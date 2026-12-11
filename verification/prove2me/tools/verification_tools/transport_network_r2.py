#!/usr/bin/env python3
"""Retry transient authenticated GETs; mathematical payloads and POST policy unchanged.

Authentication refresh POSTs are attempted once, outside GET retries. The
refresh guard also prevents a base-client expiry check from making a failed
refresh look like a retryable GET transport error.
"""
from pathlib import Path
import http.client
import ssl
import sys
import time
import urllib.error

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "release/c2_fullproof_20261211/scripts"))
import transport as core

BaseClient = core.Client
READ_ERRORS = (urllib.error.URLError, TimeoutError, ConnectionError,
               ssl.SSLEOFError, ssl.SSLZeroReturnError,
               http.client.IncompleteRead, http.client.BadStatusLine)


class AuthenticationRefreshError(RuntimeError):
    """Never caught by a GET retry, including refresh triggered by BaseClient."""


class ReadRetryClient(BaseClient):
    def refresh(self):
        try:
            return super().refresh()
        except Exception as error:
            raise AuthenticationRefreshError("Authentication refresh failed: " + type(error).__name__) from error

    def request(self, method, path, body=None, mime="application/json", auth=True):
        if method != "GET":
            return super().request(method, path, body, mime, auth)
        for attempt in range(6):
            # Separate auth action: a failed refresh is never retried here.
            # Margin covers the bounded retry interval and the base recheck.
            if auth and (not self.token or time.time() + 60 >= self.expiry):
                self.refresh()
            try:
                status, row = super().request(method, path, body, mime, auth)
                if status not in (429, 500, 502, 503, 504) or attempt == 5:
                    return status, row
                reason = "HTTP " + str(status)
            except READ_ERRORS as error:
                if attempt == 5:
                    raise
                reason = type(error).__name__
            print("READ-ONLY RETRY", path, "attempt", attempt + 1, "reason", reason, flush=True)
            time.sleep(min(2 ** attempt, 16))


core.Client = ReadRetryClient
if __name__ == "__main__":
    core.main()
