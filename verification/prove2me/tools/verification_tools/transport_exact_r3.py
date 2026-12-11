#!/usr/bin/env python3
"""Use supported exact-name filters; full-text search treats underscore names as >8 words."""
from pathlib import Path
import sys
import urllib.parse
sys.path.insert(0,str(Path(__file__).resolve().parent))
import transport_network_r2 as network
core=network.core

def exact_lookup_path(path):
 parsed=urllib.parse.urlsplit(path)
 if parsed.path not in ('/definitions','/theorems'):return path
 params=urllib.parse.parse_qs(parsed.query,keep_blank_values=True)
 if 'q' not in params:return path
 field='definition_name' if parsed.path=='/definitions' else 'theorem_name'
 values=params.pop('q')
 if len(values)!=1 or field in params:raise ValueError('Ambiguous exact-name lookup parameters')
 params[field]=values
 return urllib.parse.urlunsplit(('', '',parsed.path,urllib.parse.urlencode(params,doseq=True),parsed.fragment))

class ExactReadClient(network.ReadRetryClient):
 def request(self,method,path,body=None,mime='application/json',auth=True):
  if method=='GET':path=exact_lookup_path(path)
  return super().request(method,path,body,mime,auth)
core.Client=ExactReadClient
if __name__=='__main__':core.main()
