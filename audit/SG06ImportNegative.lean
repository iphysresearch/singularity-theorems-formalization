import SingularityLab.MatrixODE.TidalVanish

/-!
# SG-06 single-module import negative control (expected to FAIL at line 10)

With only `TidalVanish` imported, the SG-05 averaged theorem must not be visible.
-/

-- expected error: unknown constant
#check @SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg
