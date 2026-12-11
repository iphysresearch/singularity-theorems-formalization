import SingularityLab.Geometry.PlaneWaveAverage

/-!
# SG-07 single-module import negative control (expected to FAIL at line 10)

With only `PlaneWaveAverage` imported, the strictness root must not be visible.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.PlaneWave.planeWave_curvature_pair_strictness
