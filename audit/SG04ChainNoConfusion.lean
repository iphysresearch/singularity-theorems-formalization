import SingularityLab

/-! SG-04 supplement: full (untruncated) type of the auto-generated `Chain.noConfusion`
(SG-03 appendix printed it with the default `pp.deepTerms false`, eliding the deep tail). -/

set_option pp.deepTerms true
set_option pp.maxSteps 100000000
set_option pp.proofs true
set_option pp.funBinderTypes true
#check @SingularityLab.Geometry.LorentzSpacetime.Chain.noConfusion

set_option pp.all true in
#check @SingularityLab.Geometry.LorentzSpacetime.Chain.noConfusion
