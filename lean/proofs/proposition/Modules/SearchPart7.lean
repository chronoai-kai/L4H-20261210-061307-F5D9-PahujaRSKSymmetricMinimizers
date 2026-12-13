import SymmetricSearch

private theorem cert_7_0_0_0 :
    weightedCheck [2,2,1,1,1,1] 0 [7,0,0,0] = true := by
  decide +kernel

private theorem cert_7_0_0 :
    weightedCheck [2,2,2,1,1,1,1] 0 [7,0,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_7_0_0_0

private theorem cert_7_0 :
    weightedCheck [2,2,2,2,1,1,1,1] 0 [7,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_7_0_0

theorem cert_7 :
    weightedCheck [2,2,2,2,2,1,1,1,1] 0 [7] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_7_0
