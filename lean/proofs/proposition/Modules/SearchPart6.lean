import SymmetricSearch

private theorem cert_6_0_0_0 :
    weightedCheck [2,2,1,1,1,1] 2 [6,0,0,0] = true := by
  decide +kernel

private theorem cert_6_0_0_1 :
    weightedCheck [2,2,1,1,1,1] 0 [6,0,0,1] = true := by
  decide +kernel

private theorem cert_6_0_0 :
    weightedCheck [2,2,2,1,1,1,1] 2 [6,0,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_6_0_0_0
  · exact cert_6_0_0_1

private theorem cert_6_0_1_0 :
    weightedCheck [2,2,1,1,1,1] 0 [6,0,1,0] = true := by
  decide +kernel

private theorem cert_6_0_1 :
    weightedCheck [2,2,2,1,1,1,1] 0 [6,0,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_6_0_1_0

private theorem cert_6_0 :
    weightedCheck [2,2,2,2,1,1,1,1] 2 [6,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_6_0_0
  · exact cert_6_0_1

private theorem cert_6_1_0_0 :
    weightedCheck [2,2,1,1,1,1] 0 [6,1,0,0] = true := by
  decide +kernel

private theorem cert_6_1_0 :
    weightedCheck [2,2,2,1,1,1,1] 0 [6,1,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_6_1_0_0

private theorem cert_6_1 :
    weightedCheck [2,2,2,2,1,1,1,1] 0 [6,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_6_1_0

theorem cert_6 :
    weightedCheck [2,2,2,2,2,1,1,1,1] 2 [6] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_6_0
  · exact cert_6_1
