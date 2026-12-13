import SymmetricSearch

private theorem cert_5_0_0_0 :
    weightedCheck [2,2,1,1,1,1] 4 [5,0,0,0] = true := by
  decide +kernel

private theorem cert_5_0_0_1 :
    weightedCheck [2,2,1,1,1,1] 2 [5,0,0,1] = true := by
  decide +kernel

private theorem cert_5_0_0_2 :
    weightedCheck [2,2,1,1,1,1] 0 [5,0,0,2] = true := by
  decide +kernel

private theorem cert_5_0_0 :
    weightedCheck [2,2,2,1,1,1,1] 4 [5,0,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_5_0_0_0
  · exact cert_5_0_0_1
  · exact cert_5_0_0_2

private theorem cert_5_0_1_0 :
    weightedCheck [2,2,1,1,1,1] 2 [5,0,1,0] = true := by
  decide +kernel

private theorem cert_5_0_1_1 :
    weightedCheck [2,2,1,1,1,1] 0 [5,0,1,1] = true := by
  decide +kernel

private theorem cert_5_0_1 :
    weightedCheck [2,2,2,1,1,1,1] 2 [5,0,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_5_0_1_0
  · exact cert_5_0_1_1

private theorem cert_5_0_2_0 :
    weightedCheck [2,2,1,1,1,1] 0 [5,0,2,0] = true := by
  decide +kernel

private theorem cert_5_0_2 :
    weightedCheck [2,2,2,1,1,1,1] 0 [5,0,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_5_0_2_0

private theorem cert_5_0 :
    weightedCheck [2,2,2,2,1,1,1,1] 4 [5,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_5_0_0
  · exact cert_5_0_1
  · exact cert_5_0_2

private theorem cert_5_1_0_0 :
    weightedCheck [2,2,1,1,1,1] 2 [5,1,0,0] = true := by
  decide +kernel

private theorem cert_5_1_0_1 :
    weightedCheck [2,2,1,1,1,1] 0 [5,1,0,1] = true := by
  decide +kernel

private theorem cert_5_1_0 :
    weightedCheck [2,2,2,1,1,1,1] 2 [5,1,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_5_1_0_0
  · exact cert_5_1_0_1

private theorem cert_5_1_1_0 :
    weightedCheck [2,2,1,1,1,1] 0 [5,1,1,0] = true := by
  decide +kernel

private theorem cert_5_1_1 :
    weightedCheck [2,2,2,1,1,1,1] 0 [5,1,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_5_1_1_0

private theorem cert_5_1 :
    weightedCheck [2,2,2,2,1,1,1,1] 2 [5,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_5_1_0
  · exact cert_5_1_1

private theorem cert_5_2_0_0 :
    weightedCheck [2,2,1,1,1,1] 0 [5,2,0,0] = true := by
  decide +kernel

private theorem cert_5_2_0 :
    weightedCheck [2,2,2,1,1,1,1] 0 [5,2,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_5_2_0_0

private theorem cert_5_2 :
    weightedCheck [2,2,2,2,1,1,1,1] 0 [5,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_5_2_0

theorem cert_5 :
    weightedCheck [2,2,2,2,2,1,1,1,1] 4 [5] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_5_0
  · exact cert_5_1
  · exact cert_5_2
