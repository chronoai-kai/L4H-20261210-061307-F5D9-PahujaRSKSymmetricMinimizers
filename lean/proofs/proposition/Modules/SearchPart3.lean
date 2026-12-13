import SymmetricSearch

private theorem cert_3_0_0_0 :
    weightedCheck [2,2,1,1,1,1] 8 [3,0,0,0] = true := by
  decide +kernel

private theorem cert_3_0_0_1 :
    weightedCheck [2,2,1,1,1,1] 6 [3,0,0,1] = true := by
  decide +kernel

private theorem cert_3_0_0_2 :
    weightedCheck [2,2,1,1,1,1] 4 [3,0,0,2] = true := by
  decide +kernel

private theorem cert_3_0_0_3 :
    weightedCheck [2,2,1,1,1,1] 2 [3,0,0,3] = true := by
  decide +kernel

private theorem cert_3_0_0_4 :
    weightedCheck [2,2,1,1,1,1] 0 [3,0,0,4] = true := by
  decide +kernel

private theorem cert_3_0_0 :
    weightedCheck [2,2,2,1,1,1,1] 8 [3,0,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 5 at hx
  interval_cases x
  · exact cert_3_0_0_0
  · exact cert_3_0_0_1
  · exact cert_3_0_0_2
  · exact cert_3_0_0_3
  · exact cert_3_0_0_4

private theorem cert_3_0_1_0 :
    weightedCheck [2,2,1,1,1,1] 6 [3,0,1,0] = true := by
  decide +kernel

private theorem cert_3_0_1_1 :
    weightedCheck [2,2,1,1,1,1] 4 [3,0,1,1] = true := by
  decide +kernel

private theorem cert_3_0_1_2 :
    weightedCheck [2,2,1,1,1,1] 2 [3,0,1,2] = true := by
  decide +kernel

private theorem cert_3_0_1_3 :
    weightedCheck [2,2,1,1,1,1] 0 [3,0,1,3] = true := by
  decide +kernel

private theorem cert_3_0_1 :
    weightedCheck [2,2,2,1,1,1,1] 6 [3,0,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 4 at hx
  interval_cases x
  · exact cert_3_0_1_0
  · exact cert_3_0_1_1
  · exact cert_3_0_1_2
  · exact cert_3_0_1_3

private theorem cert_3_0_2_0 :
    weightedCheck [2,2,1,1,1,1] 4 [3,0,2,0] = true := by
  decide +kernel

private theorem cert_3_0_2_1 :
    weightedCheck [2,2,1,1,1,1] 2 [3,0,2,1] = true := by
  decide +kernel

private theorem cert_3_0_2_2 :
    weightedCheck [2,2,1,1,1,1] 0 [3,0,2,2] = true := by
  decide +kernel

private theorem cert_3_0_2 :
    weightedCheck [2,2,2,1,1,1,1] 4 [3,0,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_3_0_2_0
  · exact cert_3_0_2_1
  · exact cert_3_0_2_2

private theorem cert_3_0_3_0 :
    weightedCheck [2,2,1,1,1,1] 2 [3,0,3,0] = true := by
  decide +kernel

private theorem cert_3_0_3_1 :
    weightedCheck [2,2,1,1,1,1] 0 [3,0,3,1] = true := by
  decide +kernel

private theorem cert_3_0_3 :
    weightedCheck [2,2,2,1,1,1,1] 2 [3,0,3] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_3_0_3_0
  · exact cert_3_0_3_1

private theorem cert_3_0_4_0 :
    weightedCheck [2,2,1,1,1,1] 0 [3,0,4,0] = true := by
  decide +kernel

private theorem cert_3_0_4 :
    weightedCheck [2,2,2,1,1,1,1] 0 [3,0,4] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_3_0_4_0

private theorem cert_3_0 :
    weightedCheck [2,2,2,2,1,1,1,1] 8 [3,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 5 at hx
  interval_cases x
  · exact cert_3_0_0
  · exact cert_3_0_1
  · exact cert_3_0_2
  · exact cert_3_0_3
  · exact cert_3_0_4

private theorem cert_3_1_0_0 :
    weightedCheck [2,2,1,1,1,1] 6 [3,1,0,0] = true := by
  decide +kernel

private theorem cert_3_1_0_1 :
    weightedCheck [2,2,1,1,1,1] 4 [3,1,0,1] = true := by
  decide +kernel

private theorem cert_3_1_0_2 :
    weightedCheck [2,2,1,1,1,1] 2 [3,1,0,2] = true := by
  decide +kernel

private theorem cert_3_1_0_3 :
    weightedCheck [2,2,1,1,1,1] 0 [3,1,0,3] = true := by
  decide +kernel

private theorem cert_3_1_0 :
    weightedCheck [2,2,2,1,1,1,1] 6 [3,1,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 4 at hx
  interval_cases x
  · exact cert_3_1_0_0
  · exact cert_3_1_0_1
  · exact cert_3_1_0_2
  · exact cert_3_1_0_3

private theorem cert_3_1_1_0 :
    weightedCheck [2,2,1,1,1,1] 4 [3,1,1,0] = true := by
  decide +kernel

private theorem cert_3_1_1_1 :
    weightedCheck [2,2,1,1,1,1] 2 [3,1,1,1] = true := by
  decide +kernel

private theorem cert_3_1_1_2 :
    weightedCheck [2,2,1,1,1,1] 0 [3,1,1,2] = true := by
  decide +kernel

private theorem cert_3_1_1 :
    weightedCheck [2,2,2,1,1,1,1] 4 [3,1,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_3_1_1_0
  · exact cert_3_1_1_1
  · exact cert_3_1_1_2

private theorem cert_3_1_2_0 :
    weightedCheck [2,2,1,1,1,1] 2 [3,1,2,0] = true := by
  decide +kernel

private theorem cert_3_1_2_1 :
    weightedCheck [2,2,1,1,1,1] 0 [3,1,2,1] = true := by
  decide +kernel

private theorem cert_3_1_2 :
    weightedCheck [2,2,2,1,1,1,1] 2 [3,1,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_3_1_2_0
  · exact cert_3_1_2_1

private theorem cert_3_1_3_0 :
    weightedCheck [2,2,1,1,1,1] 0 [3,1,3,0] = true := by
  decide +kernel

private theorem cert_3_1_3 :
    weightedCheck [2,2,2,1,1,1,1] 0 [3,1,3] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_3_1_3_0

private theorem cert_3_1 :
    weightedCheck [2,2,2,2,1,1,1,1] 6 [3,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 4 at hx
  interval_cases x
  · exact cert_3_1_0
  · exact cert_3_1_1
  · exact cert_3_1_2
  · exact cert_3_1_3

private theorem cert_3_2_0_0 :
    weightedCheck [2,2,1,1,1,1] 4 [3,2,0,0] = true := by
  decide +kernel

private theorem cert_3_2_0_1 :
    weightedCheck [2,2,1,1,1,1] 2 [3,2,0,1] = true := by
  decide +kernel

private theorem cert_3_2_0_2 :
    weightedCheck [2,2,1,1,1,1] 0 [3,2,0,2] = true := by
  decide +kernel

private theorem cert_3_2_0 :
    weightedCheck [2,2,2,1,1,1,1] 4 [3,2,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_3_2_0_0
  · exact cert_3_2_0_1
  · exact cert_3_2_0_2

private theorem cert_3_2_1_0 :
    weightedCheck [2,2,1,1,1,1] 2 [3,2,1,0] = true := by
  decide +kernel

private theorem cert_3_2_1_1 :
    weightedCheck [2,2,1,1,1,1] 0 [3,2,1,1] = true := by
  decide +kernel

private theorem cert_3_2_1 :
    weightedCheck [2,2,2,1,1,1,1] 2 [3,2,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_3_2_1_0
  · exact cert_3_2_1_1

private theorem cert_3_2_2_0 :
    weightedCheck [2,2,1,1,1,1] 0 [3,2,2,0] = true := by
  decide +kernel

private theorem cert_3_2_2 :
    weightedCheck [2,2,2,1,1,1,1] 0 [3,2,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_3_2_2_0

private theorem cert_3_2 :
    weightedCheck [2,2,2,2,1,1,1,1] 4 [3,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_3_2_0
  · exact cert_3_2_1
  · exact cert_3_2_2

private theorem cert_3_3_0_0 :
    weightedCheck [2,2,1,1,1,1] 2 [3,3,0,0] = true := by
  decide +kernel

private theorem cert_3_3_0_1 :
    weightedCheck [2,2,1,1,1,1] 0 [3,3,0,1] = true := by
  decide +kernel

private theorem cert_3_3_0 :
    weightedCheck [2,2,2,1,1,1,1] 2 [3,3,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_3_3_0_0
  · exact cert_3_3_0_1

private theorem cert_3_3_1_0 :
    weightedCheck [2,2,1,1,1,1] 0 [3,3,1,0] = true := by
  decide +kernel

private theorem cert_3_3_1 :
    weightedCheck [2,2,2,1,1,1,1] 0 [3,3,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_3_3_1_0

private theorem cert_3_3 :
    weightedCheck [2,2,2,2,1,1,1,1] 2 [3,3] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_3_3_0
  · exact cert_3_3_1

private theorem cert_3_4_0_0 :
    weightedCheck [2,2,1,1,1,1] 0 [3,4,0,0] = true := by
  decide +kernel

private theorem cert_3_4_0 :
    weightedCheck [2,2,2,1,1,1,1] 0 [3,4,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_3_4_0_0

private theorem cert_3_4 :
    weightedCheck [2,2,2,2,1,1,1,1] 0 [3,4] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_3_4_0

theorem cert_3 :
    weightedCheck [2,2,2,2,2,1,1,1,1] 8 [3] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 5 at hx
  interval_cases x
  · exact cert_3_0
  · exact cert_3_1
  · exact cert_3_2
  · exact cert_3_3
  · exact cert_3_4
