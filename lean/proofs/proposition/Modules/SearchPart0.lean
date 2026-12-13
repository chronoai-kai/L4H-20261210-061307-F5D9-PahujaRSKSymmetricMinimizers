import SymmetricSearch

private theorem cert_0_0_0_0 :
    weightedCheck [2,2,1,1,1,1] 14 [0,0,0,0] = true := by
  decide +kernel

private theorem cert_0_0_0_1 :
    weightedCheck [2,2,1,1,1,1] 12 [0,0,0,1] = true := by
  decide +kernel

private theorem cert_0_0_0_2 :
    weightedCheck [2,2,1,1,1,1] 10 [0,0,0,2] = true := by
  decide +kernel

private theorem cert_0_0_0_3 :
    weightedCheck [2,2,1,1,1,1] 8 [0,0,0,3] = true := by
  decide +kernel

private theorem cert_0_0_0_4 :
    weightedCheck [2,2,1,1,1,1] 6 [0,0,0,4] = true := by
  decide +kernel

private theorem cert_0_0_0_5 :
    weightedCheck [2,2,1,1,1,1] 4 [0,0,0,5] = true := by
  decide +kernel

private theorem cert_0_0_0_6 :
    weightedCheck [2,2,1,1,1,1] 2 [0,0,0,6] = true := by
  decide +kernel

private theorem cert_0_0_0_7 :
    weightedCheck [2,2,1,1,1,1] 0 [0,0,0,7] = true := by
  decide +kernel

private theorem cert_0_0_0 :
    weightedCheck [2,2,2,1,1,1,1] 14 [0,0,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 8 at hx
  interval_cases x
  · exact cert_0_0_0_0
  · exact cert_0_0_0_1
  · exact cert_0_0_0_2
  · exact cert_0_0_0_3
  · exact cert_0_0_0_4
  · exact cert_0_0_0_5
  · exact cert_0_0_0_6
  · exact cert_0_0_0_7

private theorem cert_0_0_1_0 :
    weightedCheck [2,2,1,1,1,1] 12 [0,0,1,0] = true := by
  decide +kernel

private theorem cert_0_0_1_1 :
    weightedCheck [2,2,1,1,1,1] 10 [0,0,1,1] = true := by
  decide +kernel

private theorem cert_0_0_1_2 :
    weightedCheck [2,2,1,1,1,1] 8 [0,0,1,2] = true := by
  decide +kernel

private theorem cert_0_0_1_3 :
    weightedCheck [2,2,1,1,1,1] 6 [0,0,1,3] = true := by
  decide +kernel

private theorem cert_0_0_1_4 :
    weightedCheck [2,2,1,1,1,1] 4 [0,0,1,4] = true := by
  decide +kernel

private theorem cert_0_0_1_5 :
    weightedCheck [2,2,1,1,1,1] 2 [0,0,1,5] = true := by
  decide +kernel

private theorem cert_0_0_1_6 :
    weightedCheck [2,2,1,1,1,1] 0 [0,0,1,6] = true := by
  decide +kernel

private theorem cert_0_0_1 :
    weightedCheck [2,2,2,1,1,1,1] 12 [0,0,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 7 at hx
  interval_cases x
  · exact cert_0_0_1_0
  · exact cert_0_0_1_1
  · exact cert_0_0_1_2
  · exact cert_0_0_1_3
  · exact cert_0_0_1_4
  · exact cert_0_0_1_5
  · exact cert_0_0_1_6

private theorem cert_0_0_2_0 :
    weightedCheck [2,2,1,1,1,1] 10 [0,0,2,0] = true := by
  decide +kernel

private theorem cert_0_0_2_1 :
    weightedCheck [2,2,1,1,1,1] 8 [0,0,2,1] = true := by
  decide +kernel

private theorem cert_0_0_2_2 :
    weightedCheck [2,2,1,1,1,1] 6 [0,0,2,2] = true := by
  decide +kernel

private theorem cert_0_0_2_3 :
    weightedCheck [2,2,1,1,1,1] 4 [0,0,2,3] = true := by
  decide +kernel

private theorem cert_0_0_2_4 :
    weightedCheck [2,2,1,1,1,1] 2 [0,0,2,4] = true := by
  decide +kernel

private theorem cert_0_0_2_5 :
    weightedCheck [2,2,1,1,1,1] 0 [0,0,2,5] = true := by
  decide +kernel

private theorem cert_0_0_2 :
    weightedCheck [2,2,2,1,1,1,1] 10 [0,0,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 6 at hx
  interval_cases x
  · exact cert_0_0_2_0
  · exact cert_0_0_2_1
  · exact cert_0_0_2_2
  · exact cert_0_0_2_3
  · exact cert_0_0_2_4
  · exact cert_0_0_2_5

private theorem cert_0_0_3_0 :
    weightedCheck [2,2,1,1,1,1] 8 [0,0,3,0] = true := by
  decide +kernel

private theorem cert_0_0_3_1 :
    weightedCheck [2,2,1,1,1,1] 6 [0,0,3,1] = true := by
  decide +kernel

private theorem cert_0_0_3_2 :
    weightedCheck [2,2,1,1,1,1] 4 [0,0,3,2] = true := by
  decide +kernel

private theorem cert_0_0_3_3 :
    weightedCheck [2,2,1,1,1,1] 2 [0,0,3,3] = true := by
  decide +kernel

private theorem cert_0_0_3_4 :
    weightedCheck [2,2,1,1,1,1] 0 [0,0,3,4] = true := by
  decide +kernel

private theorem cert_0_0_3 :
    weightedCheck [2,2,2,1,1,1,1] 8 [0,0,3] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 5 at hx
  interval_cases x
  · exact cert_0_0_3_0
  · exact cert_0_0_3_1
  · exact cert_0_0_3_2
  · exact cert_0_0_3_3
  · exact cert_0_0_3_4

private theorem cert_0_0_4_0 :
    weightedCheck [2,2,1,1,1,1] 6 [0,0,4,0] = true := by
  decide +kernel

private theorem cert_0_0_4_1 :
    weightedCheck [2,2,1,1,1,1] 4 [0,0,4,1] = true := by
  decide +kernel

private theorem cert_0_0_4_2 :
    weightedCheck [2,2,1,1,1,1] 2 [0,0,4,2] = true := by
  decide +kernel

private theorem cert_0_0_4_3 :
    weightedCheck [2,2,1,1,1,1] 0 [0,0,4,3] = true := by
  decide +kernel

private theorem cert_0_0_4 :
    weightedCheck [2,2,2,1,1,1,1] 6 [0,0,4] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 4 at hx
  interval_cases x
  · exact cert_0_0_4_0
  · exact cert_0_0_4_1
  · exact cert_0_0_4_2
  · exact cert_0_0_4_3

private theorem cert_0_0_5_0 :
    weightedCheck [2,2,1,1,1,1] 4 [0,0,5,0] = true := by
  decide +kernel

private theorem cert_0_0_5_1 :
    weightedCheck [2,2,1,1,1,1] 2 [0,0,5,1] = true := by
  decide +kernel

private theorem cert_0_0_5_2 :
    weightedCheck [2,2,1,1,1,1] 0 [0,0,5,2] = true := by
  decide +kernel

private theorem cert_0_0_5 :
    weightedCheck [2,2,2,1,1,1,1] 4 [0,0,5] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_0_0_5_0
  · exact cert_0_0_5_1
  · exact cert_0_0_5_2

private theorem cert_0_0_6_0 :
    weightedCheck [2,2,1,1,1,1] 2 [0,0,6,0] = true := by
  decide +kernel

private theorem cert_0_0_6_1 :
    weightedCheck [2,2,1,1,1,1] 0 [0,0,6,1] = true := by
  decide +kernel

private theorem cert_0_0_6 :
    weightedCheck [2,2,2,1,1,1,1] 2 [0,0,6] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_0_0_6_0
  · exact cert_0_0_6_1

private theorem cert_0_0_7_0 :
    weightedCheck [2,2,1,1,1,1] 0 [0,0,7,0] = true := by
  decide +kernel

private theorem cert_0_0_7 :
    weightedCheck [2,2,2,1,1,1,1] 0 [0,0,7] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_0_0_7_0

private theorem cert_0_0 :
    weightedCheck [2,2,2,2,1,1,1,1] 14 [0,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 8 at hx
  interval_cases x
  · exact cert_0_0_0
  · exact cert_0_0_1
  · exact cert_0_0_2
  · exact cert_0_0_3
  · exact cert_0_0_4
  · exact cert_0_0_5
  · exact cert_0_0_6
  · exact cert_0_0_7

private theorem cert_0_1_0_0 :
    weightedCheck [2,2,1,1,1,1] 12 [0,1,0,0] = true := by
  decide +kernel

private theorem cert_0_1_0_1 :
    weightedCheck [2,2,1,1,1,1] 10 [0,1,0,1] = true := by
  decide +kernel

private theorem cert_0_1_0_2 :
    weightedCheck [2,2,1,1,1,1] 8 [0,1,0,2] = true := by
  decide +kernel

private theorem cert_0_1_0_3 :
    weightedCheck [2,2,1,1,1,1] 6 [0,1,0,3] = true := by
  decide +kernel

private theorem cert_0_1_0_4 :
    weightedCheck [2,2,1,1,1,1] 4 [0,1,0,4] = true := by
  decide +kernel

private theorem cert_0_1_0_5 :
    weightedCheck [2,2,1,1,1,1] 2 [0,1,0,5] = true := by
  decide +kernel

private theorem cert_0_1_0_6 :
    weightedCheck [2,2,1,1,1,1] 0 [0,1,0,6] = true := by
  decide +kernel

private theorem cert_0_1_0 :
    weightedCheck [2,2,2,1,1,1,1] 12 [0,1,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 7 at hx
  interval_cases x
  · exact cert_0_1_0_0
  · exact cert_0_1_0_1
  · exact cert_0_1_0_2
  · exact cert_0_1_0_3
  · exact cert_0_1_0_4
  · exact cert_0_1_0_5
  · exact cert_0_1_0_6

private theorem cert_0_1_1_0 :
    weightedCheck [2,2,1,1,1,1] 10 [0,1,1,0] = true := by
  decide +kernel

private theorem cert_0_1_1_1 :
    weightedCheck [2,2,1,1,1,1] 8 [0,1,1,1] = true := by
  decide +kernel

private theorem cert_0_1_1_2 :
    weightedCheck [2,2,1,1,1,1] 6 [0,1,1,2] = true := by
  decide +kernel

private theorem cert_0_1_1_3 :
    weightedCheck [2,2,1,1,1,1] 4 [0,1,1,3] = true := by
  decide +kernel

private theorem cert_0_1_1_4 :
    weightedCheck [2,2,1,1,1,1] 2 [0,1,1,4] = true := by
  decide +kernel

private theorem cert_0_1_1_5 :
    weightedCheck [2,2,1,1,1,1] 0 [0,1,1,5] = true := by
  decide +kernel

private theorem cert_0_1_1 :
    weightedCheck [2,2,2,1,1,1,1] 10 [0,1,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 6 at hx
  interval_cases x
  · exact cert_0_1_1_0
  · exact cert_0_1_1_1
  · exact cert_0_1_1_2
  · exact cert_0_1_1_3
  · exact cert_0_1_1_4
  · exact cert_0_1_1_5

private theorem cert_0_1_2_0 :
    weightedCheck [2,2,1,1,1,1] 8 [0,1,2,0] = true := by
  decide +kernel

private theorem cert_0_1_2_1 :
    weightedCheck [2,2,1,1,1,1] 6 [0,1,2,1] = true := by
  decide +kernel

private theorem cert_0_1_2_2 :
    weightedCheck [2,2,1,1,1,1] 4 [0,1,2,2] = true := by
  decide +kernel

private theorem cert_0_1_2_3 :
    weightedCheck [2,2,1,1,1,1] 2 [0,1,2,3] = true := by
  decide +kernel

private theorem cert_0_1_2_4 :
    weightedCheck [2,2,1,1,1,1] 0 [0,1,2,4] = true := by
  decide +kernel

private theorem cert_0_1_2 :
    weightedCheck [2,2,2,1,1,1,1] 8 [0,1,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 5 at hx
  interval_cases x
  · exact cert_0_1_2_0
  · exact cert_0_1_2_1
  · exact cert_0_1_2_2
  · exact cert_0_1_2_3
  · exact cert_0_1_2_4

private theorem cert_0_1_3_0 :
    weightedCheck [2,2,1,1,1,1] 6 [0,1,3,0] = true := by
  decide +kernel

private theorem cert_0_1_3_1 :
    weightedCheck [2,2,1,1,1,1] 4 [0,1,3,1] = true := by
  decide +kernel

private theorem cert_0_1_3_2 :
    weightedCheck [2,2,1,1,1,1] 2 [0,1,3,2] = true := by
  decide +kernel

private theorem cert_0_1_3_3 :
    weightedCheck [2,2,1,1,1,1] 0 [0,1,3,3] = true := by
  decide +kernel

private theorem cert_0_1_3 :
    weightedCheck [2,2,2,1,1,1,1] 6 [0,1,3] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 4 at hx
  interval_cases x
  · exact cert_0_1_3_0
  · exact cert_0_1_3_1
  · exact cert_0_1_3_2
  · exact cert_0_1_3_3

private theorem cert_0_1_4_0 :
    weightedCheck [2,2,1,1,1,1] 4 [0,1,4,0] = true := by
  decide +kernel

private theorem cert_0_1_4_1 :
    weightedCheck [2,2,1,1,1,1] 2 [0,1,4,1] = true := by
  decide +kernel

private theorem cert_0_1_4_2 :
    weightedCheck [2,2,1,1,1,1] 0 [0,1,4,2] = true := by
  decide +kernel

private theorem cert_0_1_4 :
    weightedCheck [2,2,2,1,1,1,1] 4 [0,1,4] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_0_1_4_0
  · exact cert_0_1_4_1
  · exact cert_0_1_4_2

private theorem cert_0_1_5_0 :
    weightedCheck [2,2,1,1,1,1] 2 [0,1,5,0] = true := by
  decide +kernel

private theorem cert_0_1_5_1 :
    weightedCheck [2,2,1,1,1,1] 0 [0,1,5,1] = true := by
  decide +kernel

private theorem cert_0_1_5 :
    weightedCheck [2,2,2,1,1,1,1] 2 [0,1,5] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_0_1_5_0
  · exact cert_0_1_5_1

private theorem cert_0_1_6_0 :
    weightedCheck [2,2,1,1,1,1] 0 [0,1,6,0] = true := by
  decide +kernel

private theorem cert_0_1_6 :
    weightedCheck [2,2,2,1,1,1,1] 0 [0,1,6] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_0_1_6_0

private theorem cert_0_1 :
    weightedCheck [2,2,2,2,1,1,1,1] 12 [0,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 7 at hx
  interval_cases x
  · exact cert_0_1_0
  · exact cert_0_1_1
  · exact cert_0_1_2
  · exact cert_0_1_3
  · exact cert_0_1_4
  · exact cert_0_1_5
  · exact cert_0_1_6

private theorem cert_0_2_0_0 :
    weightedCheck [2,2,1,1,1,1] 10 [0,2,0,0] = true := by
  decide +kernel

private theorem cert_0_2_0_1 :
    weightedCheck [2,2,1,1,1,1] 8 [0,2,0,1] = true := by
  decide +kernel

private theorem cert_0_2_0_2 :
    weightedCheck [2,2,1,1,1,1] 6 [0,2,0,2] = true := by
  decide +kernel

private theorem cert_0_2_0_3 :
    weightedCheck [2,2,1,1,1,1] 4 [0,2,0,3] = true := by
  decide +kernel

private theorem cert_0_2_0_4 :
    weightedCheck [2,2,1,1,1,1] 2 [0,2,0,4] = true := by
  decide +kernel

private theorem cert_0_2_0_5 :
    weightedCheck [2,2,1,1,1,1] 0 [0,2,0,5] = true := by
  decide +kernel

private theorem cert_0_2_0 :
    weightedCheck [2,2,2,1,1,1,1] 10 [0,2,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 6 at hx
  interval_cases x
  · exact cert_0_2_0_0
  · exact cert_0_2_0_1
  · exact cert_0_2_0_2
  · exact cert_0_2_0_3
  · exact cert_0_2_0_4
  · exact cert_0_2_0_5

private theorem cert_0_2_1_0 :
    weightedCheck [2,2,1,1,1,1] 8 [0,2,1,0] = true := by
  decide +kernel

private theorem cert_0_2_1_1 :
    weightedCheck [2,2,1,1,1,1] 6 [0,2,1,1] = true := by
  decide +kernel

private theorem cert_0_2_1_2 :
    weightedCheck [2,2,1,1,1,1] 4 [0,2,1,2] = true := by
  decide +kernel

private theorem cert_0_2_1_3 :
    weightedCheck [2,2,1,1,1,1] 2 [0,2,1,3] = true := by
  decide +kernel

private theorem cert_0_2_1_4 :
    weightedCheck [2,2,1,1,1,1] 0 [0,2,1,4] = true := by
  decide +kernel

private theorem cert_0_2_1 :
    weightedCheck [2,2,2,1,1,1,1] 8 [0,2,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 5 at hx
  interval_cases x
  · exact cert_0_2_1_0
  · exact cert_0_2_1_1
  · exact cert_0_2_1_2
  · exact cert_0_2_1_3
  · exact cert_0_2_1_4

private theorem cert_0_2_2_0 :
    weightedCheck [2,2,1,1,1,1] 6 [0,2,2,0] = true := by
  decide +kernel

private theorem cert_0_2_2_1 :
    weightedCheck [2,2,1,1,1,1] 4 [0,2,2,1] = true := by
  decide +kernel

private theorem cert_0_2_2_2 :
    weightedCheck [2,2,1,1,1,1] 2 [0,2,2,2] = true := by
  decide +kernel

private theorem cert_0_2_2_3 :
    weightedCheck [2,2,1,1,1,1] 0 [0,2,2,3] = true := by
  decide +kernel

private theorem cert_0_2_2 :
    weightedCheck [2,2,2,1,1,1,1] 6 [0,2,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 4 at hx
  interval_cases x
  · exact cert_0_2_2_0
  · exact cert_0_2_2_1
  · exact cert_0_2_2_2
  · exact cert_0_2_2_3

private theorem cert_0_2_3_0 :
    weightedCheck [2,2,1,1,1,1] 4 [0,2,3,0] = true := by
  decide +kernel

private theorem cert_0_2_3_1 :
    weightedCheck [2,2,1,1,1,1] 2 [0,2,3,1] = true := by
  decide +kernel

private theorem cert_0_2_3_2 :
    weightedCheck [2,2,1,1,1,1] 0 [0,2,3,2] = true := by
  decide +kernel

private theorem cert_0_2_3 :
    weightedCheck [2,2,2,1,1,1,1] 4 [0,2,3] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_0_2_3_0
  · exact cert_0_2_3_1
  · exact cert_0_2_3_2

private theorem cert_0_2_4_0 :
    weightedCheck [2,2,1,1,1,1] 2 [0,2,4,0] = true := by
  decide +kernel

private theorem cert_0_2_4_1 :
    weightedCheck [2,2,1,1,1,1] 0 [0,2,4,1] = true := by
  decide +kernel

private theorem cert_0_2_4 :
    weightedCheck [2,2,2,1,1,1,1] 2 [0,2,4] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_0_2_4_0
  · exact cert_0_2_4_1

private theorem cert_0_2_5_0 :
    weightedCheck [2,2,1,1,1,1] 0 [0,2,5,0] = true := by
  decide +kernel

private theorem cert_0_2_5 :
    weightedCheck [2,2,2,1,1,1,1] 0 [0,2,5] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_0_2_5_0

private theorem cert_0_2 :
    weightedCheck [2,2,2,2,1,1,1,1] 10 [0,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 6 at hx
  interval_cases x
  · exact cert_0_2_0
  · exact cert_0_2_1
  · exact cert_0_2_2
  · exact cert_0_2_3
  · exact cert_0_2_4
  · exact cert_0_2_5

private theorem cert_0_3_0_0 :
    weightedCheck [2,2,1,1,1,1] 8 [0,3,0,0] = true := by
  decide +kernel

private theorem cert_0_3_0_1 :
    weightedCheck [2,2,1,1,1,1] 6 [0,3,0,1] = true := by
  decide +kernel

private theorem cert_0_3_0_2 :
    weightedCheck [2,2,1,1,1,1] 4 [0,3,0,2] = true := by
  decide +kernel

private theorem cert_0_3_0_3 :
    weightedCheck [2,2,1,1,1,1] 2 [0,3,0,3] = true := by
  decide +kernel

private theorem cert_0_3_0_4 :
    weightedCheck [2,2,1,1,1,1] 0 [0,3,0,4] = true := by
  decide +kernel

private theorem cert_0_3_0 :
    weightedCheck [2,2,2,1,1,1,1] 8 [0,3,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 5 at hx
  interval_cases x
  · exact cert_0_3_0_0
  · exact cert_0_3_0_1
  · exact cert_0_3_0_2
  · exact cert_0_3_0_3
  · exact cert_0_3_0_4

private theorem cert_0_3_1_0 :
    weightedCheck [2,2,1,1,1,1] 6 [0,3,1,0] = true := by
  decide +kernel

private theorem cert_0_3_1_1 :
    weightedCheck [2,2,1,1,1,1] 4 [0,3,1,1] = true := by
  decide +kernel

private theorem cert_0_3_1_2 :
    weightedCheck [2,2,1,1,1,1] 2 [0,3,1,2] = true := by
  decide +kernel

private theorem cert_0_3_1_3 :
    weightedCheck [2,2,1,1,1,1] 0 [0,3,1,3] = true := by
  decide +kernel

private theorem cert_0_3_1 :
    weightedCheck [2,2,2,1,1,1,1] 6 [0,3,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 4 at hx
  interval_cases x
  · exact cert_0_3_1_0
  · exact cert_0_3_1_1
  · exact cert_0_3_1_2
  · exact cert_0_3_1_3

private theorem cert_0_3_2_0 :
    weightedCheck [2,2,1,1,1,1] 4 [0,3,2,0] = true := by
  decide +kernel

private theorem cert_0_3_2_1 :
    weightedCheck [2,2,1,1,1,1] 2 [0,3,2,1] = true := by
  decide +kernel

private theorem cert_0_3_2_2 :
    weightedCheck [2,2,1,1,1,1] 0 [0,3,2,2] = true := by
  decide +kernel

private theorem cert_0_3_2 :
    weightedCheck [2,2,2,1,1,1,1] 4 [0,3,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_0_3_2_0
  · exact cert_0_3_2_1
  · exact cert_0_3_2_2

private theorem cert_0_3_3_0 :
    weightedCheck [2,2,1,1,1,1] 2 [0,3,3,0] = true := by
  decide +kernel

private theorem cert_0_3_3_1 :
    weightedCheck [2,2,1,1,1,1] 0 [0,3,3,1] = true := by
  decide +kernel

private theorem cert_0_3_3 :
    weightedCheck [2,2,2,1,1,1,1] 2 [0,3,3] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_0_3_3_0
  · exact cert_0_3_3_1

private theorem cert_0_3_4_0 :
    weightedCheck [2,2,1,1,1,1] 0 [0,3,4,0] = true := by
  decide +kernel

private theorem cert_0_3_4 :
    weightedCheck [2,2,2,1,1,1,1] 0 [0,3,4] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_0_3_4_0

private theorem cert_0_3 :
    weightedCheck [2,2,2,2,1,1,1,1] 8 [0,3] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 5 at hx
  interval_cases x
  · exact cert_0_3_0
  · exact cert_0_3_1
  · exact cert_0_3_2
  · exact cert_0_3_3
  · exact cert_0_3_4

private theorem cert_0_4_0_0 :
    weightedCheck [2,2,1,1,1,1] 6 [0,4,0,0] = true := by
  decide +kernel

private theorem cert_0_4_0_1 :
    weightedCheck [2,2,1,1,1,1] 4 [0,4,0,1] = true := by
  decide +kernel

private theorem cert_0_4_0_2 :
    weightedCheck [2,2,1,1,1,1] 2 [0,4,0,2] = true := by
  decide +kernel

private theorem cert_0_4_0_3 :
    weightedCheck [2,2,1,1,1,1] 0 [0,4,0,3] = true := by
  decide +kernel

private theorem cert_0_4_0 :
    weightedCheck [2,2,2,1,1,1,1] 6 [0,4,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 4 at hx
  interval_cases x
  · exact cert_0_4_0_0
  · exact cert_0_4_0_1
  · exact cert_0_4_0_2
  · exact cert_0_4_0_3

private theorem cert_0_4_1_0 :
    weightedCheck [2,2,1,1,1,1] 4 [0,4,1,0] = true := by
  decide +kernel

private theorem cert_0_4_1_1 :
    weightedCheck [2,2,1,1,1,1] 2 [0,4,1,1] = true := by
  decide +kernel

private theorem cert_0_4_1_2 :
    weightedCheck [2,2,1,1,1,1] 0 [0,4,1,2] = true := by
  decide +kernel

private theorem cert_0_4_1 :
    weightedCheck [2,2,2,1,1,1,1] 4 [0,4,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_0_4_1_0
  · exact cert_0_4_1_1
  · exact cert_0_4_1_2

private theorem cert_0_4_2_0 :
    weightedCheck [2,2,1,1,1,1] 2 [0,4,2,0] = true := by
  decide +kernel

private theorem cert_0_4_2_1 :
    weightedCheck [2,2,1,1,1,1] 0 [0,4,2,1] = true := by
  decide +kernel

private theorem cert_0_4_2 :
    weightedCheck [2,2,2,1,1,1,1] 2 [0,4,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_0_4_2_0
  · exact cert_0_4_2_1

private theorem cert_0_4_3_0 :
    weightedCheck [2,2,1,1,1,1] 0 [0,4,3,0] = true := by
  decide +kernel

private theorem cert_0_4_3 :
    weightedCheck [2,2,2,1,1,1,1] 0 [0,4,3] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_0_4_3_0

private theorem cert_0_4 :
    weightedCheck [2,2,2,2,1,1,1,1] 6 [0,4] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 4 at hx
  interval_cases x
  · exact cert_0_4_0
  · exact cert_0_4_1
  · exact cert_0_4_2
  · exact cert_0_4_3

private theorem cert_0_5_0_0 :
    weightedCheck [2,2,1,1,1,1] 4 [0,5,0,0] = true := by
  decide +kernel

private theorem cert_0_5_0_1 :
    weightedCheck [2,2,1,1,1,1] 2 [0,5,0,1] = true := by
  decide +kernel

private theorem cert_0_5_0_2 :
    weightedCheck [2,2,1,1,1,1] 0 [0,5,0,2] = true := by
  decide +kernel

private theorem cert_0_5_0 :
    weightedCheck [2,2,2,1,1,1,1] 4 [0,5,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_0_5_0_0
  · exact cert_0_5_0_1
  · exact cert_0_5_0_2

private theorem cert_0_5_1_0 :
    weightedCheck [2,2,1,1,1,1] 2 [0,5,1,0] = true := by
  decide +kernel

private theorem cert_0_5_1_1 :
    weightedCheck [2,2,1,1,1,1] 0 [0,5,1,1] = true := by
  decide +kernel

private theorem cert_0_5_1 :
    weightedCheck [2,2,2,1,1,1,1] 2 [0,5,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_0_5_1_0
  · exact cert_0_5_1_1

private theorem cert_0_5_2_0 :
    weightedCheck [2,2,1,1,1,1] 0 [0,5,2,0] = true := by
  decide +kernel

private theorem cert_0_5_2 :
    weightedCheck [2,2,2,1,1,1,1] 0 [0,5,2] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_0_5_2_0

private theorem cert_0_5 :
    weightedCheck [2,2,2,2,1,1,1,1] 4 [0,5] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact cert_0_5_0
  · exact cert_0_5_1
  · exact cert_0_5_2

private theorem cert_0_6_0_0 :
    weightedCheck [2,2,1,1,1,1] 2 [0,6,0,0] = true := by
  decide +kernel

private theorem cert_0_6_0_1 :
    weightedCheck [2,2,1,1,1,1] 0 [0,6,0,1] = true := by
  decide +kernel

private theorem cert_0_6_0 :
    weightedCheck [2,2,2,1,1,1,1] 2 [0,6,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_0_6_0_0
  · exact cert_0_6_0_1

private theorem cert_0_6_1_0 :
    weightedCheck [2,2,1,1,1,1] 0 [0,6,1,0] = true := by
  decide +kernel

private theorem cert_0_6_1 :
    weightedCheck [2,2,2,1,1,1,1] 0 [0,6,1] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_0_6_1_0

private theorem cert_0_6 :
    weightedCheck [2,2,2,2,1,1,1,1] 2 [0,6] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact cert_0_6_0
  · exact cert_0_6_1

private theorem cert_0_7_0_0 :
    weightedCheck [2,2,1,1,1,1] 0 [0,7,0,0] = true := by
  decide +kernel

private theorem cert_0_7_0 :
    weightedCheck [2,2,2,1,1,1,1] 0 [0,7,0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_0_7_0_0

private theorem cert_0_7 :
    weightedCheck [2,2,2,2,1,1,1,1] 0 [0,7] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 1 at hx
  interval_cases x
  · exact cert_0_7_0

theorem cert_0 :
    weightedCheck [2,2,2,2,2,1,1,1,1] 14 [0] = true := by
  apply weightedCheck_cons
  intro x hx
  change x < 8 at hx
  interval_cases x
  · exact cert_0_0
  · exact cert_0_1
  · exact cert_0_2
  · exact cert_0_3
  · exact cert_0_4
  · exact cert_0_5
  · exact cert_0_6
  · exact cert_0_7
