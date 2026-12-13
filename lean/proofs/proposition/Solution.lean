import Target
import SearchPart0
import SearchPart1
import SearchPart2
import SearchPart3
import SearchPart4
import SearchPart5
import SearchPart6
import SearchPart7

private theorem checked : weightedCheck symmetricEntryWeights 14 [] = true := by
  change weightedCheck [2,2,2,2,2,2,1,1,1,1] 14 [] = true
  apply weightedCheck_cons
  intro x hx
  change x < 8 at hx
  interval_cases x
  · exact cert_0
  · exact cert_1
  · exact cert_2
  · exact cert_3
  · exact cert_4
  · exact cert_5
  · exact cert_6
  · exact cert_7

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  apply pahuja_counterexample_of_symmetric_lower_bound
  exact symmetric_inv_lower checked
