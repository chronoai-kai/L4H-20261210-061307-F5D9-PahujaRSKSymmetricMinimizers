import SymmetricMatrices

def symmetricSafe (entries : List ℕ) : Bool :=
  let matrix := symmetricMatrix entries
  if pahujaShape matrix = pahujaWitnessShape then
    decide (29 ≤ pahujaInversions matrix)
  else true

def weightedCheck : List ℕ → ℕ → List ℕ → Bool
  | [], total, initial => if total = 0 then symmetricSafe initial else true
  | weight :: weights, total, initial =>
      (List.range (total / weight + 1)).all fun count =>
        weightedCheck weights (total - weight * count) (initial ++ [count])

theorem weightedCheck_sound (weights : List ℕ)
    (positive : ∀ w ∈ weights, 0 < w) (total : ℕ) (initial entries : List ℕ)
    (length_eq : entries.length = weights.length)
    (weight_eq : weightedSum weights entries = total)
    (checked : weightedCheck weights total initial = true) :
    symmetricSafe (initial ++ entries) = true := by
  induction weights generalizing total initial entries with
  | nil =>
    cases entries with
    | nil =>
      have hz : total = 0 := by simpa [weightedSum] using weight_eq.symm
      rw [hz] at checked
      simpa [weightedCheck] using checked
    | cons x xs => simp at length_eq
  | cons w ws ih =>
    cases entries with
    | nil => simp at length_eq
    | cons x xs =>
      have hw : 0 < w := positive w (by simp)
      have htail : weightedSum ws xs + w * x = total := by
        simpa only [weightedSum, List.zipWith_cons_cons, List.sum_cons, Nat.add_comm] using weight_eq
      have hx : x < total / w + 1 := by
        apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le hw).2
        rw [Nat.mul_comm]
        omega
      have hc := List.all_eq_true.mp (show
        (List.range (total / w + 1)).all (fun y =>
          weightedCheck ws (total - w * y) (initial ++ [y])) = true from checked)
        x (List.mem_range.mpr hx)
      have check := ih (fun v hv => positive v (by simp [hv])) (total - w * x)
        (initial ++ [x]) xs (by simpa using length_eq) (by omega) hc
      simpa only [List.append_assoc, List.singleton_append] using check

theorem symmetric_inv_lower (checked : weightedCheck symmetricEntryWeights 14 [] = true)
    (matrix : Fin 4 → Fin 4 → ℕ) (symm : ∀ i j, matrix i j = matrix j i)
    (shape : pahujaShape matrix = pahujaWitnessShape) : 29 ≤ pahujaInversions matrix := by
  have hsize := pahujaShape_sum matrix
  rw [shape] at hsize
  have weight_eq : weightedSum symmetricEntryWeights (symmetricEntries matrix) = 14 := by
    rw [symmetricEntries_sum matrix symm, ← hsize]
    rfl
  have good := weightedCheck_sound symmetricEntryWeights (by decide) 14 []
    (symmetricEntries matrix) (by rfl) weight_eq checked
  simpa [symmetricSafe, symmetricMatrix_entries matrix symm, shape] using good

theorem weightedCheck_cons (w : ℕ) (ws : List ℕ) (total : ℕ) (initial : List ℕ)
    (children : ∀ x < total / w + 1,
      weightedCheck ws (total - w * x) (initial ++ [x]) = true) :
    weightedCheck (w :: ws) total initial = true := by
  rw [weightedCheck, List.all_eq_true]
  exact fun x hx => children x (List.mem_range.mp hx)
