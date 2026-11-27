import OMAStatements.S_oeis_a002449

open OMA.S_oeis_a002449

private theorem nested_sum (n i : ℕ) : H n i = c (n + 1) (2 * i) := by
  induction n generalizing i with
  | zero => simp [H, c]
  | succ n ih =>
      simp only [H.eq_2, c.eq_2]
      exact Finset.sum_congr rfl (fun j _ => ih j)

theorem OMA.solution : type_of% @OMA.S_oeis_a002449.main := by
  intro n _
  rw [nested_sum]
  change (∑ m ∈ Finset.Icc 1 1, c (n + 1) (2 * m)) = c (n + 1) (2 * 1)
  simp
