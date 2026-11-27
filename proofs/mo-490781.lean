import OMAStatements.S_mo_490781

open OMA.S_mo_490781

private def witness : Fin 5 → ℤ := ![-3, -3, -2, 4, 4]

private theorem count_witness : cnt 5 3 (fun i => (witness i : ℝ)) = 3 := by
  unfold cnt
  have he : ((Finset.univ : Finset (Finset (Fin 5))).filter
      (fun S => S.card = 3 ∧ 0 ≤ ∑ i ∈ S, (witness i : ℝ))) =
      Finset.univ.filter (fun S => S.card = 3 ∧ 0 ≤ ∑ i ∈ S, witness i) := by
    ext S
    have hsign : (0 : ℝ) ≤ (∑ i ∈ S, witness i : ℤ) ↔ 0 ≤ ∑ i ∈ S, witness i := by
      exact_mod_cast (Iff.rfl : (0 ≤ ∑ i ∈ S, witness i) ↔ 0 ≤ ∑ i ∈ S, witness i)
    simp only [Finset.mem_filter, ← Int.cast_sum, hsign]
  rw [he]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490781.main) := by
  intro h
  have hsum : (0 : ℝ) ≤ ∑ i : Fin 5, (witness i : ℝ) := by
    norm_num [Fin.sum_univ_succ, witness]
  have hb : A 5 3 ≤ 3 := Nat.sInf_le ⟨fun i => (witness i : ℝ), hsum, count_witness.symm⟩
  have he := h.2 5 3 (by decide) (by decide) (by decide) (by decide)
  norm_num at he
  omega
