import OMAStatements.S_oeis_a048775

open OMA.S_oeis_a048775

private def centralOdd (n : ℕ) : ℤ := ((2 * n + 1).choose (n + 1) : ℤ)

private theorem centralOdd_step (n : ℕ) :
    ((n : ℤ) + 2) * centralOdd (n + 1) = (4 * (n : ℤ) + 6) * centralOdd n := by
  have h := Nat.choose_mul_succ_eq (2 * n + 1) (n + 1)
  rw [show 2 * n + 1 + 1 - (n + 1) = n + 1 by omega] at h
  have hmid : (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1).choose (n + 1) := by
    apply mul_right_cancel₀ (show n + 1 ≠ 0 by omega)
    calc
      (2 * n + 2).choose (n + 1) * (n + 1) =
          (2 * n + 1).choose (n + 1) * (2 * n + 2) := h.symm
      _ = (2 * (2 * n + 1).choose (n + 1)) * (n + 1) := by ring
  have hs := Nat.add_one_mul_choose_eq (2 * n + 2) (n + 1)
  rw [hmid] at hs
  have hn' : (n + 2) * (2 * (n + 1) + 1).choose (n + 1 + 1) =
      (4 * n + 6) * (2 * n + 1).choose (n + 1) := by
    rw [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by omega]
    calc
      _ = (2 * n + 2 + 1).choose (n + 1 + 1) * (n + 2) := Nat.mul_comm _ _
      _ = (2 * n + 2 + 1) * (2 * (2 * n + 1).choose (n + 1)) := hs.symm
      _ = _ := by ring
  unfold centralOdd
  exact_mod_cast hn'

theorem OMA.solution : type_of% @OMA.S_oeis_a048775.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 5 := ⟨n - 5, by omega⟩
  have h0 := centralOdd_step (k + 4)
  have h1 := centralOdd_step (k + 3)
  have h2 := centralOdd_step (k + 2)
  have h3 := centralOdd_step (k + 1)
  simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
    show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega]
  change ((↑(k + 5) : ℤ) + 1) * (centralOdd (k + 5) - (↑(k + 5) + 1)) +
      (-7 * (↑(k + 5) : ℤ) - 2) * (centralOdd (k + 4) - (↑(k + 4) + 1)) +
      3 * (5 * (↑(k + 5) : ℤ) - 3) * (centralOdd (k + 3) - (↑(k + 3) + 1)) +
      (-13 * (↑(k + 5) : ℤ) + 20) * (centralOdd (k + 2) - (↑(k + 2) + 1)) +
      2 * (2 * (↑(k + 5) : ℤ) - 5) * (centralOdd (k + 1) - (↑(k + 1) + 1)) = 0
  push_cast at *
  linear_combination h0 - 3 * h1 + 3 * h2 - h3
