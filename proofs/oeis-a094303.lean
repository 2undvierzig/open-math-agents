import OMAStatements.S_oeis_a094303

open OMA.S_oeis_a094303

private theorem companion_step (k : ℕ) :
    companion (k + 3) =
      ((companion (k + 2)).1 + (companion (k + 2)).2,
       (companion (k + 2)).1 * (companion (k + 2)).2) := rfl

private theorem state_eq_swap (k : ℕ) :
    state (k + 1) = ((companion (k + 2)).2, (companion (k + 2)).1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change ((state (k + 1)).1 * (state (k + 1)).2,
        (state (k + 1)).2 + (state (k + 1)).1) = _
      rw [ih, companion_step k]
      simp [Nat.mul_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a094303.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  change (state (k + 1)).1 = (companion (k + 3)).1 - (companion (k + 2)).1
  rw [state_eq_swap, companion_step k]
  simp
