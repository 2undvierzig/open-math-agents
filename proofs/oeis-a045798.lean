import OMAStatements.S_oeis_a045798

open OMA.S_oeis_a045798

private theorem oddish_residues (k : ℕ) :
    oddish k ↔ k % 20 = 11 ∨ k % 20 = 13 ∨ k % 20 = 17 ∨ k % 20 = 19 := by
  have hcop : Nat.Coprime k 10 ↔
      k % 10 = 1 ∨ k % 10 = 3 ∨ k % 10 = 7 ∨ k % 10 = 9 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm k 10, Nat.gcd_rec 10 k]
    have hlt : k % 10 < 10 := Nat.mod_lt _ (by decide)
    generalize k % 10 = r at hlt ⊢
    interval_cases r <;> decide
  unfold oddish
  rw [hcop]
  omega

private def oddishAt (i : ℕ) : ℕ :=
  20 * (i / 4) + if i % 4 = 0 then 11 else if i % 4 = 1 then 13 else
    if i % 4 = 2 then 17 else 19

private theorem oddishAt_strictMono : StrictMono oddishAt := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold oddishAt
  split_ifs <;> omega

private theorem oddishAt_mem (i : ℕ) : oddish (oddishAt i) := by
  rw [oddish_residues]
  unfold oddishAt
  split_ifs <;> omega

private theorem oddishAt_surj {k : ℕ} (hk : oddish k) : ∃ i, oddishAt i = k := by
  rcases (oddish_residues k).mp hk with h | h | h | h
  · refine ⟨4 * (k / 20), ?_⟩
    unfold oddishAt
    split_ifs <;> omega
  · refine ⟨4 * (k / 20) + 1, ?_⟩
    unfold oddishAt
    split_ifs <;> omega
  · refine ⟨4 * (k / 20) + 2, ?_⟩
    unfold oddishAt
    split_ifs <;> omega
  · refine ⟨4 * (k / 20) + 3, ?_⟩
    unfold oddishAt
    split_ifs <;> omega

private theorem nth_oddish_eq (n : ℕ) : Nat.nth oddish n = oddishAt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [Nat.nth_eq_sInf]
      apply IsLeast.csInf_eq
      refine ⟨⟨oddishAt_mem n, ?_⟩, ?_⟩
      · intro i hi
        rw [ih i hi]
        exact oddishAt_strictMono hi
      · rintro k ⟨hk, hlt⟩
        obtain ⟨i, rfl⟩ := oddishAt_surj hk
        apply oddishAt_strictMono.monotone
        by_contra! hi
        have h := hlt i hi
        rw [ih i hi] at h
        exact (lt_irrefl _) h

private theorem oddishAt_period (i : ℕ) : oddishAt (i + 4) = oddishAt i + 20 := by
  unfold oddishAt
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a045798.main := by
  intro n hn
  simp only [a, nth_oddish_eq]
  have h₁ := oddishAt_period (n - 5)
  have h₂ := oddishAt_period (n - 6)
  rw [show n - 5 + 4 = n - 1 by omega] at h₁
  rw [show n - 6 + 4 = n - 1 - 1 by omega] at h₂
  rw [show n - 4 - 1 = n - 5 by omega, show n - 5 - 1 = n - 6 by omega]
  omega
