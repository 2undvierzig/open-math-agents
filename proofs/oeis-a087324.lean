import OMAStatements.S_oeis_a087324

open OMA.S_oeis_a087324

private theorem empty_signature (n : ℕ) (hn : 1 ≤ n) (hs : sig n = 0) : n = 1 := by
  have h := Multiset.map_eq_zero.mp hs
  exact ((Nat.primeFactors_eq_empty.mp (Finset.val_eq_zero.mp h)).resolve_left (by omega))

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087324.main) := by
  intro h
  obtain ⟨n, ⟨hn, hc, he⟩, hs⟩ := h.2 0 (by simp)
  have h₁ := empty_signature n hn hs
  have h₂ := empty_signature (comp9 n) hc (he.symm.trans hs)
  subst n
  have hd : comp9 1 = 8 := by decide
  omega
