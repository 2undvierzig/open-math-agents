import OMAStatements.S_oeis_a368749

namespace FactorialGap

open Finset

private lemma factorial_block (N k : ℕ) (hk : 2 ≤ k) (hN : k ≤ N) :
    ¬ Nat.Prime (N.factorial + k) := by
  intro hp
  have hd : k ∣ N.factorial + k :=
    dvd_add (Nat.dvd_factorial (by omega) hN) dvd_rfl
  have hf := Nat.factorial_pos N
  rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega

theorem proof : type_of% @OMA.S_oeis_a368749.main := by
  intro bound
  let N := 6 * (bound + 1)
  let M := N.factorial
  have hN : 6 ≤ N := by dsimp [N]; omega
  have hM : 2 ≤ M := le_trans (by omega : 2 ≤ N) (Nat.self_le_factorial N)
  let primesBelow := (range (M + 2)).filter Nat.Prime
  have hne : primesBelow.Nonempty :=
    ⟨2, mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩⟩
  let p := primesBelow.max' hne
  have hp := mem_filter.mp (max'_mem primesBelow hne)
  have hp_le := mem_range.mp hp.1
  have hqexists : ∃ q : ℕ, M + 1 < q ∧ q.Prime := by
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (M + 2)
    exact ⟨q, by omega, hprime⟩
  let q := Nat.find hqexists
  have hq := Nat.find_spec hqexists
  have hblock : M + N < q := by
    by_contra! h
    have he : M + (q - M) = q := by omega
    have hh := factorial_block N (q - M) (by omega) (by omega)
    exact hh (he.symm ▸ hq.2)
  refine ⟨p, q, hp.2, hq.2, by omega, ?_, ?_⟩
  · intro r hpr hrq hr
    by_cases h : r < M + 2
    · have hm : r ∈ primesBelow := mem_filter.2 ⟨mem_range.2 h, hr⟩
      exact (not_lt_of_ge (le_max' primesBelow r hm)) hpr
    · exact (Nat.find_min hqexists hrq) ⟨by omega, hr⟩
  · let f : ℕ ↪ ℕ :=
      ⟨fun i ↦ M + 6 * (i + 1), by
        intro i j hij
        change M + 6 * (i + 1) = M + 6 * (j + 1) at hij
        omega⟩
    have h6 : 6 ∣ M := Nat.dvd_factorial (by decide) hN
    have hnot6 : ¬ IsPrimePow (6 : ℕ) := by decide +kernel
    have hsub : (range bound).map f ⊆ (Ioo p q).filter (fun n : ℕ ↦ ¬ IsPrimePow n) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
      have hib := mem_range.1 hi
      apply mem_filter.2
      constructor
      · apply mem_Ioo.2
        change p < M + 6 * (i + 1) ∧ M + 6 * (i + 1) < q
        change M + 6 * (bound + 1) < q at hblock
        constructor <;> omega
      · intro h
        have hd : 6 ∣ f i := dvd_add h6 (dvd_mul_right 6 (i + 1))
        exact hnot6 (h.dvd hd (by decide))
    simpa only [card_map, card_range] using card_le_card hsub

end FactorialGap

theorem OMA.solution : type_of% @OMA.S_oeis_a368749.main := FactorialGap.proof
