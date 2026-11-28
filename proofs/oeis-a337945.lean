import OMAStatements.S_oeis_a337945

namespace ClausenCharacterization

open OMA.S_oeis_a337945 Finset

private lemma dvd_squares_iff {m s t : ℕ} (hst : s + t = m) :
    m ∣ s ^ 2 + t ^ 2 ↔ m ∣ 2 * s ^ 2 := by
  have h : s ^ 2 + t ^ 2 + 2 * s * m = 2 * s ^ 2 + m * m := by
    rw [← hst]
    ring
  have hm : m ∣ 2 * s * m := dvd_mul_left m _
  have hn : m ∣ m * m := dvd_mul_left m m
  calc
    m ∣ s ^ 2 + t ^ 2 ↔ m ∣ s ^ 2 + t ^ 2 + 2 * s * m := Nat.dvd_add_iff_left hm
    _ ↔ m ∣ 2 * s ^ 2 + m * m := by rw [h]
    _ ↔ m ∣ 2 * s ^ 2 := (Nat.dvd_add_iff_left hn).symm

private lemma term_of_small_square {m s : ℕ} (hs : 0 < s) (hle : 2 * s ≤ m)
    (hd : m ∣ 2 * s ^ 2) : IsTerm m := by
  let t := m - s
  have hst : s + t = m := by dsimp [t]; omega
  have hlt : 0 < t := by dsimp [t]; omega
  rcases (dvd_squares_iff hst).2 hd with ⟨k, hk⟩
  have hprod : 0 < s * t := Nat.mul_pos hs hlt
  have hgap : s ^ 2 + t ^ 2 < m * m := by
    rw [← hst]
    nlinarith
  have hkp : 1 ≤ k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, mul_zero] at hk
    have : 0 < s ^ 2 := pow_pos hs 2
    omega
  have hkm : k < m := by
    by_contra! h
    have hh := Nat.mul_le_mul_left m h
    rw [← hk] at hh
    omega
  exact ⟨s, t, k, hk.trans (Nat.mul_comm m k), hst, hs, by omega, hkp, by omega⟩

private lemma term_iff (m : ℕ) (hm : 1 ≤ m) : IsTerm m ↔ ¬ (Odd m ∧ Squarefree m) := by
  constructor
  · rintro ⟨s, t, k, hk, hst, hs, hsle, _, _⟩ ⟨ho, hsf⟩
    have hd : m ∣ s ^ 2 + t ^ 2 := ⟨k, hk.trans (Nat.mul_comm k m)⟩
    have hd2 := (dvd_squares_iff hst).1 hd
    have hds := (hsf.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).1
      (ho.coprime_two_right.dvd_of_dvd_mul_left hd2)
    have hsge := Nat.le_of_dvd (by omega : 0 < s) hds
    omega
  · intro h
    rcases Nat.even_or_odd m with he | ho
    · rcases he with ⟨s, hs⟩
      apply term_of_small_square (s := s) (by omega) (by omega)
      refine ⟨s, ?_⟩
      rw [hs]
      ring
    · have hns : ¬ Squarefree m := fun hsf ↦ h ⟨ho, hsf⟩
      rw [Nat.squarefree_iff_prime_squarefree] at hns
      push Not at hns
      rcases hns with ⟨p, hp, v, hv⟩
      have hp1 := hp.two_le
      have hv1 : 0 < v := by
        by_contra! hzero
        have hv0 : v = 0 := by omega
        simp [hv0] at hv
        omega
      have hle : 2 * (p * v) ≤ m := by
        rw [hv]
        nlinarith [Nat.mul_le_mul_right (p * v) hp1]
      apply term_of_small_square (s := p * v) (Nat.mul_pos hp.pos hv1) hle
      refine ⟨2 * v, ?_⟩
      rw [hv]
      ring

private lemma clausen_zero (m : ℕ) (hm : 1 ≤ m) :
    clausen m 0 = ∏ p ∈ m.primeFactors, p := by
  unfold clausen
  congr 1
  ext p
  simp only [mem_filter, mem_range, Nat.add_zero, Nat.sub_zero,
    Nat.mem_primeFactors_of_ne_zero (by omega : m ≠ 0)]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨hp, hd⟩
    exact ⟨by have := Nat.le_of_dvd hm hd; omega, hp, hd⟩

private lemma clausen_zero_sqfree (m : ℕ) (hm : 1 ≤ m) : Squarefree (clausen m 0) := by
  rw [clausen_zero m hm]
  apply Finset.squarefree_prod_of_pairwise_isCoprime (f := id)
  · intro p hp q hq hpq
    change IsRelPrime p q
    have hp' := (Nat.mem_primeFactors.mp hp).1
    have hq' := (Nat.mem_primeFactors.mp hq).1
    exact Nat.coprime_iff_isRelPrime.1
      (hp'.coprime_iff_not_dvd.2 fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp' hq').1 h))
  · intro p hp
    exact (Nat.mem_primeFactors.mp hp).1.prime.squarefree

private lemma clausen_one_odd (m : ℕ) (hm : 1 ≤ m) (ho : Odd m) : clausen m 1 = 2 := by
  unfold clausen
  have h : (range (m + 1 + 1)).filter (fun p => p.Prime ∧ (p - 1) ∣ m) = {2} := by
    ext p
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨_, hp, hd⟩
      by_contra hne
      rcases hp.odd_of_ne_two hne with ⟨u, hu⟩
      have huu : p - 1 = 2 * u := by omega
      rw [huu] at hd
      exact (Nat.prime_two.coprime_iff_not_dvd.1 ho.coprime_two_left)
        ((dvd_mul_right 2 u).trans hd)
    · rintro rfl
      exact ⟨by omega, Nat.prime_two, by simp⟩
  rw [h, Finset.prod_singleton]

private lemma clausen_one_even_bound (m : ℕ) (hm : 1 ≤ m) (he : Even m) :
    3 ≤ clausen m 1 := by
  unfold clausen
  have hm2 : 2 ≤ m := by
    rcases he with ⟨u, hu⟩
    omega
  have hmem : 3 ∈ (range (m + 1 + 1)).filter (fun p => p.Prime ∧ (p - 1) ∣ m) := by
    rw [mem_filter, mem_range]
    exact ⟨by omega, Nat.prime_three, even_iff_two_dvd.1 he⟩
  apply Nat.le_of_dvd _ (Finset.dvd_prod_of_mem id hmem)
  apply Finset.prod_pos
  intro p hp
  exact (mem_filter.mp hp).2.1.pos

private lemma clausen_iff (m : ℕ) (hm : 1 ≤ m) :
    m * clausen m 1 = 2 * clausen m 0 ↔ Odd m ∧ Squarefree m := by
  rcases Nat.even_or_odd m with he | ho
  · have h3 := clausen_one_even_bound m hm he
    have h0 : clausen m 0 ≤ m := by
      rw [clausen_zero m hm]
      exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    have hlt : 2 * clausen m 0 < m * clausen m 1 := by
      calc
        2 * clausen m 0 ≤ 2 * m := Nat.mul_le_mul_left 2 h0
        _ < 3 * m := by omega
        _ ≤ m * clausen m 1 := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left m h3
    exact ⟨fun h ↦ (ne_of_gt hlt h).elim, fun h ↦ ((Nat.not_even_iff_odd.2 h.1) he).elim⟩
  · rw [clausen_one_odd m hm ho]
    refine ⟨fun h ↦ ⟨ho, ?_⟩, ?_⟩
    · have heq : m = clausen m 0 := by omega
      exact heq.symm ▸ clausen_zero_sqfree m hm
    · rintro ⟨_, h⟩
      rw [clausen_zero m hm, Nat.prod_primeFactors_of_squarefree h, Nat.mul_comm]

end ClausenCharacterization

theorem OMA.solution : type_of% @OMA.S_oeis_a337945.main := by
  constructor
  · intro m hm
    exact (ClausenCharacterization.term_iff m hm).trans (not_congr (ClausenCharacterization.clausen_iff m hm)).symm
  · exact ClausenCharacterization.term_iff
