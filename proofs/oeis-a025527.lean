import OMAStatements.S_oeis_a025527

namespace FactorialLcmTotient

open Finset OMA.S_oeis_a025527

private theorem quotient (m : ℕ) : m.factorial / L m = m.factorial.totient / (L m).totient := by
  have hF : 0 < m.factorial := Nat.factorial_pos _
  have hd : L m ∣ m.factorial := by
    apply Finset.lcm_dvd
    intro d hm
    exact Nat.dvd_factorial (mem_Icc.mp hm).1 (mem_Icc.mp hm).2
  have hL : 0 < L m := Nat.pos_of_dvd_of_pos hd hF
  have hs : m.factorial.primeFactors = (L m).primeFactors := by
    apply subset_antisymm _ (Nat.primeFactors_mono hd hF.ne')
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hle := hp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hq)
    have hqL : q ∣ L m := Finset.dvd_lcm (mem_Icc.mpr ⟨hp.pos, hle⟩)
    exact Nat.mem_primeFactors.mpr ⟨hp, hqL, hL.ne'⟩
  obtain ⟨t, ht⟩ := hd
  let P := ∏ q ∈ (L m).primeFactors, q
  let Q := ∏ q ∈ (L m).primeFactors, (q - 1)
  have hP : 0 < P := Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  have hΦF : m.factorial.totient * P = m.factorial * Q := by
    simpa only [hs, P, Q] using Nat.totient_mul_prod_primeFactors m.factorial
  have hΦL : (L m).totient * P = L m * Q := Nat.totient_mul_prod_primeFactors (L m)
  have hΦ : m.factorial.totient = (L m).totient * t := by
    apply Nat.eq_of_mul_eq_mul_right hP
    calc
      _ = m.factorial * Q := hΦF
      _ = (L m * Q) * t := by rw [ht]; ac_rfl
      _ = _ := by rw [← hΦL]; ac_rfl
  have h1 : m.factorial / L m = t := by rw [ht, Nat.mul_div_cancel_left t hL]
  have h2 : m.factorial.totient / (L m).totient = t := by
    rw [hΦ, Nat.mul_div_cancel_left t (Nat.totient_pos.mpr hL)]
  exact h1.trans h2.symm

end FactorialLcmTotient

theorem OMA.solution : type_of% @OMA.S_oeis_a025527.main := by
  intro p _
  exact FactorialLcmTotient.quotient (p - 1)
