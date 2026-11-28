import OMAStatements.S_oeis_a014865

namespace FifteenRecurrence

open OMA.S_oeis_a014865

private lemma s_step (k : ℕ) : s (k + 1) = 15 * s k + (k + 1) := by
  cases k <;> rfl

private lemma closed (k : ℕ) : 196 * s k + 14 * k = 15 * (15 ^ k - 1) := by
  have h : 196 * s k + 14 * k + 15 = 15 ^ (k + 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [s_step, pow_succ]
      nlinarith
  have hpow : 1 ≤ (15 : ℕ) ^ k := Nat.succ_le_of_lt (by positivity)
  rw [pow_succ] at h
  nlinarith [Nat.sub_add_cancel hpow]

private lemma lift_two (e : ℕ) : 2 ^ (e + 3) ∣ (15 : ℕ) ^ (2 ^ (e + 1)) - 1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    let x : ℕ := 15 ^ (2 ^ (e + 1))
    have hx : 1 ≤ x := Nat.succ_le_of_lt (by dsimp [x]; positivity)
    have hx2 : 1 ≤ x ^ 2 := Nat.succ_le_of_lt (by positivity)
    have heven : 2 ∣ x + 1 :=
      even_iff_two_dvd.1 ((show Odd (15 : ℕ) by decide).pow.add_one)
    have hsq : x ^ 2 - 1 = (x - 1) * (x + 1) := by
      nlinarith [Nat.sub_add_cancel hx, Nat.sub_add_cancel hx2]
    have hleft : 2 ^ (e + 1 + 3) = 2 ^ (e + 3) * (2 : ℕ) := by
      rw [show e + 1 + 3 = e + 3 + 1 by omega, pow_succ]
    have hright : (15 : ℕ) ^ (2 ^ (e + 1 + 1)) - 1 = (x - 1) * (x + 1) := by
      rw [pow_succ (2 : ℕ) (e + 1), pow_mul]
      exact hsq
    rw [hleft, hright]
    exact mul_dvd_mul ih heven

private lemma odd_term (k : ℕ) (hk : IsTerm k) : Odd k := by
  by_contra h
  have hd2 : 2 ∣ k := even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 h)
  let e := k.factorization 2
  have he : 0 < e := Nat.prime_two.factorization_pos_of_dvd hk.1.ne' hd2
  have hd : 2 ^ e ∣ k := Nat.ordProj_dvd k 2
  have hdsmall : 2 ^ (e + 2) ∣ (15 : ℕ) ^ (2 ^ e) - 1 := by
    have heq : e - 1 + 1 = e := by omega
    have heq' : e - 1 + 3 = e + 2 := by omega
    simpa only [heq, heq'] using lift_two (e - 1)
  have h1 : 1 ≤ (15 : ℕ) ^ (2 ^ e) := Nat.succ_le_of_lt (by positivity)
  have hmod := Nat.modEq_of_dvd' h1 hdsmall
  obtain ⟨j, hj⟩ := hd
  have hdlarge : 2 ^ (e + 2) ∣ (15 : ℕ) ^ k - 1 := by
    rw [hj, pow_mul]
    exact (by simpa only [one_pow] using hmod.pow j : 1 ≡ ((15 : ℕ) ^ (2 ^ e)) ^ j [MOD 2 ^ (e + 2)]).dvd'
  have hsum : 2 ^ (e + 2) ∣ 196 * s k + 14 * k := by
    rw [closed]
    exact dvd_mul_of_dvd_right hdlarge _
  have hscaled : 2 ^ (e + 2) ∣ 196 * s k := by
    have hbase : 2 ^ e ∣ s k := (show 2 ^ e ∣ k by exact Nat.ordProj_dvd k 2).trans hk.2
    have hre : (2 : ℕ) ^ (e + 2) = 4 * 2 ^ e := by rw [pow_add]; ring
    rw [hre]
    exact mul_dvd_mul (by decide : 4 ∣ 196) hbase
  have h14 := (Nat.dvd_add_iff_right hscaled).2 hsum
  have h7 : 2 ^ (e + 1) ∣ 7 * k := by
    have hh : 2 * 2 ^ (e + 1) ∣ 2 * (7 * k) := by
      rw [← pow_succ', show 2 * (7 * k) = 14 * k by ring]
      exact h14
    exact Nat.dvd_of_mul_dvd_mul_left (by decide) hh
  have htoo := ((by decide : Nat.Coprime 2 7).pow_left (e + 1)).dvd_of_dvd_mul_left h7
  have := (Nat.prime_two.pow_dvd_iff_le_factorization hk.1.ne').1 htoo
  change e + 1 ≤ e at this
  omega

private lemma small_prime (k : ℕ) (hk : IsTerm k) (hgt : 1 < k) :
    3 ∣ k ∨ 5 ∣ k ∨ 7 ∣ k := by
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ k := Nat.minFac_dvd k
  have hp2 : p ≠ 2 := fun h ↦
    ((Nat.not_even_iff_odd.2 (odd_term k hk)) (even_iff_two_dvd.2 (h ▸ hd)))
  have hp_le : p ≤ 7 := by
    by_contra! h
    have hp15 : ¬ p ∣ 15 := by
      intro hh
      have hh' : p ∣ 3 * 5 := hh
      rcases hp.dvd_mul.mp hh' with h3 | h5
      · have := Nat.le_of_dvd (by decide : 0 < 3) h3
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 5) h5
        omega
    have hd_sum : p ∣ 15 * ((15 : ℕ) ^ k - 1) := by
      rw [← closed]
      exact dvd_add (dvd_mul_of_dvd_right (hd.trans hk.2) _) (dvd_mul_of_dvd_right hd _)
    have hd_pow : p ∣ (15 : ℕ) ^ k - 1 := (hp.dvd_mul.mp hd_sum).resolve_left hp15
    have hmod := (Nat.modEq_of_dvd' (Nat.succ_le_of_lt (by positivity) : 1 ≤ (15 : ℕ) ^ k) hd_pow).symm
    have hZ := (ZMod.natCast_eq_natCast_iff ((15 : ℕ) ^ k) 1 p).2 hmod
    simp only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hZ
    have hp15z : (15 : ZMod p) ≠ 0 := by
      intro hh
      exact hp15 ((ZMod.natCast_eq_zero_iff 15 p).1 (by simpa only [Nat.cast_ofNat] using hh))
    let : Fact p.Prime := ⟨hp⟩
    have hcop : Nat.Coprime k (p - 1) := by
      apply Nat.coprime_of_dvd
      intro q hq hqk hqp
      have hl := Nat.minFac_le_of_dvd hq.two_le hqk
      have hr := Nat.le_of_dvd (by omega : 0 < p - 1) hqp
      change p ≤ q at hl
      omega
    have horder : orderOf (15 : ZMod p) ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hZ)
        (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hp15z))
    have ho := orderOf_eq_one_iff.mp (Nat.dvd_one.mp horder)
    have hz : (14 : ZMod p) = 0 := by
      linear_combination ho
    have hd14 := (ZMod.natCast_eq_zero_iff 14 p).1 hz
    have hp14 := hp.dvd_mul.mp (show p ∣ 2 * 7 from hd14)
    rcases hp14 with hh | hh
    · have := Nat.le_of_dvd (by decide : 0 < 2) hh
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 7) hh
      omega
  have hpge := hp.two_le
  interval_cases p <;> first | contradiction | exact Or.inl hd | exact Or.inr (Or.inl hd) |
    exact Or.inr (Or.inr hd)

theorem proof : type_of% @OMA.S_oeis_a014865.main := by
  refine ⟨odd_term, ?_, small_prime⟩
  intro k hk hk7 hprime
  rcases small_prime k hk (by omega) with h3 | h5 | h7
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).1 h3
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hprime).1 h5
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hprime).1 h7
    omega

end FifteenRecurrence

theorem OMA.solution : type_of% @OMA.S_oeis_a014865.main := FifteenRecurrence.proof
