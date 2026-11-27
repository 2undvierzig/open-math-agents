import OMAStatements.S_mo_483085

namespace WagstaffEulerQuotient

open OMA.S_mo_483085

private theorem defining_eq (n : ℕ) (hn : Odd n) : 3 * W n = 2 ^ n + 1 := by
  have hm : 2 ^ n ≡ 2 [MOD 3] := by
    obtain ⟨k, hk⟩ := hn
    rw [show n = 2 * k + 1 by omega, pow_add, pow_mul]
    have h : 2 ^ 2 ≡ 1 [MOD 3] := by decide
    simpa using (h.pow k).mul_right 2
  unfold W
  change 2 ^ n % 3 = 2 at hm
  omega

private theorem totient_multiple (n N : ℕ) (hn : 5 ≤ n) (hN : 3 * N = 2 ^ n + 1) :
    (2 * n) ∣ N.totient := by
  have hp : 2 ^ (n - 2) < N := by
    have he : 2 ^ n = 4 * 2 ^ (n - 2) := by rw [show n = 2 + (n - 2) by omega, pow_add]; norm_num
    have hpos : 0 < 2 ^ (n - 2) := by positivity
    omega
  have hlarge : 2 < N := by
    have hm : 2 ^ 1 ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ho : Odd N := by
    have he : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [show n = 1 + (n - 1) by omega, pow_add]; norm_num
    exact ⟨N / 2, by omega⟩
  let : NeZero N := ⟨by omega⟩
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime 2 ho.coprime_two_left
  have hu : (u : ZMod N) = 2 := by simp [u]
  have hpow : (u : ZMod N) ^ n = -1 := by
    have he := congrArg (fun k : ℕ => (k : ZMod N)) hN
    simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self, mul_zero, Nat.cast_add,
      Nat.cast_pow, Nat.cast_one] at he
    rw [hu]
    linear_combination -he
  have hne : (-1 : ZMod N) ≠ 1 := by
    intro he
    have hz : (2 : ZMod N) = 0 := by linear_combination -he
    have hd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have horder : orderOf u = 2 * n := by
    have hd : orderOf u ∣ 2 * n := by
      apply orderOf_dvd_of_pow_eq_one
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, mul_comm, pow_mul, hpow]
      ring
    have hnd : ¬ orderOf u ∣ n := by
      intro h
      have he : u ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp h
      apply hne
      rw [← hpow, ← Units.val_pow_eq_pow_val, he, Units.val_one]
    obtain ⟨k, hk⟩ := hd
    by_contra h
    have hk3 : 3 ≤ k := by
      by_contra hlt
      interval_cases k
      · simp at hk; omega
      · simp at hk; omega
      · apply hnd
        exact ⟨1, by omega⟩
    have hbound : orderOf u ≤ n - 2 := by
      have hh := Nat.mul_le_mul_left (orderOf u) hk3
      omega
    have hpos : 0 < orderOf u := by
      by_contra hzero
      have hz : orderOf u = 0 := by omega
      simp [hz] at hk
      omega
    have hp2 : 2 ^ orderOf u < N :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hbound) hp
    have hm : 2 ^ orderOf u % N = 1 % N := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Units.val_pow_eq_pow_val, Units.val_one, hu] using congrArg (fun x : (ZMod N)ˣ => (x : ZMod N)) (pow_orderOf_eq_one u)
    rw [Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt (show 1 < N by omega)] at hm
    have hb : 2 ^ 1 ≤ 2 ^ orderOf u := Nat.pow_le_pow_right (by decide) hpos
    omega
  rw [← ZMod.card_units_eq_totient, ← horder]
  exact orderOf_dvd_card

private theorem quotient_eq (n N k : ℕ) (hN : 3 * N = 2 ^ n + 1)
    (hφ : N.totient = 2 * n * k) (hk : 0 < k) (hlt : 6 * k < N) :
    a N = N - 6 * k := by
  let x : ZMod (N ^ 2) := N
  have hx : x ^ 2 = 0 := by
    change (N : ZMod (N ^ 2)) ^ 2 = 0
    calc
      _ = ((N ^ 2 : ℕ) : ZMod (N ^ 2)) := (Nat.cast_pow N 2).symm
      _ = 0 := ZMod.natCast_self (N ^ 2)
  have hp : (2 : ZMod (N ^ 2)) ^ n = 3 * x - 1 := by
    have he := congrArg (fun j : ℕ => (j : ZMod (N ^ 2))) hN
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at he
    change (3 : ZMod (N ^ 2)) * x = 2 ^ n + 1 at he
    linear_combination -he
  have hb : (2 : ZMod (N ^ 2)) ^ (2 * n) = 1 - 6 * x := by
    rw [mul_comm, pow_mul, hp]
    linear_combination 9 * hx
  have hpower (j : ℕ) : (1 - 6 * x) ^ j = 1 - 6 * (j : ZMod (N ^ 2)) * x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ (1 - 6 * x) j, ih]
      simp only [Nat.cast_succ]
      linear_combination (36 * (j : ZMod (N ^ 2))) * hx
  have hmod : (2 : ZMod (N ^ 2)) ^ N.totient = 1 - 6 * (k : ZMod (N ^ 2)) * x := by
    rw [hφ, pow_mul, hb, hpower]
  have hsub : 1 ≤ 2 ^ N.totient := Nat.succ_le_of_lt (by positivity)
  have hcast : ((2 ^ N.totient - 1 : ℕ) : ZMod (N ^ 2)) = (N * (N - 6 * k) : ℕ) := by
    simp only [Nat.cast_sub hsub, Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
    change (2 : ZMod (N ^ 2)) ^ N.totient - 1 = x * (x - 6 * (k : ZMod (N ^ 2)))
    rw [hmod]
    linear_combination -hx
  have hlt₂ : N * (N - 6 * k) < N ^ 2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hres : (2 ^ N.totient - 1) % (N ^ 2) = N * (N - 6 * k) :=
    ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast).trans (Nat.mod_eq_of_lt hlt₂)
  rw [a, hres, Nat.mul_div_cancel_left _ (by omega)]

private theorem odd_quotient (n : ℕ) (ho : Odd n) (hn : 1 < n) : a (W n) % 2 = 1 := by
  by_cases h : n = 3
  · subst n
    decide
  have hn5 : 5 ≤ n := by obtain ⟨j, hj⟩ := ho; omega
  have hN := defining_eq n ho
  let N := W n
  change 3 * N = 2 ^ n + 1 at hN
  change a N % 2 = 1
  have hp : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn5
  have hnN : 1 < N := by omega
  obtain ⟨k, hk⟩ := totient_multiple n N hn5 hN
  have hkpos : 0 < k := by
    by_contra hz
    have he : k = 0 := by omega
    have hφpos : 0 < N.totient := Nat.totient_pos.mpr (by omega)
    simp [he] at hk
    omega
  have hlt : 6 * k < N := by
    have he : 6 * k ≤ (2 * n) * k := Nat.mul_le_mul_right k (by omega)
    have := Nat.totient_lt N hnN
    omega
  have he : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [show n = 1 + (n - 1) by omega, pow_add]; norm_num
  rw [quotient_eq n N k hN hk hkpos hlt]
  omega

end WagstaffEulerQuotient

/-- Formalization of the modular argument of Qiping Zhou, MathOverflow answer 513641. -/
theorem OMA.solution : type_of% @OMA.S_mo_483085.main := by
  refine ⟨WagstaffEulerQuotient.odd_quotient, ?_⟩
  intro n ho hn he
  have h := WagstaffEulerQuotient.odd_quotient n ho hn
  omega
