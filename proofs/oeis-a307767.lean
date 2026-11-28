import OMAStatements.S_oeis_a307767

namespace OMA.S_oeis_a307767

private theorem mod_of_prime_factors (d n : ℕ) (hn : 0 < n)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q ≡ 1 [MOD d]) :
    n ≡ 1 [MOD d] := by
  refine induction_on_primes (motive := fun m =>
    0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q ≡ 1 [MOD d]) → m ≡ 1 [MOD d])
    (by omega) (by intro _ _; exact Nat.ModEq.refl 1) ?_ n hn h
  intro p m hp ih hpos hf
  have hp' := hf p hp (dvd_mul_right p m)
  have hm := ih (Nat.pos_of_mul_pos_left hpos) (fun q hq hqm =>
    hf q hq (hqm.trans (dvd_mul_left m p)))
  simpa using hp'.mul hm

private theorem two_not_square (n : ℕ) (hn : 3 ≤ n) (ho : Odd n)
    (h : (2 : ZMod n) ^ ((n - 1) / 2) = -1) :
    ¬ ∃ x : ℕ, x < n ∧ x ^ 2 ≡ 2 [MOD n] := by
  rintro ⟨x, _, hx⟩
  obtain ⟨k,m,hm,hfac⟩ := Nat.exists_eq_two_pow_mul_odd (show n - 1 ≠ 0 by omega)
  have hexp : n - 1 = 2 * ((n - 1) / 2) := by
    obtain ⟨r, hr⟩ := ho
    omega
  have hqmod (q : ℕ) (hq : q.Prime) (hqn : q ∣ n) : q ≡ 1 [MOD 2 ^ (k + 1)] := by
    let _ : Fact q.Prime := ⟨hq⟩
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hqn)
    have hsign : (-1 : ZMod q) ≠ 1 := by
      intro hh
      have ht : (2 : ZMod q) = 0 := by linear_combination -hh
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 q).mp ht))
    have hroot : (x : ZMod q) ^ 2 = 2 := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff (x ^ 2) 2 q).mpr (hx.of_dvd hqn)
    have hsent : (2 : ZMod q) ^ ((n - 1) / 2) = -1 := by
      simpa only [map_pow, map_ofNat, map_neg, map_one] using congrArg (ZMod.castHom hqn (ZMod q)) h
    let y : ZMod q := (x : ZMod q) ^ m
    have hy : y ^ (2 ^ k) = -1 := by
      dsimp [y]
      rw [← pow_mul, mul_comm m (2 ^ k), ← hfac, hexp, pow_mul, hroot, hsent]
    have hy_ne : y ≠ 0 := by
      intro hz
      rw [hz, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))] at hy
      exact (neg_ne_zero.mpr one_ne_zero) hy.symm
    have hy_sq : y ^ (2 ^ (k + 1)) = 1 := by
      rw [pow_succ, pow_mul, hy]
      norm_num
    have ho_y : orderOf y = 2 ^ (k + 1) :=
      orderOf_eq_prime_pow (p := 2) (by rw [hy]; exact hsign) hy_sq
    have hdvd : 2 ^ (k + 1) ∣ q - 1 := by
      rw [← ho_y, orderOf_dvd_iff_pow_eq_one]
      exact ZMod.pow_card_sub_one_eq_one hy_ne
    exact (Nat.modEq_of_dvd' (show 1 ≤ q by exact hq.pos) hdvd).symm
  have hall := mod_of_prime_factors (2 ^ (k + 1)) n (by omega) hqmod
  have hb : 2 ^ (k + 1) ∣ n - 1 :=
    (Nat.modEq_iff_dvd' (show 1 ≤ n by omega)).mp hall.symm
  rw [hfac, pow_succ, Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ k)] at hb
  exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hb)

private theorem least_nonresidue (n : ℕ) (hn : 3 ≤ n) (ho : Odd n)
    (h : (2 : ZMod n) ^ ((n - 1) / 2) = -1) : A020649 n = 2 := by
  let S : Set ℕ := {q : ℕ | ¬ ∃ x : ℕ, x < n ∧ x ^ 2 ≡ q [MOD n]}
  have h₂ : 2 ∈ S := two_not_square n hn ho h
  have hm := Nat.sInf_mem (show S.Nonempty from ⟨2, h₂⟩)
  have hb := Nat.sInf_le h₂
  change sInf S = 2
  by_contra hne
  change ¬ ∃ x : ℕ, x < n ∧ x ^ 2 ≡ sInf S [MOD n] at hm
  rcases (show sInf S = 0 ∨ sInf S = 1 by omega) with h₀ | h₁
  · rw [h₀] at hm
    exact hm ⟨0, by omega, Nat.ModEq.refl 0⟩
  · rw [h₁] at hm
    exact hm ⟨1, by omega, Nat.ModEq.refl 1⟩

end OMA.S_oeis_a307767

theorem OMA.solution : type_of% @OMA.S_oeis_a307767.main := by
  intro n hn ho h
  have he := OMA.S_oeis_a307767.least_nonresidue n hn ho h
  exact ⟨he, fun hp => ⟨ho, by omega, hp, by simpa [he] using h⟩⟩
