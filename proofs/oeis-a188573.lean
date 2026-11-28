import OMAStatements.S_oeis_a188573

namespace OMA.S_oeis_a188573

open Function

private def stepMod (p : ℕ) (x : ZMod p × ZMod p × ZMod p × ZMod p) :
    ZMod p × ZMod p × ZMod p × ZMod p :=
  (x.1 + 2 * x.2.1 + 3 * x.2.2.1, x.1 + x.2.1 + 3 * x.2.2.2,
    x.1 + x.2.2.1 + 2 * x.2.2.2, x.2.1 + x.2.2.1 + x.2.2.2)

private def reduce (p : ℕ) (x : ℤ × ℤ × ℤ × ℤ) :
    ZMod p × ZMod p × ZMod p × ZMod p :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2)

private theorem coeffs_mod (p n : ℕ) :
    reduce p (coeffs n) = (stepMod p)^[n] (1, 0, 0, 0) := by
  have hs : Semiconj (reduce p) step (stepMod p) := by
    intro x
    simp [reduce, step, stepMod, Int.cast_add, Int.cast_mul]
  simpa [coeffs, reduce] using hs.iterate_right n (1, 0, 0, 0)

private theorem projected (p n : ℕ) :
    (a n : ZMod p) = ((stepMod p)^[n] (1, 0, 0, 0)).2.2.2 := by
  exact congrArg (fun x => x.2.2.2) (coeffs_mod p n)

private theorem step_injective {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    Injective (stepMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h8 : (8 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ (2 : ℕ) ^ 3 :=
      (ZMod.natCast_eq_zero_iff 8 p).mp (by simpa using h)
    exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  rintro ⟨a₁,b₁,c₁,d₁⟩ ⟨a₂,b₂,c₂,d₂⟩ h
  have ha : a₁ + 2*b₁ + 3*c₁ = a₂ + 2*b₂ + 3*c₂ := congrArg Prod.fst h
  have hb : a₁ + b₁ + 3*d₁ = a₂ + b₂ + 3*d₂ := congrArg (fun x => x.2.1) h
  have hc : a₁ + c₁ + 2*d₁ = a₂ + c₂ + 2*d₂ := congrArg (fun x => x.2.2.1) h
  have hd : b₁ + c₁ + d₁ = b₂ + c₂ + d₂ := congrArg (fun x => x.2.2.2) h
  have ea : a₁ = a₂ := by
    apply mul_left_cancel₀ h8
    linear_combination 4 * ha + 4 * hb - 12 * hd
  have eb : b₁ = b₂ := by
    apply mul_left_cancel₀ h8
    linear_combination 2 * ha + 4 * hb - 6 * hc
  have ec : c₁ = c₂ := by
    apply mul_left_cancel₀ h8
    linear_combination -4 * hb + 4 * hc + 4 * hd
  have ed : d₁ = d₂ := by
    apply mul_left_cancel₀ h8
    linear_combination -2 * ha + 2 * hc + 4 * hd
  simp [ea, eb, ec, ed]

private theorem zero_mod_two (n : ℕ) (hn : 2 ≤ n) : (2 : ℤ) ∣ a n := by
  have hstart : (stepMod 2)^[2] (1, 0, 0, 0) = (0, 0, 0, 0) := by decide +kernel
  have hfixed : IsFixedPt (stepMod 2) (0, 0, 0, 0) := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a n) 2).mp
  rw [projected, show n = n - 2 + 2 by omega, iterate_add_apply, hstart,
    hfixed.iterate (n - 2)]

private theorem odd_result {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    {n : ℕ | (p : ℤ) ∣ a n}.Infinite ∧
      ∃ N T : ℕ, 0 < T ∧ ∀ n, N ≤ n → ((p : ℤ) ∣ a (n + T) ↔ (p : ℤ) ∣ a n) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨T, hT, hper⟩ := Function.mem_periodicPts.mp
    ((step_injective hp hp₂).mem_periodicPts (1, 0, 0, 0))
  have hreturn (k : ℕ) : (stepMod p)^[T * k] (1, 0, 0, 0) = (1, 0, 0, 0) :=
    hper.mul_const k
  constructor
  · apply Set.infinite_of_forall_exists_gt
    intro k
    refine ⟨T * (k + 1), ?_, ?_⟩
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [projected, hreturn]
    · have hle := Nat.mul_le_mul_right (k + 1) (show 1 ≤ T by omega)
      omega
  · refine ⟨0, T, hT, fun n _ => ?_⟩
    have ht : (stepMod p)^[T] (1, 0, 0, 0) = (1, 0, 0, 0) := hper
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      projected, projected, iterate_add_apply, ht]

end OMA.S_oeis_a188573

theorem OMA.solution : type_of% @OMA.S_oeis_a188573.main := by
  intro p hp
  by_cases h : p = 2
  · subst p
    constructor
    · apply Set.infinite_of_forall_exists_gt
      intro n
      exact ⟨n + 2, OMA.S_oeis_a188573.zero_mod_two _ (by omega), by omega⟩
    · exact ⟨2, 1, by decide, fun n hn =>
        iff_of_true (OMA.S_oeis_a188573.zero_mod_two _ (by omega))
          (OMA.S_oeis_a188573.zero_mod_two n hn)⟩
  · exact OMA.S_oeis_a188573.odd_result hp h
