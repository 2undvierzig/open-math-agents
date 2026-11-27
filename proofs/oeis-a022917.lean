import OMAStatements.S_oeis_a022917

namespace BalancedMultinomial

open OMA.S_oeis_a022917

private def divisor (n : ℕ) : ℕ :=
  (n / 4).factorial * ((n + 1) / 4).factorial * ((n + 2) / 4).factorial *
    ((n + 3) / 4).factorial

private theorem divisor_dvd (n : ℕ) : divisor n ∣ n.factorial := by
  let w := n / 4
  let x := (n + 1) / 4
  let y := (n + 2) / 4
  let z := (n + 3) / 4
  have he : w + x + y + z = n := by dsimp [w, x, y, z]; omega
  have h₁ := Nat.factorial_mul_factorial_dvd_factorial_add w x
  have h₂ := (Nat.mul_dvd_mul_right h₁ y.factorial).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add (w + x) y)
  have h₃ := (Nat.mul_dvd_mul_right h₂ z.factorial).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add (w + x + y) z)
  rw [he] at h₃
  exact h₃

private theorem divisor_pos (n : ℕ) : 0 < divisor n := by unfold divisor; positivity

private theorem divisor_succ (n : ℕ) : divisor (n + 1) = (n / 4 + 1) * divisor n := by
  change ((n + 1) / 4).factorial * ((n + 1 + 1) / 4).factorial * ((n + 1 + 2) / 4).factorial *
    ((n + 1 + 3) / 4).factorial = (n / 4 + 1) * divisor n
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
    show (n + 1 + 3) / 4 = n / 4 + 1 by omega, Nat.factorial_succ, divisor]
  ring

private theorem cast_a (n : ℕ) : (a n : ℚ) = (n.factorial : ℚ) / divisor n := by
  change ((n.factorial / divisor n : ℕ) : ℚ) = _
  rw [Nat.cast_div (divisor_dvd n) (by exact_mod_cast (divisor_pos n).ne')]

private theorem step (n : ℕ) : (a (n + 1) : ℚ) = ((n : ℚ) + 1) / ((n / 4 : ℕ) + (1 : ℚ)) * a n := by
  rw [cast_a, cast_a, Nat.factorial_succ, divisor_succ]
  push_cast
  have hp : (divisor n : ℚ) ≠ 0 := by exact_mod_cast (divisor_pos n).ne'
  field_simp

private theorem rational_recurrence (k : ℕ) :
    let m : ℚ := ((k + 5 : ℕ) : ℚ);
    -(126 * m - 1) * (m + 3) * (m + 2) * (m + 1) * (a (k + 5) : ℚ)
      + 4 * (-208 * m ^ 4 - 51 * m ^ 3 + 793 * m ^ 2 + 376 * m - 6) * (a (k + 4) : ℚ)
      + 16 * (334 * m ^ 3 - 114 * m ^ 2 - 5 * m - 369) * (a (k + 3) : ℚ)
      + 64 * (m - 2) * (334 * m ^ 2 + 264 * m - 213) * (a (k + 2) : ℚ)
      + 768 * (m - 2) * (m - 3) * (42 * m ^ 2 + 153 * m + 113) * (a (k + 1) : ℚ)
      + 1024 * (208 * m + 177) * (m - 2) * (m - 3) * (m - 4) * (a k : ℚ) = 0 := by
  dsimp only
  rw [step (k + 4), step (k + 3), step (k + 2), step (k + 1), step k]
  let q := k / 4
  let r := k % 4
  have hr : r < 4 := Nat.mod_lt _ (by decide)
  have he : k = 4 * q + r := by dsimp [q, r]; omega
  have h₁ : (k + 1) / 4 = q + (r + 1) / 4 := by dsimp [q, r]; omega
  have h₂ : (k + 2) / 4 = q + (r + 2) / 4 := by dsimp [q, r]; omega
  have h₃ : (k + 3) / 4 = q + (r + 3) / 4 := by dsimp [q, r]; omega
  have h₄ : (k + 4) / 4 = q + (r + 4) / 4 := by dsimp [q, r]; omega
  rw [h₄, h₃, h₂, h₁, show k / 4 = q from rfl, he]
  interval_cases r <;> norm_num <;> field_simp <;> ring

private theorem solution : type_of% @OMA.S_oeis_a022917.main := by
  intro n hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [show n = k + 5 by omega]
  dsimp only
  rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
    show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega,
    show k + 5 - 5 = k by omega]
  apply Int.cast_injective (α := ℚ)
  push_cast
  simpa only [Nat.cast_add, Nat.cast_ofNat] using rational_recurrence k

end BalancedMultinomial

theorem OMA.solution : type_of% @OMA.S_oeis_a022917.main := BalancedMultinomial.solution
