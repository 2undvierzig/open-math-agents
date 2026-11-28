import OMAStatements.S_oeis_a295867

namespace OMA.S_oeis_a295867

private def product (n : ℕ) : ℕ := A000217 n * A007494 n

private def input (i : ℕ) : ℕ := (6 * i + 4) / 5

private theorem twice_triangular (n : ℕ) : 2 * A000217 n = n * (n + 1) := by
  unfold A000217
  have h : n * (n + 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    by_cases hh : n % 2 = 0
    · simp [hh]
    · simp [show (n + 1) % 2 = 0 by omega]
  omega

private theorem twice_other (n : ℕ) : 2 * A007494 n = 3 * n + n % 2 := by
  unfold A007494
  omega

private theorem scaled (n : ℕ) : 4 * product n = n * (n + 1) * (3 * n + n % 2) := by
  rw [← twice_triangular, ← twice_other, product]
  ring

private theorem eligible (n : ℕ) : 3 ∣ product n ↔ n % 6 ≠ 1 := by
  have hs := congrArg (fun k : ℕ => k % 3) (scaled n)
  change (4 * product n) % 3 = (n * (n + 1) * (3 * n + n % 2)) % 3 at hs
  rw [show (4 * product n) % 3 = product n % 3 by omega,
    Nat.mul_mod (n * (n + 1)), Nat.mul_mod n (n + 1)] at hs
  rw [Nat.dvd_iff_mod_eq_zero, hs]
  have hb : n % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 6 <;>
    norm_num [show n % 3 = (n % 6) % 3 by omega,
      show (n + 1) % 3 = (n % 6 + 1) % 3 by omega,
      show (3 * n + n % 2) % 3 = (n % 6) % 2 by omega, h]

private theorem input_mono : StrictMono input := by
  intro i j hij
  unfold input
  omega

private theorem product_mono : StrictMono product := by
  apply strictMono_nat_of_lt_succ
  intro n
  have ht := twice_triangular n
  have ht' := twice_triangular (n + 1)
  have ht₁ : A000217 n < A000217 (n + 1) := by
    nlinarith only [ht, ht', show 0 < n + 1 by omega]
  have hp : 0 < A007494 (n + 1) := by unfold A007494; omega
  have hm : A007494 n ≤ A007494 (n + 1) := by unfold A007494; omega
  exact (Nat.mul_le_mul_left _ hm).trans_lt (Nat.mul_lt_mul_of_pos_right ht₁ hp)

private theorem enumeration : Nat.nth P = product ∘ input := by
  have hm : StrictMono (product ∘ input) := product_mono.comp input_mono
  have hr : Set.range (product ∘ input) = Set.ofPred P := by
    ext x
    simp only [Set.mem_range, Function.comp_apply, Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(eligible _).2 (by unfold input; omega), ⟨input i, rfl⟩⟩
    · rintro ⟨hd, n, rfl⟩
      have hf := (eligible _).1 hd
      refine ⟨5 * (n / 6) + (n % 6 - 1), congrArg product ?_⟩
      unfold input
      have hb : n % 6 < 6 := Nat.mod_lt _ (by decide)
      interval_cases h : n % 6 <;> omega
  have hinf : (Set.ofPred P).Infinite := by
    rw [← hr]
    exact Set.infinite_range_of_injective hm.injective
  apply ((Nat.nth_strictMono hinf).range_inj hm).mp
  rw [Nat.range_nth_of_infinite hinf, hr]

private theorem input_shift (n : ℕ) (hn : 5 ≤ n) : input n = input (n - 5) + 6 := by
  unfold input
  omega

private theorem block_diff (n : ℕ) (hn : 15 ≤ n) :
    (a n : ℤ) - 3 * a (n - 5) + 3 * a (n - 10) - a (n - 15) = 972 := by
  have h1 := input_shift n (by omega)
  have h2 := input_shift (n - 5) (by omega)
  have h3 := input_shift (n - 10) (by omega)
  rw [show n - 5 - 5 = n - 10 by omega] at h2
  rw [show n - 10 - 5 = n - 15 by omega] at h3
  unfold a
  rw [enumeration]
  simp only [Function.comp_apply]
  have hs (k : ℕ) : 4 * (product k : ℤ) =
      (k : ℤ) * (k + 1) * (3 * k + (k % 2 : ℕ)) := by exact_mod_cast scaled k
  have h0 := hs (input n)
  have h5 := hs (input (n - 5))
  have h10 := hs (input (n - 10))
  have h15 := hs (input (n - 15))
  have h1p : input n % 2 = input (n - 15) % 2 := by omega
  have h2p : input (n - 5) % 2 = input (n - 15) % 2 := by omega
  have h3p : input (n - 10) % 2 = input (n - 15) % 2 := by omega
  rw [h1p] at h0
  rw [h2p] at h5
  rw [h3p] at h10
  simp only [h1, h2, h3, Nat.cast_add, Nat.cast_ofNat] at h0 h5 h10
  rw [h1, h2, h3]
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
  linear_combination h0 - 3 * h5 + 3 * h10 - h15

end OMA.S_oeis_a295867

theorem OMA.solution : type_of% @OMA.S_oeis_a295867.main := by
  intro n hn
  have h0 := OMA.S_oeis_a295867.block_diff n (by omega)
  have h1 := OMA.S_oeis_a295867.block_diff (n - 1) (by omega)
  rw [show n - 1 - 5 = n - 6 by omega, show n - 1 - 10 = n - 11 by omega,
    show n - 1 - 15 = n - 16 by omega] at h1
  linarith only [h0, h1]
