import OMAStatements.S_oeis_a066052

namespace PermutationRecurrences

open Function Equiv

private def Inv (α : Type) := {f : α → α // Involutive f}

private instance [Finite α] : Finite (Inv α) :=
  Finite.of_injective (fun f : Inv α ↦ f.val) Subtype.val_injective

private abbrev Rest {α : Type} (a b : α) := {x : α // x ≠ a ∧ x ≠ b}

private def restrictTo {α : Type} (a b : α) (f : Inv α) (hf : f.val a = b) :
    Inv (Rest a b) :=
  ⟨fun x ↦ ⟨f.val x.val, fun h ↦ x.property.2 (by rw [← f.property x.val, h, hf]),
      fun h ↦ x.property.1 (f.property.injective (h.trans hf.symm))⟩,
    fun x ↦ Subtype.ext (f.property x.val)⟩

private def restrict {α : Type} (a : α) (f : Inv α) : Inv (Rest a (f.val a)) :=
  restrictTo a (f.val a) f rfl

private lemma pack_eq {α : Type} (a b : α) (f : Inv α) (e : f.val a = b) :
    (⟨f.val a, restrict a f⟩ : Σ c : α, Inv (Rest a c)) = ⟨b, restrictTo a b f e⟩ := by
  subst b
  rfl

private def extendFun {α : Type} [DecidableEq α] (a b : α) (g : Inv (Rest a b))
    (x : α) : α :=
  if h : x = a then b else if h' : x = b then a else (g.val ⟨x, h, h'⟩).val

private lemma extend_a {α : Type} [DecidableEq α] (a b : α) (g : Inv (Rest a b)) :
    extendFun a b g a = b := by simp [extendFun]

private lemma extend_b {α : Type} [DecidableEq α] (a b : α) (g : Inv (Rest a b)) :
    extendFun a b g b = a := by
  by_cases h : b = a
  · subst b
    exact extend_a a a g
  · simp [extendFun, h]

private lemma extend_rest {α : Type} [DecidableEq α] (a b : α) (g : Inv (Rest a b))
    (x : Rest a b) : extendFun a b g x.val = (g.val x).val := by
  simp only [extendFun, dif_neg x.property.1, dif_neg x.property.2]

private def extend {α : Type} [DecidableEq α] (a b : α) (g : Inv (Rest a b)) : Inv α :=
  ⟨extendFun a b g, by
    intro x
    by_cases ha : x = a
    · rw [ha, extend_a, extend_b]
    by_cases hb : x = b
    · rw [hb, extend_b, extend_a]
    let y : Rest a b := ⟨x, ha, hb⟩
    change extendFun a b g (extendFun a b g y.val) = y.val
    rw [extend_rest, extend_rest]
    exact congrArg Subtype.val (g.property y)⟩

private def split {α : Type} [DecidableEq α] (a : α) : Inv α ≃ Σ b : α, Inv (Rest a b) where
  toFun f := ⟨f.val a, restrict a f⟩
  invFun p := extend a p.1 p.2
  left_inv f := by
    apply Subtype.ext
    funext x
    change extendFun a (f.val a) (restrict a f) x = f.val x
    by_cases ha : x = a
    · rw [ha, extend_a]
    by_cases hb : x = f.val a
    · rw [hb, extend_b, f.property]
    exact extend_rest a (f.val a) (restrict a f) ⟨x, ha, hb⟩
  right_inv p := by
    rcases p with ⟨b, g⟩
    change (⟨(extend a b g).val a, restrict a (extend a b g)⟩ : Σ c : α, Inv (Rest a c)) =
      ⟨b, g⟩
    rw [pack_eq a b (extend a b g) (extend_a a b g)]
    congr 1
    apply Subtype.ext
    funext x
    apply Subtype.ext
    exact extend_rest a b g x

private def invCongr {α β : Type} (e : α ≃ β) : Inv α ≃ Inv β where
  toFun f := ⟨fun x ↦ e (f.val (e.symm x)), fun x ↦ by
    simp only [symm_apply_apply]
    rw [f.property, apply_symm_apply]⟩
  invFun f := ⟨fun x ↦ e.symm (f.val (e x)), fun x ↦ by
    simp only [apply_symm_apply]
    rw [f.property, symm_apply_apply]⟩
  left_inv f := by apply Subtype.ext; funext x; simp
  right_inv f := by apply Subtype.ext; funext x; simp

private noncomputable def count (n : ℕ) : ℕ := Nat.card (Inv (Fin n))

private lemma card_rest (n : ℕ) (b : Fin (n + 2)) :
    Fintype.card (Rest 0 b) = if b = 0 then n + 1 else n := by
  classical
  let e : Rest (0 : Fin (n + 2)) b ≃ {x : Fin (n + 2) // ¬ (x = 0 ∨ x = b)} :=
    Equiv.subtypeEquivRight fun _ ↦ not_or.symm
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_fin]
  by_cases h : b = 0
  · subst b
    simp
  · rw [if_neg h, Fintype.card_subtype_eq_or_eq_of_ne (Ne.symm h)]
    omega

private lemma count_step (n : ℕ) : count (n + 2) = count (n + 1) + (n + 1) * count n := by
  classical
  let (β : Type) [Finite β] : Fintype (Inv β) := Fintype.ofFinite _
  have hcard (b : Fin (n + 2)) :
      Fintype.card (Inv (Rest 0 b)) = count (if b = 0 then n + 1 else n) := by
    rw [← Nat.card_eq_fintype_card, count, ← card_rest n b]
    exact Nat.card_congr (invCongr (Fintype.equivFin _))
  rw [count, Nat.card_congr (split (0 : Fin (n + 2))), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp_rw [hcard]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (n + 2)))]
  rw [if_pos rfl]
  have hs : (∑ b ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0,
      count (if b = 0 then n + 1 else n)) =
      ∑ _b ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0, count n := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [if_neg (Finset.ne_of_mem_erase hb)]
  rw [hs, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, show n + 2 - 1 = n + 1 by omega, add_comm]
  simp

private lemma order_iff {n : ℕ} (f : Perm (Fin n)) :
    (¬ 3 ≤ orderOf f) ↔ Function.Involutive f := by
  have hp := orderOf_pos f
  have hdvd : (¬ 3 ≤ orderOf f) ↔ orderOf f ∣ 2 := by
    rw [Nat.dvd_prime Nat.prime_two]
    omega
  rw [hdvd, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h x
    simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using congrArg (fun g : Perm (Fin n) ↦ g x) h
  · intro h
    apply Equiv.ext
    intro x
    simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using h x

private def smallEquiv (n : ℕ) :
    {f : Perm (Fin n) // ¬ 3 ≤ orderOf f} ≃ Inv (Fin n) where
  toFun f := ⟨f.val, (order_iff f.val).1 f.property⟩
  invFun f := ⟨f.property.toPerm f.val, (order_iff _).2 f.property⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv _ := Subtype.ext rfl

open OMA.S_oeis_a066052

private lemma a_plus_count (n : ℕ) : a n + count n = n.factorial := by
  classical
  have hc : ((Finset.univ : Finset (Perm (Fin n))).filter fun f ↦ ¬ 3 ≤ orderOf f).card = count n := by
    rw [count, ← Nat.card_congr (smallEquiv n), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [a, ← hc, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

private lemma a_step (n : ℕ) :
    (a (n + 2) : ℤ) = a (n + 1) + ((n : ℤ) + 1) * a n +
      (n : ℤ) * ((n : ℤ) + 1) * n.factorial := by
  have h0 : (a n : ℤ) + count n = n.factorial := by exact_mod_cast a_plus_count n
  have h1 : (a (n + 1) : ℤ) + count (n + 1) = (n + 1).factorial := by
    exact_mod_cast a_plus_count (n + 1)
  have h2 : (a (n + 2) : ℤ) + count (n + 2) = (n + 2).factorial := by
    exact_mod_cast a_plus_count (n + 2)
  have hs : (count (n + 2) : ℤ) = count (n + 1) + ((n : ℤ) + 1) * count n := by
    exact_mod_cast count_step n
  rw [Nat.factorial_succ] at h1
  rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ] at h2
  push_cast at h1 h2
  rw [show n + 1 + 1 = n + 2 by omega] at h2
  linear_combination h2 - h1 - ((n : ℤ) + 1) * h0 - hs

theorem proof : type_of% @OMA.S_oeis_a066052.main := by
  constructor
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
    have h0 := a_step j
    have h1 := a_step (j + 1)
    rw [Nat.factorial_succ] at h1
    push_cast at h1 ⊢
    linear_combination -(j : ℤ) * h1 + ((j : ℤ) + 2) * ((j : ℤ) + 1) * h0
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
    have h0 := a_step j
    have h1 := a_step (j + 1)
    have h2 := a_step (j + 2)
    rw [Nat.factorial_succ] at h1
    rw [show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ] at h2
    push_cast at h1 h2 ⊢
    linear_combination h2 - ((j : ℤ) + 6) * h1 + 2 * ((j : ℤ) + 2) * h0

end PermutationRecurrences

theorem OMA.solution : type_of% @OMA.S_oeis_a066052.main := PermutationRecurrences.proof
