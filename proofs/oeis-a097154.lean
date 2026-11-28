import OMAStatements.S_oeis_a097154

namespace OMA.S_oeis_a097154

private theorem max_le_nine (l : List ℕ) (h : ∀ d ∈ l, d < 10) :
    l.foldr max 0 ≤ 9 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨by have := h x (by simp); omega, ih (fun d hd => h d (by simp [hd]))⟩

private theorem digit_le_max (l : List ℕ) {d : ℕ} (h : d ∈ l) :
    d ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem mod_nine (l : List ℕ) :
    Nat.ofDigits 10 l.reverse % 9 = Nat.ofDigits 10 l % 9 := by
  rw [Nat.ofDigits_mod 10 9 l.reverse, Nat.ofDigits_mod 10 9 l]
  simp [Nat.ofDigits_one, List.sum_reverse]

private theorem zero_value (l : List ℕ) :
    Nat.ofDigits 10 l = 0 ↔ ∀ d ∈ l, d = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [Nat.ofDigits_cons]
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [← ih]
    omega

private theorem digits_value (d e : ℕ) (l : List ℕ) :
    Nat.ofDigits 10 ((d :: l) ++ [e]) =
      d + 10 * Nat.ofDigits 10 l + 10 * 10 ^ l.length * e := by
  rw [Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_singleton, List.length_cons, pow_succ']

private theorem only_two_digits (l : List ℕ) (hl : ∀ d ∈ l, d < 10)
    (he : ∀ h : l ≠ [], l.getLast h ≠ 0)
    (hm : l.foldr max 0 = 9)
    (hf : Nat.ofDigits 10 l.reverse = Nat.ofDigits 10 l + 9) :
    Nat.ofDigits 10 l = 89 := by
  cases l with
  | nil => simp at hm
  | cons d ds =>
    cases hrev : ds.reverse with
    | nil =>
      have hz : ds = [] := by simpa using congrArg List.reverse hrev
      subst ds
      simp at hf
    | cons e t =>
      let l := t.reverse
      have hd : ds = l ++ [e] := by simpa [l] using congrArg List.reverse hrev
      subst ds
      change Nat.ofDigits 10 ((d :: l) ++ [e]).reverse =
        Nat.ofDigits 10 ((d :: l) ++ [e]) + 9 at hf
      change ((d :: l) ++ [e]).foldr max 0 = 9 at hm
      change Nat.ofDigits 10 ((d :: l) ++ [e]) = 89
      have hd₁ : d < 10 := hl d (by simp)
      have he₁ : e < 10 := hl e (by simp)
      have hpos : e ≠ 0 := by
        have h := he (by simp)
        simpa using h
      have hr : ((d :: l) ++ [e]).reverse = (e :: l.reverse) ++ [d] := by simp
      have hmod := congrArg (fun x : ℕ => x % 10) hf
      rw [hr, Nat.add_mod, Nat.ofDigits_mod_eq_head!, Nat.ofDigits_mod_eq_head!] at hmod
      have hmod' : e = (d + 9) % 10 := by
        simpa [Nat.mod_eq_of_lt he₁, Nat.mod_eq_of_lt hd₁] using hmod
      have hu : Nat.ofDigits 10 l < 10 ^ l.length :=
        Nat.ofDigits_lt_base_pow_length (by decide) (fun x hx => hl x (by simp [hx]))
      have hv : Nat.ofDigits 10 l.reverse < 10 ^ l.length := by
        simpa only [List.length_reverse] using
          (Nat.ofDigits_lt_base_pow_length (b := 10) (l := l.reverse) (by decide)
            (fun x hx => hl x (by simp [List.mem_reverse.mp hx])))
      rw [hr, digits_value, digits_value, List.length_reverse] at hf
      have hd₀ : d ≠ 0 := by
        intro hz
        have hh : e = 9 := by omega
        rw [hz, hh, mul_zero, add_zero, zero_add] at hf
        rw [show 10 * 10 ^ l.length * 9 = 90 * 10 ^ l.length by ring] at hf
        omega
      have hd₂ : d = e + 1 := by omega
      have hh := hf
      rw [hd₂, mul_add, mul_one] at hh
      have hv₀ : Nat.ofDigits 10 l.reverse = 0 := by omega
      have hu₀ : Nat.ofDigits 10 l = 0 := by
        apply (zero_value l).mpr
        intro x hx
        exact (zero_value l.reverse).mp hv₀ x (by simpa using hx)
      have hpow : 10 ^ l.length = 1 := by omega
      have hnil : l = [] := by
        apply List.length_eq_zero_iff.mp
        by_contra hnon
        have hlt : 1 < (10 : ℕ) ^ l.length := Nat.one_lt_pow hnon (by decide)
        omega
      rw [hnil] at hm ⊢
      have hd₉ : d = 9 := by
        simpa [Nat.max_eq_left (show e ≤ d by omega)] using hm
      have he₈ : e = 8 := by omega
      simp [hd₉, he₈, Nat.ofDigits]

private theorem fixed_positive (n : ℕ) (hn : 0 < n) (hf : f n = n) : n = 89 := by
  let L := Nat.digits 10 n
  have hlt : ∀ d ∈ L, d < 10 := fun d hd => Nat.digits_lt_base (by decide) hd
  have hnz : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast : ∀ h : L ≠ [], L.getLast h ≠ 0 := fun _ => Nat.getLast_digit_ne_zero 10 (by omega)
  have hpos : 0 < L.foldr max 0 := by
    have hd := digit_le_max L (List.getLast_mem hnz)
    have hh := hlast hnz
    omega
  have hmax := max_le_nine L hlt
  have he : Nat.ofDigits 10 L.reverse = n + L.foldr max 0 := by
    change Nat.ofDigits 10 L.reverse - L.foldr max 0 = n at hf
    omega
  have hn' : Nat.ofDigits 10 L = n := Nat.ofDigits_digits 10 n
  have hmod := mod_nine L
  rw [he, hn'] at hmod
  have h9 : L.foldr max 0 = 9 := by omega
  rw [h9, ← hn'] at he
  rw [← hn']
  exact only_two_digits L hlt hlast h9 he

end OMA.S_oeis_a097154

theorem OMA.solution : type_of% @OMA.S_oeis_a097154.main := by
  open OMA.S_oeis_a097154 in
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (fixed_positive n (by omega) h)
  · rintro (rfl | rfl) <;> decide +kernel
