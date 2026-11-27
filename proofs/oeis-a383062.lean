import OMAStatements.S_oeis_a383062

open OMA.S_oeis_a383062

private def connector (k : ℕ) : ℕ := 10 ^ (k + 1) * 2

private theorem connector_injective : Function.Injective connector := by
  intro i j h
  unfold connector at h
  exact Nat.succ.inj ((pow_right_injective₀ (by decide : 0 < (10 : ℕ))
    (by decide : (10 : ℕ) ≠ 1)) (mul_right_cancel₀ (by decide : (2 : ℕ) ≠ 0) h))

private theorem connector_digits (k : ℕ) :
    Nat.digits 10 (connector k) = List.replicate (k + 1) 0 ++ [2] := by
  unfold connector
  rw [Nat.digits_base_pow_mul (by decide) (by decide), show Nat.digits 10 2 = [2] by decide]

private theorem connector_reversed (k : ℕ) :
    (Nat.digits 10 (connector k)).reverse = 2 :: List.replicate (k + 1) 0 := by
  simp [connector_digits]

private theorem connector_admissible (k : ℕ) : admissible (connector k) := by
  unfold admissible
  rw [connector_reversed]
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro x y l r h
  have hy : y ∈ (2 :: List.replicate (k + 1) 0) := by rw [h]; simp
  simp only [List.mem_cons, List.mem_replicate] at hy
  unfold digitStep
  rcases hy with hy | hy
  · subst y
    simp
  · have he : y = 0 := by aesop
    subst y
    simp

private theorem connector_follows (k previous : ℕ) : follows previous (connector k) := by
  simp [follows, firstDigit, connector_reversed, digitStep]

private theorem follows_connector (k m : ℕ) : follows (connector k) m := by
  have h : lastDigit (connector k) = 0 := by
    simp [lastDigit, connector_digits, List.replicate_succ]
  unfold follows digitStep
  rw [h]
  omega

private theorem step_state (n : ℕ) :
    state (n + 1) = (insert (a n) (state n).1, a n) := rfl

private theorem used_iff (n m : ℕ) : m ∈ (state n).1 ↔ ∃ i < n, a i = m := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
      rw [step_state, Finset.mem_insert, ih]
      constructor
      · rintro (h | ⟨i, hi, h⟩)
        · exact ⟨n, by omega, h.symm⟩
        · exact ⟨i, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        by_cases he : i = n
        · subst i
          exact Or.inl h.symm
        · exact Or.inr ⟨i, by omega, h⟩

private theorem step_spec (n : ℕ) :
    admissible (a n) ∧ a n ∉ (state n).1 ∧ follows (state n).2 (a n) := by
  let used := (state n).1
  have h : ¬ Set.range connector ⊆ (used : Set ℕ) := by
    intro hs
    exact Set.infinite_range_of_injective connector_injective (used.finite_toSet.subset hs)
  obtain ⟨m, ⟨k, rfl⟩, hm⟩ := Set.not_subset.mp h
  let candidates := {m : ℕ | admissible m ∧ m ∉ used ∧ follows (state n).2 m}
  have hn : candidates.Nonempty :=
    ⟨connector k, connector_admissible k, hm, connector_follows k _⟩
  exact Nat.sInf_mem hn

private theorem sequence_injective : Function.Injective a := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((step_spec j).2.1 ((used_iff j _).mpr ⟨i, hij, h⟩))
  · exact hij
  · exact False.elim ((step_spec i).2.1 ((used_iff i _).mpr ⟨j, hij, h.symm⟩))

private theorem bounded_impossible (f : ℕ → ℕ) (hf : Function.Injective f)
    (m : ℕ) (hb : ∀ n, f n ≤ m) : False := by
  let g (n : ℕ) : Fin (m + 1) := ⟨f n, by have := hb n; omega⟩
  exact not_injective_infinite_finite g (fun i j h => hf (congrArg Fin.val h))

private theorem next_le_unvisited {m n : ℕ} (hm : admissible m)
    (hu : ∀ i, a i ≠ m) (hf : follows (state n).2 m) : a n ≤ m :=
  Nat.sInf_le ⟨hm, fun h => by obtain ⟨i, _, hi⟩ := (used_iff n m).mp h; exact hu i hi, hf⟩

private theorem connector_hit (k : ℕ) : ∃ n, a n = connector k := by
  by_contra! hu
  exact bounded_impossible a sequence_injective (connector k)
    (fun n => next_le_unvisited (connector_admissible k) hu (connector_follows k _))

theorem OMA.solution : type_of% @OMA.S_oeis_a383062.main := by
  refine ⟨sequence_injective, fun m => ⟨?_, ?_⟩⟩
  · rintro ⟨n, rfl⟩
    exact (step_spec n).1
  · intro hm
    by_contra! hu
    choose i hi using connector_hit
    let f := fun k => a (i k + 1)
    have hfi : Function.Injective f := by
      intro k l he
      have hj := Nat.succ.inj (sequence_injective he)
      apply connector_injective
      rw [← hi k, ← hi l, hj]
    apply bounded_impossible f hfi m
    intro k
    apply next_le_unvisited hm hu
    rw [step_state, show (insert (a (i k)) (state (i k)).1, a (i k)).2 = a (i k) by rfl, hi k]
    exact follows_connector k m
