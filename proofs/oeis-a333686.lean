import OMAStatements.S_oeis_a333686

open scoped Matrix
open PowerSeries

namespace ThreeColumnWalks

private abbrev Block := Matrix (Fin 6) (Fin 6) ℤ

private def ordinary : Block :=
  !![1, 1, 1, 1, 0, 0;
   1, 1, 1, 0, 0, 0;
   1, 1, 1, 0, 0, 1;
   0, 0, 1, 1, 0, 0;
   1, 0, 1, 0, 1, 0;
   1, 0, 0, 0, 0, 1]

private def stage0 : Block :=
  !![0, 1, 1, 1, 0, 0;
   1, 1, 1, 0, 0, 0;
   1, 1, 0, 0, 0, 1;
   0, 0, 1, 1, 0, 0;
   1, 0, 1, 0, 1, 0;
   1, 0, 0, 0, 0, 1]

private def stage1 : Block :=
  !![9, 8, 10, 4, 0, 4;
   8, 7, 8, 3, 0, 3;
   10, 8, 9, 4, 0, 4;
   4, 3, 4, 2, 0, 2;
   8, 6, 8, 3, 1, 3;
   4, 3, 4, 2, 0, 2]

private def stage2 : Block :=
  !![101, 88, 101, 44, 0, 44;
   88, 77, 88, 38, 0, 38;
   101, 88, 101, 44, 0, 44;
   44, 38, 44, 20, 0, 19;
   88, 76, 88, 38, 1, 38;
   44, 38, 44, 19, 0, 20]

private def stage3 : Block :=
  !![1104, 959, 1105, 480, 0, 479;
   959, 833, 959, 416, 0, 416;
   1105, 959, 1104, 479, 0, 480;
   479, 416, 480, 209, 0, 208;
   959, 832, 959, 416, 1, 416;
   480, 416, 479, 208, 0, 209]

private def stage4 : Block :=
  !![12045, 10462, 12046, 5231, 0, 5231;
   10462, 9087, 10462, 4543, 0, 4543;
   12046, 10462, 12045, 5231, 0, 5231;
   5231, 4543, 5231, 2272, 0, 2272;
   10462, 9086, 10462, 4543, 1, 4543;
   5231, 4543, 5231, 2272, 0, 2272]

private def stage5 : Block :=
  !![131399, 114122, 131399, 57061, 0, 57061;
   114122, 99117, 114122, 49558, 0, 49558;
   131399, 114122, 131399, 57061, 0, 57061;
   57061, 49558, 57061, 24780, 0, 24779;
   114122, 99116, 114122, 49558, 1, 49558;
   57061, 49558, 57061, 24779, 0, 24780]

private def stage6 : Block :=
  !![1433340, 1244881, 1433341, 622441, 0, 622440;
   1244881, 1081201, 1244881, 540600, 0, 540600;
   1433341, 1244881, 1433340, 622440, 0, 622441;
   622440, 540600, 622441, 270301, 0, 270300;
   1244881, 1081200, 1244881, 540600, 1, 540600;
   622441, 540600, 622440, 270300, 0, 270301]

private def firstRow : Matrix (Fin 1) (Fin 6) ℤ :=
  !![1, 1, 1, 1, 0, 0]

private def lastRow : Matrix (Fin 6) (Fin 1) ℤ :=
  !![1;
   1;
   1;
   1;
   1;
   0]

private def wrap : Block →ₗ[ℤ] Block where
  toFun X := ordinary * X * ordinary
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    change ordinary * (c • X) * ordinary = c • (ordinary * X * ordinary)
    rw [Matrix.mul_smul, Matrix.smul_mul]

private def evaluate : Block →ₗ[ℤ] ℤ where
  toFun X := (firstRow * X * lastRow) 0 0
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' c X := by
    change (firstRow * (c • X) * lastRow) 0 0 = c • (firstRow * X * lastRow) 0 0
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

private theorem wrap_stage0 : wrap stage0 = stage1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem wrap_stage1 : wrap stage1 = stage2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem wrap_stage2 : wrap stage2 = stage3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem wrap_stage3 : wrap stage3 = stage4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem wrap_stage4 : wrap stage4 = stage5 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem wrap_stage5 : wrap stage5 = stage6 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private def wrapped : ℕ → Block
  | 0 => stage0
  | n + 1 => wrap (wrapped n)

private theorem wrapped_step (n : ℕ) :
    wrapped (n + 6) = (10 : ℕ) • wrapped (n + 5) + (10 : ℕ) • wrapped (n + 4) -
      (10 : ℕ) • wrapped (n + 2) - (10 : ℕ) • wrapped (n + 1) + wrapped n := by
  induction n with
  | zero =>
    simp only [wrapped, wrap_stage0, wrap_stage1, wrap_stage2,
      wrap_stage3, wrap_stage4, wrap_stage5]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  | succ n ih =>
    simpa only [Nat.succ_add, wrapped, map_nsmul, map_add, map_sub] using congrArg wrap ih

private def transferCount : ℕ → ℤ
  | 0 => 1
  | n + 1 => evaluate (wrapped n)

private theorem transfer_recurrence (n : ℕ) :
    transferCount (n + 6) = 10 * transferCount (n + 5) + 10 * transferCount (n + 4) -
      10 * transferCount (n + 2) - 10 * transferCount (n + 1) + transferCount n := by
  cases n with
  | zero =>
    simp only [transferCount, wrapped, wrap_stage0, wrap_stage1,
      wrap_stage2, wrap_stage3, wrap_stage4]
    decide
  | succ n =>
    have h := congrArg evaluate (wrapped_step n)
    simp only [map_nsmul, map_add, map_sub] at h
    simpa only [Nat.succ_add, transferCount, nsmul_eq_mul, Nat.cast_ofNat] using h

end ThreeColumnWalks

namespace ThreeColumnWalks

private theorem transfer_initial :
    transferCount 0 = 1 ∧ transferCount 1 = 10 ∧ transferCount 2 = 101 ∧
    transferCount 3 = 1105 ∧ transferCount 4 = 12046 ∧ transferCount 5 = 131399 := by
  simp only [transferCount, wrapped, wrap_stage0, wrap_stage1, wrap_stage2, wrap_stage3]
  decide

/-- The recurrence and initial values of the transfer-matrix sequence give
the rational generating function in the problem. -/
private theorem transfer_series :
    let x : PowerSeries ℤ := PowerSeries.X
    PowerSeries.mk transferCount * ((1 - x) * (1 + x) * (1 + x + x ^ 2) *
      (1 - 11 * x + x ^ 2)) =
      (1 - 3 * x - x ^ 2) * (1 + 3 * x + x ^ 2 + x ^ 3) := by
  dsimp only
  let x : PowerSeries ℤ := PowerSeries.X
  change PowerSeries.mk transferCount * ((1 - x) * (1 + x) * (1 + x + x ^ 2) *
      (1 - 11 * x + x ^ 2)) = (1 - 3 * x - x ^ 2) * (1 + 3 * x + x ^ 2 + x ^ 3)
  rw [show ((1 - x) * (1 + x) * (1 + x + x ^ 2) * (1 - 11 * x + x ^ 2)) =
      1 - C 10 * x - C 10 * x ^ 2 + C 10 * x ^ 4 + C 10 * x ^ 5 - x ^ 6 by
        simpa only [map_ofNat] using (by ring : _ =
          1 - 10 * x - 10 * x ^ 2 + 10 * x ^ 4 + 10 * x ^ 5 - x ^ 6),
    show (1 - 3 * x - x ^ 2) * (1 + 3 * x + x ^ 2 + x ^ 3) =
      1 - C 9 * x ^ 2 - C 5 * x ^ 3 - C 4 * x ^ 4 - x ^ 5 by
        simpa only [map_ofNat] using (by ring : _ = 1 - 9 * x ^ 2 - 5 * x ^ 3 - 4 * x ^ 4 - x ^ 5)]
  apply PowerSeries.ext
  intro n
  have hx (p : PowerSeries ℤ) : coeff n (p * x) =
      if 1 ≤ n then coeff (n - 1) p else 0 := by
    simpa [x] using coeff_mul_X_pow' p 1 n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, hx,
    x, coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_one, coeff_X_pow, coeff_C]
  rcases transfer_initial with ⟨h0, h1, h2, h3, h4, h5⟩
  by_cases hn : n < 6
  · interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5]
  · have he : n - 6 + 6 = n := by omega
    have hrec := transfer_recurrence (n - 6)
    rw [he, show n - 6 + 5 = n - 1 by omega, show n - 6 + 4 = n - 2 by omega,
      show n - 6 + 2 = n - 4 by omega, show n - 6 + 1 = n - 5 by omega] at hrec
    simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega),
      if_pos (show 6 ≤ n by omega), if_neg (show n ≠ 0 by omega),
      if_neg (show n - 2 ≠ 0 by omega), if_neg (show n - 3 ≠ 0 by omega),
      if_neg (show n - 4 ≠ 0 by omega), if_neg (show n ≠ 5 by omega)]
    linarith

end ThreeColumnWalks

namespace ThreeColumnWalks

open OMA.S_oeis_a333686

private def inStrip (height : ℕ) (p : Site) : Prop := p.1 < height ∧ p.2 < 3

private def strip (height : ℕ) : SimpleGraph Site where
  Adj p q := adjacent p q ∧ inStrip height p ∧ inStrip height q
  symm := ⟨by
    intro p q h
    refine ⟨?_, h.2.2, h.2.1⟩
    unfold adjacent at *
    rw [Nat.dist_comm q.1 p.1, Nat.dist_comm q.2 p.2]
    exact h.1⟩
  loopless := ⟨by
    intro p h
    simp [adjacent] at h⟩

private theorem chain_in_strip {height : ℕ} {l : List Site}
    (ha : l.IsChain adjacent) (hv : ∀ p ∈ l, inStrip height p) :
    l.IsChain (strip height).Adj := by
  induction l with
  | nil => simp
  | cons p l ih =>
    cases l with
    | nil => simp
    | cons q l =>
      have h := List.isChain_cons_cons.mp ha
      refine List.isChain_cons_cons.mpr ⟨?_, ih h.2 (fun x hx => hv x (by simp [hx]))⟩
      change adjacent p q ∧ inStrip height p ∧ inStrip height q
      exact ⟨h.1, hv p (by simp), hv q (by simp)⟩

private theorem support_in_strip {height : ℕ} {p q : Site}
    (w : (strip height).Walk p q) (hp : inStrip height p) :
    ∀ x ∈ w.support, inStrip height x := by
  induction w with
  | nil => simpa
  | @cons p r q e w ih =>
    intro x hx
    rcases List.mem_cons.mp hx with he | hm
    · simpa [he] using hp
    · change adjacent p r ∧ inStrip height p ∧ inStrip height r at e
      exact ih e.2.2 x hm

private abbrev MarkedPath (height : ℕ) (start finish mark : Site) :=
  {w : (strip height).Walk start finish // w.IsPath ∧ mark ∈ w.support}

private def toMarked {height : ℕ} {start finish mark : Site}
    (l : {w : List Site // isWalk height 3 start finish w ∧ mark ∈ w}) :
    MarkedPath height start finish mark := by
  obtain ⟨l, ⟨⟨hhead, hlast, hnodup, hchain, hbound⟩, hmark⟩⟩ := l
  have hne : l ≠ [] := by intro he; simp [he] at hhead
  have hstart : l.head hne = start := by
    simpa [List.head?_eq_some_head hne] using hhead
  have hend : l.getLast hne = finish := by
    simpa [List.getLast?_eq_some_getLast hne] using hlast
  let w := (SimpleGraph.Walk.ofSupport l hne (chain_in_strip hchain hbound)).copy hstart hend
  have hw : w.support = l := by simp [w]
  exact ⟨w, (w.isPath_def).mpr (hw.symm ▸ hnodup), hw.symm ▸ hmark⟩

private theorem toMarked_support {height : ℕ} {start finish mark : Site}
    (l : {w : List Site // isWalk height 3 start finish w ∧ mark ∈ w}) :
    (toMarked l).1.support = l.1 := by
  obtain ⟨l, ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩⟩ := l
  simp [toMarked]

private def fromMarked {height : ℕ} {start finish mark : Site}
    (hs : inStrip height start) (w : MarkedPath height start finish mark) :
    {l : List Site // isWalk height 3 start finish l ∧ mark ∈ l} := by
  refine ⟨w.1.support, ⟨?_, ?_, (w.1.isPath_def).mp w.2.1, ?_,
    support_in_strip w.1 hs⟩, w.2.2⟩
  · rw [List.head?_eq_some_head w.1.support_ne_nil, SimpleGraph.Walk.head_support]
  · rw [List.getLast?_eq_some_getLast w.1.support_ne_nil, SimpleGraph.Walk.getLast_support]
  · apply w.1.isChain_adj_support.imp
    intro p q e
    change adjacent p q ∧ inStrip height p ∧ inStrip height q at e
    exact e.1

private def markedEquiv {height : ℕ} {start finish mark : Site} (hs : inStrip height start) :
    {l : List Site // isWalk height 3 start finish l ∧ mark ∈ l} ≃
      MarkedPath height start finish mark where
  toFun := toMarked
  invFun := fromMarked hs
  left_inv l := Subtype.ext (toMarked_support l)
  right_inv w := Subtype.ext (SimpleGraph.Walk.ext_support
    (toMarked_support (fromMarked hs w)))

private theorem count_eq_marked (n : ℕ) :
    count n = (Nat.card (MarkedPath (2 * n + 1) (0, 0) (2 * n, 2) (n, 1)) : ℤ) := by
  rw [count, Nat.card_congr (markedEquiv (height := 2 * n + 1) (by
    constructor <;> simp))]

end ThreeColumnWalks

namespace ThreeColumnWalks

private abbrev Port := Fin 8
private abbrev Edge := Port × Port
private abbrev State := Fin 6

private def column (i : Fin 3) : Port := Fin.castLE (by decide) i

private def outgoing (i : Fin 3) : Port := ⟨5 + i.val, by omega⟩

private def anchor (s : State) : Fin 3 := ⟨s.val % 3, Nat.mod_lt _ (by decide)⟩

private def paired (s : State) : List Edge :=
  if s.val < 3 then [] else
    if anchor s = 0 then [(1, 2)] else
    if anchor s = 1 then [(0, 2)] else [(0, 1)]

private def incomingEdges : Option State → List Edge
  | none => [(3, 0)]
  | some s => (3, column (anchor s)) :: paired s

private def outgoingEdges : Option State → List Edge
  | none => [(2, 4)]
  | some s =>
    if s.val < 3 then [(column (anchor s), outgoing (anchor s))]
    else [(0, 5), (1, 6), (2, 7)]

private def horizontalEdges (bits : Fin 4) : List Edge :=
  (if bits.val % 2 = 1 then [(0, 1)] else []) ++
  (if bits.val / 2 = 1 then [(1, 2)] else [])

private def rowEdges (old next : Option State) (bits : Fin 4) : List Edge :=
  incomingEdges old ++ horizontalEdges bits ++ outgoingEdges next

private def portDegree (edges : List Edge) (i : Port) : ℕ :=
  (edges.filter (fun e => e.1 == i || e.2 == i)).length

private def mergeLabels (label : Port → Port) (e : Edge) : Port → Port :=
  fun k => if label k = label e.1 then label e.2 else label k

private def componentLabels : List Edge → (Port → Port) → Option (Port → Port)
  | [], label => some label
  | e :: es, label =>
    if label e.1 = label e.2 then none else componentLabels es (mergeLabels label e)

private def terminalMatches (next : Option State) (label : Port → Port) : Bool :=
  match next with
  | none => label 3 == label 4
  | some s => label 3 == label (outgoing (anchor s))

private def rowValid (old next : Option State) (marked : Bool) (bits : Fin 4) : Bool :=
  let edges := rowEdges old next bits
  let good (p : Port) := let d := portDegree edges p; d = 0 ∨ d = 2
  decide (good 0 ∧ good 1 ∧ good 2 ∧ (marked = true → portDegree edges 1 = 2)) &&
    (match componentLabels edges id with
      | none => false
      | some labels => terminalMatches next labels)

private def rowCount (old next : Option State) (marked : Bool) : ℤ :=
  ((Finset.univ.filter fun bits : Fin 4 => rowValid old next marked bits).card : ℤ)

private theorem ordinary_entries (i j : State) : ordinary i j = rowCount (some i) (some j) false := by
  fin_cases i <;> fin_cases j <;> decide

private theorem middle_entries (i j : State) : stage0 i j = rowCount (some i) (some j) true := by
  fin_cases i <;> fin_cases j <;> decide

private theorem first_entries (j : State) : firstRow 0 j = rowCount none (some j) false := by
  fin_cases j <;> decide

private theorem last_entries (i : State) : lastRow i 0 = rowCount (some i) none false := by
  fin_cases i <;> decide

private theorem single_entry : rowCount none none true = 1 := by decide

end ThreeColumnWalks

namespace ThreeColumnWalks

private def rowChoices (old next : Option State) (marked : Bool) : Type :=
  {bits : Fin 4 // bits ∈ Finset.univ.filter fun b => rowValid old next marked b}

private instance rowChoiceFinite (old next : Option State) (marked : Bool) :
    Finite (rowChoices old next marked) := by
  unfold rowChoices
  infer_instance

private theorem card_rowChoices (old next : Option State) (marked : Bool) :
    (Nat.card (rowChoices old next marked) : ℤ) = rowCount old next marked := by
  change (Nat.card (↑(Finset.univ.filter (fun bits : Fin 4 => rowValid old next marked bits)) : Type) : ℤ) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

private def centerChoices : ℕ → State → State → Type
  | 0, i, j => rowChoices (some i) (some j) true
  | n + 1, i, j => Σ r : State, Σ l : State,
    (rowChoices (some i) (some l) false × centerChoices n l r) ×
      rowChoices (some r) (some j) false

private instance centerChoiceFinite (n : ℕ) (i j : State) : Finite (centerChoices n i j) := by
  induction n generalizing i j with
  | zero =>
    unfold centerChoices
    infer_instance
  | succ n ih =>
    let _ : ∀ l r, Finite (centerChoices n l r) := ih
    unfold centerChoices
    infer_instance

private theorem card_centerChoices (n : ℕ) (i j : State) :
    (Nat.card (centerChoices n i j) : ℤ) = (wrapped n) i j := by
  induction n generalizing i j with
  | zero =>
    simp only [centerChoices, wrapped, card_rowChoices, middle_entries]
  | succ n ih =>
    simp only [centerChoices, Nat.card_sigma, Nat.card_prod, Nat.cast_sum, Nat.cast_mul,
      card_rowChoices, ih, wrapped]
    change _ = (ordinary * wrapped n * ordinary) i j
    simp only [Matrix.mul_apply, Finset.sum_mul, ordinary_entries]

private def FinishedChoices : ℕ → Type
  | 0 => rowChoices none none true
  | n + 1 => Σ r : State, Σ l : State,
    (rowChoices none (some l) false × centerChoices n l r) × rowChoices (some r) none false

private theorem card_finishedChoices (n : ℕ) :
    (Nat.card (FinishedChoices n) : ℤ) = transferCount n := by
  cases n with
  | zero =>
    simp only [FinishedChoices, card_rowChoices, single_entry, transferCount]
  | succ n =>
    simp only [FinishedChoices, Nat.card_sigma, Nat.card_prod, Nat.cast_sum, Nat.cast_mul,
      card_rowChoices, card_centerChoices, transferCount]
    change _ = (firstRow * wrapped n * lastRow) 0 0
    simp only [Matrix.mul_apply, Finset.sum_mul, first_entries, last_entries]

end ThreeColumnWalks

namespace ThreeColumnWalks

private inductive Linked {V : Type*} (edges : List (V × V)) : V → V → Prop
  | refl (x) : Linked edges x x
  | edge (e : V × V) : e ∈ edges → Linked edges e.1 e.2
  | symm {x y} : Linked edges x y → Linked edges y x
  | trans {x y z} : Linked edges x y → Linked edges y z → Linked edges x z

private theorem linked_mono {V : Type*} {a b : List (V × V)} (h : ∀ e ∈ a, e ∈ b)
    {x y : V} (hr : Linked a x y) : Linked b x y := by
  induction hr with
  | refl x => exact .refl x
  | edge e he => exact .edge e (h e he)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private theorem merge_correct {old : List Edge} {label : Port → Port}
    (hlabel : ∀ u v, label u = label v ↔ Linked old u v)
    (e : Edge) (u v : Port) :
    mergeLabels label e u = mergeLabels label e v ↔ Linked (old ++ [e]) u v := by
  have keep {a b : Port} (h : label a = label b) :
      mergeLabels label e a = mergeLabels label e b := by simp [mergeLabels, h]
  have old_connected {a b : Port} (h : label a = label b) : Linked (old ++ [e]) a b :=
    linked_mono (fun f hf => List.mem_append_left _ hf) ((hlabel a b).mp h)
  have last_connected : Linked (old ++ [e]) e.1 e.2 :=
    .edge e (by simp)
  constructor
  · intro h
    by_cases hU : label u = label e.1
    · by_cases hV : label v = label e.1
      · exact old_connected (hU.trans hV.symm)
      · have hV' : label e.2 = label v := by simpa [mergeLabels, hU, hV] using h
        exact .trans (old_connected hU) (.trans last_connected (old_connected hV'))
    · by_cases hV : label v = label e.1
      · have hU' : label u = label e.2 := by simpa [mergeLabels, hU, hV] using h
        exact .trans (old_connected hU') (.trans (.symm last_connected) (old_connected hV.symm))
      · exact old_connected (by simpa [mergeLabels, hU, hV] using h)
  · intro h
    induction h with
    | refl u => rfl
    | edge f hf =>
      rcases List.mem_append.mp hf with hf | hf
      · exact keep ((hlabel f.1 f.2).mpr (.edge f hf))
      · have hfe : f = e := by simpa using hf
        subst f
        simp [mergeLabels]
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def NoRedundant {V : Type*} (old : List (V × V)) : List (V × V) → Prop
  | [] => True
  | e :: es => ¬ Linked old e.1 e.2 ∧ NoRedundant (old ++ [e]) es

private theorem componentLabels_correct {edges old : List Edge} {label : Port → Port}
    (valid : ∀ u v, label u = label v ↔ Linked old u v) :
    (∃ new, componentLabels edges label = some new) ↔ NoRedundant old edges := by
  induction edges generalizing label old with
  | nil => simp [componentLabels, NoRedundant]
  | cons e es ih =>
    by_cases he : label e.1 = label e.2
    · have hc : Linked old e.1 e.2 := (valid _ _).mp he
      simp [componentLabels, NoRedundant, he, hc]
    · have hc : ¬ Linked old e.1 e.2 := fun hc => he ((valid _ _).mpr hc)
      simp only [componentLabels, NoRedundant, if_neg he, hc, not_false_eq_true, true_and]
      exact ih (merge_correct valid e)

private theorem componentLabels_final {edges old : List Edge} {label new : Port → Port}
    (valid : ∀ u v, label u = label v ↔ Linked old u v)
    (hs : componentLabels edges label = some new) :
    ∀ u v, new u = new v ↔ Linked (old ++ edges) u v := by
  induction edges generalizing label old with
  | nil =>
    have he : label = new := by simpa [componentLabels] using hs
    simpa [he] using valid
  | cons e es ih =>
    by_cases he : label e.1 = label e.2
    · simp [componentLabels, he] at hs
    · simp only [componentLabels, if_neg he] at hs
      rw [show old ++ e :: es = (old ++ [e]) ++ es by simp]
      exact ih (merge_correct valid e) hs

end ThreeColumnWalks

namespace ThreeColumnWalks

private theorem linked_empty {V : Type*} (x y : V) : x = y ↔ Linked [] x y := by
  refine ⟨fun h => h ▸ Linked.refl _, fun h => ?_⟩
  induction h with
  | refl _ => rfl
  | edge _ h => simp at h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def targetPort (next : Option State) : Port :=
  match next with
  | none => 4
  | some s => outgoing (anchor s)

private theorem rowValid_characterization (old next : Option State) (marked : Bool)
    (bits : Fin 4) :
    rowValid old next marked bits = true ↔
      let E := rowEdges old next bits
      (portDegree E 0 = 0 ∨ portDegree E 0 = 2) ∧
      (portDegree E 1 = 0 ∨ portDegree E 1 = 2) ∧
      (portDegree E 2 = 0 ∨ portDegree E 2 = 2) ∧
      (marked = true → portDegree E 1 = 2) ∧
      NoRedundant [] E ∧ Linked E 3 (targetPort next) := by
  let E := rowEdges old next bits
  have empty : ∀ u v : Port, id u = id v ↔ Linked [] u v := linked_empty
  have hL (label : Port → Port) (h : componentLabels E id = some label) :
      terminalMatches next label = true ↔ Linked E 3 (targetPort next) := by
    have hlink u v : label u = label v ↔ Linked E u v := by
      simpa using componentLabels_final empty h u v
    cases next <;> simp [terminalMatches, targetPort, hlink]
  have correct := componentLabels_correct (edges := E) empty
  have hbool :
      (match componentLabels E id with
      | none => false
      | some labels => terminalMatches next labels) = true ↔
        NoRedundant [] E ∧ Linked E 3 (targetPort next) := by
    cases h : componentLabels E id with
    | none => simp [h] at correct; simp [correct]
    | some labels =>
      have good := correct.mp ⟨labels, h⟩
      simp [good, hL labels h]
  simp only [rowValid, Bool.and_eq_true, decide_eq_true_eq, E, hbool, and_assoc]

end ThreeColumnWalks

namespace ThreeColumnWalks

open OMA.S_oeis_a333686

/-- Once row choices are identified with paths, the two conclusions follow
from the matrix recurrence. -/
private theorem result_of_row_equiv
    (hequiv : ∀ n, Nonempty
      (MarkedPath (2 * n + 1) (0, 0) (2 * n, 2) (n, 1) ≃ FinishedChoices n)) :
    type_of% @OMA.S_oeis_a333686.main := by
  have hc (n : ℕ) : count n = transferCount n := by
    obtain ⟨e⟩ := hequiv n
    rw [count_eq_marked, Nat.card_congr e, card_finishedChoices]
  constructor
  · simpa only [show count = transferCount from funext hc] using transfer_series
  · intro n
    simp only [hc]
    exact transfer_recurrence n

end ThreeColumnWalks

namespace ThreeColumnWalks

private theorem linked_append_edge {V : Type*} (old : List (V × V)) (e : V × V) (u v : V) :
    Linked (old ++ [e]) u v ↔
      Linked old u v ∨ (Linked old u e.1 ∧ Linked old e.2 v) ∨
        (Linked old u e.2 ∧ Linked old e.1 v) := by
  classical
  let reroute (x : V) := if Linked old x e.1 then e.2 else x
  have keep {x y : V} (h : Linked old x y) : Linked old (reroute x) (reroute y) := by
    by_cases hx : Linked old x e.1
    · have hy := h.symm.trans hx
      simp only [reroute, if_pos hx, if_pos hy]
      exact .refl _
    · have hy : ¬ Linked old y e.1 := fun hy => hx (h.trans hy)
      simpa only [reroute, if_neg hx, if_neg hy] using h
  have newEdge : Linked old (reroute e.1) (reroute e.2) := by
    have he : Linked old e.1 e.1 := .refl _
    by_cases h : Linked old e.2 e.1
    · simp only [reroute, if_pos he, if_pos h]
      exact .refl _
    · simp only [reroute, if_pos he, if_neg h]
      exact .refl _
  constructor
  · intro h
    have hroute : Linked old (reroute u) (reroute v) := by
      induction h with
      | refl x => exact .refl _
      | edge f hf =>
        rcases List.mem_append.mp hf with hf | hf
        · exact keep (.edge f hf)
        · have hf' : f = e := by simpa using hf
          subst f
          exact newEdge
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    by_cases hu : Linked old u e.1 <;> by_cases hv : Linked old v e.1
    · exact Or.inl (hu.trans hv.symm)
    · exact Or.inr (Or.inl ⟨hu, by simpa only [reroute, if_pos hu, if_neg hv] using hroute⟩)
    · exact Or.inr (Or.inr ⟨by simpa only [reroute, if_neg hu, if_pos hv] using hroute, hv.symm⟩)
    · exact Or.inl (by simpa only [reroute, if_neg hu, if_neg hv] using hroute)
  · intro h
    have lift {x y : V} (h : Linked old x y) : Linked (old ++ [e]) x y :=
      linked_mono (fun f hf => List.mem_append_left _ hf) h
    have he : Linked (old ++ [e]) e.1 e.2 := .edge e (by simp)
    rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact lift h
    · exact (lift h₁).trans (he.trans (lift h₂))
    · exact (lift h₁).trans (he.symm.trans (lift h₂))

private theorem append_link_congr {V : Type*} {a b : List (V × V)} {W : Set V}
    (h : ∀ x ∈ W, ∀ y ∈ W, Linked a x y ↔ Linked b x y)
    {e : V × V} (h₁ : e.1 ∈ W) (h₂ : e.2 ∈ W) :
    ∀ x ∈ W, ∀ y ∈ W, Linked (a ++ [e]) x y ↔ Linked (b ++ [e]) x y := by
  intro x hx y hy
  simp only [linked_append_edge, h x hx y hy, h x hx e.1 h₁, h x hx e.2 h₂,
    h e.1 h₁ y hy, h e.2 h₂ y hy]

/-- For future edges that only meet the boundary, the connectivity relation
on the boundary determines whether attachment creates a cycle. -/
private theorem noRedundant_boundary_congr {V : Type*} {a b : List (V × V)} {W : Set V}
    (h : ∀ x ∈ W, ∀ y ∈ W, Linked a x y ↔ Linked b x y)
    {future : List (V × V)} (hf : ∀ e ∈ future, e.1 ∈ W ∧ e.2 ∈ W) :
    NoRedundant a future ↔ NoRedundant b future := by
  induction future generalizing a b with
  | nil => simp [NoRedundant]
  | cons e es ih =>
    obtain ⟨h₁, h₂⟩ := hf e (by simp)
    unfold NoRedundant
    rw [h e.1 h₁ e.2 h₂,
      ih (append_link_congr h h₁ h₂) (fun f hm => hf f (by simp [hm]))]

private theorem linked_boundary_congr {V : Type*} {a b : List (V × V)} {W : Set V}
    (h : ∀ x ∈ W, ∀ y ∈ W, Linked a x y ↔ Linked b x y)
    {future : List (V × V)} (hf : ∀ e ∈ future, e.1 ∈ W ∧ e.2 ∈ W) :
    ∀ x ∈ W, ∀ y ∈ W, Linked (a ++ future) x y ↔ Linked (b ++ future) x y := by
  induction future generalizing a b with
  | nil => simpa using h
  | cons e es ih =>
    obtain ⟨h₁, h₂⟩ := hf e (by simp)
    simpa using ih (append_link_congr h h₁ h₂) (fun f hm => hf f (by simp [hm]))

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private def simpleEdges {V : Type*} (edges : List (V × V)) : SimpleGraph V :=
  fromEdgeSet {e | ∃ f ∈ edges, s(f.1, f.2) = e}

private theorem simpleEdges_adj {V : Type*} {edges : List (V × V)} {u v : V} :
    (simpleEdges edges).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges) := by
  rw [simpleEdges, fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hm, he⟩, hn⟩
    refine ⟨hn, ?_⟩
    have he' : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      simpa only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] using he
    exact he'.elim (fun h => Or.inl (by simpa [h.1, h.2] using hm))
      (fun h => Or.inr (by simpa [h.1, h.2] using hm))
  · rintro ⟨hn, h | h⟩
    · exact ⟨⟨(u, v), h, rfl⟩, hn⟩
    · exact ⟨⟨(v, u), h, Sym2.eq_swap⟩, hn⟩

private theorem linked_iff_reachable {V : Type*} {edges : List (V × V)} {u v : V} :
    Linked edges u v ↔ (simpleEdges edges).Reachable u v := by
  constructor
  · intro hp
    induction hp with
    | refl x => exact Reachable.refl x
    | edge e h =>
      by_cases he : e.1 = e.2
      · exact he ▸ Reachable.refl _
      · exact (simpleEdges_adj.mpr ⟨he, Or.inl h⟩).reachable
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro ⟨w⟩
    induction w with
    | nil => exact .refl _
    | @cons x y z ha w ih =>
      rcases (simpleEdges_adj.mp ha).2 with h | h
      · exact (Linked.edge (x, y) h).trans ih
      · exact (Linked.edge (y, x) h).symm.trans ih

private theorem simpleEdges_append_edge {V : Type*} (edges : List (V × V)) (e : V × V) :
    simpleEdges (edges ++ [e]) = simpleEdges edges ⊔ SimpleGraph.edge e.1 e.2 := by
  ext u v
  simp only [simpleEdges_adj, List.mem_append, List.mem_singleton, SimpleGraph.sup_adj]
  rw [SimpleGraph.edge_adj]
  rcases e with ⟨x, y⟩
  simp only [Prod.mk.injEq]
  grind

private theorem simpleEdges_acyclic {V : Type*} {old edges : List (V × V)}
    (hOld : (simpleEdges old).IsAcyclic) (hNew : NoRedundant old edges) :
    (simpleEdges (old ++ edges)).IsAcyclic := by
  induction edges generalizing old with
  | nil => simpa using hOld
  | cons e es ih =>
    obtain ⟨he, ht⟩ := hNew
    have he' : ¬ (simpleEdges old).Reachable e.1 e.2 := fun h => he (linked_iff_reachable.mpr h)
    have hstep : (simpleEdges (old ++ [e])).IsAcyclic := by
      rw [simpleEdges_append_edge]
      exact IsAcyclic.sup_edge_of_not_reachable he' hOld
    simpa using ih hstep ht

private theorem path_spanning_acyclic {V : Type*} {G : SimpleGraph V} {s t : V}
    {p : G.Walk s t} (hp : p.IsPath) : p.toSubgraph.spanningCoe.IsAcyclic := by
  induction p with
  | @nil v =>
    rw [show (Walk.nil (G := G) (u := v)).toSubgraph.spanningCoe = ⊥ by ext; simp]
    exact isAcyclic_bot
  | @cons x y z adj w ih =>
    have hn : x ∉ w.support := by
      simpa [Walk.isPath_def] using (List.nodup_cons.mp ((Walk.isPath_def _).mp hp)).1
    have hs : w.toSubgraph.spanningCoe.neighborSet x = ∅ := by
      ext v
      simp only [mem_neighborSet, Subgraph.spanningCoe_adj, Set.mem_empty_iff_false,
        iff_false]
      intro hv
      exact hn (Walk.mem_support_of_adj_toSubgraph hv)
    have hr : ¬ w.toSubgraph.spanningCoe.Reachable x y :=
      not_reachable_of_neighborSet_left_eq_empty adj.ne hs
    have hforest := IsAcyclic.sup_edge_of_not_reachable hr (ih hp.of_cons)
    convert hforest using 1
    ext a b
    simp [Walk.toSubgraph, SimpleGraph.edge_adj, or_comm]

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private theorem path_degrees_on_support {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (hst : s ≠ t) {p : G.Walk s t} (hp : p.IsPath) {x : V} (hx : x ∈ p.support) :
    (p.toSubgraph.neighborSet x).ncard = if x = s ∨ x = t then 1 else 2 := by
  classical
  by_cases hs : x = s
  · subst x
    rw [hp.neighborSet_toSubgraph_startpoint (Walk.not_nil_of_ne hst)]
    simp
  · by_cases ht : x = t
    · subst x
      rw [hp.neighborSet_toSubgraph_endpoint (Walk.not_nil_of_ne hst)]
      simp
    · obtain ⟨i, hi, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      have h0 : i ≠ 0 := by
        rintro rfl
        exact hs (hi.symm.trans p.getVert_zero)
      have hi' : i < p.length := by
        refine lt_of_le_of_ne hlen ?_
        intro he
        rw [he, Walk.getVert_length] at hi
        exact ht hi.symm
      rw [← hi, hp.ncard_neighborSet_toSubgraph_internal_eq_two h0 hi']
      simp [hi, hs, ht]

private theorem closed_under_walk {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (closed : ∀ x y, P x → G.Adj x y → P y) {x y : V}
    (p : G.Walk x y) (hx : P x) : P y := by
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (closed _ _ hx h)

private theorem spanning_path_saturates {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (hst : s ≠ t) {p : G.Walk s t} (hp : p.IsPath)
    (hfinite : ∀ x, (G.neighborSet x).Finite)
    (hdeg : ∀ x, (G.neighborSet x).ncard ≤ if x = s ∨ x = t then 1 else 2)
    (hconnected : ∀ x y, G.Adj x y → G.Reachable s x) :
    p.toSubgraph.spanningCoe = G := by
  classical
  have hnbr (x : V) (hx : x ∈ p.support) :
      p.toSubgraph.neighborSet x = G.neighborSet x :=
    Set.eq_of_subset_of_ncard_le (fun y hy => p.toSubgraph.adj_sub hy)
      (by rw [path_degrees_on_support hst hp hx]; exact hdeg x) (hfinite x)
  have closed {x y : V} (hx : x ∈ p.support) (hxy : G.Adj x y) : y ∈ p.support := by
    have he : p.toSubgraph.Adj x y := show y ∈ p.toSubgraph.neighborSet x from
      (hnbr x hx).symm ▸ hxy
    exact Walk.mem_support_of_adj_toSubgraph he.symm
  have supports (x : V) (hreach : G.Reachable s x) : x ∈ p.support := by
    obtain ⟨q⟩ := hreach
    exact closed_under_walk (fun _ _ hx ha => closed hx ha) q p.start_mem_support
  ext u v
  constructor
  · exact p.toSubgraph.adj_sub
  · intro huv
    have hu : u ∈ p.support := supports u (hconnected u v huv)
    change v ∈ p.toSubgraph.neighborSet u
    rw [hnbr u hu]
    exact huv

private def restrictToPathGraph {V : Type*} {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) : p.toSubgraph.spanningCoe.Walk s t :=
  p.mapToSubgraph.map p.toSubgraph.coeEmbeddingSpanningCoe.toHom

private theorem restrict_support {V : Type*} {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) : (restrictToPathGraph p).support = p.support := by
  have h := congrArg Walk.support (Walk.map_mapToSubgraph_hom p)
  exact (Walk.support_map p.toSubgraph.coeEmbeddingSpanningCoe.toHom p.mapToSubgraph).trans
    ((Walk.support_map p.toSubgraph.hom p.mapToSubgraph).symm.trans h)

private theorem path_graph_injective {V : Type*} {G : SimpleGraph V} {s t : V}
    {p q : G.Walk s t} (hp : p.IsPath) (hq : q.IsPath)
    (hgraph : p.toSubgraph.spanningCoe = q.toSubgraph.spanningCoe) : p = q := by
  have hforest := path_spanning_acyclic hp
  have hp' : (restrictToPathGraph p).IsPath := by
    rw [Walk.isPath_def, restrict_support]
    exact hp.support_nodup
  have hq' : (restrictToPathGraph q).IsPath := by
    rw [Walk.isPath_def, restrict_support]
    exact hq.support_nodup
  have cast_support (H K : SimpleGraph V) (h : H = K) (w : K.Walk s t) :
      (h.symm ▸ w : H.Walk s t).support = w.support := by subst K; rfl
  let q' : p.toSubgraph.spanningCoe.Walk s t := hgraph.symm ▸ restrictToPathGraph q
  have hqSup : q'.support = q.support :=
    (cast_support _ _ hgraph _).trans (restrict_support q)
  have hqPath : q'.IsPath := (Walk.isPath_def _).mpr (hqSup.symm ▸ hq.support_nodup)
  have hw := @Subsingleton.elim _ (hforest.subsingleton_path s t)
    ⟨restrictToPathGraph p, hp'⟩ ⟨q', hqPath⟩
  have he := congrArg (fun w : p.toSubgraph.spanningCoe.Path s t => w.1.support) hw
  exact Walk.ext_support ((restrict_support p).symm.trans (he.trans hqSup))

end ThreeColumnWalks

namespace ThreeColumnWalks

private def oldPort (i : Fin 4) : Port :=
  if h : i.val < 3 then column ⟨i.val, h⟩ else 3

private def newPort (i : Fin 4) : Port :=
  if h : i.val < 3 then outgoing ⟨i.val, h⟩ else 3

private def labelLink (edges : List Edge) (u v : Port) : Bool :=
  match componentLabels edges id with
  | none => false
  | some label => label u == label v

private theorem rowValid_unmarked {old next : Option State} {marked : Bool} {bits : Fin 4}
    (h : rowValid old next marked bits = true) : rowValid old next false bits = true := by
  have hp := rowValid_characterization old next marked bits |>.mp h
  simp only [rowValid_characterization, Bool.false_eq_true, false_implies, true_and]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩

set_option maxHeartbeats 1000000 in
private theorem resulting_labels (old : Option State) (next : State) (bits : Fin 4) :
    rowValid old (some next) false bits = true → ∀ u v : Fin 4,
      labelLink (rowEdges old (some next) bits) (newPort u) (newPort v) =
      labelLink (incomingEdges (some next)) (oldPort u) (oldPort v) := by
  cases old with
  | none => fin_cases next <;> fin_cases bits <;> decide
  | some old => fin_cases old <;> fin_cases next <;> fin_cases bits <;> decide

private theorem labelLink_iff {edges : List Edge} (h : NoRedundant [] edges) (u v : Port) :
    labelLink edges u v = true ↔ Linked edges u v := by
  have hempty : ∀ u v : Port, id u = id v ↔ Linked [] u v := linked_empty
  obtain ⟨label, hl⟩ := (componentLabels_correct hempty).mpr h
  have eq := componentLabels_final hempty hl u v
  simpa [labelLink, hl] using eq

private theorem incoming_acyclic (s : State) : NoRedundant [] (incomingEdges (some s)) := by
  have hempty : ∀ u v : Port, id u = id v ↔ Linked [] u v := linked_empty
  apply (componentLabels_correct hempty).mp
  fin_cases s <;> exact ⟨_, rfl⟩

private theorem resulting_links {old : Option State} {next : State} {bits : Fin 4} {marked : Bool}
    (h : rowValid old (some next) marked bits = true) (u v : Fin 4) :
    Linked (rowEdges old (some next) bits) (newPort u) (newPort v) ↔
      Linked (incomingEdges (some next)) (oldPort u) (oldPort v) := by
  have hr := (rowValid_characterization old (some next) marked bits).mp h
  rw [← labelLink_iff hr.2.2.2.2.1, ← labelLink_iff (incoming_acyclic next),
    resulting_labels old next bits (rowValid_unmarked h) u v]

end ThreeColumnWalks

namespace ThreeColumnWalks

private def mapEdge {V W : Type*} (f : V → W) (p : V × V) : W × W := (f p.1, f p.2)

private theorem Linked.map {V W : Type*} (f : V → W) {edges : List (V × V)} {x y : V}
    (h : Linked edges x y) : Linked (edges.map (mapEdge f)) (f x) (f y) := by
  induction h with
  | refl x => exact .refl _
  | edge e h => exact .edge (mapEdge f e) (List.mem_map.mpr ⟨e, h, rfl⟩)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private theorem linked_map_iff {V W : Type*} {f : V → W} (hf : Function.Injective f)
    {edges : List (V × V)} {x y : V} :
    Linked (edges.map (mapEdge f)) (f x) (f y) ↔ Linked edges x y := by
  classical
  let _ : Nonempty V := ⟨x⟩
  let g := Function.invFun f
  have hg : Function.LeftInverse g f := Function.leftInverse_invFun hf
  constructor
  · intro h
    have he : (edges.map (mapEdge f)).map (mapEdge g) = edges := by
      rw [List.map_map]
      calc
        _ = edges.map id := by
          apply List.map_congr_left
          intro e _
          change (g (f e.1), g (f e.2)) = e
          rw [hg e.1, hg e.2]
        _ = _ := List.map_id edges
    have h' := h.map g
    rw [he, hg x, hg y] at h'
    exact h'
  · exact Linked.map f

private theorem noRedundant_map_iff {V W : Type*} {f : V → W} (hf : Function.Injective f)
    {old future : List (V × V)} :
    NoRedundant (old.map (mapEdge f)) (future.map (mapEdge f)) ↔ NoRedundant old future := by
  induction future generalizing old with
  | nil => simp [NoRedundant]
  | cons e es ih =>
    simp only [List.map_cons, NoRedundant]
    rw [← List.map_singleton, ← List.map_append, ih]
    change (¬ Linked (old.map (mapEdge f)) (f e.1) (f e.2) ∧
      NoRedundant (old ++ [e]) es) ↔ _
    rw [linked_map_iff hf]

private def vertices {V : Type*} (edges : List (V × V)) : Set V :=
  {v | ∃ e ∈ edges, v = e.1 ∨ v = e.2}

private theorem linked_eq_or_incident {V : Type*} {edges : List (V × V)} {x y : V}
    (h : Linked edges x y) : x = y ∨ (x ∈ vertices edges ∧ y ∈ vertices edges) := by
  induction h with
  | refl x => exact Or.inl rfl
  | edge e he => exact Or.inr ⟨⟨e, he, Or.inl rfl⟩, ⟨e, he, Or.inr rfl⟩⟩
  | symm _ ih =>
    rcases ih with he | hm
    · exact Or.inl he.symm
    · exact Or.inr hm.symm
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with he | hm
    · simpa only [he] using ih₂
    · rcases ih₂ with he | hn
      · exact Or.inr ⟨hm.1, he ▸ hm.2⟩
      · exact Or.inr ⟨hm.1, hn.2⟩

private theorem linked_eq_of_outside {V : Type*} {edges : List (V × V)} {x y : V}
    (h : Linked edges x y) (hx : x ∉ vertices edges) : x = y :=
  (linked_eq_or_incident h).resolve_right fun h => hx h.1

end ThreeColumnWalks

namespace ThreeColumnWalks

private abbrev GridVertex := Bool ⊕ (ℕ × Fin 3)

private def frame (r : ℕ) (p : Port) : GridVertex :=
  match p.val with
  | 0 => .inr (r, 0)
  | 1 => .inr (r, 1)
  | 2 => .inr (r, 2)
  | 3 => .inl false
  | 4 => .inl true
  | 5 => .inr (r + 1, 0)
  | 6 => .inr (r + 1, 1)
  | _ => .inr (r + 1, 2)

private theorem frame_injective (r : ℕ) : Function.Injective (frame r) := by
  intro p q h
  fin_cases p <;> fin_cases q <;> simp [frame] at h ⊢

private theorem consecutive_frames (r : ℕ) (p : Fin 4) :
    frame r (newPort p) = frame (r + 1) (oldPort p) := by
  fin_cases p <;> rfl

private theorem noRedundant_append {V : Type*} {old a b : List (V × V)} :
    NoRedundant old (a ++ b) ↔ NoRedundant old a ∧ NoRedundant (old ++ a) b := by
  induction a generalizing old with
  | nil => simp [NoRedundant]
  | cons e xs ih =>
    simp only [List.cons_append, NoRedundant, ih]
    rw [show (old ++ [e]) ++ xs = old ++ e :: xs by simp]
    tauto

private def rowExtension (next : Option State) (bits : Fin 4) : List Edge :=
  horizontalEdges bits ++ outgoingEdges next

/-- A row computed with the compressed incoming matching can be attached
to any prefix with the same connectivity on the eight ports. -/
private theorem attach_row {V : Type*} {f : Port → V} (hf : Function.Injective f)
    {P : List (V × V)} {old : State} {next : Option State} {marked : Bool} {bits : Fin 4}
    (before : ∀ u v, Linked P (f u) (f v) ↔ Linked (incomingEdges (some old)) u v)
    (valid : rowValid (some old) next marked bits = true) :
    NoRedundant P ((rowExtension next bits).map (mapEdge f)) ∧
      ∀ u v, Linked (P ++ (rowExtension next bits).map (mapEdge f)) (f u) (f v) ↔
        Linked (rowEdges (some old) next bits) u v := by
  let I := incomingEdges (some old)
  let X := rowExtension next bits
  let W := Set.range f
  have hframe : ∀ x ∈ W, ∀ y ∈ W, Linked P x y ↔ Linked (I.map (mapEdge f)) x y := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact (before x y).trans (linked_map_iff hf).symm
  have hends : ∀ e ∈ X.map (mapEdge f), e.1 ∈ W ∧ e.2 ∈ W := by
    intro e he
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp he
    exact ⟨⟨g.1, rfl⟩, ⟨g.2, rfl⟩⟩
  have hrow : rowEdges (some old) next bits = I ++ X := by
    simp only [rowEdges, rowExtension, I, X, List.append_assoc]
  have hread := (rowValid_characterization (some old) next marked bits).mp valid
  have hno : NoRedundant I X := by
    have h := hread.2.2.2.2.1
    rw [hrow, noRedundant_append] at h
    simpa using h.2
  refine ⟨(noRedundant_boundary_congr hframe hends).mpr ((noRedundant_map_iff hf).mpr hno), ?_⟩
  intro u v
  refine (linked_boundary_congr hframe hends _ ⟨u, rfl⟩ _ ⟨v, rfl⟩).trans ?_
  rw [← List.map_append, ← hrow]
  exact linked_map_iff hf

end ThreeColumnWalks

namespace ThreeColumnWalks

private theorem advance_boundary {r : ℕ} {P : List (GridVertex × GridVertex)}
    {old next : State} {marked : Bool} {bits : Fin 4}
    (before : ∀ u v, Linked P (frame r u) (frame r v) ↔ Linked (incomingEdges (some old)) u v)
    (valid : rowValid (some old) (some next) marked bits = true) :
    let added := (rowExtension (some next) bits).map (mapEdge (frame r))
    NoRedundant P added ∧ ∀ u v : Fin 4,
      Linked (P ++ added) (frame (r + 1) (oldPort u)) (frame (r + 1) (oldPort v)) ↔
        Linked (incomingEdges (some next)) (oldPort u) (oldPort v) := by
  obtain ⟨hno, hlink⟩ := attach_row (frame_injective r) before valid
  refine ⟨hno, fun u v => ?_⟩
  rw [← consecutive_frames r u, ← consecutive_frames r v]
  exact (hlink (newPort u) (newPort v)).trans (resulting_links valid u v)

private theorem first_boundary {next : State} {bits : Fin 4}
    (valid : rowValid none (some next) false bits = true) :
    let P := (rowEdges none (some next) bits).map (mapEdge (frame 0))
    NoRedundant [] P ∧ ∀ u v : Fin 4,
      Linked P (frame 1 (oldPort u)) (frame 1 (oldPort v)) ↔
        Linked (incomingEdges (some next)) (oldPort u) (oldPort v) := by
  have hr := (rowValid_characterization none (some next) false bits).mp valid
  have hno := hr.2.2.2.2.1
  refine ⟨(noRedundant_map_iff (old := []) (frame_injective 0)).mpr hno, fun u v => ?_⟩
  rw [← consecutive_frames 0 u, ← consecutive_frames 0 v]
  exact (linked_map_iff (frame_injective 0)).trans (resulting_links valid u v)

private theorem finish_boundary {r : ℕ} {P : List (GridVertex × GridVertex)}
    {old : State} {bits : Fin 4}
    (before : ∀ u v, Linked P (frame r u) (frame r v) ↔ Linked (incomingEdges (some old)) u v)
    (valid : rowValid (some old) none false bits = true) :
    let added := (rowExtension none bits).map (mapEdge (frame r))
    NoRedundant P added ∧ Linked (P ++ added) (.inl false) (.inl true) := by
  have hr := (rowValid_characterization (some old) none false bits).mp valid
  exact ⟨(attach_row (frame_injective r) before valid).1,
    ((attach_row (frame_injective r) before valid).2 3 4).mpr hr.2.2.2.2.2⟩

end ThreeColumnWalks

namespace ThreeColumnWalks

private theorem linked_agree_of_isolated {V : Type*} {P Q : List (V × V)} {U B : Set V}
    (h : ∀ x ∈ B, ∀ y ∈ B, Linked P x y ↔ Linked Q x y)
    (isolated : ∀ x ∈ U, x ∉ B → x ∉ vertices P ∧ x ∉ vertices Q) :
    ∀ x ∈ U, ∀ y ∈ U, Linked P x y ↔ Linked Q x y := by
  classical
  intro x hx y hy
  by_cases hxB : x ∈ B
  · by_cases hyB : y ∈ B
    · exact h x hxB y hyB
    · obtain ⟨hP, hQ⟩ := isolated y hy hyB
      constructor
      · intro hp
        have hxy := linked_eq_of_outside hp.symm hP
        subst y
        exact .refl _
      · intro hq
        have hxy := linked_eq_of_outside hq.symm hQ
        subst y
        exact .refl _
  · obtain ⟨hP, hQ⟩ := isolated x hx hxB
    constructor
    · intro hp
      have hxy := linked_eq_of_outside hp hP
      subst y
      exact .refl _
    · intro hq
      have hxy := linked_eq_of_outside hq hQ
      subst y
      exact .refl _

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private def Leaf {V : Type*} (G : SimpleGraph V) (x : V) : Prop :=
  ∃! y, G.Adj x y

private theorem component_leaf {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) (x : C)
    (hx : Leaf C.toSimpleGraph x) : Leaf G x.val := by
  obtain ⟨y, hadj, huniq⟩ := hx
  have hxy : G.Adj x.val y.val := hadj
  refine ⟨y.val, hxy, ?_⟩
  intro v hv
  have hvC : v ∈ C.supp := C.mem_supp_of_adj_mem_supp x.2 hv
  exact congrArg Subtype.val (huniq ⟨v, hvC⟩ hv)

private theorem component_has_two_leaves {V : Type*} [Finite V] {G : SimpleGraph V}
    (forest : G.IsAcyclic) {u v : V} (huv : G.Adj u v) :
    ∃ x y, x ≠ y ∧ G.Reachable u x ∧ G.Reachable u y ∧ Leaf G x ∧ Leaf G y := by
  classical
  let C := G.connectedComponentMk u
  have hu : u ∈ C.supp := rfl
  have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu huv
  let _ : Nontrivial C := ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, fun h => huv.ne (congrArg Subtype.val h)⟩⟩
  let _ : Fintype C := Fintype.ofFinite C
  have tree : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, forest.induce C.supp⟩
  obtain ⟨x, y, hxy, hdx, hdy⟩ := tree.exists_ne_and_degree_eq_one
  exact ⟨x.val, y.val, fun h => hxy (Subtype.ext h), C.reachable_of_mem_supp hu x.2,
    C.reachable_of_mem_supp hu y.2, component_leaf C x (degree_eq_one_iff_existsUnique_adj.mp hdx),
    component_leaf C y (degree_eq_one_iff_existsUnique_adj.mp hdy)⟩

/-- In a finite forest with only two possible leaves, every occupied vertex
belongs to the component joining those leaves. -/
private theorem edge_connected_to_leaf {V : Type*} [Finite V] {G : SimpleGraph V}
    (forest : G.IsAcyclic) {s t : V}
    (leaves : ∀ x, Leaf G x → x = s ∨ x = t) {u v : V} (e : G.Adj u v) :
    G.Reachable s u ∧ G.Reachable t u := by
  obtain ⟨a, b, hab, hua, hub, ha, hb⟩ := component_has_two_leaves forest e
  rcases leaves a ha with rfl | rfl <;> rcases leaves b hb with rfl | rfl
  · exact (hab rfl).elim
  · exact ⟨hua.symm, hub.symm⟩
  · exact ⟨hub.symm, hua.symm⟩
  · exact (hab rfl).elim

private theorem forest_spanned_by_path {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (forest : G.IsAcyclic) {s t : V} (hne : s ≠ t) (hs : Leaf G s)
    (leaves : ∀ x, Leaf G x → x = s ∨ x = t)
    (hdeg : ∀ x, (G.neighborSet x).ncard ≤ if x = s ∨ x = t then 1 else 2) :
    ∃ p : G.Walk s t, p.IsPath ∧ p.toSubgraph.spanningCoe = G := by
  obtain ⟨u, hsu, _⟩ := hs
  have ht := (edge_connected_to_leaf forest leaves hsu).2
  obtain ⟨p, hp⟩ := ht.symm.exists_isPath
  exact ⟨p, hp, spanning_path_saturates hne hp (fun _ => Set.toFinite _) hdeg
    (fun _ _ e => (edge_connected_to_leaf forest leaves e).1)⟩

end ThreeColumnWalks

namespace ThreeColumnWalks

private inductive Segment : List Bool → Option State → Option State → Type
  | single {flag a b} : rowChoices a b flag → Segment [flag] a b
  | cons {flag flags a b k} : rowChoices a (some k) flag →
      Segment flags (some k) b → Segment (flag :: flags) a b

private def Segment.snoc {flags : List Bool} {a : Option State} {k : State}
    (rows : Segment flags a (some k)) {flag : Bool} {b : Option State}
    (last : rowChoices (some k) b flag) : Segment (flags ++ [flag]) a b :=
  match rows with
  | .single first => .cons first (.single last)
  | .cons first rest => .cons first (rest.snoc last)

private def Segment.uncons {flag : Bool} {flags : List Bool} {a b : Option State}
    (hne : flags ≠ []) (rows : Segment (flag :: flags) a b) :
    Σ k : State, rowChoices a (some k) flag × Segment flags (some k) b :=
  match rows with
  | .single _ => False.elim (hne rfl)
  | .cons (k := k) first rest => ⟨k, first, rest⟩

private def Segment.only {flag : Bool} {a b : Option State} (rows : Segment [flag] a b) :
    rowChoices a b flag :=
  match rows with
  | .single row => row
  | .cons _ impossible => nomatch impossible

private theorem Segment.nonempty {flags : List Bool} {a b : Option State}
    (rows : Segment flags a b) : flags ≠ [] := by
  cases rows <;> simp

private def Segment.unsnoc {a b : Option State} {flag : Bool} (flags : List Bool)
    (hne : flags ≠ []) (rows : Segment (flags ++ [flag]) a b) :
    Σ k : State, Segment flags a (some k) × rowChoices (some k) b flag :=
  match flags with
  | [] => False.elim (hne rfl)
  | [_] =>
    let v := rows.uncons (by simp)
    ⟨v.1, .single v.2.1, v.2.2.only⟩
  | _ :: g :: gs =>
    let v := rows.uncons (by simp)
    let w := v.2.2.unsnoc (g :: gs) (by simp)
    ⟨w.1, .cons v.2.1 w.2.1, w.2.2⟩

private def innerFlags : ℕ → List Bool
  | 0 => [true]
  | n + 1 => false :: innerFlags n ++ [false]

private theorem innerFlags_nonempty (n : ℕ) : innerFlags n ≠ [] := by
  cases n <;> simp [innerFlags]

private def centerSegment : ∀ {n i j}, centerChoices n i j →
    Segment (innerFlags n) (some i) (some j)
  | 0, _, _, row => .single row
  | n + 1, _, _, ⟨_, _, ⟨first, center⟩, last⟩ =>
    .cons first ((centerSegment (n := n) center).snoc last)

private def finishedSegment : ∀ {n}, FinishedChoices n →
    Segment (match n with | 0 => [true] | k + 1 => false :: innerFlags k ++ [false]) none none
  | 0, row => .single row
  | _ + 1, ⟨_, _, ⟨first, center⟩, last⟩ =>
    .cons first ((centerSegment center).snoc last)

end ThreeColumnWalks

namespace ThreeColumnWalks

private theorem Segment.unsnoc_snoc {flags : List Bool} {a : Option State} {k : State}
    (rows : Segment flags a (some k)) {flag : Bool} {b : Option State}
    (last : rowChoices (some k) b flag) :
    (rows.snoc last).unsnoc flags rows.nonempty = ⟨k, rows, last⟩ := by
  induction flags generalizing a with
  | nil => cases rows
  | cons f fs ih =>
    cases fs with
    | nil =>
      cases rows with
      | single first => rfl
      | cons first rest => cases rest
    | cons g gs =>
      cases rows with
      | cons first rest =>
        have h := ih rest
        let lift (z : Σ j : State, Segment (g :: gs) _ (some j) × rowChoices (some j) b flag) :
            Σ j : State, Segment (f :: g :: gs) a (some j) × rowChoices (some j) b flag :=
          ⟨z.1, .cons first z.2.1, z.2.2⟩
        exact congrArg lift h

private theorem Segment.snoc_unsnoc {a b : Option State} {flag : Bool} {flags : List Bool}
    (hne : flags ≠ []) (rows : Segment (flags ++ [flag]) a b) :
    ((rows.unsnoc flags hne).2.1).snoc (rows.unsnoc flags hne).2.2 = rows := by
  induction flags generalizing a b with
  | nil => exact (hne rfl).elim
  | cons flag' flags ih =>
    cases flags with
    | nil =>
      cases rows with
      | cons first rest =>
        cases rest with
        | single last => rfl
        | cons first rest => cases rest
    | cons f fs =>
      cases rows with
      | cons first rest =>
        exact congrArg (Segment.cons first) (ih (by simp) rest)

private def centerFromSegment : ∀ {n i j}, Segment (innerFlags n) (some i) (some j) →
    centerChoices n i j
  | 0, _, _, rows => rows.only
  | n + 1, _, _, rows =>
    let head := rows.uncons (by simp)
    let endRows := head.2.2.unsnoc (innerFlags n) (innerFlags_nonempty n)
    ⟨endRows.1, head.1, (head.2.1, centerFromSegment (n := n) endRows.2.1), endRows.2.2⟩

private def finishedFromSegment :
    ∀ {n}, Segment (match n with | 0 => [true] | k + 1 => false :: innerFlags k ++ [false])
      none none → FinishedChoices n
  | 0, rows => rows.only
  | n + 1, rows =>
    let head := rows.uncons (by simp)
    let endRows := head.2.2.unsnoc (innerFlags n) (innerFlags_nonempty n)
    ⟨endRows.1, head.1, (head.2.1, centerFromSegment (n := n) endRows.2.1), endRows.2.2⟩

end ThreeColumnWalks

namespace ThreeColumnWalks

private def beforeRow (r : ℕ) : GridVertex → Prop
  | .inl b => b = false
  | .inr (q, _) => q ≤ r

private def physicalRow (old next : Option State) (bits : Fin 4) : List Edge :=
  match old with
  | none => rowEdges none next bits
  | some _ => rowExtension next bits

private theorem physicalRow_no_sink (old : Option State) (next : State) (bits : Fin 4) :
    ∀ e ∈ physicalRow old (some next) bits, e.1 ≠ 4 ∧ e.2 ≠ 4 := by
  cases old with
  | none => fin_cases next <;> fin_cases bits <;> decide
  | some old =>
    change ∀ e ∈ rowExtension (some next) bits, e.1 ≠ 4 ∧ e.2 ≠ 4
    fin_cases next <;> fin_cases bits <;> decide

private theorem earlier_congr (r : ℕ) (p : GridVertex) :
    beforeRow r p → beforeRow (r + 1) p := by
  cases p with
  | inl b => exact id
  | inr q => exact fun h => Nat.le_succ_of_le h

private theorem frame_allowed_next (r : ℕ) (p : Port) (hp : p ≠ 4) :
    beforeRow (r + 1) (frame r p) := by
  fin_cases p <;> simp [frame, beforeRow] at hp ⊢

private theorem frame_future_isolated (r : ℕ) (p : Port) (hp : 4 ≤ p.val) :
    ¬ beforeRow r (frame r p) := by
  fin_cases p <;> simp [frame, beforeRow] at hp ⊢

private theorem oldPort_cast (p : Fin 4) : (oldPort p).val = p.val := by
  fin_cases p <;> rfl

private theorem port_less_four_incoming {s : State} {e : Edge}
    (he : e ∈ incomingEdges (some s)) : e.1.val < 4 ∧ e.2.val < 4 := by
  have all (q : State) : ∀ e ∈ incomingEdges (some q), e.1.val < 4 ∧ e.2.val < 4 := by
    fin_cases q <;> decide
  exact all s e he

private theorem future_ports_outside_incoming {s : State} {p : Port} (hp : 4 ≤ p.val) :
    p ∉ vertices (incomingEdges (some s)) := by
  rintro ⟨e, he, h | h⟩
  · have hl := (port_less_four_incoming he).1
    rw [h] at hp
    omega
  · have hl := (port_less_four_incoming he).2
    rw [h] at hp
    omega

private theorem prefix_state_lift {r : ℕ} {P : List (GridVertex × GridVertex)} {s : State}
    (hbounded : ∀ p ∈ vertices P, beforeRow r p)
    (hp : ∀ a b : Fin 4, Linked P (frame r (oldPort a)) (frame r (oldPort b)) ↔
      Linked (incomingEdges (some s)) (oldPort a) (oldPort b)) :
    ∀ u v, Linked P (frame r u) (frame r v) ↔ Linked (incomingEdges (some s)) u v := by
  let C := (incomingEdges (some s)).map (mapEdge (frame r))
  let U := Set.range (frame r)
  let B := Set.range (fun p : Fin 4 => frame r (oldPort p))
  have same : ∀ x ∈ B, ∀ y ∈ B, Linked P x y ↔ Linked C x y := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact (hp a b).trans (linked_map_iff (frame_injective r)).symm
  have split (p : Port) (h : frame r p ∉ B) : 4 ≤ p.val := by
    by_contra! hn
    apply h
    refine ⟨⟨p.val, hn⟩, congrArg (frame r) ?_⟩
    exact Fin.ext (oldPort_cast ⟨p.val, hn⟩)
  have isolated : ∀ x ∈ U, x ∉ B → x ∉ vertices P ∧ x ∉ vertices C := by
    rintro _ ⟨p, rfl⟩ h
    refine ⟨fun hp => frame_future_isolated r p (split p h) (hbounded _ hp), ?_⟩
    rintro ⟨e, he, hE⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    apply future_ports_outside_incoming (s := s) (split p h)
    exact ⟨d, hd, hE.imp (fun h => frame_injective r h) (fun h => frame_injective r h)⟩
  intro u v
  exact (linked_agree_of_isolated same isolated _ ⟨u, rfl⟩ _ ⟨v, rfl⟩).trans
    (linked_map_iff (frame_injective r))

end ThreeColumnWalks

namespace ThreeColumnWalks

private structure Ready (r : ℕ) (old : Option State) (P : List (GridVertex × GridVertex)) : Prop where
  noCycle : NoRedundant [] P
  bounded : ∀ p ∈ vertices P, beforeRow r p
  represented : match old with
    | none => P = []
    | some s => ∀ u v, Linked P (frame r u) (frame r v) ↔ Linked (incomingEdges (some s)) u v

private theorem ready_empty (r : ℕ) : Ready r none [] :=
  ⟨trivial, by rintro x ⟨e, he, _⟩; simp at he, rfl⟩

private theorem row_valid_of_choice {old next : Option State} {flag : Bool}
    (choice : rowChoices old next flag) : rowValid old next flag choice.val = true :=
  (Finset.mem_filter.mp choice.property).2

private theorem advance_ready {r : ℕ} {old : Option State} {P : List (GridVertex × GridVertex)}
    (ready : Ready r old P) {t : State} {flag : Bool} (choice : rowChoices old (some t) flag) :
    Ready (r + 1) (some t) (P ++ (physicalRow old (some t) choice.val).map (mapEdge (frame r))) := by
  let X := (physicalRow old (some t) choice.val).map (mapEdge (frame r))
  have hbound : ∀ v ∈ vertices (P ++ X), beforeRow (r + 1) v := by
    rintro v ⟨e, he, he'⟩
    rcases List.mem_append.mp he with he | he
    · exact earlier_congr r v (ready.bounded v ⟨e, he, he'⟩)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      obtain ⟨h₁, h₂⟩ := physicalRow_no_sink old t choice.val f hf
      rcases he' with hv | hv
      · exact hv ▸ frame_allowed_next r f.1 h₁
      · exact hv ▸ frame_allowed_next r f.2 h₂
  have hv := row_valid_of_choice choice
  refine ⟨?_, hbound, prefix_state_lift hbound ?_⟩
  · cases old with
    | none =>
      have hP : P = [] := ready.represented
      subst P
      change NoRedundant [] ((rowEdges none (some t) choice.val).map (mapEdge (frame r)))
      exact (noRedundant_map_iff (old := []) (frame_injective r)).mpr
        ((rowValid_characterization none (some t) flag choice.val).mp hv).2.2.2.2.1
    | some s =>
      rw [noRedundant_append]
      exact ⟨ready.noCycle, (attach_row (frame_injective r) ready.represented hv).1⟩
  · intro u v
    rw [← consecutive_frames r u, ← consecutive_frames r v]
    cases old with
    | none =>
      have hP : P = [] := ready.represented
      subst P
      change Linked ((rowEdges none (some t) choice.val).map (mapEdge (frame r)))
          (frame r (newPort u)) (frame r (newPort v)) ↔ _
      exact (linked_map_iff (frame_injective r)).trans (resulting_links hv u v)
    | some s =>
      exact ((attach_row (frame_injective r) ready.represented hv).2 _ _).trans
        (resulting_links hv u v)

private def Segment.physical {flags : List Bool} {old endState : Option State}
    (rows : Segment flags old endState) (r : ℕ) : List (GridVertex × GridVertex) :=
  match rows with
  | .single choice => (physicalRow old endState choice.val).map (mapEdge (frame r))
  | .cons (k := k) first rest =>
    (physicalRow old (some k) first.val).map (mapEdge (frame r)) ++ rest.physical (r + 1)

private theorem finish_ready {r : ℕ} {old : Option State} {P : List (GridVertex × GridVertex)}
    (ready : Ready r old P) {flag : Bool} (choice : rowChoices old none flag) :
    let all := P ++ (physicalRow old none choice.val).map (mapEdge (frame r))
    NoRedundant [] all ∧ Linked all (.inl false) (.inl true) := by
  have hv := row_valid_of_choice choice
  have hread := (rowValid_characterization old none flag choice.val).mp hv
  cases old with
  | none =>
    have hP : P = [] := ready.represented
    subst P
    refine ⟨(noRedundant_map_iff (old := []) (frame_injective r)).mpr hread.2.2.2.2.1, ?_⟩
    exact Linked.map (frame r) hread.2.2.2.2.2
  | some s =>
    obtain ⟨hn, hr⟩ := attach_row (frame_injective r) ready.represented hv
    exact ⟨noRedundant_append.mpr ⟨ready.noCycle, hn⟩, (hr 3 4).mpr hread.2.2.2.2.2⟩

private theorem segment_complete {flags : List Bool} {old : Option State}
    (rows : Segment flags old none) {r : ℕ} {P : List (GridVertex × GridVertex)}
    (ready : Ready r old P) :
    NoRedundant [] (P ++ rows.physical r) ∧
      Linked (P ++ rows.physical r) (.inl false) (.inl true) := by
  induction flags generalizing old r P with
  | nil => cases rows
  | cons head flags ih =>
    cases rows with
    | single row => exact finish_ready ready row
    | cons first rest =>
      simpa only [Segment.physical, List.append_assoc] using ih rest (advance_ready ready first)

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private def undirected {V : Type*} (e : V × V) : Sym2 V := s(e.1, e.2)

private theorem noRedundant_edge_properties {V : Type*} {old added : List (V × V)}
    (oldUnique : (old.map undirected).Nodup) (h : NoRedundant old added) :
    ((old ++ added).map undirected).Nodup ∧ ∀ e ∈ added, e.1 ≠ e.2 := by
  induction added generalizing old with
  | nil => simp [oldUnique]
  | cons e es ih =>
    obtain ⟨hn, ht⟩ := h
    have he : e.1 ≠ e.2 := fun he => hn (he ▸ Linked.refl _)
    have fresh : undirected e ∉ old.map undirected := by
      intro hm
      obtain ⟨d, hd, heq⟩ := List.mem_map.mp hm
      rcases e with ⟨a, b⟩
      rcases d with ⟨c, d⟩
      have hh : (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
        simpa only [undirected, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq]
          using heq
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn (.edge _ hd)
      · exact hn (.symm (.edge _ hd))
    have hnext : ((old ++ [e]).map undirected).Nodup := by
      rw [List.map_append, List.map_singleton, List.nodup_append_comm, List.singleton_append,
        List.nodup_cons]
      exact ⟨fresh, oldUnique⟩
    obtain ⟨ht₁, ht₂⟩ := ih hnext ht
    refine ⟨by simpa using ht₁, ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact he
    · exact ht₂ f hf

private def incidentEdges {V : Type*} [DecidableEq V] (edges : List (V × V)) (v : V) :=
  edges.filter (fun e => decide (e.1 = v ∨ e.2 = v))

private def incidents {V : Type*} [DecidableEq V] (edges : List (V × V)) (v : V) : ℕ :=
  (incidentEdges edges v).length

private def opposite {V : Type*} [DecidableEq V] (v : V) (e : V × V) : V :=
  if e.1 = v then e.2 else e.1

private theorem degree_is_incidents {V : Type*} [DecidableEq V] {edges : List (V × V)}
    (h : NoRedundant [] edges) (v : V) :
    ((simpleEdges edges).neighborSet v).ncard = incidents edges v := by
  have hprops := noRedundant_edge_properties (old := []) List.nodup_nil h
  have huv : (edges.map undirected).Nodup := by simpa using hprops.1
  let I := incidentEdges edges v
  have memI {e : V × V} : e ∈ I ↔ e ∈ edges ∧ (e.1 = v ∨ e.2 = v) := by simp [I, incidentEdges]
  have eShape {e : V × V} (he : e ∈ I) :
      undirected e = s(v, opposite v e) := by
    rcases (memI.mp he).2 with h₁ | h₂
    · simp [undirected, opposite, h₁]
    · by_cases h₁ : e.1 = v
      · simp [undirected, opposite, h₁]
      · simp [undirected, opposite, h₁, h₂, Sym2.eq_swap]
  let L := I.map (opposite v)
  have hL : L.Nodup := by
    apply List.Nodup.map_on _ ((List.Nodup.of_map undirected huv).filter _)
    intro e he f hf hef
    apply List.inj_on_of_nodup_map huv (memI.mp he).1 (memI.mp hf).1
    rw [eShape he, eShape hf, hef]
  have hset : (simpleEdges edges).neighborSet v = (L.toFinset : Set V) := by
    ext u
    simp only [mem_neighborSet, simpleEdges_adj, Finset.mem_coe, List.mem_toFinset, L, List.mem_map]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨(v, u), memI.mpr ⟨h, Or.inl rfl⟩, by simp [opposite]⟩
      · exact ⟨(u, v), memI.mpr ⟨h, Or.inr rfl⟩, by simp [opposite, hne.symm]⟩
    · rintro ⟨e, he, rfl⟩
      have hloop := hprops.2 e (memI.mp he).1
      rcases e with ⟨a, b⟩
      rcases (memI.mp he).2 with ha | hb
      · change a = v at ha
        subst a
        exact ⟨by simpa [opposite] using hloop, Or.inl (by simpa [opposite] using (memI.mp he).1)⟩
      · change b = v at hb
        subst b
        have hne : a ≠ v := hloop
        exact ⟨by simpa [opposite, hne] using hne.symm,
          Or.inr (by simpa [opposite, hne] using (memI.mp he).1)⟩
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hL]
  exact List.length_map _

end ThreeColumnWalks

namespace ThreeColumnWalks

private theorem incidents_append {V : Type*} [DecidableEq V] (a b : List (V × V)) (v : V) :
    incidents (a ++ b) v = incidents a v + incidents b v := by
  simp [incidents, incidentEdges]

private theorem incidents_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (edges : List (V × V)) (v : V) :
    incidents (edges.map (mapEdge f)) (f v) = incidents edges v := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, incidents, incidentEdges, List.filter_cons, mapEdge] at ih ⊢
    simp only [hf.eq_iff]
    split <;> simp only [List.length_cons, ih]

private theorem incidents_outside {V : Type*} [DecidableEq V] {edges : List (V × V)} {v : V}
    (h : v ∉ vertices edges) : incidents edges v = 0 := by
  have hzero : incidentEdges edges v = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    have hE : e ∈ edges ∧ (e.1 = v ∨ e.2 = v) := by simpa [incidentEdges] using he
    apply h
    exact ⟨e, hE.1, hE.2.imp Eq.symm Eq.symm⟩
  simp [incidents, hzero]

private theorem portDegree_is_incidents (e : List Edge) (p : Port) :
    portDegree e p = incidents e p := by
  unfold portDegree incidents incidentEdges
  congr 1
  apply List.filter_congr
  intro uv _
  by_cases h₁ : uv.1 = p <;> by_cases h₂ : uv.2 = p <;> simp [h₁, h₂]

private def incomingCount (old : Option State) (c : Fin 3) : ℕ :=
  match old with
  | none => 0
  | some s => portDegree (incomingEdges (some s)) (column c)

private theorem degree_current (old next : Option State) (bits : Fin 4) (c : Fin 3) :
    incomingCount old c + incidents (physicalRow old next bits) (column c) =
      portDegree (rowEdges old next bits) (column c) := by
  cases old with
  | none => simp [incomingCount, physicalRow, portDegree_is_incidents]
  | some s =>
    simp only [incomingCount, physicalRow, rowEdges, rowExtension, List.append_assoc,
      portDegree_is_incidents, incidents_append]

private theorem degree_next (old : Option State) (s : State) (bits : Fin 4) (c : Fin 3) :
    incidents (physicalRow old (some s) bits) (outgoing c) = incomingCount (some s) c := by
  rw [← portDegree_is_incidents]
  cases old with
  | none => fin_cases s <;> fin_cases c <;> fin_cases bits <;> decide
  | some old =>
    change portDegree (rowExtension (some s) bits) (outgoing c) = _
    fin_cases s <;> fin_cases c <;> fin_cases bits <;> decide

private theorem frame_current (r : ℕ) (c : Fin 3) : frame r (column c) = .inr (r, c) := by
  fin_cases c <;> rfl

private theorem frame_next (r : ℕ) (c : Fin 3) : frame r (outgoing c) = .inr (r + 1, c) := by
  fin_cases c <;> rfl

private theorem rowDegree_marked {old next : Option State} {flag : Bool} (choice : rowChoices old next flag) :
    (∀ c : Fin 3,
      portDegree (rowEdges old next choice.val) (column c) = 0 ∨
      portDegree (rowEdges old next choice.val) (column c) = 2) ∧
      (flag = true → portDegree (rowEdges old next choice.val) (column 1) = 2) := by
  have h := (rowValid_characterization old next flag choice.val).mp (row_valid_of_choice choice)
  refine ⟨?_, h.2.2.2.1⟩
  intro c
  fin_cases c
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

end ThreeColumnWalks

namespace ThreeColumnWalks

private def DegreeReady (r : ℕ) (old : Option State) (P : List (GridVertex × GridVertex)) : Prop :=
  ∀ c : Fin 3, incidents P (.inr (r, c)) = incomingCount old c

private theorem degreeReady_empty (r : ℕ) : DegreeReady r none [] := fun _ => rfl

private theorem current_degree_ready {r : ℕ} {old next : Option State}
    {P : List (GridVertex × GridVertex)} (hd : DegreeReady r old P)
    (bits : Fin 4) (c : Fin 3) :
    incidents (P ++ (physicalRow old next bits).map (mapEdge (frame r))) (.inr (r, c)) =
      portDegree (rowEdges old next bits) (column c) := by
  rw [incidents_append, hd c, ← frame_current r c, incidents_map (frame r) (frame_injective r)]
  exact degree_current old next bits c

private theorem next_degree_ready {r : ℕ} {old : Option State} {P : List (GridVertex × GridVertex)}
    (ready : Ready r old P) (next : State) (bits : Fin 4) :
    DegreeReady (r + 1) (some next) (P ++ (physicalRow old (some next) bits).map (mapEdge (frame r))) := by
  intro c
  have ho : (.inr (r + 1, c) : GridVertex) ∉ vertices P := by
    intro hm
    have hb := ready.bounded _ hm
    simp [beforeRow] at hb
  rw [incidents_append, incidents_outside ho, Nat.zero_add, ← frame_next r c,
    incidents_map (frame r) (frame_injective r)]
  exact degree_next old next bits c

private theorem frame_vertex_floor {r q : ℕ} {c : Fin 3} {p : Port}
    (h : frame r p = .inr (q, c)) : r ≤ q := by
  fin_cases p <;> simp [frame] at h <;> omega

private theorem row_vertex_floor {r q : ℕ} {c : Fin 3} {old next : Option State} {bits : Fin 4}
    (h : (.inr (q, c) : GridVertex) ∈ vertices
      ((physicalRow old next bits).map (mapEdge (frame r)))) : r ≤ q := by
  obtain ⟨e, he, h'⟩ := h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  exact h'.elim (fun h => frame_vertex_floor h.symm) (fun h => frame_vertex_floor h.symm)

private theorem segment_vertex_floor {flags : List Bool} {old next : Option State}
    (rows : Segment flags old next) {r q : ℕ} {c : Fin 3}
    (h : (.inr (q, c) : GridVertex) ∈ vertices (rows.physical r)) : r ≤ q := by
  induction rows generalizing r with
  | single row => exact row_vertex_floor h
  | cons row rest ih =>
    obtain ⟨e, he, he'⟩ := h
    simp only [Segment.physical, List.mem_append] at he
    rcases he with he | he
    · exact row_vertex_floor ⟨e, he, he'⟩
    · exact Nat.le_trans (Nat.le_succ _) (ih ⟨e, he, he'⟩)

private theorem segment_cell_degrees {flags : List Bool} {a b : Option State}
    (rows : Segment flags a b) {r : ℕ} {P : List (GridVertex × GridVertex)}
    (ready : Ready r a P) (dready : DegreeReady r a P) {k : ℕ} (hk : k < flags.length) :
    (∀ c : Fin 3, let d := incidents (P ++ rows.physical r) (.inr (r + k, c))
      d = 0 ∨ d = 2) ∧
    (flags[k]? = some true → incidents (P ++ rows.physical r) (.inr (r + k, 1)) = 2) := by
  induction rows generalizing P r k with
  | @single flag a b row =>
    have hzero : k = 0 := by simpa using hk
    subst k
    have hd := rowDegree_marked row
    have eq (c : Fin 3) : incidents (P ++ (Segment.single row).physical r) (.inr (r, c)) =
        portDegree (rowEdges a b row.val) (column c) :=
      current_degree_ready dready row.val c
    exact ⟨fun c => (eq c).symm ▸ hd.1 c, fun hm => (eq 1).symm ▸ hd.2 (by simpa using hm)⟩
  | @cons flag flags a b mid first rest ih =>
    cases k with
    | zero =>
      have hrest (c : Fin 3) : incidents (rest.physical (r + 1)) (.inr (r, c)) = 0 := by
        apply incidents_outside
        intro h
        have H := segment_vertex_floor rest h
        omega
      have hd := rowDegree_marked first
      have eq (c : Fin 3) :
          incidents (P ++ (Segment.cons first rest).physical r) (.inr (r, c)) =
            portDegree (rowEdges a (some mid) first.val) (column c) := by
        simp only [Segment.physical, ← List.append_assoc P]
        rw [incidents_append, hrest c, Nat.add_zero]
        exact current_degree_ready dready first.val c
      exact ⟨fun c => (eq c).symm ▸ hd.1 c, fun hm => (eq 1).symm ▸ hd.2 (by simpa using hm)⟩
    | succ k =>
      have hk' : k < flags.length := by simpa using hk
      have h := ih (advance_ready ready first) (next_degree_ready ready mid first.val) hk'
      simpa only [Segment.physical, List.append_assoc, Nat.succ_add, Nat.add_succ,
        List.getElem?_cons_succ] using h

end ThreeColumnWalks

namespace ThreeColumnWalks

set_option maxHeartbeats 1500000 in
private theorem physical_terminal_degrees (old next : Option State) (bits : Fin 4) :
    incidents (physicalRow old next bits) 3 = (if old = none then 1 else 0) ∧
    incidents (physicalRow old next bits) 4 = (if next = none then 1 else 0) := by
  cases old with
  | none =>
    cases next with
    | none => fin_cases bits <;> decide
    | some s => fin_cases bits <;> fin_cases s <;> decide
  | some t =>
    cases next with
    | none =>
      change incidents (rowExtension none bits) 3 = 0 ∧ incidents (rowExtension none bits) 4 = 1
      fin_cases bits <;> decide
    | some s =>
      change incidents (rowExtension (some s) bits) 3 = 0 ∧ incidents (rowExtension (some s) bits) 4 = 0
      fin_cases bits <;> fin_cases s <;> decide

private theorem mapped_terminal_degrees (r : ℕ) (old next : Option State) (bits : Fin 4) :
    incidents ((physicalRow old next bits).map (mapEdge (frame r))) (.inl false) =
       (if old = none then 1 else 0) ∧
    incidents ((physicalRow old next bits).map (mapEdge (frame r))) (.inl true) =
       (if next = none then 1 else 0) := by
  have h := physical_terminal_degrees old next bits
  change incidents _ (frame r 3) = _ ∧ incidents _ (frame r 4) = _
  simpa only [incidents_map (frame r) (frame_injective r)] using
    (show incidents _ (frame r 3) = _ ∧ incidents _ (frame r 4) = _ from
      ⟨(incidents_map (frame r) (frame_injective r) _ 3).trans h.1,
       (incidents_map (frame r) (frame_injective r) _ 4).trans h.2⟩)

private theorem segment_terminal_degrees {flags : List Bool} {old next : Option State}
    (rows : Segment flags old next) (r : ℕ) :
    incidents (rows.physical r) (.inl false) = (if old = none then 1 else 0) ∧
    incidents (rows.physical r) (.inl true) = (if next = none then 1 else 0) := by
  induction rows generalizing r with
  | single row => exact mapped_terminal_degrees r _ _ row.val
  | @cons f fs a b k first rest ih =>
    obtain ⟨hs, ht⟩ := mapped_terminal_degrees r a (some k) first.val
    obtain ⟨hr₁, hr₂⟩ := ih (r + 1)
    simp only [Segment.physical, incidents_append, hs, ht, hr₁, hr₂, Option.some_ne_none,
      if_false, Nat.add_zero, Nat.zero_add, and_self]

end ThreeColumnWalks

namespace ThreeColumnWalks

private theorem vertices_finite {V : Type*} (edges : List (V × V)) : (vertices edges).Finite := by
  refine ((edges.map Prod.fst).finite_toSet.union (edges.map Prod.snd).finite_toSet).subset ?_
  rintro x ⟨e, he, h | h⟩
  · exact Or.inl (List.mem_map.mpr ⟨e, he, h.symm⟩)
  · exact Or.inr (List.mem_map.mpr ⟨e, he, h.symm⟩)

private theorem physical_last_ports (old : Option State) (bits : Fin 4) :
    ∀ e ∈ physicalRow old none bits, e.1.val < 5 ∧ e.2.val < 5 := by
  cases old with
  | none => fin_cases bits <;> decide
  | some s =>
    change ∀ e ∈ rowExtension none bits, e.1.val < 5 ∧ e.2.val < 5
    fin_cases bits <;> decide

private theorem frame_vertex_ceiling {r q : ℕ} {c : Fin 3} {p : Port}
    (h : frame r p = .inr (q, c)) : q ≤ r + 1 := by
  fin_cases p <;> simp [frame] at h <;> omega

private theorem frame_vertex_ceiling_last {r q : ℕ} {c : Fin 3} {p : Port}
    (hp : p.val < 5) (h : frame r p = .inr (q, c)) : q ≤ r := by
  fin_cases p <;> simp [frame] at hp h <;> omega

private theorem segment_vertex_ceiling {flags : List Bool} {old : Option State}
    (rows : Segment flags old none) {r q : ℕ} {c : Fin 3}
    (h : (.inr (q, c) : GridVertex) ∈ vertices (rows.physical r)) :
    q < r + flags.length := by
  induction flags generalizing old r with
  | nil => cases rows
  | cons f fs ih =>
    cases rows with
    | single row =>
      obtain ⟨e, he, h'⟩ := h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      obtain ⟨h₁, h₂⟩ := physical_last_ports _ row.val p hp
      have hle := h'.elim (fun h => frame_vertex_ceiling_last h₁ h.symm)
        (fun h => frame_vertex_ceiling_last h₂ h.symm)
      simpa using Nat.lt_succ_of_le hle
    | cons row rest =>
      obtain ⟨e, he, h'⟩ := h
      simp only [Segment.physical, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        have hle := h'.elim (fun h => frame_vertex_ceiling h.symm) (fun h => frame_vertex_ceiling h.symm)
        have hnon : 0 < fs.length := List.length_pos_iff.mpr rest.nonempty
        simp only [List.length_cons]
        omega
      · simpa only [List.length_cons, Nat.add_succ, Nat.succ_add] using ih rest ⟨e, he, h'⟩

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph OMA.S_oeis_a333686

private abbrev Cell := ℕ × Fin 3

private def forgetColumn (p : Cell) : Site := (p.1, p.2.val)

private def boundedColumn (p : Site) : Cell := (p.1, Fin.ofNat 3 p.2)

private theorem forget_boundedColumn {p : Site} (h : p.2 < 3) :
    forgetColumn (boundedColumn p) = p := by
  rcases p with ⟨r, c⟩
  simp [forgetColumn, boundedColumn, Nat.mod_eq_of_lt h]

private theorem boundedColumn_forget (p : Cell) : boundedColumn (forgetColumn p) = p := by
  rcases p with ⟨r, c⟩
  change (r, Fin.ofNat 3 c.val) = (r, c)
  exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt c.isLt))

private theorem forgetColumn_inj : Function.Injective forgetColumn :=
  Function.LeftInverse.injective boundedColumn_forget

private def narrowStrip (h : ℕ) : SimpleGraph Cell :=
  (strip h).comap forgetColumn

private def forgetColumnHom (h : ℕ) : narrowStrip h →g strip h :=
  ⟨forgetColumn, id⟩

private def boundedColumnHom (h : ℕ) : strip h →g narrowStrip h where
  toFun := boundedColumn
  map_rel' {u v} he := by
    change (strip h).Adj (forgetColumn (boundedColumn u)) (forgetColumn (boundedColumn v))
    have hb : adjacent u v ∧ inStrip h u ∧ inStrip h v := he
    rw [forget_boundedColumn hb.2.1.2, forget_boundedColumn hb.2.2.2]
    exact he

private abbrev NarrowMarked (h : ℕ) (s t m : Cell) :=
  {p : (narrowStrip h).Walk s t // p.IsPath ∧ m ∈ p.support}

private def toNarrow {h : ℕ} {s t m : Site} (hs : inStrip h s) (_hm : m.2 < 3)
    (w : MarkedPath h s t m) : NarrowMarked h (boundedColumn s) (boundedColumn t) (boundedColumn m) := by
  let p : (narrowStrip h).Walk (boundedColumn s) (boundedColumn t) := w.1.map (boundedColumnHom h)
  have he : p.support = w.1.support.map boundedColumn := Walk.support_map _ _
  refine ⟨p, ?_, ?_⟩
  · rw [Walk.isPath_def, he]
    apply List.Nodup.map_on _ w.2.1.support_nodup
    intro x hx y hy eq
    have ex : boundedColumn x = boundedColumn y := eq
    have hX := support_in_strip w.1 hs x hx
    have hY := support_in_strip w.1 hs y hy
    simpa only [forget_boundedColumn hX.2, forget_boundedColumn hY.2] using congrArg forgetColumn ex
  · rw [he]
    exact List.mem_map.mpr ⟨m, w.2.2, rfl⟩

private def fromNarrow {h : ℕ} {s t m : Site} (hs : s.2 < 3) (ht : t.2 < 3) (hm : m.2 < 3)
    (w : NarrowMarked h (boundedColumn s) (boundedColumn t) (boundedColumn m)) :
    MarkedPath h s t m := by
  let p := (w.1.map (forgetColumnHom h)).copy (forget_boundedColumn hs) (forget_boundedColumn ht)
  have he : p.support = w.1.support.map forgetColumn := by
    exact (Walk.support_copy _ _ _).trans (Walk.support_map _ _)
  refine ⟨p, (Walk.isPath_def _).mpr (he.symm ▸ w.2.1.support_nodup.map forgetColumn_inj), ?_⟩
  rw [he]
  have hh : forgetColumn (boundedColumn m) ∈ w.1.support.map forgetColumn :=
    List.mem_map.mpr ⟨boundedColumn m, w.2.2, rfl⟩
  simpa only [forget_boundedColumn hm] using hh

private theorem toNarrow_support {h : ℕ} {s t m : Site} (hs : inStrip h s) (hm : m.2 < 3)
    (p : MarkedPath h s t m) :
    (toNarrow hs hm p).1.support = p.1.support.map boundedColumn :=
  Walk.support_map _ _

private theorem fromNarrow_support {h : ℕ} {s t m : Site}
    (hs : s.2 < 3) (ht : t.2 < 3) (hm : m.2 < 3)
    (p : NarrowMarked h (boundedColumn s) (boundedColumn t) (boundedColumn m)) :
    (fromNarrow hs ht hm p).1.support = p.1.support.map forgetColumn :=
  (Walk.support_copy _ _ _).trans (Walk.support_map _ _)

private def narrowMarkedEquiv {h : ℕ} {s t m : Site}
    (hs : inStrip h s) (ht : t.2 < 3) (hm : m.2 < 3) :
    MarkedPath h s t m ≃ NarrowMarked h (boundedColumn s) (boundedColumn t) (boundedColumn m) where
  toFun := toNarrow hs hm
  invFun := fromNarrow hs.2 ht hm
  left_inv w := by
    apply Subtype.ext
    apply Walk.ext_support
    rw [fromNarrow_support, toNarrow_support, List.map_map]
    calc
      _ = w.1.support.map id := by
        apply List.map_congr_left
        intro x hx
        exact forget_boundedColumn (support_in_strip w.1 hs x hx).2
      _ = _ := List.map_id _
  right_inv w := by
    apply Subtype.ext
    apply Walk.ext_support
    rw [toNarrow_support, fromNarrow_support, List.map_map]
    calc
      _ = w.1.support.map id := by
        apply List.map_congr_left
        intro x _
        exact boundedColumn_forget x
      _ = _ := List.map_id _

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private inductive CapAdj {V : Type*} (G : SimpleGraph V) (s t : V) : Bool ⊕ V → Bool ⊕ V → Prop
  | cells {x y : V} : G.Adj x y → CapAdj G s t (.inr x) (.inr y)
  | start : CapAdj G s t (.inl false) (.inr s)
  | startRev : CapAdj G s t (.inr s) (.inl false)
  | finish : CapAdj G s t (.inr t) (.inl true)
  | finishRev : CapAdj G s t (.inl true) (.inr t)

private def capGraph {V : Type*} (G : SimpleGraph V) (s t : V) : SimpleGraph (Bool ⊕ V) where
  Adj := CapAdj G s t
  symm := ⟨by
    intro u v he
    cases he with
    | cells h => exact .cells h.symm
    | start => exact .startRev
    | startRev => exact .start
    | finish => exact .finishRev
    | finishRev => exact .finish⟩
  loopless := ⟨by
    intro u he
    cases he with
    | cells h => exact G.irrefl h⟩

private def capInclusion {V : Type*} (G : SimpleGraph V) (s t : V) : G →g capGraph G s t :=
  ⟨Sum.inr, CapAdj.cells⟩

private theorem cap_start_neighbor {V : Type*} {G : SimpleGraph V} {s t : V} {u : Bool ⊕ V}
    (h : (capGraph G s t).Adj (.inl false) u) : u = .inr s := by
  change CapAdj G s t (.inl false) u at h
  cases h
  rfl

private theorem cap_end_neighbor {V : Type*} {G : SimpleGraph V} {s t : V} {u : Bool ⊕ V}
    (h : (capGraph G s t).Adj u (.inl true)) : u = .inr t := by
  change CapAdj G s t u (.inl true) at h
  cases h
  rfl

private def cappedWalk {V : Type*} {G : SimpleGraph V} {s t : V} (p : G.Walk s t) :
    (capGraph G s t).Walk (.inl false) (.inl true) :=
  (Walk.cons (CapAdj.start : (capGraph G s t).Adj _ _) (p.map (capInclusion G s t))).concat
    (CapAdj.finish : (capGraph G s t).Adj _ _)

private theorem capped_support {V : Type*} {G : SimpleGraph V} {s t : V} (p : G.Walk s t) :
    (cappedWalk p).support = .inl false :: (p.support.map Sum.inr ++ [.inl true]) := by
  let q : (capGraph G s t).Walk (.inl false) (.inr t) :=
    .cons CapAdj.start (p.map (capInclusion G s t))
  have hq : q.support = .inl false :: p.support.map Sum.inr :=
    congrArg (List.cons (Sum.inl false : Bool ⊕ V)) (Walk.support_map (capInclusion G s t) p)
  calc
    _ = q.support ++ [.inl true] := Walk.support_concat q
      (show (capGraph G s t).Adj (.inr t) (.inl true) from CapAdj.finish)
    _ = _ := congrArg (fun l => l ++ [.inl true]) hq

private theorem capped_isPath {V : Type*} {G : SimpleGraph V} {s t : V}
    {p : G.Walk s t} (h : p.IsPath) : (cappedWalk p).IsPath := by
  rw [Walk.isPath_def, capped_support, List.nodup_cons, List.nodup_append']
  refine ⟨by simp, h.support_nodup.map Sum.inr_injective, by simp, ?_⟩
  exact List.disjoint_left.mpr (by simp)

private def middleCells (V : Type*) : Set (Bool ⊕ V) := Set.range Sum.inr

private def capRemoval {V : Type*} (G : SimpleGraph V) (s t : V) :
    (capGraph G s t).induce (middleCells V) →g G where
  toFun := fun x => x.val.elim (fun _ => s) id
  map_rel' {a b} he := by
    obtain ⟨a, ⟨x, hx⟩⟩ := a
    obtain ⟨b, ⟨y, hy⟩⟩ := b
    subst a b
    change CapAdj G s t (.inr x) (.inr y) at he
    cases he with
    | cells he => exact he

private theorem cap_reconstruct {V : Type*} {G : SimpleGraph V} {s t : V}
    (w : (capGraph G s t).Walk (.inl false) (.inl true)) (hw : w.IsPath) :
    ∃ p : G.Walk s t, p.IsPath ∧ cappedWalk p = w := by
  have hnone : ¬ w.Nil := Walk.not_nil_of_ne (by simp)
  have hs := cap_start_neighbor (w.adj_snd hnone)
  have htill : ¬ w.tail.Nil := Walk.not_nil_of_ne (by rw [hs]; simp)
  have ht := cap_end_neighbor (w.tail.adj_penultimate htill)
  let body := w.tail.dropLast
  have heq : w.support = .inl false :: (body.support ++ [.inl true]) :=
    (Walk.cons_support_tail hnone).symm.trans
      (congrArg (List.cons (.inl false)) (Walk.support_dropLast_concat htill).symm)
  have hbody : ∀ x ∈ body.support, x ∈ middleCells V := by
    intro x hx
    cases x with
    | inr y => exact ⟨y, rfl⟩
    | inl bit =>
      obtain ⟨hs', htail⟩ := List.nodup_cons.mp (heq ▸ hw.support_nodup)
      have ht' := (List.nodup_append'.mp htail).2.2
      cases bit
      · exact (hs' (List.mem_append_left _ hx)).elim
      · exact (List.disjoint_left.mp ht' hx (by simp)).elim
  let body' := body.induce (middleCells V) hbody
  let hom := capRemoval G s t
  let clipped := body'.map hom
  have hstart : hom ⟨w.snd, hbody _ body.start_mem_support⟩ = s := by
    change w.snd.elim (fun _ => s) id = s
    rw [hs]
    rfl
  have hend : hom ⟨w.tail.penultimate, hbody _ body.end_mem_support⟩ = t := by
    change w.tail.penultimate.elim (fun _ => s) id = t
    rw [ht]
    rfl
  let p := clipped.copy hstart hend
  have hsup : p.support.map Sum.inr = body.support := by
    have hp : p.support = body'.support.map hom :=
      (Walk.support_copy _ _ _).trans (Walk.support_map _ _)
    rw [hp, List.map_map]
    calc
      _ = body'.support.map Subtype.val := by
        apply List.map_congr_left
        rintro ⟨v, ⟨x, rfl⟩⟩ _
        rfl
      _ = body.support := by
        exact (congrArg (List.map Subtype.val) (Walk.support_induce body hbody)).trans
          (List.attachWith_map_subtype_val hbody)
  have hpn : p.IsPath := by
    apply (Walk.isPath_def _).mpr
    apply List.Nodup.of_map Sum.inr
    rw [hsup]
    exact hw.tail.dropLast.support_nodup
  exact ⟨p, hpn, Walk.ext_support ((capped_support p).trans (by rw [hsup, heq]))⟩

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private abbrev OpenMarked {V : Type*} (G : SimpleGraph V) (s t m : V) :=
  {p : G.Walk s t // p.IsPath ∧ m ∈ p.support}

private abbrev CappedMarked {V : Type*} (G : SimpleGraph V) (s t m : V) :=
  {p : (capGraph G s t).Walk (.inl false) (.inl true) // p.IsPath ∧ .inr m ∈ p.support}

private def capMarked {V : Type*} {G : SimpleGraph V} {s t m : V}
    (p : OpenMarked G s t m) : CappedMarked G s t m :=
  ⟨cappedWalk p.1, capped_isPath p.2.1, by
    rw [capped_support]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, p.2.2, rfl⟩))⟩

private noncomputable def capMarkedEquiv {V : Type*} {G : SimpleGraph V} {s t m : V} :
    OpenMarked G s t m ≃ CappedMarked G s t m :=
  Equiv.ofBijective capMarked <| by
    constructor
    · intro p q h
      have hs := congrArg (fun w : CappedMarked G s t m => w.1.support) h
      change (cappedWalk p.1).support = (cappedWalk q.1).support at hs
      simp only [capped_support, List.cons.injEq, true_and, List.append_left_inj] at hs
      exact Subtype.ext (Walk.ext_support (List.map_injective_iff.mpr Sum.inr_injective hs))
    · intro w
      obtain ⟨p, hp, he⟩ := cap_reconstruct w.1 w.2.1
      have hmark := w.2.2
      rw [← he, capped_support] at hmark
      have hm : m ∈ p.support := by simpa using hmark
      exact ⟨⟨p, hp, hm⟩, Subtype.ext he⟩

private theorem physical_shape (old next : Option State) (bits : Fin 4) {e : Edge}
    (he : e ∈ physicalRow old next bits) :
    (e = (0, 1) ∨ e = (1, 2)) ∨
    (next ≠ none ∧ (e = (0, 5) ∨ e = (1, 6) ∨ e = (2, 7))) ∨
    (old = none ∧ e = (3, 0)) ∨ (next = none ∧ e = (2, 4)) := by
  have hh (x : Edge) (hx : x ∈ horizontalEdges bits) : x = (0, 1) ∨ x = (1, 2) := by
    fin_cases bits <;> simp [horizontalEdges] at hx <;> tauto
  have ho (s : State) (x : Edge) (hx : x ∈ outgoingEdges (some s)) :
      x = (0, 5) ∨ x = (1, 6) ∨ x = (2, 7) := by
    fin_cases s <;> simp [outgoingEdges, anchor, column, outgoing] at hx <;> tauto
  cases old with
  | none =>
    simp only [physicalRow, rowEdges, incomingEdges, List.mem_append, List.mem_singleton] at he
    rcases he with (hi | hi) | ho'
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩))
    · exact Or.inl (hh e hi)
    · cases next with
      | none => exact Or.inr (Or.inr (Or.inr ⟨rfl, by simpa [outgoingEdges] using ho'⟩))
      | some s => exact Or.inr (Or.inl ⟨by simp, ho s e ho'⟩)
  | some old =>
    simp only [physicalRow, rowExtension, List.mem_append] at he
    rcases he with hh' | ho'
    · exact Or.inl (hh e hh')
    · cases next with
      | none => exact Or.inr (Or.inr (Or.inr ⟨rfl, by simpa [outgoingEdges] using ho'⟩))
      | some s => exact Or.inr (Or.inl ⟨by simp, ho s e ho'⟩)

private def cappedStrip (height : ℕ) : SimpleGraph GridVertex :=
  capGraph (narrowStrip height) (0, 0) (height - 1, 2)

private theorem narrowAdj_of_step {height : ℕ} {x y : Cell}
    (hx : x.1 < height) (hy : y.1 < height)
    (h : Nat.dist x.1 y.1 + Nat.dist x.2.val y.2.val = 1) :
    (narrowStrip height).Adj x y :=
  ⟨h, ⟨hx, x.2.isLt⟩, ⟨hy, y.2.isLt⟩⟩

private theorem physicalRow_cap_adj {height r : ℕ} {old next : Option State}
    {bits : Fin 4} {e : Edge} (he : e ∈ physicalRow old next bits)
    (hr : r < height) (hs : old = none → r = 0)
    (ht : next = none → r + 1 = height) (hv : next ≠ none → r + 1 < height) :
    (cappedStrip height).Adj (frame r e.1) (frame r e.2) := by
  rcases physical_shape old next bits he with (h | h) | ⟨hn, h | h | h⟩ | ⟨hn, h⟩ | ⟨hn, h⟩
  · subst e
    exact CapAdj.cells (narrowAdj_of_step hr hr (by simp [Nat.dist]))
  · subst e
    exact CapAdj.cells (narrowAdj_of_step hr hr (by simp [Nat.dist]))
  · subst e
    exact CapAdj.cells (narrowAdj_of_step hr (hv hn) (by simp [Nat.dist]))
  · subst e
    exact CapAdj.cells (narrowAdj_of_step hr (hv hn) (by simp [Nat.dist]))
  · subst e
    exact CapAdj.cells (narrowAdj_of_step hr (hv hn) (by simp [Nat.dist]))
  · subst e
    obtain rfl := hs hn
    exact CapAdj.start
  · subst e
    have eq : height - 1 = r := by have h := ht hn; omega
    unfold cappedStrip
    rw [eq]
    exact CapAdj.finish

private theorem segment_cap_edges {flags : List Bool} {old : Option State}
    (rows : Segment flags old none) {r : ℕ}
    (hs : old = none → r = 0) :
    ∀ e ∈ rows.physical r, (cappedStrip (r + flags.length)).Adj e.1 e.2 := by
  induction flags generalizing old r with
  | nil => cases rows
  | cons f fs ih =>
    cases rows with
    | single row =>
      intro u hu
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      exact physicalRow_cap_adj he (height := r + 1)
        (by omega) hs (fun _ => rfl) (fun hh => (hh rfl).elim)
    | cons row rest =>
      have hn : 0 < fs.length := List.length_pos_iff.mpr rest.nonempty
      intro uv huv
      simp only [Segment.physical, List.mem_append] at huv
      rcases huv with hm | hm
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        exact physicalRow_cap_adj he (height := r + (f :: fs).length)
          (by simp) hs (fun hh => by simp at hh) (fun _ => by simp; omega)
      · have h := ih rest (r := r + 1) (fun hh => by simp at hh) uv hm
        simpa only [List.length_cons, Nat.succ_add, Nat.add_succ] using h

private theorem segment_cap_le {flags : List Bool} {old : Option State}
    (rows : Segment flags old none) {r : ℕ} (hs : old = none → r = 0) :
    simpleEdges (rows.physical r) ≤ cappedStrip (r + flags.length) := by
  intro u v huv
  rcases (simpleEdges_adj.mp huv).2 with h | h
  · exact segment_cap_edges rows hs (u, v) h
  · exact (segment_cap_edges rows hs (v, u) h).symm

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private theorem leaf_iff_ncard_one {V : Type*} {G : SimpleGraph V} {u : V} :
    Leaf G u ↔ (G.neighborSet u).ncard = 1 := by
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨v, hv, hu⟩
    refine ⟨v, Set.ext fun z => ?_⟩
    exact ⟨fun hz => hu z hz, fun hz => hz.symm ▸ hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_, ?_⟩
    · change v ∈ G.neighborSet u
      rw [hv]
      exact Set.mem_singleton _
    · intro z hz
      change z ∈ G.neighborSet u at hz
      rw [hv] at hz
      exact hz

private theorem simpleEdges_adj_incident {V : Type*} {E : List (V × V)} {x y : V}
    (he : (simpleEdges E).Adj x y) : x ∈ vertices E ∧ y ∈ vertices E := by
  rcases (simpleEdges_adj.mp he).2 with h | h
  · exact ⟨⟨(x, y), h, Or.inl rfl⟩, ⟨(x, y), h, Or.inr rfl⟩⟩
  · exact ⟨⟨(y, x), h, Or.inr rfl⟩, ⟨(y, x), h, Or.inl rfl⟩⟩

private theorem simpleEdges_spanned {V : Type*} [DecidableEq V] {E : List (V × V)}
    {s t : V} (hne : s ≠ t) (hForest : NoRedundant [] E)
    (hs : incidents E s = 1) (ht : incidents E t = 1)
    (hother : ∀ u, u ≠ s → u ≠ t → incidents E u = 0 ∨ incidents E u = 2) :
    ∃ p : (simpleEdges E).Walk s t, p.IsPath ∧ p.toSubgraph.spanningCoe = simpleEdges E := by
  classical
  let H := simpleEdges E
  let A := vertices E
  let J := H.induce A
  let _ : Finite A := (vertices_finite E).to_subtype
  have Hforest : H.IsAcyclic := by
    have hempty : (simpleEdges ([] : List (V × V))).IsAcyclic := by
      rw [show simpleEdges ([] : List (V × V)) = ⊥ by ext v w; simp [simpleEdges_adj]]
      exact isAcyclic_bot
    simpa using simpleEdges_acyclic hempty hForest
  have Jforest : J.IsAcyclic := Hforest.induce A
  have memb (x : V) (h : incidents E x = 1) : x ∈ A := by
    by_contra h'
    have hz := incidents_outside h'
    omega
  let a : A := ⟨s, memb s hs⟩
  let b : A := ⟨t, memb t ht⟩
  have he (x : A) : (J.neighborSet x).ncard = incidents E x.val := by
    rw [← degree_is_incidents hForest x.val, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    apply Nat.card_congr
    exact
      { toFun := fun y => ⟨y.val.val, y.2⟩
        invFun := fun y => ⟨⟨y.val, (simpleEdges_adj_incident y.2).2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hJleaf (x : A) (h : Leaf J x) : x = a ∨ x = b := by
    have hc := (leaf_iff_ncard_one.mp h)
    rw [he] at hc
    by_cases hxs : x.val = s
    · exact Or.inl (Subtype.ext hxs)
    · by_cases hxt : x.val = t
      · exact Or.inr (Subtype.ext hxt)
      · rcases hother x.val hxs hxt with hh | hh <;> omega
  have hJdeg (x : A) : (J.neighborSet x).ncard ≤ if x = a ∨ x = b then 1 else 2 := by
    rw [he]
    by_cases hxs : x = a
    · subst x
      simp [a, hs]
    · by_cases hxt : x = b
      · subst x
        simp [b, ht]
      · simp only [hxs, hxt, or_self, if_false]
        rcases hother x.val (fun he => hxs (Subtype.ext he)) (fun he => hxt (Subtype.ext he)) with
          hh | hh <;> simp [hh]
  have hS : Leaf J a := leaf_iff_ncard_one.mpr ((he a).trans hs)
  obtain ⟨p, hp, _⟩ := forest_spanned_by_path Jforest (fun h => hne (congrArg Subtype.val h))
    hS hJleaf hJdeg
  let lift : J →g H := ⟨Subtype.val, id⟩
  let q : H.Walk s t := p.map lift
  have hq : q.IsPath :=
    (Walk.isPath_map_iff_of_injective (f := lift) Subtype.val_injective).mpr hp
  have hfinite (x : V) : (H.neighborSet x).Finite :=
    (vertices_finite E).subset (fun y h => (simpleEdges_adj_incident h).2)
  have hdeg (x : V) : (H.neighborSet x).ncard ≤ if x = s ∨ x = t then 1 else 2 := by
    rw [degree_is_incidents hForest]
    by_cases hxs : x = s
    · simp [hxs, hs]
    · by_cases hxt : x = t
      · simp [hxt, ht]
      · simp only [hxs, hxt, or_self, if_false]
        rcases hother x hxs hxt with hh | hh <;> simp [hh]
  have hconn (x y : V) (hxy : H.Adj x y) : H.Reachable s x := by
    obtain ⟨hx, hy⟩ := simpleEdges_adj_incident hxy
    have hxy' : J.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    obtain ⟨w⟩ := (edge_connected_to_leaf Jforest hJleaf hxy').1
    exact (w.map lift).reachable
  exact ⟨q, hq, spanning_path_saturates hne hq hfinite hdeg hconn⟩

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private theorem innerFlags_length (n : ℕ) : (innerFlags n).length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [innerFlags, List.length_cons, List.length_append, List.length_nil, ih]
    omega

private theorem innerFlags_mid (n : ℕ) : (innerFlags n)[n]? = some true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (false :: (innerFlags n ++ [false]))[n + 1]? = some true
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [innerFlags_length]; omega)]
    exact ih

private def windowSegment (n : ℕ) (x : FinishedChoices n) : Segment (innerFlags n) none none := by
  cases n with
  | zero => exact finishedSegment x
  | succ n => exact finishedSegment x

private def assembly (n : ℕ) (x : FinishedChoices n) : List (GridVertex × GridVertex) :=
  (windowSegment n x).physical 0

private theorem assembly_gives_path (n : ℕ) (x : FinishedChoices n) :
    ∃ p : CappedMarked (narrowStrip (2 * n + 1)) (0, 0) (2 * n, 2) (n, 1),
      p.1.toSubgraph.spanningCoe = simpleEdges (assembly n x) := by
  let w := windowSegment n x
  let E := assembly n x
  have hno : NoRedundant [] E := by
    simpa [w, E, assembly] using (segment_complete w (ready_empty 0)).1
  obtain ⟨hs, ht⟩ := segment_terminal_degrees w 0
  have hdeg (u : GridVertex) (hu : u ≠ .inl false) (hv : u ≠ .inl true) :
      incidents E u = 0 ∨ incidents E u = 2 := by
    cases u with
    | inl b => cases b <;> contradiction
    | inr cell =>
      obtain ⟨r, col⟩ := cell
      by_cases hr : r < (innerFlags n).length
      · have hd := (segment_cell_degrees w (ready_empty 0) (degreeReady_empty 0) hr).1 col
        simpa [E, assembly, w] using hd
      · left
        apply incidents_outside
        intro hm
        exact hr (by simpa [E, assembly, w] using segment_vertex_ceiling w hm)
  obtain ⟨p, hp, hspan⟩ :=
    simpleEdges_spanned (by simp) hno (by simpa [E, assembly, w] using hs)
      (by simpa [E, assembly, w] using ht) hdeg
  have hle : simpleEdges E ≤ capGraph (narrowStrip (2 * n + 1))
      ((0, 0) : Cell) (2 * n, 2) := by
    have h := segment_cap_le w (r := 0) (fun _ => rfl)
    simpa [E, w, assembly, innerFlags_length, cappedStrip] using h
  let q := p.mapLe hle
  have hq : q.IsPath := hp.mapLe hle
  have hspanq : q.toSubgraph.spanningCoe = simpleEdges E := by
    rw [← hspan]
    ext a b
    exact Walk.adj_toSubgraph_mapLe hle
  have hd : incidents E (.inr (n, 1)) = 2 := by
    have hh : n < (innerFlags n).length := by rw [innerFlags_length]; omega
    have H := (segment_cell_degrees w (ready_empty 0) (degreeReady_empty 0) hh).2 (innerFlags_mid n)
    simpa [E, assembly, w] using H
  have hqmem : (.inr (n, 1) : GridVertex) ∈ q.support := by
    have hh : ((simpleEdges E).neighborSet (.inr (n, 1))).ncard = 2 := by
      rw [degree_is_incidents hno, hd]
    rw [← hspanq] at hh
    by_contra hn
    have empty : q.toSubgraph.spanningCoe.neighborSet (.inr (n, 1)) = ∅ := by
      ext a
      simp only [mem_neighborSet, Subgraph.spanningCoe_adj, Set.mem_empty_iff_false, iff_false]
      intro ha
      exact hn (Walk.mem_support_of_adj_toSubgraph ha)
    simp [empty] at hh
  exact ⟨⟨q, hq, hqmem⟩, hspanq⟩

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private theorem simpleEdges_mono {V : Type*} {a b : List (V × V)}
    (h : ∀ e ∈ a, e ∈ b) : simpleEdges a ≤ simpleEdges b := by
  intro x y hxy
  obtain ⟨hne, hx | hy⟩ := simpleEdges_adj.mp hxy
  · exact simpleEdges_adj.mpr ⟨hne, Or.inl (h _ hx)⟩
  · exact simpleEdges_adj.mpr ⟨hne, Or.inr (h _ hy)⟩

private theorem noRedundant_of_forest {V : Type*} {old added : List (V × V)}
    (hnodup : ((old ++ added).map undirected).Nodup)
    (hneq : ∀ e ∈ added, e.1 ≠ e.2) (hforest : (simpleEdges (old ++ added)).IsAcyclic) :
    NoRedundant old added := by
  induction added generalizing old with
  | nil => exact trivial
  | cons e es ih =>
    have he : e.1 ≠ e.2 := hneq e (by simp)
    have horient : undirected e ∉ old.map undirected := by
      have h := List.nodup_middle.mp (by simpa using hnodup :
        ((old.map undirected) ++ undirected e :: (es.map undirected)).Nodup)
      exact fun hm => (List.nodup_cons.mp h).1 (List.mem_append_left _ hm)
    have hsingle : (simpleEdges (old ++ [e])).IsAcyclic := by
      exact hforest.anti (simpleEdges_mono (fun f hf => by
        simp only [List.mem_append, List.mem_singleton] at hf
        rcases hf with ho | rfl
        · exact List.mem_append_left _ ho
        · simp))
    rw [simpleEdges_append_edge] at hsingle
    refine ⟨?_, ?_⟩
    · intro hreach
      rcases (isAcyclic_sup_fromEdgeSet_iff.mp hsingle).2 (linked_iff_reachable.mp hreach) with
        heq | hadj
      · exact he heq
      · rcases (simpleEdges_adj.mp hadj).2 with hf | hf
        · exact horient (List.mem_map.mpr ⟨(e.1, e.2), hf, rfl⟩)
        · exact horient (List.mem_map.mpr ⟨(e.2, e.1), hf, Sym2.eq_swap⟩)
    · apply ih
      · simpa using hnodup
      · exact fun e hm => hneq e (by simp [hm])
      · simpa using hforest

end ThreeColumnWalks

namespace ThreeColumnWalks

private def allHorizontal : List Edge := [(0, 1), (1, 2)]

private def allVertical : List Edge := [(0, 5), (1, 6), (2, 7)]

private def horizontalMask (selected : Edge → Bool) : Fin 4 :=
  ⟨(if selected (0, 1) then 1 else 0) + (if selected (1, 2) then 2 else 0),
    by split <;> split <;> decide⟩

private theorem horizontalMask_edges (selected : Edge → Bool) :
    horizontalEdges (horizontalMask selected) = allHorizontal.filter selected := by
  cases h₁ : selected (0, 1) <;> cases h₂ : selected (1, 2) <;>
    simp [allHorizontal, horizontalEdges, horizontalMask, h₁, h₂]

private def canonicalPorts (r height : ℕ) : List Edge :=
  (if r = 0 then [(3, 0)] else []) ++ allHorizontal ++
    (if r + 1 = height then [(2, 4)] else allVertical)

private def canonicalRow (r height : ℕ) : List (GridVertex × GridVertex) :=
  (canonicalPorts r height).map (mapEdge (frame r))

private def canonicalGrid (height : ℕ) : List (GridVertex × GridVertex) :=
  (List.range height).flatMap (fun r => canonicalRow r height)

private theorem physical_in_canonical {r height : ℕ} {old next : Option State}
    {bits : Fin 4} (hs : old = none → r = 0)
    (ht : next = none ↔ r + 1 = height)
    {e : Edge} (he : e ∈ physicalRow old next bits) :
    e ∈ canonicalPorts r height := by
  rcases physical_shape old next bits he with h | ⟨hn, h⟩ | ⟨hn, he⟩ | ⟨hn, he⟩
  · simp [canonicalPorts, allHorizontal]
    tauto
  · have hlast : r + 1 ≠ height := fun h => hn (ht.mpr h)
    simp [canonicalPorts, hlast, allVertical, allHorizontal]
    tauto
  · simp [canonicalPorts, hs hn, he]
  · simp [canonicalPorts, ht.mp hn, he]

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private def component_neighbors {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) (u : C) :
    (C.toSimpleGraph.neighborSet u) ≃ (G.neighborSet u.val) where
  toFun v := ⟨v.val.val, v.2⟩
  invFun v := ⟨⟨v.val, C.mem_supp_of_adj_mem_supp u.2 v.2⟩, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem tree_two_leaves_only {V : Type*} [Finite V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (tree : G.IsTree)
    (deg : ∀ x, (G.neighborSet x).ncard ≤ 2) :
    ∃ s t, s ≠ t ∧ ∀ x, Leaf G x ↔ x = s ∨ x = t := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨s, t, hst, hs, ht⟩ := tree.exists_ne_and_degree_eq_one
  have hS : Leaf G s := degree_eq_one_iff_existsUnique_adj.mp hs
  have hT : Leaf G t := degree_eq_one_iff_existsUnique_adj.mp ht
  obtain ⟨p, hp⟩ := tree.connected.exists_isPath s t
  have hsaturate := spanning_path_saturates hst hp (fun _ => Set.toFinite _)
    (fun x => by
      by_cases h : x = s ∨ x = t
      · rcases h with rfl | rfl
        · simp [leaf_iff_ncard_one.mp hS]
        · simp [leaf_iff_ncard_one.mp hT]
      · simpa [h] using deg x)
    (fun x _ _ => tree.connected s x)
  refine ⟨s, t, hst, fun x => ⟨?_, ?_⟩⟩
  · intro hX
    have hdeg := leaf_iff_ncard_one.mp hX
    obtain ⟨y, hxy, _⟩ := hX
    have he : p.toSubgraph.Adj x y := by
      change p.toSubgraph.spanningCoe.Adj x y
      rw [hsaturate]
      exact hxy
    have hmem := p.mem_support_of_adj_toSubgraph he
    have H := path_degrees_on_support hst hp hmem
    change (p.toSubgraph.spanningCoe.neighborSet x).ncard = _ at H
    rw [hsaturate, hdeg] at H
    by_contra hno
    simp [hno] at H
  · rintro (rfl | rfl)
    · exact hS
    · exact hT

private theorem leaf_has_unique_partner {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (forest : G.IsAcyclic) (deg : ∀ x, (G.neighborSet x).ncard ≤ 2)
    {u : V} (hu : Leaf G u) :
    ∃! v, v ≠ u ∧ G.Reachable u v ∧ Leaf G v := by
  classical
  let C := G.connectedComponentMk u
  let u' : C := ⟨u, rfl⟩
  have hu1 := leaf_iff_ncard_one.mp hu
  obtain ⟨z, huz, _⟩ := hu
  let z' : C := ⟨z, C.mem_supp_of_adj_mem_supp u'.2 huz⟩
  let _ : Nontrivial C := ⟨⟨u', z', fun h => huz.ne (congrArg Subtype.val h)⟩⟩
  have htree : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, forest.induce C.supp⟩
  have hcard (x : C) : (C.toSimpleGraph.neighborSet x).ncard = (G.neighborSet x.val).ncard :=
    Nat.card_congr (component_neighbors C x)
  have hd (x : C) : (C.toSimpleGraph.neighborSet x).ncard ≤ 2 := by rw [hcard]; exact deg x.val
  obtain ⟨x, y, hxy, hl⟩ := tree_two_leaves_only htree hd
  have hu' : Leaf C.toSimpleGraph u' := by
    rw [leaf_iff_ncard_one, hcard]
    exact hu1
  have convertLeaf (x : C) : Leaf C.toSimpleGraph x ↔ Leaf G x.val := by
    simp only [leaf_iff_ncard_one, hcard]
  have hup := (hl u').mp hu'
  have make (a b : C) (hab : a ≠ b) (ha : a = u')
      (hL : ∀ x, Leaf C.toSimpleGraph x ↔ x = a ∨ x = b) :
      ∃! v, v ≠ u ∧ G.Reachable u v ∧ Leaf G v := by
    refine ⟨b.val, ⟨?_, C.reachable_of_mem_supp u'.2 b.2, (convertLeaf b).mp
      ((hL b).mpr (Or.inr rfl))⟩, ?_⟩
    · intro he
      exact hab (Subtype.ext (by simpa [ha, u'] using he.symm))
    · rintro v ⟨hne, hreach, hleaf⟩
      have hv : v ∈ C.supp := ConnectedComponent.eq.mpr hreach.symm
      rcases (hL ⟨v, hv⟩).mp ((convertLeaf ⟨v, hv⟩).mpr hleaf) with h | h
      · exact (hne (by simpa [ha, u'] using congrArg Subtype.val h)).elim
      · exact congrArg Subtype.val h
  rcases hup with hx | hy
  · exact make x y hxy hx.symm hl
  · exact make y x hxy.symm hy.symm (fun x => (hl x).trans or_comm)

end ThreeColumnWalks

namespace ThreeColumnWalks

private def matchState (s : State) (u : Fin 4) : Option (Fin 4) :=
  let a : Fin 4 := Fin.castLE (by decide) (anchor s)
  if u = 3 then some a else
  if u = a then some 3 else
  if s.val < 3 then none else
    some (Fin.ofNat 4 (3 - u.val - a.val))

private def BoundaryMatching (m : Fin 4 → Option (Fin 4)) : Prop :=
  m 3 ≠ none ∧ ∀ u v, m u = some v → u ≠ v ∧ m v = some u

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem matching_is_state :
    ∀ m : Fin 4 → Option (Fin 4), BoundaryMatching m → ∃ s : State, ∀ u, m u = matchState s u := by
  unfold BoundaryMatching
  decide

private theorem matchState_injective :
    ∀ s t : State, (∀ u, matchState s u = matchState t u) → s = t := by decide

private theorem matchState_labels (s : State) :
    ∀ u v : Fin 4, labelLink (incomingEdges (some s)) (oldPort u) (oldPort v) =
      decide (u = v ∨ matchState s u = some v) := by
  fin_cases s <;> decide

private theorem matchState_links (s : State) (u v : Fin 4) :
    Linked (incomingEdges (some s)) (oldPort u) (oldPort v) ↔
      u = v ∨ matchState s u = some v := by
  rw [← labelLink_iff (incoming_acyclic s), matchState_labels s u v, decide_eq_true_eq]

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph OMA.S_oeis_a333686

private theorem canonical_mem_of_port {height r : ℕ} (hr : r < height)
    {e : Edge} (he : e ∈ canonicalPorts r height) :
    mapEdge (frame r) e ∈ canonicalGrid height := by
  apply List.mem_flatMap.mpr
  exact ⟨r, List.mem_range.mpr hr, List.mem_map.mpr ⟨e, he, rfl⟩⟩

private theorem canonical_horizontal (height r : ℕ) (hr : r < height) {a b : Fin 3}
    (hab : a.val + 1 = b.val) : (.inr (r, a), .inr (r, b)) ∈ canonicalGrid height := by
  fin_cases a <;> fin_cases b <;> simp at hab
  · exact canonical_mem_of_port hr (e := (0, 1)) (by simp [canonicalPorts, allHorizontal])
  · exact canonical_mem_of_port hr (e := (1, 2)) (by simp [canonicalPorts, allHorizontal])

private theorem canonical_vertical (height r : ℕ) (hr : r + 1 < height) (a : Fin 3) :
    (.inr (r, a), .inr (r + 1, a)) ∈ canonicalGrid height := by
  have hh : r < height := by omega
  have hlast : r + 1 ≠ height := Nat.ne_of_lt hr
  fin_cases a
  · exact canonical_mem_of_port hh (e := (0, 5)) (by simp [canonicalPorts, allVertical, hlast])
  · exact canonical_mem_of_port hh (e := (1, 6)) (by simp [canonicalPorts, allVertical, hlast])
  · exact canonical_mem_of_port hh (e := (2, 7)) (by simp [canonicalPorts, allVertical, hlast])

private theorem cap_adj_in_canonical {height : ℕ} (hn : 0 < height) {u v : GridVertex}
    (h : (cappedStrip height).Adj u v) :
    (u, v) ∈ canonicalGrid height ∨ (v, u) ∈ canonicalGrid height := by
  change CapAdj (narrowStrip height) (0, 0) (height - 1, 2) u v at h
  have hStart : (Sum.inl false, Sum.inr (0, 0)) ∈ canonicalGrid height :=
    canonical_mem_of_port hn (e := (3, 0)) (by simp [canonicalPorts])
  have hEnd : (Sum.inr (height - 1, 2), Sum.inl true) ∈ canonicalGrid height := by
    have hr : height - 1 < height := by omega
    have he : height - 1 + 1 = height := by omega
    exact canonical_mem_of_port hr (e := (2, 4)) (by simp [canonicalPorts, he])
  cases h with
  | start => exact Or.inl hStart
  | startRev => exact Or.inr hStart
  | finish => exact Or.inl hEnd
  | finishRev => exact Or.inr hEnd
  | @cells x y h =>
    obtain ⟨r, a⟩ := x
    obtain ⟨q, b⟩ := y
    have hw : (Nat.dist r q + Nat.dist a.val b.val = 1) ∧ r < height ∧ q < height :=
      ⟨h.1, h.2.1.1, h.2.2.1⟩
    rcases hw with ⟨hstep, hr, hq⟩
    by_cases he : r = q
    · subst q
      have hcol : a.val + 1 = b.val ∨ b.val + 1 = a.val := by
        unfold Nat.dist at hstep
        omega
      exact hcol.imp (canonical_horizontal height r hr) (canonical_horizontal height r hr)
    · have hrow : r + 1 = q ∨ q + 1 = r := by unfold Nat.dist at hstep; omega
      have hcol : a = b := by
        apply Fin.ext
        unfold Nat.dist at hstep
        omega
      subst b
      rcases hrow with he | he
      · subst q; exact Or.inl (canonical_vertical height r hq a)
      · subst r; exact Or.inr (canonical_vertical height q hr a)

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private def vertexLevel (height : ℕ) : GridVertex → ℕ
  | .inl b => if b then height else 0
  | .inr (r, _) => r

private def edgeLayer (height : ℕ) (e : GridVertex × GridVertex) : ℕ :=
  min (vertexLevel height e.1) (vertexLevel height e.2)

private theorem edgeLayer_congr {height : ℕ} {e f : GridVertex × GridVertex}
    (h : undirected e = undirected f) : edgeLayer height e = edgeLayer height f := by
  obtain ⟨a, b⟩ := e
  obtain ⟨c, d⟩ := f
  have he : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    simpa only [undirected, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] using h
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Nat.min_comm _ _

private theorem canonical_row_layer {height r : ℕ} (hr : r < height) {e : GridVertex × GridVertex}
    (he : e ∈ canonicalRow r height) : edgeLayer height e = r := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  simp only [canonicalPorts, List.mem_append] at hp
  rcases hp with (hsource | hhor) | hend
  · by_cases h : r = 0
    · subst r
      simp at hsource
      subst p
      rfl
    · simp [h] at hsource
  · simp [allHorizontal] at hhor
    rcases hhor with rfl | rfl <;> simp [edgeLayer, mapEdge, frame, vertexLevel]
  · by_cases h : r + 1 = height
    · simp [h] at hend
      subst p
      simp [edgeLayer, mapEdge, frame, vertexLevel, Nat.min_eq_left hr.le]
    · simp [h, allVertical] at hend
      rcases hend with rfl | rfl | rfl <;>
        simp [edgeLayer, mapEdge, frame, vertexLevel]

private theorem canonicalRow_nodup (r height : ℕ) :
    ((canonicalRow r height).map undirected).Nodup := by
  have hPort : ((canonicalPorts r height).map undirected).Nodup := by
    unfold canonicalPorts
    split <;> split <;> decide
  change (((canonicalPorts r height).map (mapEdge (frame r))).map undirected).Nodup
  rw [List.map_map]
  have hMap : undirected ∘ mapEdge (frame r) = Sym2.map (frame r) ∘ undirected := rfl
  rw [hMap, ← List.map_map]
  exact hPort.map (Sym2.map.injective (frame_injective r))

private theorem canonicalGrid_nodup (height : ℕ) :
    ((canonicalGrid height).map undirected).Nodup := by
  simp only [canonicalGrid, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun r _ => canonicalRow_nodup r height, ?_⟩
  apply List.Pairwise.imp _ (List.Pairwise.and_mem.mp List.nodup_range)
  intro r q h
  obtain ⟨hr, hq, hrq⟩ := h
  apply List.disjoint_left.mpr
  intro e he₁ he₂
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he₁
  obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp he₂
  have hl := edgeLayer_congr (height := height) hyEq
  rw [canonical_row_layer (List.mem_range.mp hq) hy,
    canonical_row_layer (List.mem_range.mp hr) hx] at hl
  exact hrq hl.symm

private noncomputable def selectedGrid (height : ℕ) (H : SimpleGraph GridVertex) :
    List (GridVertex × GridVertex) := by
  classical
  exact (canonicalGrid height).filter (fun e => decide (H.Adj e.1 e.2))

private theorem mem_selectedGrid {height : ℕ} {H : SimpleGraph GridVertex} {e : GridVertex × GridVertex} :
    e ∈ selectedGrid height H ↔ e ∈ canonicalGrid height ∧ H.Adj e.1 e.2 := by
  classical
  simp [selectedGrid]

private theorem selectedGrid_edges {height : ℕ} (hn : 0 < height)
    {H : SimpleGraph GridVertex} (hle : H ≤ cappedStrip height) :
    simpleEdges (selectedGrid height H) = H := by
  ext u v
  rw [simpleEdges_adj]
  constructor
  · rintro ⟨_, hx | hy⟩
    · exact (mem_selectedGrid.mp hx).2
    · exact ((mem_selectedGrid.mp hy).2).symm
  · intro h
    refine ⟨h.ne, ?_⟩
    rcases cap_adj_in_canonical hn (hle h) with hx | hy
    · exact Or.inl (mem_selectedGrid.mpr ⟨hx, h⟩)
    · exact Or.inr (mem_selectedGrid.mpr ⟨hy, h.symm⟩)

private theorem selectedGrid_no_cycle {height : ℕ} (hn : 0 < height)
    {H : SimpleGraph GridVertex} (hle : H ≤ cappedStrip height) (hforest : H.IsAcyclic) :
    NoRedundant [] (selectedGrid height H) := by
  classical
  apply noRedundant_of_forest
  · simp only [List.nil_append, selectedGrid]
    exact (canonicalGrid_nodup height).sublist (List.Sublist.map _ List.filter_sublist)
  · exact fun e he => (mem_selectedGrid.mp he).2.ne
  · simpa only [List.nil_append, selectedGrid_edges hn hle] using hforest

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private theorem support_incident {V : Type*} {E : List (V × V)} {s t : V}
    (p : (simpleEdges E).Walk s t) (hs : s ∈ vertices E) :
    ∀ x ∈ p.support, x ∈ vertices E := by
  induction p with
  | nil => simpa
  | cons he tail ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hs
    · exact ih (simpleEdges_adj_incident he).2 x hm

private theorem listForest_partner {V : Type*} [DecidableEq V] {E : List (V × V)}
    (noCycle : NoRedundant [] E) (hdeg : ∀ x, incidents E x ≤ 2) {u : V}
    (hu : Leaf (simpleEdges E) u) :
    ∃! v, v ≠ u ∧ Linked E u v ∧ Leaf (simpleEdges E) v := by
  classical
  let G := simpleEdges E
  let A := vertices E
  let J := G.induce A
  let _ : Finite A := (vertices_finite E).to_subtype
  have hG : G.IsAcyclic := by
    have hb : simpleEdges ([] : List (V × V)) = ⊥ := by ext x y; simp [simpleEdges_adj]
    simpa using simpleEdges_acyclic (old := []) (by rw [hb]; exact isAcyclic_bot) noCycle
  have occ {v : V} (hv : Leaf G v) : v ∈ A := by
    obtain ⟨w, he, _⟩ := hv
    exact (simpleEdges_adj_incident he).1
  let u' : A := ⟨u, occ hu⟩
  have nc (x : A) : (J.neighborSet x).ncard = (G.neighborSet x.val).ncard :=
    Nat.card_congr
      { toFun := fun y => ⟨y.val.val, y.2⟩
        invFun := fun y => ⟨⟨y.val, (simpleEdges_adj_incident y.2).2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have leaf (x : A) : Leaf J x ↔ Leaf G x.val := by
    simp only [leaf_iff_ncard_one, nc]
  have degJ (x : A) : (J.neighborSet x).ncard ≤ 2 := by
    rw [nc, degree_is_incidents noCycle]
    exact hdeg x.val
  have reach (a b : A) : J.Reachable a b ↔ Linked E a.val b.val := by
    rw [linked_iff_reachable]
    constructor
    · rintro ⟨p⟩
      exact (p.map (show J →g G from ⟨Subtype.val, id⟩)).reachable
    · rintro ⟨p⟩
      exact (p.induce A (support_incident p a.2)).reachable
  obtain ⟨v, ⟨hvu, hr, hv⟩, uniq⟩ :=
    leaf_has_unique_partner (hG.induce A) degJ ((leaf u').mpr hu)
  refine ⟨v.val, ⟨fun he => hvu (Subtype.ext he), (reach u' v).mp hr, (leaf v).mp hv⟩, ?_⟩
  rintro w ⟨hwu, hreach, hw⟩
  let w' : A := ⟨w, occ hw⟩
  have eq := uniq w' ⟨fun he => hwu (congrArg Subtype.val he), (reach u' w').mpr hreach,
    (leaf w').mpr hw⟩
  exact congrArg Subtype.val eq

/-- A prefix forest whose only occupied boundary vertices are leaves
induces one of the six possible boundary states. -/
private theorem state_of_prefix_forest {V : Type*} [DecidableEq V] {E : List (V × V)}
    (h : NoRedundant [] E) (deg : ∀ x, incidents E x ≤ 2) (B : Fin 4 → V)
    (hB : Function.Injective B) (atSource : Leaf (simpleEdges E) (B 3))
    (onBoundary : ∀ x, Leaf (simpleEdges E) x → x ∈ Set.range B)
    (onlyLeaves : ∀ i : Fin 4, B i ∈ vertices E → Leaf (simpleEdges E) (B i)) :
    ∃ s : State, ∀ i j, Linked E (B i) (B j) ↔
      Linked (incomingEdges (some s)) (oldPort i) (oldPort j) := by
  classical
  let P := simpleEdges E
  let Relation (i j : Fin 4) := j ≠ i ∧ Linked E (B i) (B j) ∧ Leaf P (B j)
  have mate : ∀ i, Leaf P (B i) → ∃! j, Relation i j := by
    intro i hi
    obtain ⟨w, ⟨hne, hr, hl⟩, hu⟩ := listForest_partner h deg hi
    obtain ⟨j, rfl⟩ := onBoundary w hl
    refine ⟨j, ⟨fun he => hne (congrArg B he), hr, hl⟩, ?_⟩
    rintro k ⟨hk, hR, hL⟩
    exact hB (hu (B k) ⟨fun he => hk (hB he), hR, hL⟩)
  let pick (i : Fin 4) (hi : Leaf P (B i)) : Fin 4 :=
    Classical.choose (ExistsUnique.exists (mate i hi))
  have pick_spec (i) (hi : Leaf P (B i)) : Relation i (pick i hi) :=
    Classical.choose_spec (ExistsUnique.exists (mate i hi))
  let M (i : Fin 4) : Option (Fin 4) := if hi : Leaf P (B i) then some (pick i hi) else none
  have m_some {i j} (hi : Leaf P (B i)) (hij : Relation i j) : M i = some j := by
    have huniq := (mate i hi).unique (pick_spec i hi) hij
    simp [M, hi, huniq]
  have hSrc : Leaf P (B 3) := atSource
  have good : BoundaryMatching M := by
    refine ⟨by simp [M, hSrc], fun i j hm => ?_⟩
    by_cases hi : Leaf P (B i)
    · have hpick : pick i hi = j := by simpa [M, hi] using hm
      have hj := hpick ▸ pick_spec i hi
      exact ⟨hj.1.symm, m_some hj.2.2 ⟨hj.1.symm, hj.2.1.symm, hi⟩⟩
    · simp [M, hi] at hm
  have relation (i j : Fin 4) : Linked E (B i) (B j) ↔ i = j ∨ M i = some j := by
    constructor
    · intro hr
      by_cases he : i = j
      · exact Or.inl he
      · have hab := (linked_eq_or_incident hr).resolve_left (fun h => he (hB h))
        exact Or.inr (m_some (onlyLeaves i hab.1) ⟨Ne.symm he, hr, onlyLeaves j hab.2⟩)
    · rintro (rfl | hm)
      · exact .refl _
      · by_cases hi : Leaf P (B i)
        · have he : pick i hi = j := by simpa [M, hi] using hm
          exact (he ▸ pick_spec i hi).2.1
        · simp [M, hi] at hm
  obtain ⟨s, hs⟩ := matching_is_state M good
  refine ⟨s, fun u v => (relation u v).trans ?_⟩
  rw [hs u]
  exact (matchState_links s u v).symm

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private noncomputable def selectedRow (height : ℕ) (H : SimpleGraph GridVertex) (r : ℕ) :
    List (GridVertex × GridVertex) := by
  classical
  exact (canonicalRow r height).filter (fun e => decide (H.Adj e.1 e.2))

private theorem mem_selectedRow {height r : ℕ} {H : SimpleGraph GridVertex} {e : GridVertex × GridVertex} :
    e ∈ selectedRow height H r ↔ e ∈ canonicalRow r height ∧ H.Adj e.1 e.2 := by
  classical
  simp [selectedRow]

private noncomputable def selectedPrefix (height : ℕ) (H : SimpleGraph GridVertex) (r : ℕ) :
    List (GridVertex × GridVertex) := (List.range r).flatMap (selectedRow height H)

private theorem selectedPrefix_full (height : ℕ) (H : SimpleGraph GridVertex) :
    selectedPrefix height H height = selectedGrid height H := by
  simp only [selectedPrefix, selectedGrid, canonicalGrid, List.filter_flatMap]
  rfl

private theorem selectedPrefix_succ (height : ℕ) (H : SimpleGraph GridVertex) (r : ℕ) :
    selectedPrefix height H (r + 1) = selectedPrefix height H r ++ selectedRow height H r := by
  simp [selectedPrefix, List.range_succ, List.flatMap_append]

private theorem mem_selectedPrefix {height r : ℕ} (hr : r ≤ height)
    {H : SimpleGraph GridVertex} {e : GridVertex × GridVertex} :
    e ∈ selectedPrefix height H r ↔ e ∈ selectedGrid height H ∧ edgeLayer height e < r := by
  simp only [selectedPrefix, List.mem_flatMap, List.mem_range, mem_selectedRow, mem_selectedGrid,
    canonicalGrid]
  constructor
  · rintro ⟨i, hi, he, hH⟩
    refine ⟨⟨⟨i, Nat.lt_of_lt_of_le hi hr, he⟩, hH⟩, ?_⟩
    rwa [canonical_row_layer (Nat.lt_of_lt_of_le hi hr) he]
  · rintro ⟨⟨⟨i, hi, he⟩, hH⟩, hcut⟩
    rw [canonical_row_layer hi he] at hcut
    exact ⟨i, hcut, he, hH⟩

private theorem selectedPrefix_sublist {height r : ℕ} (hr : r ≤ height)
    (H : SimpleGraph GridVertex) : List.Sublist (selectedPrefix height H r) (selectedGrid height H) := by
  rw [← selectedPrefix_full]
  exact (List.range_sublist.mpr hr).flatMap (selectedRow height H)

private theorem selectedPrefix_no_cycle {height r : ℕ} (hn : 0 < height) (hr : r ≤ height)
    {H : SimpleGraph GridVertex} (hle : H ≤ cappedStrip height) (hf : H.IsAcyclic) :
    NoRedundant [] (selectedPrefix height H r) := by
  have sub := selectedPrefix_sublist hr H
  have hsub : simpleEdges (selectedPrefix height H r) ≤ H := by
    calc
      _ ≤ simpleEdges (selectedGrid height H) := simpleEdges_mono (fun e he => sub.subset he)
      _ = H := selectedGrid_edges hn hle
  have hfull := noRedundant_edge_properties (old := []) List.nodup_nil
    (selectedGrid_no_cycle hn hle hf)
  apply noRedundant_of_forest
  · simp only [List.nil_append]
    exact (show ((selectedGrid height H).map undirected).Nodup by simpa using hfull.1).sublist
      (sub.map _)
  · exact fun e he => hfull.2 e (sub.subset he)
  · simpa only [List.nil_append] using hf.anti hsub

private theorem canonical_row_touches_cell {height r q : ℕ} {c : Fin 3}
    {e : GridVertex × GridVertex} (he : e ∈ canonicalRow r height)
    (hc : e.1 = .inr (q, c) ∨ e.2 = .inr (q, c)) :
    q = r ∨ q = r + 1 ∧ e = (.inr (r, c), .inr (q, c)) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  simp only [canonicalPorts, List.mem_append] at hp
  have h : p = (3, 0) ∨ p = (0, 1) ∨ p = (1, 2) ∨
      p = (0, 5) ∨ p = (1, 6) ∨ p = (2, 7) ∨ p = (2, 4) := by
    rcases hp with (hsrc | hhor) | hrest
    · by_cases h : r = 0
      · exact Or.inl (by simpa [h] using hsrc)
      · simp [h] at hsrc
    · simp [allHorizontal] at hhor
      tauto
    · by_cases h : r + 1 = height
      · simp [h] at hrest
        tauto
      · simp [h, allVertical] at hrest
        tauto
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mapEdge, frame] at hc ⊢ <;> tauto

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private theorem canonicalGrid_touches_cell {height q : ℕ} {c : Fin 3}
    {e : GridVertex × GridVertex} (he : e ∈ canonicalGrid height)
    (hc : e.1 = .inr (q, c) ∨ e.2 = .inr (q, c)) :
    edgeLayer height e = q ∨ edgeLayer height e + 1 = q ∧
      e = (.inr (edgeLayer height e, c), .inr (q, c)) := by
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp he
  rw [canonical_row_layer (List.mem_range.mp hr) he]
  exact (canonical_row_touches_cell he hc).imp Eq.symm (And.imp Eq.symm id)

private theorem incidents_eq_of_subset {V : Type*} [DecidableEq V] {P E : List (V × V)}
    (sub : List.Sublist P E) (nodup : E.Nodup) (u : V)
    (all : ∀ e ∈ E, e.1 = u ∨ e.2 = u → e ∈ P) :
    incidents P u = incidents E u := by
  have hP : (incidentEdges P u).Nodup := (nodup.sublist sub).filter _
  have hE : (incidentEdges E u).Nodup := nodup.filter _
  have eq : (incidentEdges P u).toFinset = (incidentEdges E u).toFinset := by
    ext e
    simp only [List.mem_toFinset, incidentEdges, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨sub.subset h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨all e h₁ h₂, h₂⟩
  simpa only [incidents, List.toFinset_card_of_nodup hP, List.toFinset_card_of_nodup hE] using
    congrArg Finset.card eq

private theorem before_cut_degree {height r q : ℕ} (hr : r ≤ height)
    {H : SimpleGraph GridVertex} (ht : 0 < height) (hle : H ≤ cappedStrip height)
    (hf : H.IsAcyclic) (hq : q < r) (c : Fin 3) :
    incidents (selectedPrefix height H r) (.inr (q, c)) =
      incidents (selectedGrid height H) (.inr (q, c)) := by
  apply incidents_eq_of_subset (selectedPrefix_sublist hr H)
  · have hn := (noRedundant_edge_properties (old := []) List.nodup_nil
        (selectedGrid_no_cycle ht hle hf)).1
    exact List.Nodup.of_map undirected (by simpa using hn)
  · intro e he hc
    have h := canonicalGrid_touches_cell (mem_selectedGrid.mp he).1 hc
    exact (mem_selectedPrefix hr).mpr ⟨he, by rcases h with heq | ⟨heq, _⟩ <;> omega⟩

private theorem after_cut_degree {height r q : ℕ} (hr : r ≤ height)
    {H : SimpleGraph GridVertex} (hq : r < q) (c : Fin 3) :
    incidents (selectedPrefix height H r) (.inr (q, c)) = 0 := by
  apply incidents_outside
  rintro ⟨e, he, he'⟩
  obtain ⟨he, hl⟩ := (mem_selectedPrefix hr).mp he
  have h := canonicalGrid_touches_cell (mem_selectedGrid.mp he).1 (he'.imp Eq.symm Eq.symm)
  rcases h with heq | ⟨heq, _⟩ <;> omega

private theorem boundary_incident_edge {height r : ℕ} (hr : r ≤ height)
    {H : SimpleGraph GridVertex} {c : Fin 3} {e : GridVertex × GridVertex}
    (he : e ∈ incidentEdges (selectedPrefix height H r) (.inr (r, c))) :
    e = (.inr (r - 1, c), .inr (r, c)) := by
  have hs : e ∈ selectedPrefix height H r ∧
      (e.1 = Sum.inr (r, c) ∨ e.2 = Sum.inr (r, c)) := by simpa [incidentEdges] using he
  obtain ⟨hg, hl⟩ := (mem_selectedPrefix hr).mp hs.1
  rcases canonicalGrid_touches_cell (mem_selectedGrid.mp hg).1 hs.2 with hx | ⟨hx, hy⟩
  · omega
  · rw [hy, show edgeLayer height e = r - 1 by omega]

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private theorem boundary_degree_le_one {height r : ℕ} (hr : r ≤ height)
    {H : SimpleGraph GridVertex} (hno : NoRedundant [] (selectedPrefix height H r)) (c : Fin 3) :
    incidents (selectedPrefix height H r) (.inr (r, c)) ≤ 1 := by
  classical
  let I := incidentEdges (selectedPrefix height H r) (.inr (r, c))
  have hnd := (noRedundant_edge_properties (old := []) List.nodup_nil hno).1
  have hP : (selectedPrefix height H r).Nodup :=
    List.Nodup.of_map undirected (by simpa using hnd)
  have hI : I.Nodup := hP.filter _
  have hsub : I.toFinset ⊆ {(.inr (r - 1, c), .inr (r, c))} := by
    intro e he
    exact Finset.mem_singleton.mpr (boundary_incident_edge hr (List.mem_toFinset.mp he))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hI, Finset.card_singleton] at hcard
  exact hcard

private theorem sink_edge_layer {height : ℕ} {H : SimpleGraph GridVertex}
    (hle : H ≤ cappedStrip height) {e : GridVertex × GridVertex}
    (he : H.Adj e.1 e.2) (hv : e.1 = .inl true ∨ e.2 = .inl true) :
    edgeLayer height e = height - 1 := by
  have ha := hle he
  rcases hv with hv | hv
  · rw [hv] at ha
    have hz := cap_end_neighbor ha.symm
    simp [edgeLayer, vertexLevel, hv, hz]
  · rw [hv] at ha
    have hz := cap_end_neighbor ha
    simp [edgeLayer, vertexLevel, hv, hz]

private theorem cut_source_degree {height r : ℕ} (ht : 0 < height) (hr : r ≤ height) (hr0 : 0 < r)
    {H : SimpleGraph GridVertex} (hle : H ≤ cappedStrip height) (hf : H.IsAcyclic) :
    incidents (selectedPrefix height H r) (.inl false) =
      incidents (selectedGrid height H) (.inl false) := by
  apply incidents_eq_of_subset (selectedPrefix_sublist hr H)
  · have h := (noRedundant_edge_properties (old := []) List.nodup_nil
        (selectedGrid_no_cycle ht hle hf)).1
    exact List.Nodup.of_map undirected (by simpa using h)
  · intro e he hi
    have hl : edgeLayer height e = 0 := by rcases hi with hh | hh <;> simp [edgeLayer, vertexLevel, hh]
    exact (mem_selectedPrefix hr).mpr ⟨he, by simpa [hl] using hr0⟩

private theorem cut_sink_degree {height r : ℕ} (hr : r < height)
    {H : SimpleGraph GridVertex} (hle : H ≤ cappedStrip height) :
    incidents (selectedPrefix height H r) (.inl true) = 0 := by
  apply incidents_outside
  rintro ⟨e, he, hi⟩
  obtain ⟨he, hl⟩ := (mem_selectedPrefix hr.le).mp he
  have hh := sink_edge_layer hle (mem_selectedGrid.mp he).2 (hi.imp Eq.symm Eq.symm)
  omega

end ThreeColumnWalks

namespace ThreeColumnWalks

open SimpleGraph

private theorem incidents_pos_of_vertex {V : Type*} [DecidableEq V] {E : List (V × V)} {x : V}
    (h : x ∈ vertices E) : 0 < incidents E x := by
  obtain ⟨e, he, hx⟩ := h
  apply List.length_pos_iff.mpr
  intro hn
  have hmem : e ∈ incidentEdges E x := by simpa [incidentEdges] using ⟨he, hx.imp Eq.symm Eq.symm⟩
  simp [hn] at hmem

private theorem oldPort_column (c : Fin 3) :
    oldPort (Fin.castLE (by decide) c) = column c := by
  fin_cases c <;> rfl

private theorem oldPort_injective : Function.Injective oldPort := by
  intro i j he
  exact Fin.ext ((oldPort_cast i).symm.trans ((congrArg Fin.val he).trans (oldPort_cast j)))

private theorem state_matching (s : State) : BoundaryMatching (matchState s) := by
  unfold BoundaryMatching
  fin_cases s <;> decide

private theorem state_incoming_count (s : State) (c : Fin 3) :
    incomingCount (some s) c =
      if matchState s (Fin.castLE (by decide) c) = none then 0 else 1 := by
  fin_cases s <;> fin_cases c <;> decide

private theorem state_outgoing_filter (s : State) :
    allVertical.filter (fun e => decide (∃ c : Fin 3, e = (column c, outgoing c) ∧
        incomingCount (some s) c = 1)) = outgoingEdges (some s) := by
  fin_cases s <;> decide

private theorem allVertical_mem {e : Edge} (he : e ∈ allVertical) :
    ∃ c : Fin 3, e = (column c, outgoing c) := by
  simp only [allVertical, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private theorem vertical_injective {a b : Fin 3}
    (he : (column a, outgoing a) = (column b, outgoing b)) : a = b :=
  Fin.ext (congrArg (fun p : Edge => p.1.val) he)

private theorem cut_state {height r : ℕ} (hr0 : 0 < r) (hr : r < height)
    {H : SimpleGraph GridVertex} (hle : H ≤ cappedStrip height) (hf : H.IsAcyclic)
    (hs : incidents (selectedGrid height H) (.inl false) = 1)
    (hd : ∀ q c, incidents (selectedGrid height H) (.inr (q, c)) = 0 ∨
      incidents (selectedGrid height H) (.inr (q, c)) = 2) :
    ∃ s : State, Ready r (some s) (selectedPrefix height H r) ∧
      DegreeReady r (some s) (selectedPrefix height H r) := by
  let P := selectedPrefix height H r
  have ht : 0 < height := by omega
  have hn := selectedPrefix_no_cycle ht hr.le hle hf
  have hsource : incidents P (.inl false) = 1 := (cut_source_degree ht hr.le hr0 hle hf).trans hs
  have hsink : incidents P (.inl true) = 0 := cut_sink_degree hr hle
  have hdeg (x : GridVertex) : incidents P x ≤ 2 := by
    cases x with
    | inl b => cases b <;> omega
    | inr cell =>
      obtain ⟨q, c⟩ := cell
      rcases lt_trichotomy q r with hq | rfl | hq
      · rw [before_cut_degree hr.le ht hle hf hq c]
        rcases hd q c with h | h <;> omega
      · exact (boundary_degree_le_one hr.le hn c).trans (by decide)
      · rw [after_cut_degree hr.le hq c]
        decide
  let B (i : Fin 4) := frame r (oldPort i)
  have inj : Function.Injective B := fun i j he => Fin.ext
    ((oldPort_cast i).symm.trans ((congrArg Fin.val (frame_injective r he)).trans (oldPort_cast j)))
  have source : Leaf (simpleEdges P) (B 3) := by
    rw [leaf_iff_ncard_one, degree_is_incidents hn]
    exact hsource
  have leaves (x : GridVertex) (hx : Leaf (simpleEdges P) x) : x ∈ Set.range B := by
    have hOne := (degree_is_incidents hn x).symm.trans (leaf_iff_ncard_one.mp hx)
    cases x with
    | inl bit =>
      cases bit
      · exact ⟨3, rfl⟩
      · rw [hsink] at hOne
        omega
    | inr cell =>
      obtain ⟨q, c⟩ := cell
      rcases lt_trichotomy q r with hq | rfl | hq
      · rw [before_cut_degree hr.le ht hle hf hq c] at hOne
        rcases hd q c with h | h <;> omega
      · refine ⟨Fin.castLE (by decide) c, ?_⟩
        exact (congrArg (frame q) (Fin.ext (oldPort_cast (Fin.castLE (by decide) c)))).trans
          (frame_current q c)
      · rw [after_cut_degree hr.le hq c] at hOne
        omega
  have boundary (i : Fin 4) (hi : B i ∈ vertices P) : Leaf (simpleEdges P) (B i) := by
    have hp := incidents_pos_of_vertex hi
    rw [leaf_iff_ncard_one, degree_is_incidents hn]
    fin_cases i
    · exact Nat.le_antisymm (boundary_degree_le_one hr.le hn 0) hp
    · exact Nat.le_antisymm (boundary_degree_le_one hr.le hn 1) hp
    · exact Nat.le_antisymm (boundary_degree_le_one hr.le hn 2) hp
    · exact hsource
  obtain ⟨s, hstate⟩ := state_of_prefix_forest hn hdeg B inj source leaves boundary
  have hb (p : GridVertex) (hp : p ∈ vertices P) : beforeRow r p := by
    cases p with
    | inl bit =>
      cases bit
      · rfl
      · have hh := incidents_pos_of_vertex hp
        omega
    | inr cell =>
      obtain ⟨q, c⟩ := cell
      by_contra h
      have hq : r < q := by simpa [beforeRow] using h
      have hh := incidents_pos_of_vertex hp
      rw [after_cut_degree hr.le hq c] at hh
      omega
  refine ⟨s, ⟨hn, hb, prefix_state_lift hb hstate⟩, ?_⟩
  intro c
  let i : Fin 4 := Fin.castLE (by decide) c
  have hBi : B i = .inr (r, c) := by
    change frame r (oldPort (Fin.castLE (by decide) c)) = _
    rw [oldPort_column, frame_current]
  rw [state_incoming_count]
  change incidents P (.inr (r, c)) = if matchState s i = none then 0 else 1
  by_cases hm : matchState s i = none
  · rw [if_pos hm]
    apply incidents_outside
    intro hv
    have hui : B i ∈ vertices P := hBi.symm ▸ hv
    obtain ⟨v, ⟨hne, hl, hv⟩, _⟩ := listForest_partner hn hdeg (boundary i hui)
    obtain ⟨j, rfl⟩ := leaves v hv
    rcases (matchState_links s i j).mp ((hstate i j).mp hl) with e | e
    · exact hne (congrArg B e.symm)
    · rw [hm] at e
      contradiction
  · rw [if_neg hm]
    obtain ⟨j, hj⟩ : ∃ j, matchState s i = some j := Option.ne_none_iff_exists'.mp hm
    have hne := (state_matching s).2 i j hj |>.1
    have hl := (hstate i j).mpr ((matchState_links s i j).mpr (Or.inr hj))
    have hmem := ((linked_eq_or_incident hl).resolve_left (fun eq => hne (inj eq))).1
    have hleaf := boundary i hmem
    rwa [leaf_iff_ncard_one, degree_is_incidents hn, hBi] at hleaf

private theorem vertical_adj_iff {height r : ℕ} {H : SimpleGraph GridVertex}
    (hr : r + 1 < height) (c : Fin 3) :
    H.Adj (.inr (r, c)) (.inr (r + 1, c)) ↔
      0 < incidents (selectedPrefix height H (r + 1)) (.inr (r + 1, c)) := by
  constructor
  · intro he
    let e : GridVertex × GridVertex := (.inr (r, c), .inr (r + 1, c))
    have hm : e ∈ selectedGrid height H := mem_selectedGrid.mpr ⟨canonical_vertical _ _ hr c, he⟩
    have layer : edgeLayer height e = r := by simp [e, edgeLayer, vertexLevel]
    exact incidents_pos_of_vertex ⟨e, (mem_selectedPrefix hr.le).mpr
      ⟨hm, layer.symm ▸ Nat.lt_succ_self r⟩, Or.inr rfl⟩
  · intro he
    obtain ⟨e, hem⟩ : ∃ e, e ∈ incidentEdges (selectedPrefix height H (r + 1)) (.inr (r + 1, c)) := by
      exact List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp he)
    have hp := (List.mem_filter.mp hem).1
    have ha := (mem_selectedGrid.mp ((mem_selectedPrefix hr.le).mp hp).1).2
    rw [boundary_incident_edge hr.le hem] at ha
    exact ha

private noncomputable def rowSelector (H : SimpleGraph GridVertex) (r : ℕ) (e : Edge) : Bool := by
  classical
  exact decide (H.Adj (frame r e.1) (frame r e.2))

private theorem rowSelector_spec {H : SimpleGraph GridVertex} {r : ℕ} {e : Edge} :
    rowSelector H r e = true ↔ H.Adj (frame r e.1) (frame r e.2) := by
  classical
  simp [rowSelector]

private theorem selected_vertical {height r : ℕ} {H : SimpleGraph GridVertex} {s : State}
    (hr : r + 1 < height) (hd : DegreeReady (r + 1) (some s) (selectedPrefix height H (r + 1))) :
    allVertical.filter (rowSelector H r) = outgoingEdges (some s) := by
  rw [← state_outgoing_filter]
  apply List.filter_congr
  intro e he
  obtain ⟨c, rfl⟩ := allVertical_mem he
  apply Bool.eq_iff_iff.mpr
  rw [rowSelector_spec, frame_current, frame_next, vertical_adj_iff hr, hd c, decide_eq_true_eq]
  have hc : incomingCount (some s) c ≤ 1 := by
    rw [state_incoming_count]
    split <;> decide
  constructor
  · intro hp
    exact ⟨c, rfl, by omega⟩
  · rintro ⟨d, h, hp⟩
    rw [vertical_injective h, hp]
    decide

private theorem selectedRow_physical {height r : ℕ} {H : SimpleGraph GridVertex} {old next : Option State}
    (hr : r < height) (ho : old = none ↔ r = 0) (hn : next = none ↔ r + 1 = height)
    (hs : H.Adj (.inl false) (.inr (0, 0)))
    (ht : H.Adj (.inr (height - 1, 2)) (.inl true))
    (hd : ∀ s, next = some s → DegreeReady (r + 1) (some s) (selectedPrefix height H (r + 1))) :
    selectedRow height H r =
      (physicalRow old next (horizontalMask (rowSelector H r))).map (mapEdge (frame r)) := by
  classical
  unfold selectedRow canonicalRow
  rw [List.filter_map]
  change ((canonicalPorts r height).filter (rowSelector H r)).map (mapEdge (frame r)) = _
  congr 1
  rw [canonicalPorts, List.filter_append, List.filter_append, ← horizontalMask_edges]
  have hfront : (if r = 0 then [(3, 0)] else []).filter (rowSelector H r) =
      match old with | none => [(3, 0)] | some _ => [] := by
    cases old with
    | none =>
      have hr0 := ho.mp rfl
      subst r
      have h : rowSelector H 0 (3, 0) = true := rowSelector_spec.mpr hs
      simp [h]
    | some s =>
      have h0 : r ≠ 0 := fun he => by simpa using ho.mpr he
      simp [h0]
  have hback : (if r + 1 = height then [(2, 4)] else allVertical).filter (rowSelector H r) =
      outgoingEdges next := by
    cases next with
    | none =>
      have he := hn.mp rfl
      have hrr : height - 1 = r := by omega
      have h : rowSelector H r (2, 4) = true := rowSelector_spec.mpr (hrr ▸ ht)
      simp [he, h, outgoingEdges]
    | some t =>
      have hne : r + 1 ≠ height := fun he => by simpa using hn.mpr he
      rw [if_neg hne]
      exact selected_vertical (s := t) (by omega) (hd t rfl)
  rw [hfront, hback]
  cases old <;> simp [physicalRow, rowEdges, rowExtension, incomingEdges]

private theorem physical_compression {r : ℕ} {P : List (GridVertex × GridVertex)}
    {old next : Option State} {bits : Fin 4} (ready : Ready r old P)
    (hno : NoRedundant [] (P ++ (physicalRow old next bits).map (mapEdge (frame r)))) :
    NoRedundant [] (rowEdges old next bits) ∧
      ∀ u v, Linked (P ++ (physicalRow old next bits).map (mapEdge (frame r))) (frame r u) (frame r v) ↔
        Linked (rowEdges old next bits) u v := by
  cases old with
  | none =>
    have hP : P = [] := ready.represented
    subst P
    refine ⟨(noRedundant_map_iff (old := []) (frame_injective r)).mp (by simpa [physicalRow] using hno), ?_⟩
    intro u v
    simpa [physicalRow] using (linked_map_iff (frame_injective r) (edges := rowEdges none next bits)
      (x := u) (y := v))
  | some s =>
    let I := incomingEdges (some s)
    let X := rowExtension next bits
    let W := Set.range (frame r)
    have hframe : ∀ x ∈ W, ∀ y ∈ W, Linked P x y ↔ Linked (I.map (mapEdge (frame r))) x y := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact (ready.represented x y).trans (linked_map_iff (frame_injective r)).symm
    have hends : ∀ e ∈ X.map (mapEdge (frame r)), e.1 ∈ W ∧ e.2 ∈ W := by
      intro e he
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp he
      exact ⟨⟨g.1, rfl⟩, ⟨g.2, rfl⟩⟩
    have hrow : rowEdges (some s) next bits = I ++ X := by
      simp only [rowEdges, rowExtension, I, X, List.append_assoc]
    have hnext : NoRedundant P (X.map (mapEdge (frame r))) := by
      exact (noRedundant_append.mp hno).2
    refine ⟨?_, ?_⟩
    · rw [hrow, noRedundant_append]
      exact ⟨incoming_acyclic s, (noRedundant_map_iff (frame_injective r)).mp
        ((noRedundant_boundary_congr hframe hends).mp hnext)⟩
    · intro u v
      refine (linked_boundary_congr hframe hends _ ⟨u, rfl⟩ _ ⟨v, rfl⟩).trans ?_
      rw [← List.map_append, ← hrow]
      exact linked_map_iff (frame_injective r)

private theorem anchor_next_link (r : ℕ) {t : State} {P : List (GridVertex × GridVertex)}
    (ready : Ready (r + 1) (some t) P) :
    Linked P (frame r 3) (frame r (targetPort (some t))) := by
  have hsrc : frame r 3 = frame (r + 1) 3 := rfl
  have hdst : frame r (targetPort (some t)) = frame (r + 1) (column (anchor t)) :=
    (frame_next r (anchor t)).trans (frame_current (r + 1) (anchor t)).symm
  rw [hsrc, hdst]
  exact (ready.represented 3 (column (anchor t))).mpr
    (Linked.edge (3, column (anchor t)) (by simp [incomingEdges]))

private theorem selected_choice {height r : ℕ} {H : SimpleGraph GridVertex} {old next : Option State}
    {flag : Bool} (hr : r < height) (ho : old = none ↔ r = 0) (hn : next = none ↔ r + 1 = height)
    (hle : H ≤ cappedStrip height) (hf : H.IsAcyclic)
    (hs : H.Adj (.inl false) (.inr (0, 0))) (ht : H.Adj (.inr (height - 1, 2)) (.inl true))
    (hreach : H.Reachable (.inl false) (.inl true))
    (hd : ∀ q c, incidents (selectedGrid height H) (.inr (q, c)) = 0 ∨
      incidents (selectedGrid height H) (.inr (q, c)) = 2)
    (hm : flag = true → incidents (selectedGrid height H) (.inr (r, 1)) = 2)
    (ready : Ready r old (selectedPrefix height H r))
    (dready : DegreeReady r old (selectedPrefix height H r))
    (readyNext : ∀ s, next = some s → Ready (r + 1) (some s) (selectedPrefix height H (r + 1)))
    (dreadyNext : ∀ s, next = some s →
      DegreeReady (r + 1) (some s) (selectedPrefix height H (r + 1))) :
    ∃ o : rowChoices old next flag,
      (physicalRow old next o.val).map (mapEdge (frame r)) = selectedRow height H r := by
  let bits := horizontalMask (rowSelector H r)
  let P := selectedPrefix height H r
  let X := (physicalRow old next bits).map (mapEdge (frame r))
  have hx : selectedRow height H r = X := selectedRow_physical hr ho hn hs ht dreadyNext
  have hp : selectedPrefix height H (r + 1) = P ++ X := by rw [selectedPrefix_succ, hx]
  have hpos : 0 < height := by omega
  have hdegree (c : Fin 3) :
      portDegree (rowEdges old next bits) (column c) =
        incidents (selectedGrid height H) (.inr (r, c)) := by
    calc
      _ = incidents (P ++ X) (.inr (r, c)) := (current_degree_ready dready bits c).symm
      _ = _ := by
        rw [← hp]
        exact before_cut_degree hr (by omega) hle hf (Nat.lt_succ_self r) c
  have hno := selectedPrefix_no_cycle hpos hr hle hf (r := r + 1)
  rw [hp] at hno
  obtain ⟨hnoc, hlink⟩ := physical_compression ready hno
  have htarget : Linked (P ++ X) (frame r 3) (frame r (targetPort next)) := by
    rw [← hp]
    cases next with
    | none =>
      have hlast := hn.mp rfl
      rw [hlast, selectedPrefix_full]
      apply linked_iff_reachable.mpr
      rw [selectedGrid_edges hpos hle]
      exact hreach
    | some s => exact anchor_next_link r (readyNext s rfl)
  have hvalid := (rowValid_characterization old next flag bits).mpr
    ⟨by change portDegree _ (column 0) = 0 ∨ portDegree _ (column 0) = 2; rw [hdegree]; exact hd r 0,
     by change portDegree _ (column 1) = 0 ∨ portDegree _ (column 1) = 2; rw [hdegree]; exact hd r 1,
     by change portDegree _ (column 2) = 0 ∨ portDegree _ (column 2) = 2; rw [hdegree]; exact hd r 2,
     fun h => (hdegree 1).trans (hm h), hnoc, (hlink _ _).mp htarget⟩
  exact ⟨⟨bits, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid⟩⟩, hx.symm⟩

private theorem selectedPrefix_zero (height : ℕ) (H : SimpleGraph GridVertex) :
    selectedPrefix height H 0 = [] := rfl

private theorem all_cut_states {height : ℕ}
    {H : SimpleGraph GridVertex} (hle : H ≤ cappedStrip height) (hf : H.IsAcyclic)
    (hs : incidents (selectedGrid height H) (.inl false) = 1)
    (hd : ∀ q c, incidents (selectedGrid height H) (.inr (q, c)) = 0 ∨
      incidents (selectedGrid height H) (.inr (q, c)) = 2) :
    ∃ C : ℕ → Option State, (∀ r, C r = none ↔ r = 0 ∨ height ≤ r) ∧
      ∀ r < height, Ready r (C r) (selectedPrefix height H r) ∧
        DegreeReady r (C r) (selectedPrefix height H r) := by
  classical
  have ex (r : ℕ) : ∃ old : Option State, (old = none ↔ r = 0 ∨ height ≤ r) ∧
      (r < height → Ready r old (selectedPrefix height H r) ∧
        DegreeReady r old (selectedPrefix height H r)) := by
    by_cases hr : r < height
    · by_cases hz : r = 0
      · subst r
        exact ⟨none, by simp, fun _ => ⟨ready_empty 0, degreeReady_empty 0⟩⟩
      · obtain ⟨s, h₁, h₂⟩ := cut_state (by omega) hr hle hf hs hd
        exact ⟨some s, by simp [hz, Nat.not_le_of_lt hr], fun _ => ⟨h₁, h₂⟩⟩
    · exact ⟨none, by simp [Nat.le_of_not_gt hr], fun hc => (hr hc).elim⟩
  choose C hC using ex
  exact ⟨C, fun r => (hC r).1, fun r hr => (hC r).2 hr⟩

private theorem rowChoice_cast_val {a b c : Option State} {f : Bool}
    (h : b = c) (x : rowChoices a b f) : (h ▸ x : rowChoices a c f).val = x.val := by
  subst c
  rfl

private def Segment.castStart {a b c : Option State} {flags : List Bool}
    (h : a = b) (s : Segment flags a c) : Segment flags b c := by
  subst b
  exact s

private theorem segment_cast_physical {a b c : Option State} {flags : List Bool}
    (h : a = b) (s : Segment flags a c) (r : ℕ) :
    (Segment.castStart h s).physical r = s.physical r := by
  subst b
  rfl

private theorem selectedRows_to_segment {height : ℕ} {H : SimpleGraph GridVertex}
    (C : ℕ → Option State) (hC : C height = none)
    (hnone : ∀ j, 0 < j → j < height → C j ≠ none) {r : ℕ} {flags : List Bool}
    (hne : flags ≠ []) (hsize : r + flags.length = height)
    (hrow : ∀ i f, flags[i]? = some f → ∃ o : rowChoices (C (r + i)) (C (r + i + 1)) f,
      (physicalRow (C (r + i)) (C (r + i + 1)) o.val).map (mapEdge (frame (r + i))) = selectedRow height H (r + i)) :
    ∃ seg : Segment flags (C r) none,
      selectedPrefix height H r ++ seg.physical r = selectedGrid height H := by
  induction flags generalizing r with
  | nil => exact (hne rfl).elim
  | cons f fs ih =>
    obtain ⟨o, ho⟩ := hrow 0 f rfl
    simp only [Nat.add_zero] at o ho
    cases fs with
    | nil =>
      have he : r + 1 = height := hsize
      have ht : C (r + 1) = none := he ▸ hC
      let first : rowChoices (C r) none f := ht ▸ o
      refine ⟨.single first, ?_⟩
      change selectedPrefix height H r ++ (physicalRow (C r) none first.val).map (mapEdge (frame r)) = _
      have hfirst : first.val = o.val := rowChoice_cast_val ht o
      rw [hfirst, ← ht, ho, ← selectedPrefix_succ, he, selectedPrefix_full]
    | cons g gs =>
      have hnr : r + 1 < height := by simp at hsize; omega
      have hfsize : (r + 1) + (g :: gs).length = height := by simp at hsize ⊢; omega
      have hrest (i : ℕ) (g' : Bool) (hg : (g :: gs)[i]? = some g') :
          ∃ a : rowChoices (C (r + 1 + i)) (C (r + 1 + i + 1)) g',
            (physicalRow (C (r + 1 + i)) (C (r + 1 + i + 1)) a.val).map (mapEdge (frame (r + 1 + i))) =
              selectedRow height H (r + 1 + i) := by
        have he : r + 1 + i = r + (i + 1) := by omega
        rw [he]
        exact hrow (i + 1) g' hg
      obtain ⟨rest, hrest⟩ := ih (r := r + 1) (by simp) hfsize hrest
      cases hm : C (r + 1) with
      | none =>
        exact (hnone _ (Nat.succ_pos r) hnr hm).elim
      | some t =>
        let first : rowChoices (C r) (some t) f := hm ▸ o
        let tail := Segment.castStart hm rest
        have hfirst : first.val = o.val := rowChoice_cast_val hm o
        have htail : tail.physical (r + 1) = rest.physical (r + 1) :=
          segment_cast_physical hm rest (r + 1)
        refine ⟨.cons first tail, ?_⟩
        rw [Segment.physical, htail, hfirst, ← hm, ho, ← List.append_assoc, ← selectedPrefix_succ]
        exact hrest

private theorem innerFlags_only_mid (n i : ℕ) (h : (innerFlags n)[i]? = some true) : i = n := by
  induction n generalizing i with
  | zero =>
    cases i <;> simp [innerFlags] at h ⊢
  | succ n ih =>
    cases i with
    | zero => simp [innerFlags] at h
    | succ i =>
      change (innerFlags n ++ [false])[i]? = some true at h
      by_cases hi : i < (innerFlags n).length
      · rw [List.getElem?_append_left hi] at h
        exact congrArg Nat.succ (ih i h)
      · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at h
        cases hh : i - (innerFlags n).length <;> simp [hh] at h

private theorem path_has_segment (n : ℕ)
    (p : CappedMarked (narrowStrip (2 * n + 1)) (0, 0) (2 * n, 2) (n, 1)) :
    ∃ seg : Segment (innerFlags n) none none,
      simpleEdges (seg.physical 0) = p.1.toSubgraph.spanningCoe := by
  classical
  let height := 2 * n + 1
  let H := p.1.toSubgraph.spanningCoe
  have hpos : 0 < height := by simp [height]
  have hle : H ≤ cappedStrip height := by
    intro a b ha
    simpa [cappedStrip, height] using p.1.toSubgraph.adj_sub ha
  have hf : H.IsAcyclic := path_spanning_acyclic p.2.1
  let E := selectedGrid height H
  have hE : simpleEdges E = H := selectedGrid_edges hpos hle
  have hno : NoRedundant [] E := selectedGrid_no_cycle hpos hle hf
  have inc (x : GridVertex) :
      incidents E x = if x ∈ p.1.support then if x = .inl false ∨ x = .inl true then 1 else 2 else 0 := by
    rw [← degree_is_incidents hno, hE]
    split
    · exact path_degrees_on_support (by simp) p.2.1 ‹_›
    · have hn : H.neighborSet x = ∅ := by
        ext v
        simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        exact fun hv => ‹x ∉ p.1.support› (Walk.mem_support_of_adj_toSubgraph hv)
      simp [hn]
  have hd (r : ℕ) (c : Fin 3) :
      incidents E (.inr (r, c)) = 0 ∨ incidents E (.inr (r, c)) = 2 := by
    rw [inc]
    split <;> simp
  have hmark : incidents E (.inr (n, 1)) = 2 := by rw [inc]; simp [p.2.2]
  have hsDeg : incidents E (.inl false) = 1 := by rw [inc]; simp
  have hreach : H.Reachable (.inl false) (.inl true) := (restrictToPathGraph p.1).reachable
  have hsAdj : H.Adj (.inl false) (.inr (0, 0)) := by
    obtain ⟨q⟩ := hreach
    cases q with
    | cons h _ =>
      have eq := cap_start_neighbor (hle h)
      simpa only [eq] using h
  have htAdj : H.Adj (.inr (height - 1, 2)) (.inl true) := by
    obtain ⟨q⟩ := hreach.symm
    cases q with
    | cons h _ =>
      have eq := cap_end_neighbor (hle h.symm)
      simpa only [eq] using h.symm
  obtain ⟨C, hc, hcut⟩ := all_cut_states hle hf hsDeg hd
  have hrows (i : ℕ) (f : Bool) (hi : (innerFlags n)[i]? = some f) :
      ∃ a : rowChoices (C i) (C (i + 1)) f,
        (physicalRow (C i) (C (i + 1)) a.val).map (mapEdge (frame i)) = selectedRow height H i := by
    have hr : i < height := by
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hi
      simpa [height, innerFlags_length] using hi
    have ho : C i = none ↔ i = 0 := by rw [hc]; omega
    have hn : C (i + 1) = none ↔ i + 1 = height := by rw [hc]; omega
    have hmid (hf : f = true) : incidents E (.inr (i, 1)) = 2 := by
      subst f
      rwa [innerFlags_only_mid n i hi]
    have hnext (t : State) (ht : C (i + 1) = some t) : i + 1 < height := by
      by_contra! hd
      have H := (hc (i + 1)).mpr (Or.inr hd)
      rw [ht] at H
      contradiction
    apply selected_choice hr ho hn hle hf hsAdj htAdj hreach hd hmid (hcut i hr).1 (hcut i hr).2
    · intro t ht
      exact ht ▸ (hcut (i + 1) (hnext t ht)).1
    · intro t ht
      exact ht ▸ (hcut (i + 1) (hnext t ht)).2
  have he : C height = none := (hc height).mpr (Or.inr le_rfl)
  have hzero : C 0 = none := (hc 0).mpr (Or.inl rfl)
  obtain ⟨seg, hseg⟩ := selectedRows_to_segment (H := H) C he
    (fun r hr ht hc' => by have := (hc r).mp hc'; omega) (innerFlags_nonempty n)
    (r := 0) (by simp [height, innerFlags_length]) (by
      intro i f hi
      rw [Nat.zero_add]
      exact hrows i f hi)
  refine ⟨Segment.castStart hzero seg, ?_⟩
  have hx : seg.physical 0 = E := by simpa [selectedPrefix_zero, E] using hseg
  exact (congrArg simpleEdges ((segment_cast_physical hzero seg 0).trans hx)).trans hE

private theorem horizontal_sublist (bits : Fin 4) : (horizontalEdges bits).Sublist allHorizontal := by
  fin_cases bits <;> decide

private theorem physicalRow_sublist {r height : ℕ} {old next : Option State}
    (hs : old = none → r = 0) (ht : next = none ↔ r + 1 = height) (bits : Fin 4) :
    (physicalRow old next bits).Sublist (canonicalPorts r height) := by
  have htail : (outgoingEdges next).Sublist (if r + 1 = height then [(2, 4)] else allVertical) := by
    cases next with
    | none => simp [ht.mp rfl, outgoingEdges]
    | some t =>
      have h : r + 1 ≠ height := fun he => by simpa using ht.mpr he
      rw [if_neg h, ← state_outgoing_filter]
      exact List.filter_sublist
  unfold canonicalPorts
  cases old with
  | none =>
    rw [if_pos (hs rfl)]
    exact ((List.Sublist.refl [(3, 0)]).append (horizontal_sublist bits)).append htail
  | some s =>
    change ([].append (horizontalEdges bits) ++ outgoingEdges next).Sublist _
    exact ((List.nil_sublist _).append (horizontal_sublist bits)).append htail

private theorem segment_canonical_sublist {flags : List Bool} {old : Option State}
    (rows : Segment flags old none) {height r : ℕ} (hsize : r + flags.length = height)
    (hs : old = none → r = 0) :
    (rows.physical r).Sublist ((List.range' r flags.length).flatMap (fun i => canonicalRow i height)) := by
  induction flags generalizing old r with
  | nil => cases rows
  | cons flag flags ih =>
    cases rows with
    | single row =>
      have he : r + 1 = height := hsize
      simpa [Segment.physical, List.range'_succ, canonicalRow] using
        (physicalRow_sublist hs (by simp [he]) row.val).map (mapEdge (frame r))
    | cons first rest =>
      have hr : r + 1 < height := by
        have hp := List.length_pos_iff.mpr rest.nonempty
        simp at hsize
        omega
      have hsize' : r + 1 + flags.length = height := by simp at hsize; omega
      simp only [Segment.physical, List.length_cons, List.range'_succ, List.flatMap_cons]
      exact ((physicalRow_sublist hs (by simp [Nat.ne_of_lt hr]) first.val).map _).append
        (ih rest hsize' (by simp))

private theorem segment_layers {flags : List Bool} {old : Option State}
    (rows : Segment flags old none) {height r : ℕ} (hsize : r + flags.length = height)
    (hs : old = none → r = 0) {e : GridVertex × GridVertex} (he : e ∈ rows.physical r) :
    r ≤ edgeLayer height e ∧ e ∈ canonicalGrid height := by
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp ((segment_canonical_sublist rows hsize hs).subset he)
  obtain ⟨j, hj, eq⟩ := List.mem_range'.mp hi
  have hr : i < height := by omega
  exact ⟨by rw [canonical_row_layer hr hm]; omega, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hr, hm⟩⟩

private theorem horizontal_row_filter (old next : Option State) (bits : Fin 4) :
    (physicalRow old next bits).filter (fun e => decide (e ∈ allHorizontal)) = horizontalEdges bits := by
  have ha : (horizontalEdges bits).filter (fun e => decide (e ∈ allHorizontal)) = horizontalEdges bits :=
    List.filter_eq_self.mpr (fun e he => decide_eq_true ((horizontal_sublist bits).subset he))
  have hb : (outgoingEdges next).filter (fun e => decide (e ∈ allHorizontal)) = [] := by
    cases next with
    | none => decide
    | some s => fin_cases s <;> decide
  have hc : ([(3, 0)] : List Edge).filter (fun e => decide (e ∈ allHorizontal)) = [] := by decide
  cases old with
  | none => simp only [physicalRow, rowEdges, incomingEdges, List.filter_append, hc, ha, hb,
      List.nil_append, List.append_nil]
  | some s => simp only [physicalRow, rowExtension, List.filter_append, ha, hb, List.append_nil]

private theorem physicalRow_bits {old a b : Option State} {x y : Fin 4}
    (h : physicalRow old a x = physicalRow old b y) : x = y := by
  have he : horizontalEdges x = horizontalEdges y := by
    rw [← horizontal_row_filter old a x, ← horizontal_row_filter old b y, h]
  revert he
  fin_cases x <;> fin_cases y <;> decide

private theorem ready_unique {r : ℕ} {P : List (GridVertex × GridVertex)} {s t : State}
    (hs : Ready r (some s) P) (ht : Ready r (some t) P) : s = t := by
  apply matchState_injective
  intro u
  have h (v : Fin 4) : matchState s u = some v ↔ matchState t u = some v := by
    by_cases h : u = v
    · subst v
      exact ⟨fun he => ((state_matching s).2 u u he).1 rfl |>.elim,
        fun he => ((state_matching t).2 u u he).1 rfl |>.elim⟩
    · have he := (matchState_links s u v).symm.trans
        ((hs.represented (oldPort u) (oldPort v)).symm.trans
          ((ht.represented (oldPort u) (oldPort v)).trans (matchState_links t u v)))
      simpa only [h, false_or] using he
  cases hx : matchState s u with
  | none =>
    cases hy : matchState t u with
    | none => rfl
    | some v => have he := (h v).mpr hy; rw [hx] at he; contradiction
  | some v => exact ((h v).mp hx).symm

private theorem Segment.physical_injective {flags : List Bool} {old : Option State}
    {height r : ℕ} {P : List (GridVertex × GridVertex)}
    (ready : Ready r old P) (hs : old = none → r = 0) (hsize : r + flags.length = height) :
    Function.Injective (fun a : Segment flags old none => a.physical r) := by
  classical
  intro a b hab
  induction flags generalizing old r P with
  | nil => cases a
  | cons f fs ih =>
    cases fs with
    | nil =>
      cases a with
      | cons first rest => cases rest
      | single x =>
        cases b with
        | cons first rest => cases rest
        | single y =>
          have hmap : Function.Injective (mapEdge (frame r)) :=
            fun ⟨a, b⟩ ⟨c, d⟩ he => Prod.ext (frame_injective r (congrArg Prod.fst he))
              (frame_injective r (congrArg Prod.snd he))
          exact congrArg Segment.single (Subtype.ext
            (physicalRow_bits ((List.map_injective_iff.mpr hmap) hab)))
    | cons g gs =>
      cases a with
      | cons x as =>
        rename_i s
        cases b with
        | cons y bs =>
          rename_i t
          let A := (physicalRow old (some s) x.val).map (mapEdge (frame r))
          let B := (physicalRow old (some t) y.val).map (mapEdge (frame r))
          have hsize' : r + 1 + (g :: gs).length = height := by simp at hsize ⊢; omega
          have hr : r + 1 < height := by simp at hsize'; omega
          let cut (e : GridVertex × GridVertex) := decide (edgeLayer height e = r)
          have hfirst {next} (c : rowChoices old (some next) f) :
              ((physicalRow old (some next) c.val).map (mapEdge (frame r))).filter cut =
                (physicalRow old (some next) c.val).map (mapEdge (frame r)) := by
            apply List.filter_eq_self.mpr
            intro e he
            have hsub := (physicalRow_sublist hs (height := height) (next := some next) (by simp [Nat.ne_of_lt hr]) c.val).map
              (mapEdge (frame r))
            exact decide_eq_true (canonical_row_layer (by omega) (hsub.subset he))
          have htail {next} (rest : Segment (g :: gs) (some next) none) :
              (rest.physical (r + 1)).filter cut = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro e he
            have h := (segment_layers rest hsize' (by simp) he).1
            change ¬ decide (edgeLayer height e = r) = true
            simp only [decide_eq_true_eq]
            omega
          have hab' : A ++ as.physical (r + 1) = B ++ bs.physical (r + 1) := hab
          have hrow : A = B := by
            have h := congrArg (List.filter cut) hab'
            simpa only [A, B, List.filter_append, hfirst, htail, List.append_nil] using h
          have ht : Ready (r + 1) (some t) (P ++ A) := by
            rw [hrow]
            exact advance_ready ready y
          have hstates : s = t := ready_unique (advance_ready ready x) ht
          subst t
          have hmap : Function.Injective (mapEdge (frame r)) :=
            fun ⟨a, b⟩ ⟨c, d⟩ he => Prod.ext (frame_injective r (congrArg Prod.fst he))
              (frame_injective r (congrArg Prod.snd he))
          have hxy : x = y := Subtype.ext (physicalRow_bits ((List.map_injective_iff.mpr hmap) hrow))
          subst y
          have he : as.physical (r + 1) = bs.physical (r + 1) := List.append_cancel_left hab'
          exact congrArg (Segment.cons x) (ih (advance_ready ready x) (by simp) hsize' he)

private theorem selectedGrid_of_sublist {height : ℕ} {E : List (GridVertex × GridVertex)}
    (hE : E.Sublist (canonicalGrid height)) (hn : ∀ e ∈ E, e.1 ≠ e.2) :
    selectedGrid height (simpleEdges E) = E := by
  classical
  let K := canonicalGrid height
  let Q (e : GridVertex × GridVertex) := decide ((simpleEdges E).Adj e.1 e.2)
  have hf : E.filter Q = E := by
    apply List.filter_eq_self.mpr
    intro e he
    exact decide_eq_true (simpleEdges_adj.mpr ⟨hn e he, Or.inl (by cases e; exact he)⟩)
  have hsub : E.Sublist (K.filter Q) := hf ▸ hE.filter Q
  symm
  change E = K.filter Q
  apply hsub.eq_of_length_le
  have hu := canonicalGrid_nodup height
  apply (List.Nodup.of_map undirected hu).filter Q |>.length_le_of_subset
  intro e he
  obtain ⟨hc, hadj⟩ := List.mem_filter.mp he
  have ha := simpleEdges_adj.mp (of_decide_eq_true hadj)
  obtain ⟨x, y⟩ := e
  rcases ha.2 with h | h
  · exact h
  · have eq : (x, y) = (y, x) :=
      List.inj_on_of_nodup_map hu hc (hE.subset h) Sym2.eq_swap
    exact eq.symm ▸ h

private theorem centerFromSegment_roundtrip {n i j} (x : centerChoices n i j) :
    centerFromSegment (centerSegment x) = x := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    obtain ⟨k, t, ⟨first, middle⟩, last⟩ := x
    change (let rows := centerSegment middle
      let v := (rows.snoc last).unsnoc (innerFlags n) (innerFlags_nonempty n)
      (⟨v.1, t, (first, centerFromSegment v.2.1), v.2.2⟩ : centerChoices (n + 1) i j)) = _
    dsimp only
    rw [Segment.unsnoc_snoc, ih]

private theorem Segment.exists_cons {f : Bool} {flags : List Bool} {a b : Option State}
    (hne : flags ≠ []) (rows : Segment (f :: flags) a b) :
    ∃ (k : State) (x : rowChoices a (some k) f) (rest : Segment flags (some k) b),
      rows = .cons x rest := by
  cases rows with
  | single row => exact (hne rfl).elim
  | cons first rest => exact ⟨_, first, rest, rfl⟩

private theorem centerSegment_roundtrip {n i j} (s : Segment (innerFlags n) (some i) (some j)) :
    centerSegment (centerFromSegment s) = s := by
  induction n generalizing i j with
  | zero =>
    cases s with
    | single row => rfl
    | cons first rest => cases rest
  | succ n ih =>
    change Segment (false :: (innerFlags n ++ [false])) (some i) (some j) at s
    obtain ⟨k, first, rest, rfl⟩ := Segment.exists_cons (by simp) s
    let t := rest.unsnoc (innerFlags n) (innerFlags_nonempty n)
    change Segment.cons first ((centerSegment (centerFromSegment t.2.1)).snoc t.2.2) =
      Segment.cons first rest
    rw [ih]
    exact congrArg (Segment.cons first) (Segment.snoc_unsnoc (innerFlags_nonempty n) rest)

private theorem windowSegment_bijective (n : ℕ) : Function.Bijective (windowSegment n) := by
  cases n with
  | zero =>
    constructor
    · intro a b hab
      exact congrArg (Segment.only (a := none) (b := none) (flag := true)) hab
    · intro rows
      cases rows with
      | single row => exact ⟨row, rfl⟩
      | cons first rest => cases rest
  | succ n =>
    have hleft (x : FinishedChoices (n + 1)) : finishedFromSegment (finishedSegment x) = x := by
      obtain ⟨k, t, ⟨first, middle⟩, last⟩ := x
      change (let rows := centerSegment middle
        let v := (rows.snoc last).unsnoc (innerFlags n) (innerFlags_nonempty n)
        (⟨v.1, t, (first, centerFromSegment v.2.1), v.2.2⟩ : FinishedChoices (n + 1))) = _
      dsimp only
      rw [Segment.unsnoc_snoc, centerFromSegment_roundtrip]
    constructor
    · intro a b hab
      rw [← hleft a, ← hleft b]
      exact congrArg (finishedFromSegment (n := n + 1)) hab
    · intro rows
      change Segment (false :: (innerFlags n ++ [false])) none none at rows
      refine ⟨finishedFromSegment rows, ?_⟩
      obtain ⟨k, first, rest, rfl⟩ := Segment.exists_cons (by simp) rows
      let t := rest.unsnoc (innerFlags n) (innerFlags_nonempty n)
      change Segment.cons first ((centerSegment (centerFromSegment t.2.1)).snoc t.2.2) =
        Segment.cons first rest
      rw [centerSegment_roundtrip]
      exact congrArg (Segment.cons first) (Segment.snoc_unsnoc (innerFlags_nonempty n) rest)

private theorem assembly_graph_injective (n : ℕ) :
    Function.Injective (fun x : FinishedChoices n => simpleEdges (assembly n x)) := by
  have hsel (x : FinishedChoices n) :
      selectedGrid (2 * n + 1) (simpleEdges (assembly n x)) = assembly n x := by
    have hs := segment_canonical_sublist (windowSegment n x) (r := 0) (height := 2 * n + 1)
      (by simp [innerFlags_length]) (fun _ => rfl)
    apply selectedGrid_of_sublist
    · simpa [assembly, canonicalGrid, List.range_eq_range', innerFlags_length] using hs
    · intro e he
      exact (segment_cap_edges (windowSegment n x) (fun _ => rfl) e he).ne
  intro a b hab
  apply (windowSegment_bijective n).1
  apply Segment.physical_injective (height := 2 * n + 1) (ready_empty 0) (fun _ => rfl)
    (by simp [innerFlags_length])
  change assembly n a = assembly n b
  change simpleEdges (assembly n a) = simpleEdges (assembly n b) at hab
  rw [← hsel a, ← hsel b, hab]

private noncomputable def cappedRowEquiv (n : ℕ) :
    FinishedChoices n ≃ CappedMarked (narrowStrip (2 * n + 1)) (0, 0) (2 * n, 2) (n, 1) := by
  classical
  let build := fun x => (assembly_gives_path n x).choose
  have hgraph (x) : (build x).1.toSubgraph.spanningCoe = simpleEdges (assembly n x) :=
    (assembly_gives_path n x).choose_spec
  apply Equiv.ofBijective build
  constructor
  · intro a b h
    apply assembly_graph_injective n
    exact (hgraph a).symm.trans (h ▸ hgraph b)
  · intro p
    obtain ⟨s, h⟩ := path_has_segment n p
    obtain ⟨x, hx⟩ := (windowSegment_bijective n).2 s
    refine ⟨x, Subtype.ext (path_graph_injective (build x).2.1 p.2.1 ?_)⟩
    exact (hgraph x).trans (by simpa [assembly, hx] using h)

private theorem row_equiv (n : ℕ) : Nonempty
    (MarkedPath (2 * n + 1) (0, 0) (2 * n, 2) (n, 1) ≃ FinishedChoices n) := by
  have hstart : inStrip (2 * n + 1) (0, 0) := by norm_num [inStrip]
  exact ⟨(narrowMarkedEquiv hstart (by change 2 < 3; decide) (by change 1 < 3; decide)).trans
    (capMarkedEquiv.trans (cappedRowEquiv n).symm)⟩

end ThreeColumnWalks

theorem OMA.solution : type_of% @OMA.S_oeis_a333686.main :=
  ThreeColumnWalks.result_of_row_equiv ThreeColumnWalks.row_equiv
