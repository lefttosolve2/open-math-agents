import OMAStatements.S_mo_451791

-- Crux: for every n h : ℕ, w : Fin n → ℕ, f : Form n (h+1), and
-- ρ : Env n, flipping all leading quantifiers and exchanging equality
-- with strict inequality at an atomic root, or complementing the table
-- at a Boolean root, preserves size, free variables and well-formedness.
-- For every such n h w f ρ, truth of f implies falsity of its flip,
-- and if the root is Boolean then falsity of f implies truth of its flip.

open OMA.S_mo_451791

namespace MO451791

private def flipBinder {n : ℕ} (q : Bool × Fin n) : Bool × Fin n :=
  (!q.1, q.2)

private def flipHead {n : ℕ} {X : Type} : Head n X → Head n X
  | .inl (b, s, t) => .inl (!b, s, t)
  | .inr ⟨k, b, v⟩ => .inr ⟨k, fun x => !(b x), v⟩

private def flipRoot {n h : ℕ} (f : Form n (h+1)) : Form n (h+1) :=
  (⟨f.1.val.map flipBinder, by simpa using f.1.property⟩, flipHead f.2)

private def booleanHead {n : ℕ} {X : Type} : Head n X → Prop
  | .inl _ => False
  | .inr _ => True

private theorem flipRoot_involutive {n h : ℕ} :
    Function.Involutive (@flipRoot n h) := by
  rintro ⟨⟨qs, hqs⟩, a | ⟨k, b, v⟩⟩
  · rcases a with ⟨c, s, t⟩
    simp [flipRoot, flipHead, flipBinder, List.map_map, Function.comp_def]
    rfl
  · simp [flipRoot, flipHead, flipBinder, List.map_map, Function.comp_def]
    rfl

private structure Related {n : ℕ} (full : Prop) (x y : Info n) : Prop where
  size : x.size = y.size
  free : x.free = y.free
  well : x.well = y.well
  sound : ∀ ρ, x.holds ρ → ¬ y.holds ρ
  complete : full → ∀ ρ, ¬ x.holds ρ → y.holds ρ

private theorem quantify_related {n : ℕ} (w : Fin n → ℕ)
    {full : Prop} {x y : Info n} (r : Related full x y) (q : Bool × Fin n) :
    Related full (quantify w q x) (quantify w (flipBinder q) y) := by
  rcases q with ⟨b, i⟩
  cases b
  · refine ⟨by simp [quantify, flipBinder, r.size],
      by simp [quantify, flipBinder, r.free], r.well, ?_, ?_⟩
    · intro ρ hx hy
      simp only [quantify, flipBinder, Bool.false_eq_true, if_false, Bool.not_false, if_true] at hx hy
      obtain ⟨k, hk⟩ := hx
      exact r.sound _ hk (hy k)
    · intro hf ρ hx
      simp only [quantify, flipBinder, Bool.false_eq_true, if_false, Bool.not_false, if_true] at hx ⊢
      exact fun k => r.complete hf _ (fun hk => hx ⟨k, hk⟩)
  · refine ⟨by simp [quantify, flipBinder, r.size],
      by simp [quantify, flipBinder, r.free], r.well, ?_, ?_⟩
    · intro ρ hx hy
      simp only [quantify, flipBinder, if_true, Bool.not_true, Bool.false_eq_true, if_false] at hx hy
      obtain ⟨k, hk⟩ := hy
      exact r.sound _ (hx k) hk
    · intro hf ρ hx
      simp only [quantify, flipBinder, if_true, Bool.not_true, Bool.false_eq_true, if_false] at hx ⊢
      push Not at hx
      obtain ⟨k, hk⟩ := hx
      exact ⟨k, r.complete hf _ hk⟩

private theorem foldr_related {n : ℕ} (w : Fin n → ℕ)
    {full : Prop} {x y : Info n} (r : Related full x y)
    (qs : List (Bool × Fin n)) :
    Related full (qs.foldr (quantify w) x)
      ((qs.map flipBinder).foldr (quantify w) y) := by
  induction qs with
  | nil => exact r
  | cons q qs ih => exact quantify_related w ih q

private noncomputable def headInfo {n h : ℕ} (w : Fin n → ℕ) : Head n (Form n h) → Info n
  | .inl a => atomInfo w a
  | .inr ⟨_, b, v⟩ => boolInfo b (fun i => info w h (v i))

private theorem head_related {n h : ℕ} (w : Fin n → ℕ)
    (a : Head n (Form n h)) :
    Related (booleanHead a) (headInfo w a) (headInfo w (flipHead a)) := by
  classical
  cases a with
  | inl a =>
    rcases a with ⟨b, s, t⟩
    refine ⟨rfl, rfl, rfl, ?_, False.elim⟩
    intro ρ
    cases b with
    | false =>
      change termValue s ρ < termValue t ρ → ¬ termValue s ρ = termValue t ρ
      exact ne_of_lt
    | true =>
      change termValue s ρ = termValue t ρ → ¬ termValue s ρ < termValue t ρ
      exact fun he => he ▸ lt_irrefl _
  | inr a =>
    rcases a with ⟨k, b, v⟩
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro ρ hx hy
      change b (fun i => decide ((info w h (v i)).holds ρ)) = true at hx
      change (!(b (fun i => decide ((info w h (v i)).holds ρ)))) = true at hy
      simp [hx] at hy
    · intro _ ρ hx
      change ¬ b (fun i => decide ((info w h (v i)).holds ρ)) = true at hx
      change (!(b (fun i => decide ((info w h (v i)).holds ρ)))) = true
      simpa using hx

private theorem root_related {n h : ℕ} (w : Fin n → ℕ) (f : Form n (h+1)) :
    Related (booleanHead f.2) (info w (h+1) f) (info w (h+1) (flipRoot f)) := by
  rcases f with ⟨qs, a⟩
  exact foldr_related w (head_related w a) qs.val

private def shortCode {α : Type} {n : ℕ} (s : Short α n) : Fin n → Option α :=
  fun i => s.val[i.val]?

private theorem shortCode_injective {α : Type} {n : ℕ} :
    Function.Injective (@shortCode α n) := by
  intro s t he
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · exact congrFun he ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by omega : s.val.length ≤ i),
      List.getElem?_eq_none (by omega : t.val.length ≤ i)]

private instance shortFinite {α : Type} [Finite α] (n : ℕ) : Finite (Short α n) :=
  Finite.of_injective shortCode shortCode_injective

private instance formFinite (n h : ℕ) : Finite (Form n h) := by
  induction h with
  | zero =>
    change Finite Empty
    infer_instance
  | succ h ih =>
    letI := ih
    change Finite (Prefix n × Head n (Form n h))
    infer_instance

private instance sideFinite {n : ℕ} (w : Fin n → ℕ) (b : Bool) : Finite (Side w b) := by
  unfold Side
  infer_instance

private theorem bounded_flip {m : ℕ} (w : Fin (m+1) → ℕ) (f : Form (m+1) (m+1)) :
    Bounded w f ↔ Bounded w (flipRoot f) := by
  have r := root_related w f
  dsimp only [Bounded]
  rw [r.size, r.free, r.well]

private def atZero {n : ℕ} (w : Fin n → ℕ) (f : Form n n) : Prop :=
  (info w n f).holds (fun _ => 0)

private theorem side_true {n : ℕ} {w : Fin n → ℕ} (f : Side w true) :
    atZero w f.val :=
  f.property.2.mpr rfl

private theorem side_false {n : ℕ} {w : Fin n → ℕ} (f : Side w false) :
    ¬ atZero w f.val :=
  fun hf => Bool.false_ne_true (f.property.2.mp hf)

private abbrev Good {m : ℕ} (w : Fin (m+1) → ℕ) :=
  {f : Side w false // atZero w (flipRoot f.val)}

private abbrev Bad {m : ℕ} (w : Fin (m+1) → ℕ) :=
  {f : Side w false // ¬ atZero w (flipRoot f.val)}

private def trueEquivGood {m : ℕ} (w : Fin (m+1) → ℕ) : Side w true ≃ Good w where
  toFun f :=
    ⟨⟨flipRoot f.val, (bounded_flip w _).mp f.property.1, by
      change atZero w (flipRoot f.val) ↔ false = true
      have hf : ¬ atZero w (flipRoot f.val) :=
        (root_related w f.val).sound _ (side_true f)
      simp [hf]⟩, by
      change atZero w (flipRoot (flipRoot f.val))
      rw [flipRoot_involutive]
      exact side_true f⟩
  invFun f :=
    ⟨flipRoot f.val.val, (bounded_flip w _).mp f.val.property.1, by
      change atZero w (flipRoot f.val.val) ↔ true = true
      simp [f.property]⟩
  left_inv f := Subtype.ext (flipRoot_involutive f.val)
  right_inv f := Subtype.ext (Subtype.ext (flipRoot_involutive f.val.val))

private theorem count_false_eq {m : ℕ} (w : Fin (m+1) → ℕ) :
    count w false = count w true + Nat.card (Bad w) := by
  classical
  have hs := Nat.card_congr (Equiv.sumCompl (fun f : Side w false => atZero w (flipRoot f.val)))
  change Nat.card (Good w ⊕ Bad w) = count w false at hs
  rw [Nat.card_sum, ← Nat.card_congr (trueEquivGood w)] at hs
  exact hs.symm

private theorem bad_root_atom {m : ℕ} {w : Fin (m+1) → ℕ} (f : Bad w) :
    ∃ a, f.val.val.2 = Sum.inl a := by
  cases he : f.val.val.2 with
  | inl a => exact ⟨a, rfl⟩
  | inr b =>
    have hb : booleanHead f.val.val.2 := by rw [he]; trivial
    exact (f.property ((root_related w f.val.val).complete hb _ (side_false f.val))).elim

private noncomputable def badToAtom {m : ℕ} {w : Fin (m+1) → ℕ} (f : Bad w) :
    Prefix (m+1) × Atom (m+1) :=
  (f.val.val.1, Classical.choose (bad_root_atom f))

private theorem badToAtom_injective {m : ℕ} (w : Fin (m+1) → ℕ) :
    Function.Injective (@badToAtom m w) := by
  intro f g he
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · have hp := congrArg (fun a : Prefix (m+1) × Atom (m+1) => a.1) he
    exact hp
  · rw [Classical.choose_spec (bad_root_atom f), Classical.choose_spec (bad_root_atom g)]
    exact congrArg Sum.inl (congrArg Prod.snd he)

private def numeralTerm (m : ℕ) (j : Fin 4) : Term (m+1) :=
  ⟨[.inr j], by simp⟩

private def falseAtom (m : ℕ) : Form (m+1) (m+1) :=
  (⟨[], by simp⟩, .inl (false, numeralTerm m 1, numeralTerm m 0))

private theorem bad_nonempty {m : ℕ} (w : Fin (m+1) → ℕ) (hm : 3 ≤ m+1) :
    Nonempty (Bad w) := by
  refine ⟨⟨⟨falseAtom m, ?_, ?_⟩, ?_⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · change (atomInfo w (false, numeralTerm m 1, numeralTerm m 0)).size ≤ m+1
      simpa [atomInfo, termCost, numeralTerm] using hm
    · change termFree (numeralTerm m 1) ∪ termFree (numeralTerm m 0) = ∅
      ext i
      simp [termFree, numeralTerm]
    · change termOK (numeralTerm m 1) ∧ termOK (numeralTerm m 0)
      constructor
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  · change (1 < 0) ↔ false = true
    simp
  · change ¬ (1 : ℕ) = 0
    simp

private theorem card_short_le {α : Type} [Finite α] (n : ℕ) :
    Nat.card (Short α n) ≤ (Nat.card α + 1)^n := by
  letI := Fintype.ofFinite α
  have hc : Nat.card (Option α) = Nat.card α + 1 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_option]
  simpa only [Nat.card_fun, Nat.card_fin, hc] using
    Nat.card_le_card_of_injective (@shortCode α n) shortCode_injective

private theorem card_bad_le {m : ℕ} (w : Fin (m+1) → ℕ) :
    Nat.card (Bad w) ≤
      (2*(m+1)+1)^(m+1) * (2 * (((m+1)+5)^(m+1) * ((m+1)+5)^(m+1))) := by
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have hp : Nat.card (Prefix (m+1)) ≤ (2*(m+1)+1)^(m+1) := by
    simpa only [Nat.card_prod, Nat.card_fin, hb] using
      (card_short_le (α := Bool × Fin (m+1)) (m+1))
  have ht : Nat.card (Term (m+1)) ≤ ((m+1)+5)^(m+1) := by
    simpa only [Nat.card_sum, Nat.card_fin] using
      (card_short_le (α := Token (m+1)) (m+1))
  calc
    _ ≤ Nat.card (Prefix (m+1) × Atom (m+1)) :=
      Nat.card_le_card_of_injective badToAtom (badToAtom_injective w)
    _ = Nat.card (Prefix (m+1)) * (2 * (Nat.card (Term (m+1)) * Nat.card (Term (m+1)))) := by
      simp only [Atom, Nat.card_prod, hb]
    _ ≤ _ := Nat.mul_le_mul hp (Nat.mul_le_mul_left 2 (Nat.mul_le_mul ht ht))

private def nullary (n h : ℕ) : Form n (h+1) :=
  (⟨[], by simp⟩, .inr ⟨0, fun _ => false, fun i => Fin.elim0 i⟩)

private def tableForm (m : ℕ) (b : Table (m+1)) : Form (m+2) (m+2) :=
  (⟨[], by simp⟩, .inr ⟨⟨m+1, by omega⟩, b, fun _ => nullary (m+2) m⟩)

private theorem tableForm_injective (m : ℕ) : Function.Injective (tableForm m) := by
  intro b c he
  let k : Fin (m+2+1) := ⟨m+1, by omega⟩
  let v : Fin k → Form (m+2) (m+1) := fun _ => nullary (m+2) m
  have hargs :
      (Sigma.mk k (b, v) : (j : Fin (m+2+1)) × Table j × (Fin j → Form (m+2) (m+1))) =
        Sigma.mk k (c, v) :=
    Sum.inr.inj (congrArg (fun f : Form (m+2) (m+2) => f.2) he)
  have hs : k = k ∧ (b, v) ≍ (c, v) := by
    rw [Sigma.mk.injEq] at hargs
    exact hargs
  have hp : (b, v) = (c, v) := eq_of_heq hs.2
  exact congrArg Prod.fst hp

private theorem tableForm_bounded {m : ℕ} (w : Fin (m+2) → ℕ) (b : Table (m+1)) :
    Bounded w (tableForm m b) := by
  have hz : (∑ i : Fin 0, (info w m (Fin.elim0 i)).size) = 0 := by
    exact Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
  simp [Bounded, tableForm, nullary, info, boolInfo]
  change 1 + (m+1) * (1 + ∑ i : Fin 0, (info w m (Fin.elim0 i)).size) ≤ m+2
  rw [hz]
  omega

private noncomputable def boundedToSum {n : ℕ} {w : Fin n → ℕ}
    (f : Form n n) (hf : Bounded w f) : Side w true ⊕ Side w false := by
  classical
  exact if ht : atZero w f then
    .inl ⟨f, hf, by change atZero w f ↔ true = true; simp [ht]⟩
  else
    .inr ⟨f, hf, by change atZero w f ↔ false = true; simp [ht]⟩

private theorem boundedToSum_val {n : ℕ} {w : Fin n → ℕ}
    (f : Form n n) (hf : Bounded w f) :
    Sum.elim Subtype.val Subtype.val (boundedToSum f hf) = f := by
  unfold boundedToSum
  split <;> rfl

private theorem total_card_lower {m : ℕ} (w : Fin (m+2) → ℕ) :
    2^(2^(m+1)) ≤ count w true + count w false := by
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have ht : Nat.card (Table (m+1)) = 2^(2^(m+1)) := by
    simp only [Table, Nat.card_fun, Nat.card_fin, hb]
  have hle := Nat.card_le_card_of_injective
    (fun b : Table (m+1) => boundedToSum (tableForm m b) (tableForm_bounded w b))
    (by
      intro b c he
      apply tableForm_injective m
      let erase : Side w true ⊕ Side w false → Form (m+2) (m+2) :=
        Sum.elim Subtype.val Subtype.val
      calc
        tableForm m b = erase (boundedToSum (tableForm m b) (tableForm_bounded w b)) :=
          (boundedToSum_val _ _).symm
        _ = erase (boundedToSum (tableForm m c) (tableForm_bounded w c)) := congrArg erase he
        _ = tableForm m c := boundedToSum_val _ _)
  rw [ht, Nat.card_sum] at hle
  exact hle

private theorem arithmetic_estimates (n : ℕ) (hn : 16 ≤ n) :
    2*n+1 ≤ 2^n ∧ n+5 ≤ 2^n ∧ 3*n*n+n+1 ≤ 2^(n-1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hh : 16 ≤ n
    · obtain ⟨ha, hb, hc⟩ := ih hh
      rw [show n.succ - 1 = (n-1)+1 by omega, pow_succ, pow_succ]
      refine ⟨by omega, by omega, ?_⟩
      nlinarith [Nat.mul_le_mul_right n hh]
    · have he : n = 15 := by omega
      subst n
      decide

private theorem arithmetic_bound (n : ℕ) (hn : 16 ≤ n) :
    2^n * ((2*n+1)^n * (2 * ((n+5)^n * (n+5)^n))) ≤ 2^(2^(n-1)) := by
  obtain ⟨ha, hb, hc⟩ := arithmetic_estimates n hn
  have hp := Nat.pow_le_pow_left ha n
  have hq := Nat.pow_le_pow_left hb n
  calc
    _ ≤ 2^n * ((2^n)^n * (2 * ((2^n)^n * (2^n)^n))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hp (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hq hq)))
    _ = 2^(3*n*n+n+1) := by
      change 2^n * ((2^n)^n * (2^1 * ((2^n)^n * (2^n)^n))) = _
      simp only [← pow_mul, ← pow_add]
      congr 1 <;> ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hc

end MO451791

open MO451791

theorem OMA.solution : type_of% @OMA.S_mo_451791.main := by
  intro n w _hw
  cases n with
  | zero =>
    letI : IsEmpty (Side w true) := ⟨fun f => f.val.elim⟩
    have ht : count w true = 0 := by
      letI := Fintype.ofFinite (Side w true)
      simp [count, Nat.card_eq_fintype_card]
    exact ⟨by simp [ht], by omega, by omega⟩
  | succ m =>
    have hcount := count_false_eq w
    refine ⟨by omega, ?_, ?_⟩
    · intro hn
      letI := bad_nonempty w hn
      have hpos : 0 < Nat.card (Bad w) := Nat.card_pos
      omega
    · intro hn
      have hd : count w false - count w true = Nat.card (Bad w) := by omega
      rw [hd]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      exact (Nat.mul_le_mul_left _ (card_bad_le w)).trans
        ((arithmetic_bound (k+2) hn).trans (total_card_lower w))
