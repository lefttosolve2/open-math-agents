import OMAStatements.S_mo_106551
import Mathlib

/-!
Source: https://mathoverflow.net/questions/106551 (Marty).
Credit: @deepqntm (statement), @para1lel (Lean reduction).
The relational form makes the two kinds of exponent outputs explicit and removes all nested
arithmetic terms. Its all/exists binders range over the same localized rationals.
-/

namespace OMA.R_mo_106551_R1

open OMA.S_mo_106551

private inductive RelFormula : ℕ → Type where
  | eq {n : ℕ} (a b : Fin n) : RelFormula n
  | lt {n : ℕ} (a b : Fin n) : RelFormula n
  | zero {n : ℕ} (a : Fin n) : RelFormula n
  | one {n : ℕ} (a : Fin n) : RelFormula n
  | add {n : ℕ} (a b c : Fin n) : RelFormula n
  | integer {n : ℕ} (a : Fin n) : RelFormula n
  | integralPower {n : ℕ} (a b : Fin n) : RelFormula n
  | fractionalPower {n : ℕ} (a b : Fin n) : RelFormula n
  | neg {n : ℕ} (φ : RelFormula n) : RelFormula n
  | conj {n : ℕ} (φ ψ : RelFormula n) : RelFormula n
  | disj {n : ℕ} (φ ψ : RelFormula n) : RelFormula n
  | all {n : ℕ} (φ : RelFormula (n + 1)) : RelFormula n
  | ex {n : ℕ} (φ : RelFormula (n + 1)) : RelFormula n

private def RelFormula.code {n : ℕ} : RelFormula n → ℕ
  | .eq a b => Nat.pair 0 (Nat.pair a.val b.val)
  | .lt a b => Nat.pair 1 (Nat.pair a.val b.val)
  | .zero a => Nat.pair 2 a.val
  | .one a => Nat.pair 3 a.val
  | .add a b c => Nat.pair 4 (Nat.pair a.val (Nat.pair b.val c.val))
  | .integer a => Nat.pair 5 a.val
  | .integralPower a b => Nat.pair 6 (Nat.pair a.val b.val)
  | .fractionalPower a b => Nat.pair 7 (Nat.pair a.val b.val)
  | .neg φ => Nat.pair 8 φ.code
  | .conj φ ψ => Nat.pair 9 (Nat.pair φ.code ψ.code)
  | .disj φ ψ => Nat.pair 10 (Nat.pair φ.code ψ.code)
  | .all φ => Nat.pair 11 φ.code
  | .ex φ => Nat.pair 12 φ.code

private def RelFormula.realize (p : ℕ) : {n : ℕ} → RelFormula n → (Fin n → ℚ) → Prop
  | _, .eq a b, v => v a = v b
  | _, .lt a b, v => v a < v b
  | _, .zero a, v => v a = 0
  | _, .one a, v => v a = 1
  | _, .add a b c, v => v a + v b = v c
  | _, .integer a, v => ∃ z : ℤ, v a = z
  | _, .integralPower a b, v => ∃ k : ℕ, v a = k ∧ v b = (p : ℚ) ^ k
  | _, .fractionalPower a b, v =>
      ∃ k : ℕ, v a = -(k + 1 : ℕ) ∧ v b = ((p : ℚ) ^ (k + 1))⁻¹
  | _, .neg φ, v => ¬ φ.realize p v
  | _, .conj φ ψ, v => φ.realize p v ∧ ψ.realize p v
  | _, .disj φ ψ, v => φ.realize p v ∨ ψ.realize p v
  | _, .all φ, v => ∀ x : ℚ, InLocalization p x → φ.realize p (Fin.snoc v x)
  | _, .ex φ, v => ∃ x : ℚ, InLocalization p x ∧ φ.realize p (Fin.snoc v x)


private theorem loc_int (p : ℕ) (a : ℤ) : InLocalization p (a : ℚ) :=
  ⟨a, 0, by simp⟩

private theorem loc_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : InLocalization p x) (hy : InLocalization p y) : InLocalization p (x + y) := by
  obtain ⟨a, j, rfl⟩ := hx
  obtain ⟨b, k, rfl⟩ := hy
  have hq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨a * (p : ℤ) ^ k + b * (p : ℤ) ^ j, j + k, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

private theorem term_realizes_local {p n : ℕ} (hp : p.Prime) (t : Term n) (v : Fin n → ℚ)
    (hv : ∀ i, InLocalization p (v i)) : InLocalization p (t.eval v) := by
  induction t with
  | var i => exact hv i
  | zero => simpa [Term.eval] using loc_int p 0
  | one => simpa [Term.eval] using loc_int p 1
  | add s t hs ht => exact loc_add hp hs ht

private theorem snoc_local {p n : ℕ} {v : Fin n → ℚ} (hv : ∀ i, InLocalization p (v i))
    {x : ℚ} (hx : InLocalization p x) (i : Fin (n + 1)) :
    InLocalization p ((Fin.snoc v x : Fin (n + 1) → ℚ) i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hv, hx]

private def termGraph {n m : ℕ} (f : Fin n → Fin m) (out : Fin m) : Term n → RelFormula m
  | .var i => .eq (f i) out
  | .zero => .zero out
  | .one => .one out
  | .add s t => .ex (.ex (.conj
      (termGraph (fun i => (f i).castSucc.castSucc) (Fin.last m).castSucc s)
      (.conj (termGraph (fun i => (f i).castSucc.castSucc) (Fin.last (m + 1)) t)
        (.add (Fin.last m).castSucc (Fin.last (m + 1)) out.castSucc.castSucc))))

private theorem termGraph_spec {p n : ℕ} (hp : p.Prime) (t : Term n) :
    ∀ {m : ℕ} (f : Fin n → Fin m) (out : Fin m) (v : Fin m → ℚ),
      (∀ i, InLocalization p (v i)) →
      ((termGraph f out t).realize p v ↔ t.eval (v ∘ f) = v out) := by
  induction t with
  | var i => intros; rfl
  | zero => intros; exact eq_comm
  | one => intros; exact eq_comm
  | add s t hs ht =>
    intro m f out v hv
    simp only [termGraph, RelFormula.realize, Term.eval]
    constructor
    · rintro ⟨x, hx, y, hy, hg, hg', hsum⟩
      have hw := snoc_local (snoc_local hv hx) hy
      have hv' : (Fin.snoc (Fin.snoc v x) y) ∘ (fun i => (f i).castSucc.castSucc) = v ∘ f := by
        funext i; simp
      have sx := (hs _ _ _ hw).mp hg
      have sy := (ht _ _ _ hw).mp hg'
      rw [hv'] at sx sy
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at sx sy hsum
      simpa only [sx, sy] using hsum
    · intro hsum
      let x := s.eval (v ∘ f)
      let y := t.eval (v ∘ f)
      have hx : InLocalization p x := term_realizes_local hp s _ (fun i => hv (f i))
      have hy : InLocalization p y := term_realizes_local hp t _ (fun i => hv (f i))
      have hw := snoc_local (snoc_local hv hx) hy
      have hv' : (Fin.snoc (Fin.snoc v x) y) ∘ (fun i => (f i).castSucc.castSucc) = v ∘ f := by
        funext i; simp
      refine ⟨x, hx, y, hy, (hs _ _ _ hw).mpr ?_, (ht _ _ _ hw).mpr ?_, ?_⟩
      · rw [hv']; simp [x]
      · rw [hv']; simp [y]
      · simpa only [Fin.snoc_castSucc, Fin.snoc_last, x, y] using hsum

private def bindOne {n : ℕ} (t : Term n) (R : Fin (n + 1) → RelFormula (n + 1)) : RelFormula n :=
  .ex (.conj (termGraph Fin.castSucc (Fin.last n) t) (R (Fin.last n)))

private def bindTwo {n : ℕ} (s t : Term n)
    (R : Fin (n + 1 + 1) → Fin (n + 1 + 1) → RelFormula (n + 1 + 1)) : RelFormula n :=
  .ex (.ex (.conj
    (termGraph (fun i => i.castSucc.castSucc) (Fin.last n).castSucc s)
    (.conj (termGraph (fun i => i.castSucc.castSucc) (Fin.last (n + 1)) t)
      (R (Fin.last n).castSucc (Fin.last (n + 1))))))

private theorem bindOne_spec {p n : ℕ} (hp : p.Prime) (t : Term n)
    (R : Fin (n + 1) → RelFormula (n + 1)) (v : Fin n → ℚ) (hv : ∀ i, InLocalization p (v i)) :
    (bindOne t R).realize p v ↔ (R (Fin.last n)).realize p (Fin.snoc v (t.eval v)) := by
  have he (x : ℚ) (hx : InLocalization p x) :
      (termGraph Fin.castSucc (Fin.last n) t).realize p (Fin.snoc v x) ↔ t.eval v = x := by
    rw [termGraph_spec hp t _ _ _ (snoc_local hv hx), Fin.snoc_comp_castSucc, Fin.snoc_last]
  simp only [bindOne, RelFormula.realize]
  constructor
  · rintro ⟨x, hx, h, hr⟩
    rwa [← (he x hx).mp h] at hr
  · intro h
    have hx := term_realizes_local hp t v hv
    exact ⟨_, hx, (he _ hx).mpr rfl, h⟩

private theorem bindTwo_spec {p n : ℕ} (hp : p.Prime) (s t : Term n)
    (R : Fin (n + 1 + 1) → Fin (n + 1 + 1) → RelFormula (n + 1 + 1))
    (v : Fin n → ℚ) (hv : ∀ i, InLocalization p (v i)) :
    (bindTwo s t R).realize p v ↔ (R (Fin.last n).castSucc (Fin.last (n + 1))).realize p
      (Fin.snoc (Fin.snoc v (s.eval v)) (t.eval v)) := by
  have he (x y : ℚ) (hx : InLocalization p x) (hy : InLocalization p y) :
      ((termGraph (fun i => i.castSucc.castSucc) (Fin.last n).castSucc s).realize p
          (Fin.snoc (Fin.snoc v x) y) ↔ s.eval v = x) ∧
      ((termGraph (fun i => i.castSucc.castSucc) (Fin.last (n + 1)) t).realize p
          (Fin.snoc (Fin.snoc v x) y) ↔ t.eval v = y) := by
    have hc : Fin.snoc (Fin.snoc v x) y ∘ (fun i : Fin n => i.castSucc.castSucc) = v := by
      funext i; simp
    have hw := snoc_local (snoc_local hv hx) hy
    rw [termGraph_spec hp s _ _ _ hw, termGraph_spec hp t _ _ _ hw, hc]
    simp
  simp only [bindTwo, RelFormula.realize]
  constructor
  · rintro ⟨x, hx, y, hy, hs, ht, h⟩
    rwa [← (he x y hx hy).1.mp hs, ← (he x y hx hy).2.mp ht] at h
  · intro h
    have hx := term_realizes_local hp s v hv
    have hy := term_realizes_local hp t v hv
    exact ⟨_, hx, _, hy, (he _ _ hx hy).1.mpr rfl, (he _ _ hx hy).2.mpr rfl, h⟩

private theorem power_cases (p : ℕ) (x y : ℚ) :
    (∃ z : ℤ, x = z ∧ y = (p : ℚ) ^ z) ↔
      (∃ k : ℕ, x = k ∧ y = (p : ℚ) ^ k) ∨
      (∃ k : ℕ, x = -(k + 1 : ℕ) ∧ y = ((p : ℚ) ^ (k + 1))⁻¹) := by
  constructor
  · rintro ⟨z, hx, hy⟩
    cases z with
    | ofNat k => exact Or.inl ⟨k, by simpa using hx, by simpa using hy⟩
    | negSucc k => exact Or.inr ⟨k, by simpa [Int.negSucc_eq] using hx, by simpa [zpow_negSucc] using hy⟩
  · rintro (⟨k, hx, hy⟩ | ⟨k, hx, hy⟩)
    · exact ⟨Int.ofNat k, by simpa using hx, by simpa using hy⟩
    · exact ⟨Int.negSucc k, by simpa [Int.negSucc_eq] using hx, by simpa [zpow_negSucc] using hy⟩

private def compile : {n : ℕ} → Formula n → RelFormula n
  | _, .eq s t => bindTwo s t .eq
  | _, .lt s t => bindTwo s t .lt
  | _, .isInteger t => bindOne t .integer
  | _, .powerGraph s t => bindTwo s t fun a b => .disj (.integralPower a b) (.fractionalPower a b)
  | _, .neg φ => .neg (compile φ)
  | _, .conj φ ψ => .conj (compile φ) (compile ψ)
  | _, .all φ => .all (compile φ)

private theorem compile_spec {p : ℕ} (hp : p.Prime) {n : ℕ} (φ : Formula n)
    (v : Fin n → ℚ) (hv : ∀ i, InLocalization p (v i)) :
    (compile φ).realize p v ↔ φ.realize p v := by
  induction φ with
  | eq s t => simp [compile, bindTwo_spec hp s t _ v hv, RelFormula.realize, Formula.realize]
  | lt s t => simp [compile, bindTwo_spec hp s t _ v hv, RelFormula.realize, Formula.realize]
  | isInteger t => simp [compile, bindOne_spec hp t _ v hv, RelFormula.realize, Formula.realize]
  | powerGraph s t =>
    simp only [compile, bindTwo_spec hp s t _ v hv, RelFormula.realize, Formula.realize,
      Fin.snoc_castSucc, Fin.snoc_last]
    exact (power_cases p _ _).symm
  | neg φ ih => exact not_congr (ih v hv)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ v hv) (ihψ v hv)
  | all φ ih =>
    change (∀ x : ℚ, InLocalization p x → (compile φ).realize p (Fin.snoc v x)) ↔ _
    exact forall_congr' fun x => forall_congr' fun hx => ih _ (snoc_local hv hx)

private abbrev Parts := ℤ × ℚ

private def separated (p : ℕ) (a : Parts) : Prop :=
  0 ≤ a.2 ∧ a.2 < 1 ∧ InLocalization p a.2

private def joinParts (a : Parts) : ℚ := (a.1 : ℚ) + a.2

private def splitParts (x : ℚ) : Parts := (⌊x⌋, Int.fract x)

private theorem join_split (x : ℚ) : joinParts (splitParts x) = x := Int.floor_add_fract x

private theorem split_join {a : Parts} (ha0 : 0 ≤ a.2) (ha1 : a.2 < 1) :
    splitParts (joinParts a) = a := by
  have hf : ⌊joinParts a⌋ = a.1 := Int.floor_eq_iff.mpr ⟨by unfold joinParts; linarith,
    by unfold joinParts; linarith⟩
  apply Prod.ext hf
  change joinParts a - (⌊joinParts a⌋ : ℚ) = a.2
  rw [hf]
  unfold joinParts
  ring

private theorem split_separated {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : InLocalization p x) :
    separated p (splitParts x) := by
  refine ⟨Int.fract_nonneg x, Int.fract_lt_one x, ?_⟩
  simpa [splitParts, Int.fract, sub_eq_add_neg] using loc_add hp hx (loc_int p (-⌊x⌋))

private theorem join_local {p : ℕ} (hp : p.Prime) {a : Parts} (ha : separated p a) :
    InLocalization p (joinParts a) := loc_add hp (loc_int p a.1) ha.2.2

private def splitAdd (a b c : Parts) : Prop :=
  (a.1 + b.1 = c.1 ∧ a.2 + b.2 = c.2) ∨
    (a.1 + b.1 + 1 = c.1 ∧ a.2 + b.2 = c.2 + 1)

private theorem splitAdd_spec {p : ℕ} {a b c : Parts} (ha : separated p a) (hb : separated p b)
    (hc : separated p c) : splitAdd a b c ↔ joinParts a + joinParts b = joinParts c := by
  have castEq (i : ℤ) (hi : a.1 + b.1 + i = c.1) :
      (a.1 : ℚ) + (b.1 : ℚ) + (i : ℚ) = (c.1 : ℚ) := by exact_mod_cast hi
  constructor
  · rintro (⟨hi, hf⟩ | ⟨hi, hf⟩)
    · unfold joinParts
      have h := castEq 0 (by simpa using hi)
      norm_num at h
      linarith
    · unfold joinParts
      have h := castEq 1 hi
      norm_num at h
      linarith
  · intro hs
    have hcarry : ((c.1 - a.1 - b.1 : ℤ) : ℚ) = a.2 + b.2 - c.2 := by
      push_cast
      unfold joinParts at hs
      linarith
    have hlo : -1 < c.1 - a.1 - b.1 := by
      exact_mod_cast (show (-1 : ℚ) < ((c.1 - a.1 - b.1 : ℤ) : ℚ) by
        rw [hcarry]; linarith [ha.1, hb.1, hc.2.1])
    have hhi : c.1 - a.1 - b.1 < 2 := by
      exact_mod_cast (show ((c.1 - a.1 - b.1 : ℤ) : ℚ) < 2 by
        rw [hcarry]; linarith [ha.2.1, hb.2.1, hc.1])
    have he : c.1 - a.1 - b.1 = 0 ∨ c.1 - a.1 - b.1 = 1 := by omega
    rcases he with he | he
    · left
      refine ⟨by omega, ?_⟩
      rw [he] at hcarry
      norm_num at hcarry
      linarith
    · right
      refine ⟨by omega, ?_⟩
      rw [he] at hcarry
      norm_num at hcarry
      linarith

private theorem splitLt_spec {p : ℕ} {a b : Parts} (ha : separated p a) (hb : separated p b) :
    (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2) ↔ joinParts a < joinParts b := by
  have hstep {i j : ℤ} (h : i < j) : (i : ℚ) + 1 ≤ j := by
    exact_mod_cast (show i + 1 ≤ j by omega)
  unfold joinParts
  constructor
  · rintro (h | ⟨he, h⟩)
    · linarith [hstep h, ha.2.1, hb.1]
    · rw [he]; linarith
  · intro h
    rcases lt_trichotomy a.1 b.1 with hi | he | hi
    · exact Or.inl hi
    · right; refine ⟨he, ?_⟩; rw [he] at h; linarith
    · linarith [hstep hi, hb.2.1, ha.1]

private theorem join_eq_int {p : ℕ} {a : Parts} (ha : separated p a) (i : ℤ) :
    joinParts a = i ↔ a.1 = i ∧ a.2 = 0 := by
  constructor
  · intro h
    have he := (split_join ha.1 ha.2.1).symm.trans (congrArg splitParts h)
    have hcast : splitParts (i : ℚ) = (i, 0) := by simp [splitParts]
    exact Prod.ext_iff.mp (he.trans hcast)
  · rintro ⟨hi, hf⟩
    simp [joinParts, hi, hf]

private theorem split_lt_one {x : ℚ} (hx : 0 ≤ x) (hx' : x < 1) : splitParts x = (0, x) := by
  have hf : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using And.intro hx hx')
  simp [splitParts, Int.fract, hf]

private def RelFormula.splitRealize (p : ℕ) : {n : ℕ} → RelFormula n → (Fin n → Parts) → Prop
  | _, .eq a b, v => v a = v b
  | _, .lt a b, v => (v a).1 < (v b).1 ∨ (v a).1 = (v b).1 ∧ (v a).2 < (v b).2
  | _, .zero a, v => (v a).1 = 0 ∧ (v a).2 = 0
  | _, .one a, v => (v a).1 = 1 ∧ (v a).2 = 0
  | _, .add a b c, v => splitAdd (v a) (v b) (v c)
  | _, .integer a, v => (v a).2 = 0
  | _, .integralPower a b, v =>
      ∃ k : ℕ, (v a).1 = k ∧ (v a).2 = 0 ∧ (v b).1 = (p : ℤ) ^ k ∧ (v b).2 = 0
  | _, .fractionalPower a b, v =>
      ∃ k : ℕ, (v a).1 = -(k + 1 : ℕ) ∧ (v a).2 = 0 ∧
        (v b).1 = 0 ∧ (v b).2 = ((p : ℚ) ^ (k + 1))⁻¹
  | _, .neg φ, v => ¬ φ.splitRealize p v
  | _, .conj φ ψ, v => φ.splitRealize p v ∧ ψ.splitRealize p v
  | _, .disj φ ψ, v => φ.splitRealize p v ∨ ψ.splitRealize p v
  | _, .all φ, v => ∀ a : Parts, separated p a → φ.splitRealize p (Fin.snoc v a)
  | _, .ex φ, v => ∃ a : Parts, separated p a ∧ φ.splitRealize p (Fin.snoc v a)

private theorem split_spec {p : ℕ} (hp : p.Prime) {n : ℕ} (φ : RelFormula n) (v : Fin n → Parts)
    (hv : ∀ i, separated p (v i)) : φ.splitRealize p v ↔ φ.realize p (joinParts ∘ v) := by
  have hsnoc {m : ℕ} (w : Fin m → Parts) (a : Parts) :
      joinParts ∘ Fin.snoc w a = Fin.snoc (joinParts ∘ w) (joinParts a) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hclosed {m : ℕ} {w : Fin m → Parts} (hw : ∀ i, separated p (w i)) {a : Parts}
      (ha : separated p a) (i : Fin (m + 1)) :
      separated p ((Fin.snoc w a : Fin (m + 1) → Parts) i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hw, ha]
  induction φ with
  | eq a b =>
    change v a = v b ↔ joinParts (v a) = joinParts (v b)
    constructor
    · exact congrArg joinParts
    · intro h
      simpa only [split_join (hv a).1 (hv a).2.1, split_join (hv b).1 (hv b).2.1]
        using congrArg splitParts h
  | lt a b => exact splitLt_spec (hv a) (hv b)
  | zero a => simpa [RelFormula.splitRealize, RelFormula.realize] using (join_eq_int (hv a) 0).symm
  | one a => simpa [RelFormula.splitRealize, RelFormula.realize] using (join_eq_int (hv a) 1).symm
  | add a b c => exact splitAdd_spec (hv a) (hv b) (hv c)
  | integer a =>
    change (v a).2 = 0 ↔ ∃ i : ℤ, joinParts (v a) = i
    simp_rw [join_eq_int (hv a)]
    simp
  | integralPower a b =>
    simp only [RelFormula.splitRealize, RelFormula.realize, Function.comp_apply]
    apply exists_congr
    intro k
    rw [show (k : ℚ) = ((k : ℤ) : ℚ) by norm_cast,
      show (p : ℚ) ^ k = (((p : ℤ) ^ k : ℤ) : ℚ) by norm_cast,
      join_eq_int (hv a), join_eq_int (hv b), and_assoc]
  | fractionalPower a b =>
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    simp only [RelFormula.splitRealize, RelFormula.realize, Function.comp_apply]
    apply exists_congr
    intro k
    have hpow : (1 : ℚ) < (p : ℚ) ^ (k + 1) := one_lt_pow₀ hp' (by omega)
    have hlt : (((p : ℚ) ^ (k + 1))⁻¹) < 1 := inv_lt_one_of_one_lt₀ hpow
    have hnonneg : 0 ≤ (((p : ℚ) ^ (k + 1))⁻¹) := inv_nonneg.mpr (by linarith)
    have hfr : joinParts (v b) = ((p : ℚ) ^ (k + 1))⁻¹ ↔
        (v b).1 = 0 ∧ (v b).2 = ((p : ℚ) ^ (k + 1))⁻¹ := by
      constructor
      · intro h
        have h' := congrArg splitParts h
        rw [split_join (hv b).1 (hv b).2.1, split_lt_one hnonneg hlt, Prod.ext_iff] at h'
        exact h'
      · rintro ⟨hi, hf⟩; simp [joinParts, hi, hf]
    rw [show (-(k + 1 : ℕ) : ℚ) = ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) by norm_cast,
      join_eq_int (hv a), hfr, and_assoc]
  | neg φ ih => exact not_congr (ih v hv)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ v hv) (ihψ v hv)
  | disj φ ψ ihφ ihψ => exact or_congr (ihφ v hv) (ihψ v hv)
  | all φ ih =>
    simp only [RelFormula.splitRealize, RelFormula.realize]
    constructor
    · intro h x hx
      have ha := split_separated hp hx
      have h' := (ih _ (hclosed hv ha)).mp (h (splitParts x) ha)
      rwa [hsnoc, join_split] at h'
    · intro h a ha
      apply (ih _ (hclosed hv ha)).mpr
      rw [hsnoc]
      exact h _ (join_local hp ha)
  | ex φ ih =>
    simp only [RelFormula.splitRealize, RelFormula.realize]
    constructor
    · rintro ⟨a, ha, h⟩
      refine ⟨joinParts a, join_local hp ha, ?_⟩
      rw [← hsnoc]
      exact (ih _ (hclosed hv ha)).mp h
    · rintro ⟨x, hx, h⟩
      have ha := split_separated hp hx
      refine ⟨splitParts x, ha, (ih _ (hclosed hv ha)).mpr ?_⟩
      rwa [hsnoc, join_split]

/-- Decide relational sentences in the integer and fractional product, using an explicit
one-bit carry and separate integral and fractional power-output relations. -/
def H1 : Prop := ∀ p : ℕ, p.Prime →
  ∃ decideRelation : ℕ → Bool, Computable decideRelation ∧
    ∀ φ : RelFormula 0, decideRelation φ.code = true ↔ φ.splitRealize p Fin.elim0

/-- Compute the change of Gödel codes that replaces terms by existentially bound witnesses. -/
def H2 : Prop := ∃ translate : ℕ → ℕ, Computable translate ∧
  ∀ φ : Formula 0, translate φ.code = (compile φ).code

theorem main : H1 → H2 → type_of% @OMA.S_mo_106551.main := by
  intro h1 h2 p hp
  obtain ⟨decideRelation, hd, hs⟩ := h1 p hp
  obtain ⟨translate, ht, hcode⟩ := h2
  refine ⟨decideRelation ∘ translate, hd.comp ht, fun φ => ?_⟩
  rw [Function.comp_apply, hcode, hs]
  have hEmpty : joinParts ∘ (Fin.elim0 : Fin 0 → Parts) = (Fin.elim0 : Fin 0 → ℚ) := by
    funext i; exact i.elim0
  rw [← hEmpty]
  exact (split_spec hp (compile φ) Fin.elim0 (fun i => i.elim0)).trans
    (compile_spec hp φ _ (fun i => i.elim0))

end OMA.R_mo_106551_R1
