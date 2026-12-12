import OMAStatements.S_mo_176316
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace OMA.P_mo_176316
open OMA.S_mo_176316

abbrev V := Fin 3 → ZMod 3

def Qv (u v : V) : V := if u + v ≠ 0 then normalizeVec (u + v) else u
def Rv (u v : V) : V := if u - v ≠ 0 then normalizeVec (u - v) else v
def sw (a b w : V) : V := if w = a then b else if w = b then a else w
def mv (u v w : V) : V := if u = v then w else sw u v (sw (Qv u v) (Rv u v) w)
def Lv (u v : V) : V := if cross3 u v ≠ 0 then normalizeVec (cross3 u v) else u
def inc (u v : V) : Prop := ∑ k : Fin 3, u k * v k = 0
instance instDecInc (u v : V) : Decidable (inc u v) := inferInstanceAs (Decidable (∑ k : Fin 3, u k * v k = 0))

def P3 (u v w : V) : Prop :=
    (u ≠ v → inc u (Lv u v) ∧ inc v (Lv u v) ∧ (inc u w → inc v w → w = Lv u v)) ∧
    mv u v (mv u v w) = w ∧ mv u v w = mv v u w ∧ mv u v u = v ∧
    (u ≠ v → Qv u v ≠ Rv u v ∧ (inc w (Lv u v) → mv u v w ≠ w) ∧ (¬ inc w (Lv u v) → mv u v w = w))

instance instDecP3 (u v w : V) : Decidable (P3 u v w) := by unfold P3; infer_instance

theorem V4 : ∀ a b c : ZMod 3, isNormalized ![a,b,c] → ∀ d e f : ZMod 3, isNormalized ![d,e,f] →
    ∀ g h i : ZMod 3, isNormalized ![g,h,i] → P3 ![a,b,c] ![d,e,f] ![g,h,i] := by
  decide +kernel

def Q7 (u v t : V) : Prop :=
    u ≠ v → u ≠ t → v ≠ t → inc t (Lv u v) →
      ∀ j k l : ZMod 3, isNormalized ![j,k,l] → mv v t (mv u v ![j,k,l]) = mv u t ![j,k,l]

instance instDecQ7 (u v t : V) : Decidable (Q7 u v t) := by unfold Q7; infer_instance

theorem V7 : ∀ a b c : ZMod 3, isNormalized ![a,b,c] → ∀ d e f : ZMod 3, isNormalized ![d,e,f] →
    ∀ g h i : ZMod 3, isNormalized ![g,h,i] → Q7 ![a,b,c] ![d,e,f] ![g,h,i] := by
  decide +kernel

def PA (a b c : ZMod 3) : Prop :=
  (![a,b,c] ≠ 0 → ∃ k : ZMod 3, k ≠ 0 ∧ normalizeVec ![a,b,c] = k • ![a,b,c]) ∧
  (∀ k : ZMod 3, k ≠ 0 → normalizeVec (k • ![a,b,c]) = normalizeVec ![a,b,c]) ∧
  (isNormalized ![a,b,c] → normalizeVec ![a,b,c] = ![a,b,c] ∧ ![a,b,c] ≠ 0)

instance instDecPA (a b c : ZMod 3) : Decidable (PA a b c) := by unfold PA; infer_instance

theorem VA : ∀ a b c : ZMod 3, PA a b c := by decide +kernel

def PE (u v : V) : Prop :=
  u ≠ v → ∀ α β : ZMod 3, α ≠ 0 → β ≠ 0 → α • u + β • v ≠ 0 ∧ α • u - β • v ≠ 0

instance instDecPE (u v : V) : Decidable (PE u v) := by unfold PE; infer_instance

theorem VE : ∀ a b c : ZMod 3, isNormalized ![a,b,c] → ∀ d e f : ZMod 3, isNormalized ![d,e,f] →
    PE ![a,b,c] ![d,e,f] := by decide +kernel

def PK (X Y : V) : Prop :=
  ∀ α β : ZMod 3, α ≠ 0 → β ≠ 0 →
    (normalizeVec (α • X + β • Y) = normalizeVec (X + Y) ∧
      normalizeVec (α • X - β • Y) = normalizeVec (X - Y)) ∨
    (normalizeVec (α • X + β • Y) = normalizeVec (X - Y) ∧
      normalizeVec (α • X - β • Y) = normalizeVec (X + Y))

instance instDecPK (X Y : V) : Decidable (PK X Y) := by unfold PK; infer_instance

theorem VK : ∀ a b c d e f : ZMod 3, PK ![a,b,c] ![d,e,f] := by decide +kernel

lemma eta3 (u : V) : ![u 0, u 1, u 2] = u := by
  ext i; fin_cases i <;> rfl

lemma pext {p q : PG23Point} : p = q ↔ p.vec = q.vec := by
  cases p; cases q; simp only [PG23Point.mk.injEq]

lemma normN (p : PG23Point) : isNormalized ![p.vec 0, p.vec 1, p.vec 2] := by
  rw [eta3]; exact p.norm

lemma p3 (p q x : PG23Point) : P3 p.vec q.vec x.vec := by
  have := V4 _ _ _ (normN p) _ _ _ (normN q) _ _ _ (normN x)
  simpa only [eta3] using this

lemma q7 (p q t x : PG23Point) (h1 : p.vec ≠ q.vec) (h2 : p.vec ≠ t.vec) (h3 : q.vec ≠ t.vec)
    (h4 : inc t.vec (Lv p.vec q.vec)) : mv q.vec t.vec (mv p.vec q.vec x.vec) = mv p.vec t.vec x.vec := by
  have := V7 _ _ _ (normN p) _ _ _ (normN q) _ _ _ (normN t)
  simp only [Q7, eta3] at this
  have := this h1 h2 h3 h4 _ _ _ (normN x)
  simpa only [eta3] using this

lemma NA (w : V) (hw : w ≠ 0) : ∃ k : ZMod 3, k ≠ 0 ∧ normalizeVec w = k • w := by
  have := (VA (w 0) (w 1) (w 2)).1
  simp only [eta3] at this
  exact this hw

lemma NB (k : ZMod 3) (hk : k ≠ 0) (w : V) : normalizeVec (k • w) = normalizeVec w := by
  have := (VA (w 0) (w 1) (w 2)).2.1 k hk
  simpa only [eta3] using this

lemma NC (p : PG23Point) : normalizeVec p.vec = p.vec ∧ p.vec ≠ 0 := by
  have := (VA (p.vec 0) (p.vec 1) (p.vec 2)).2.2 (normN p)
  simpa only [eta3] using this

lemma NE (p q : PG23Point) (h : p.vec ≠ q.vec) (α β : ZMod 3) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α • p.vec + β • q.vec ≠ 0 ∧ α • p.vec - β • q.vec ≠ 0 := by
  have := VE _ _ _ (normN p) _ _ _ (normN q)
  simp only [PE, eta3] at this
  exact this h α β hα hβ

lemma NK (X Y : V) : PK X Y := by
  have := VK (X 0) (X 1) (X 2) (Y 0) (Y 1) (Y 2)
  simpa only [eta3] using this

lemma swap_vec (a b z : PG23Point) : (Equiv.swap a b z).vec = sw a.vec b.vec z.vec := by
  unfold sw
  by_cases h1 : z = a
  · subst h1; simp
  · have h1' : z.vec ≠ a.vec := fun e => h1 (pext.mpr e)
    rw [if_neg h1']
    by_cases h2 : z = b
    · subst h2; simp
    · have h2' : z.vec ≠ b.vec := fun e => h2 (pext.mpr e)
      rw [if_neg h2', Equiv.swap_apply_of_ne_of_ne h1 h2]

def qpt (p₀ p : PG23Point) : PG23Point :=
  if hq : p₀.vec + p.vec ≠ 0 then mkPoint (p₀.vec + p.vec) hq else p₀
def rpt (p₀ p : PG23Point) : PG23Point :=
  if hr : p₀.vec - p.vec ≠ 0 then mkPoint (p₀.vec - p.vec) hr else p

lemma qpt_vec (p₀ p : PG23Point) : (qpt p₀ p).vec = Qv p₀.vec p.vec := by
  unfold qpt Qv; split_ifs <;> rfl
lemma rpt_vec (p₀ p : PG23Point) : (rpt p₀ p).vec = Rv p₀.vec p.vec := by
  unfold rpt Rv; split_ifs <;> rfl

lemma move_eq (p₀ p : PG23Point) (h : p₀ ≠ p) :
    conwayMove p₀ p = Equiv.swap p₀ p * Equiv.swap (qpt p₀ p) (rpt p₀ p) := by
  unfold conwayMove; rw [dif_pos h]; rfl

lemma move_self (p : PG23Point) : conwayMove p p = 1 := by
  unfold conwayMove; simp

lemma move_vec (p q x : PG23Point) : (conwayMove p q x).vec = mv p.vec q.vec x.vec := by
  unfold mv
  by_cases h : p = q
  · subst h; simp [move_self]
  · have h' : p.vec ≠ q.vec := fun e => h (pext.mpr e)
    rw [move_eq p q h, if_neg h', Equiv.Perm.mul_apply, swap_vec, swap_vec, qpt_vec, rpt_vec]

lemma line_vec (p q : PG23Point) : (lineThrough p q).vec = Lv p.vec q.vec := by
  unfold lineThrough Lv; split_ifs <;> rfl

lemma inc_comm (u v : V) : inc u v ↔ inc v u := by
  unfold inc; simp only [mul_comm]

lemma move_sign (p q : PG23Point) : Equiv.Perm.sign (conwayMove p q) = 1 := by
  by_cases h : p = q
  · subst h; simp [move_self]
  · have h' : p.vec ≠ q.vec := fun e => h (pext.mpr e)
    have hqr : qpt p q ≠ rpt p q := by
      intro e
      have := congrArg PG23Point.vec e
      rw [qpt_vec, rpt_vec] at this
      exact ((p3 p q p).2.2.2.2 h').1 this
    rw [move_eq p q h, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h, Equiv.Perm.sign_swap hqr]
    rfl

lemma move_apply_self (p q : PG23Point) : conwayMove p q p = q := by
  rw [pext, move_vec]; exact (p3 p q p).2.2.2.1

lemma walk_sign : ∀ (w : List PG23Point) (p₀ : PG23Point), Equiv.Perm.sign (walkPerm p₀ w) = 1
  | [], p₀ => by simp [walkPerm]
  | p₁ :: rest, p₀ => by
    rw [walkPerm, Equiv.Perm.sign_mul, walk_sign rest p₁, move_sign p₀ p₁]; rfl

lemma walk_pos : ∀ (w : List PG23Point) (p₀ : PG23Point),
    walkPerm p₀ w p₀ = (p₀ :: w).getLast (List.cons_ne_nil _ _)
  | [], p₀ => by simp [walkPerm]
  | p₁ :: rest, p₀ => by
    rw [walkPerm, Equiv.Perm.mul_apply, move_apply_self, walk_pos rest p₁, List.getLast_cons_cons]

lemma inj_swap {α : Type*} [DecidableEq α] (f : α → α) (hf : Function.Injective f) (a b z : α) :
    f (Equiv.swap a b z) = Equiv.swap (f a) (f b) (f z) := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [hf.eq_iff]
  split_ifs <;> rfl

lemma phiN (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (w : V) (hw : w ≠ 0) :
    normalizeVec (M.mulVec (normalizeVec w)) = normalizeVec (M.mulVec w) := by
  obtain ⟨γ, hγ, h⟩ := NA w hw
  rw [h, Matrix.mulVec_smul, NB γ hγ]

section GL
variable (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (hM : IsUnit M.det)
include hM

lemma mv_inj : Function.Injective M.mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).mpr hM)

lemma mv_ne (w : V) (hw : w ≠ 0) : M.mulVec w ≠ 0 := by
  intro e
  exact hw (mv_inj M hM (e.trans (Matrix.mulVec_zero M).symm))

lemma act_vec (p : PG23Point) : (projActFun M p).vec = normalizeVec (M.mulVec p.vec) := by
  unfold projActFun; rw [dif_pos (mv_ne M hM _ (NC p).2)]; rfl

lemma act_inj : Function.Injective (projActFun M) := by
  intro p q e
  have e' := congrArg PG23Point.vec e
  rw [act_vec M hM, act_vec M hM] at e'
  obtain ⟨α, hα, h1⟩ := NA _ (mv_ne M hM _ (NC p).2)
  obtain ⟨β, hβ, h2⟩ := NA _ (mv_ne M hM _ (NC q).2)
  rw [h1, h2, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul] at e'
  have e2 := congrArg normalizeVec (mv_inj M hM e')
  rw [NB α hα, NB β hβ, (NC p).1, (NC q).1] at e2
  exact pext.mpr e2

lemma keyK (p₀ p : PG23Point) (h : p₀ ≠ p) :
    (projActFun M (qpt p₀ p) = qpt (projActFun M p₀) (projActFun M p) ∧
      projActFun M (rpt p₀ p) = rpt (projActFun M p₀) (projActFun M p)) ∨
    (projActFun M (qpt p₀ p) = rpt (projActFun M p₀) (projActFun M p) ∧
      projActFun M (rpt p₀ p) = qpt (projActFun M p₀) (projActFun M p)) := by
  have h' : p₀.vec ≠ p.vec := fun e => h (pext.mpr e)
  have hs := NE p₀ p h' 1 1 one_ne_zero one_ne_zero
  have hd := NE p₀ p h' 1 1 one_ne_zero one_ne_zero
  simp only [one_smul] at hs hd
  obtain ⟨α, hα, hu⟩ := NA _ (mv_ne M hM _ (NC p₀).2)
  obtain ⟨β, hβ, hv⟩ := NA _ (mv_ne M hM _ (NC p).2)
  have hQ : (projActFun M (qpt p₀ p)).vec = normalizeVec (M.mulVec p₀.vec + M.mulVec p.vec) := by
    rw [act_vec M hM, qpt_vec, Qv, if_pos hs.1, phiN M _ hs.1, Matrix.mulVec_add]
  have hR : (projActFun M (rpt p₀ p)).vec = normalizeVec (M.mulVec p₀.vec - M.mulVec p.vec) := by
    rw [act_vec M hM, rpt_vec, Rv, if_pos hd.2, phiN M _ hd.2, Matrix.mulVec_sub]
  have hne := NE p₀ p h' α β hα hβ
  have hQ' : (qpt (projActFun M p₀) (projActFun M p)).vec =
      normalizeVec (α • M.mulVec p₀.vec + β • M.mulVec p.vec) := by
    rw [qpt_vec, act_vec M hM, act_vec M hM, hu, hv, Qv, if_pos]
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    exact mv_ne M hM _ hne.1
  have hR' : (rpt (projActFun M p₀) (projActFun M p)).vec =
      normalizeVec (α • M.mulVec p₀.vec - β • M.mulVec p.vec) := by
    rw [rpt_vec, act_vec M hM, act_vec M hM, hu, hv, Rv, if_pos]
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    exact mv_ne M hM _ hne.2
  simp only [pext, hQ, hR, hQ', hR']
  rcases NK (M.mulVec p₀.vec) (M.mulVec p.vec) α β hα hβ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; exact ⟨e1.symm, e2.symm⟩
  · right; exact ⟨e2.symm, e1.symm⟩

end GL

end OMA.P_mo_176316

open OMA.P_mo_176316 OMA.S_mo_176316 in
/-- Reduce everything to statements about normalized vectors in 𝔽₃³ checked by `decide +kernel`;
GL₃ equivariance via injectivity and the {q,r} pair being preserved up to order. -/
theorem OMA.solution : type_of% @OMA.S_mo_176316.main := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    have h' : p.vec ≠ q.vec := fun e => hpq (pext.mpr e)
    obtain ⟨a1, a2, a3⟩ := (p3 p q p).1 h'
    refine ⟨?_, ?_, fun l h1 h2 => ?_⟩
    · show inc _ _; rw [line_vec]; exact a1
    · show inc _ _; rw [line_vec]; exact a2
    · have := ((p3 p q l).1 h').2.2 h1 h2
      rw [pext, line_vec]; exact this
  · intro l₁ l₂ hl
    have h' : l₁.vec ≠ l₂.vec := fun e => hl (pext.mpr e)
    obtain ⟨a1, a2, _⟩ := (p3 l₁ l₂ l₁).1 h'
    refine ⟨lineThrough l₁ l₂, ⟨?_, ?_⟩, ?_⟩
    · show inc _ _; rw [line_vec, inc_comm]; exact a1
    · show inc _ _; rw [line_vec, inc_comm]; exact a2
    · rintro y ⟨h1, h2⟩
      have := ((p3 l₁ l₂ y).1 h').2.2 ((inc_comm _ _).mp h1) ((inc_comm _ _).mp h2)
      rw [pext, line_vec]; exact this
  · intro p₀ p h
    have h' : p₀.vec ≠ p.vec := fun e => h (pext.mpr e)
    refine ⟨?_, ?_, move_apply_self p₀ p, ?_, move_sign p₀ p, ?_, ?_⟩
    · ext1 x
      rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, pext, move_vec, move_vec]
      exact (p3 p₀ p x).2.1
    · ext1 x
      rw [pext, move_vec, move_vec]
      exact (p3 p₀ p x).2.2.1
    · rw [pext, move_vec, (p3 p₀ p p).2.2.1]
      exact (p3 p p₀ p).2.2.2.1
    · intro x hx e
      have := congrArg PG23Point.vec e
      rw [move_vec] at this
      have hx' : inc x.vec (Lv p₀.vec p.vec) := by rw [← line_vec]; exact hx
      exact ((p3 p₀ p x).2.2.2.2 h').2.1 hx' this
    · intro x hx
      have hx' : ¬ inc x.vec (Lv p₀.vec p.vec) := by rw [← line_vec]; exact hx
      rw [pext, move_vec]
      exact ((p3 p₀ p x).2.2.2.2 h').2.2 hx'
  · intro l p₀ p q h1 h2 h3 i1 i2 i3
    have h1' : p₀.vec ≠ p.vec := fun e => h1 (pext.mpr e)
    have h2' : p₀.vec ≠ q.vec := fun e => h2 (pext.mpr e)
    have h3' : p.vec ≠ q.vec := fun e => h3 (pext.mpr e)
    have hl : l.vec = Lv p₀.vec p.vec := ((p3 p₀ p l).1 h1').2.2 i1 i2
    have i3' : inc q.vec (Lv p₀.vec p.vec) := by rw [← hl]; exact i3
    ext1 x
    rw [Equiv.Perm.mul_apply, pext, move_vec, move_vec, move_vec]
    exact q7 p₀ p q x h1' h2' h3' i3'
  · intro p₀ w hw hl
    refine ⟨?_, walk_sign w p₀⟩
    rw [walk_pos, List.getLast_cons hw]
    rw [List.getLast?_eq_some_getLast hw] at hl
    exact Option.some.inj hl
  · intro M hM
    have hinj := act_inj M hM
    refine ⟨Finite.injective_iff_bijective.mp hinj, fun p₀ p x => ?_⟩
    by_cases h : p₀ = p
    · subst h; simp [move_self]
    · have hσ : projActFun M p₀ ≠ projActFun M p := fun e => h (hinj e)
      rw [move_eq p₀ p h, move_eq _ _ hσ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        inj_swap _ hinj, inj_swap _ hinj]
      rcases keyK M hM p₀ p h with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2, Equiv.swap_comm (rpt _ _)]
