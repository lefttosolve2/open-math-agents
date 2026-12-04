import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Equiv.Bool
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Conv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-
The graph and tour constructions below adapt the OpenAI math library,
OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph and IndependentSetPadding.
Source: https://github.com/openai/math/tree/main/lean/OAI/LinearAlgebra/SpectralBooks
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
The degree restriction on the intermediate bipartite graph is unnecessary here;
the construction uses the incidence graph directly and then adds isolated rows.
-/

namespace S230
noncomputable section
namespace IndependentSetGrid
open scoped BigOperators Classical
variable {m n : ℕ} {R : Type*} [CommSemiring R]
abbrev Bits (m n : ℕ) := (Fin m → Bool) × (Fin n → Bool)
def Independent (E : Fin m → Fin n → Prop) (b : Bits m n) : Prop :=
  ∀ i j, E i j → b.1 i = true → b.2 j ≠ true
def generatingSum (E : Fin m → Fin n → Prop)
    (row : Fin m → Bool → R) (col : Fin n → Bool → R) : R :=
  ∑ b : Bits m n, if Independent E b then
    (∏ i, row i (b.1 i)) * ∏ j, col j (b.2 j) else 0
def polynomial (E : Fin m → Fin n → Prop) : MvPolynomial ((Fin m ⊕ Fin n) × Bool) R :=
  generatingSum E (fun i b => MvPolynomial.X (Sum.inl i, b))
    (fun j b => MvPolynomial.X (Sum.inr j, b))
end IndependentSetGrid
end
end S230


namespace S230

noncomputable section

namespace IndependentSetGraph

open scoped Classical BigOperators
variable {V E σ τ R : Type*} [CommSemiring R]

def independent (left right : E → V) (b : V → Bool) : Prop :=
  ∀ e, b (left e) = true → b (right e) ≠ true

def weightedSum [Fintype V] (left right : E → V) (w : V → Bool → R) : R :=
  ∑ b : V → Bool, if independent left right b then ∏ v, w v (b v) else 0

def polynomial (R : Type*) [CommSemiring R] [Fintype V] (left right : E → V) :
    MvPolynomial (V × Bool) R :=
  weightedSum left right (fun v b => MvPolynomial.X (v,b))

abbrev ProjectionAtom (R σ : Type*) := σ ⊕ R

def atomPolynomial (a : ProjectionAtom R σ) : MvPolynomial σ R :=
  a.elim MvPolynomial.X MvPolynomial.C

def project (p : σ → ProjectionAtom R τ) (f : MvPolynomial σ R) : MvPolynomial τ R :=
  MvPolynomial.aeval (fun i => atomPolynomial (p i)) f

theorem project_X (p : σ → ProjectionAtom R τ) (i : σ) :
    project p (MvPolynomial.X i) = atomPolynomial (p i) := by simp [project]

theorem project_C (p : σ → ProjectionAtom R τ) (c : R) :
    project p (MvPolynomial.C c) = MvPolynomial.C c := by simp [project]

theorem map_weightedSum {S : Type*} [CommSemiring S] [Fintype V] (φ : R →+* S)
    (left right : E → V) (w : V → Bool → R) :
    φ (weightedSum left right w) = weightedSum left right (fun v b => φ (w v b)) := by
  simp [weightedSum, map_sum, apply_ite, map_prod]

theorem project_polynomial [Fintype V] (p : V × Bool → ProjectionAtom R τ) (left right : E → V) :
    project p (polynomial R left right) =
      weightedSum left right (fun v b => atomPolynomial (p (v,b))) := by
  unfold project polynomial
  simp only [map_sum, weightedSum, apply_ite, map_prod, MvPolynomial.aeval_X, map_zero]

theorem polynomial_isHomogeneous [Fintype V] (left right : E → V) :
    (polynomial R left right).IsHomogeneous (Fintype.card V) := by
  unfold polynomial weightedSum
  apply MvPolynomial.IsHomogeneous.sum
  intro b _
  split
  · simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ : V => 1)
      (fun i _ => MvPolynomial.isHomogeneous_X (R := R) (i, b i))
  · exact MvPolynomial.isHomogeneous_zero _ _ _

end IndependentSetGraph

end

end S230


namespace S230

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev TourOption (m : ℕ) :=
  {v : Fin m × Fin m × Fin m // v.2.1 ≠ v.2.2 ∧ ((v.1 : ℕ) = 0 → (v.2.1 : ℕ) = 0)}

namespace TourOption

variable {m : ℕ}
abbrev pos (a : TourOption m) := a.val.1
abbrev src (a : TourOption m) := a.val.2.1
abbrev dst (a : TourOption m) := a.val.2.2

theorem ext {a b : TourOption m} (hp : pos a = pos b) (hs : src a = src b)
    (hd : dst a = dst b) : a = b := Subtype.ext (Prod.ext hp (Prod.ext hs hd))

def conflict (a b : TourOption m) : Prop :=
  a ≠ b ∧ (pos a = pos b ∨ src a = src b ∨
    (finRotate m (pos a) = pos b ∧ dst a ≠ src b) ∨
    (finRotate m (pos b) = pos a ∧ dst b ≠ src a))

theorem conflict_symm {a b : TourOption m} (hc : conflict a b) : conflict b a := by
  unfold conflict at *
  grind

def code (a : TourOption m) : Fin (m * (m * m)) :=
  finProdFinEquiv (pos a, finProdFinEquiv (src a, dst a))

theorem code_injective : Function.Injective (code : TourOption m → _) := by
  intro a b h
  have he := finProdFinEquiv.injective h
  have hsd := finProdFinEquiv.injective (Prod.mk.inj he).2
  exact TourOption.ext (Prod.mk.inj he).1 (Prod.mk.inj hsd).1 (Prod.mk.inj hsd).2

abbrev Edge (m : ℕ) := {e : TourOption m × TourOption m //
  code e.1 < code e.2 ∧ conflict e.1 e.2}

abbrev left (e : Edge m) := e.val.1
abbrev right (e : Edge m) := e.val.2

theorem independent_iff (x : TourOption m → Bool) :
    independent left right x ↔
      ∀ a b, x a = true → x b = true → ¬ conflict a b := by
  constructor
  · intro hi a b ha hb hc
    have hne := code_injective.ne hc.1
    rcases lt_or_gt_of_ne hne with h | h
    · exact hi ⟨(a,b), h, hc⟩ ha hb
    · exact hi ⟨(b,a), h, conflict_symm hc⟩ hb ha
  · intro h e ha hb
    exact h _ _ ha hb e.property.2

end TourOption

private theorem next_ne {m : ℕ} (hm : 2 ≤ m) (t : Fin m) : finRotate m t ≠ t :=
  Equiv.Perm.mem_support.mp ((support_finRotate_of_le hm).symm ▸ Finset.mem_univ t)

variable {m : ℕ} [NeZero m]

abbrev RootedTour (m : ℕ) [NeZero m] := {π : Equiv.Perm (Fin m) // π 0 = 0}

open TourOption

def tourArc (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) : TourOption m :=
  ⟨(t, π.val t, π.val (finRotate m t)), π.val.injective.ne (Ne.symm (next_ne hm t)),
    fun ht => by have ht' : t = 0 := Fin.ext ht; simp [ht', π.property]⟩

def tourBits (π : RootedTour m) (a : TourOption m) : Bool :=
  decide (src a = π.val (pos a) ∧ dst a = π.val (finRotate m (pos a)))

private theorem bits_on_iff (π : RootedTour m) (a : TourOption m) :
    tourBits π a = true ↔ src a = π.val (pos a) ∧ dst a = π.val (finRotate m (pos a)) := by
  simp [tourBits]

private theorem bits_at (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) :
    tourBits π (tourArc hm π t) = true := (bits_on_iff ..).2 ⟨rfl, rfl⟩

private theorem bits_injective (hm : 2 ≤ m) :
    Function.Injective (tourBits : RootedTour m → TourOption m → Bool) := by
  intro π ρ h
  apply Subtype.ext
  apply Equiv.ext
  intro t
  have hbit := bits_at hm π t
  rw [h] at hbit
  exact ((bits_on_iff ..).1 hbit).1

def coveringOptions (x : TourOption m → Bool) : Prop :=
  ∀ t, ∃ a, pos a = t ∧ x a = true

private theorem bits_valid (hm : 2 ≤ m) (π : RootedTour m) :
    independent left right (tourBits π) ∧ coveringOptions (tourBits π) := by
  refine ⟨(independent_iff _).2 ?_, fun t => ⟨tourArc hm π t, rfl, bits_at hm π t⟩⟩
  intro a b ha hb hconf
  obtain ⟨has,had⟩ := (bits_on_iff ..).1 ha
  obtain ⟨hbs,hbd⟩ := (bits_on_iff ..).1 hb
  have heq (hp : pos a = pos b) : a = b := TourOption.ext hp (by rw [has,hbs,hp]) (by rw [had,hbd,hp])
  obtain ⟨hne, hc | hc | ⟨hp, he⟩ | ⟨hp, he⟩⟩ := hconf
  · exact hne (heq hc)
  · exact hne (heq (π.val.injective (has.symm.trans (hc.trans hbs))))
  · exact he (by rw [had,hbs,hp])
  · exact he (by rw [hbd,has,hp])

private theorem bits_surject_onto_valid (hm : 2 ≤ m) (x : TourOption m → Bool)
    (hi : independent left right x) (hc : coveringOptions x) :
    ∃ π : RootedTour m, tourBits π = x := by
  choose s hs hsx using hc
  have hconf := (independent_iff x).1 hi
  have huniq {t : Fin m} {a : TourOption m} (ht : pos a = t) (ha : x a = true) : a = s t := by
    by_contra hne
    exact hconf a (s t) ha (hsx t) ⟨hne, Or.inl (ht.trans (hs t).symm)⟩
  have hinj : Function.Injective (fun t => src (s t)) := by
    intro t u h
    by_contra hne
    have hsu : s t ≠ s u := fun he => hne ((hs t).symm.trans ((congrArg pos he).trans (hs u)))
    exact hconf (s t) (s u) (hsx t) (hsx u) ⟨hsu, Or.inr (Or.inl h)⟩
  let π := Equiv.ofBijective (fun t => src (s t)) ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hroot : π 0 = 0 := Fin.ext ((s 0).property.2 (by rw [show (s 0).val.1 = 0 from hs 0]; rfl))
  have hhead (t : Fin m) : dst (s t) = src (s (finRotate m t)) := by
    by_contra hbad
    have hne : s t ≠ s (finRotate m t) := fun he =>
      next_ne hm t ((hs _).symm.trans ((congrArg pos he.symm).trans (hs t)))
    exact hconf _ _ (hsx t) (hsx _) ⟨hne, Or.inr (Or.inr (Or.inl ⟨by rw [hs,hs],hbad⟩))⟩
  refine ⟨⟨π,hroot⟩, ?_⟩
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [bits_on_iff]
  constructor
  · rintro ⟨hs',hd'⟩
    have he := TourOption.ext (hs (pos a)).symm hs' (hd'.trans (hhead _).symm)
    exact he ▸ hsx (pos a)
  · intro ha
    have he := huniq (t := pos a) rfl ha
    exact ⟨congrArg src he, (congrArg dst he).trans (hhead _)⟩

private theorem bits_weight {R : Type*} [CommMonoid R] (hm : 2 ≤ m) (π : RootedTour m)
    (w : Fin m → Fin m → R) :
    (∏ a : TourOption m, if tourBits π a then w (src a) (dst a) else 1) =
      ∏ t, w (π.val t) (π.val (finRotate m t)) := by
  symm
  apply Fintype.prod_of_injective (tourArc hm π)
  · exact fun _ _ he => congrArg pos he
  · intro a ha
    have hbits : tourBits π a ≠ true := by
      intro h
      obtain ⟨hs,hd⟩ := (bits_on_iff ..).1 h
      exact ha ⟨pos a, TourOption.ext rfl hs.symm hd.symm⟩
    simp [hbits]
  · intro t
    rw [bits_at hm π t]
    rfl

theorem sum_coveringOptions {R : Type*} [CommSemiring R] (hm : 2 ≤ m) (w : Fin m → Fin m → R) :
    (∑ x : TourOption m → Bool, if independent left right x ∧ coveringOptions x then
      ∏ a, (if x a then w (src a) (dst a) else 1) else 0) =
      ∑ π : RootedTour m, ∏ t, w (π.val t) (π.val (finRotate m t)) := by
  symm
  apply Fintype.sum_of_injective tourBits (bits_injective hm)
  · intro x hx
    split_ifs with h
    · exact (hx (bits_surject_onto_valid hm x h.1 h.2)).elim
    · rfl
  · intro π
    rw [if_pos (bits_valid hm π), bits_weight hm]

end
end IndependentSetGraph

end S230


namespace S230

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev HamiltonianPerm (m : ℕ) := {p : Equiv.Perm (Fin m) // p.IsCycleOn Set.univ}

def hamiltonianCyclePolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  ∑ p : HamiltonianPerm m, ∏ a : Fin m, MvPolynomial.X (a, p.val a)

variable {m : ℕ} [NeZero m]

private theorem rotate_pow_zero (t : Fin m) : (finRotate m ^ t.val) 0 = t := by
  rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate]
  simp [finCycle]

private def successorPerm (hm : 2 ≤ m) (π : RootedTour m) : HamiltonianPerm m := by
  let p := π.val * finRotate m * π.val⁻¹
  refine ⟨p, ?_⟩
  have hr : (finRotate m).IsCycleOn Set.univ := by
    have hs := (isCycle_finRotate_of_le hm).isCycleOn
    convert hs using 1
    ext a
    change True ↔ finRotate m a ≠ a
    exact iff_of_true trivial (Equiv.Perm.mem_support.mp ((support_finRotate_of_le hm).symm ▸ Finset.mem_univ a))
  simpa [p] using hr.conj (g := π.val)

private theorem successorPerm_apply (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) :
    (successorPerm hm π).val (π.val t) = π.val (finRotate m t) := by
  change (π.val * finRotate m * π.val⁻¹) (π.val t) = _
  simp [Equiv.Perm.mul_apply]

private theorem successorPerm_injective (hm : 2 ≤ m) : Function.Injective (successorPerm hm) := by
  intro π ρ he
  apply Subtype.ext
  apply Equiv.ext
  intro t
  have hav (τ : RootedTour m) : ((successorPerm hm τ).val ^ t.val) 0 = τ.val t := by
    change ((τ.val * finRotate m * τ.val⁻¹) ^ t.val) 0 = _
    have hzero : τ.val⁻¹ 0 = 0 := τ.val.injective (by simp [τ.property])
    rw [conj_pow, Equiv.Perm.mul_apply, hzero, Equiv.Perm.mul_apply, rotate_pow_zero]
  rw [← hav π, he, hav]

private theorem successorPerm_surjective (hm : 2 ≤ m) : Function.Surjective (successorPerm hm) := by
  intro p
  let orbit (t : Fin m) := (p.val ^ t.val) 0
  have hf : p.val.IsCycleOn (Finset.univ : Finset (Fin m)) := by simpa using p.property
  have hsur : Function.Surjective orbit := by
    intro a
    obtain ⟨n, hn, ha⟩ := hf.exists_pow_eq (Finset.mem_univ 0) (Finset.mem_univ a)
    exact ⟨⟨n, by simpa using hn⟩, ha⟩
  let e := Equiv.ofBijective orbit ⟨Finite.injective_iff_surjective.mpr hsur, hsur⟩
  let π : RootedTour m := ⟨e, by change (p.val ^ (0 : Fin m).val) 0 = 0; simp⟩
  refine ⟨π, Subtype.ext (Equiv.ext fun a => ?_)⟩
  obtain ⟨t, rfl⟩ := π.val.surjective a
  rw [successorPerm_apply]
  change (p.val ^ (finRotate m t).val) 0 = p.val ((p.val ^ t.val) 0)
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  apply (hf.pow_apply_eq_pow_apply (Finset.mem_univ 0)).mpr
  simpa [finRotate_apply, Fin.val_add, Fin.val_one, Nat.add_mod_mod] using Nat.mod_modEq (t.val + 1) m

theorem rootedTour_sum_eq_cycles {R : Type*} [CommMonoid R] [AddCommMonoid R] (hm : 2 ≤ m)
    (w : Fin m → Fin m → R) :
    (∑ π : RootedTour m, ∏ t, w (π.val t) (π.val (finRotate m t))) =
      ∑ p : HamiltonianPerm m, ∏ i, w i (p.val i) := by
  let e := Equiv.ofBijective (successorPerm hm) ⟨successorPerm_injective hm, successorPerm_surjective hm⟩
  rw [← e.sum_comp (fun p => ∏ i, w i (p.val i))]
  apply Finset.sum_congr rfl
  intro π _
  rw [← Equiv.prod_comp π.val (fun i => w i ((e π).val i))]
  apply Finset.prod_congr rfl
  intro t _
  exact congrArg (w (π.val t)) (successorPerm_apply hm π t).symm

end
end IndependentSetGraph

end S230


namespace S230

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

variable {O T E R : Type*} [Fintype O] [Fintype T] [CommRing R]

abbrev markedLeft (left : E → O) : E ⊕ O → O ⊕ T :=
  Sum.elim (Sum.inl ∘ left) Sum.inl

abbrev markedRight (right : E → O) (pos : O → T) : E ⊕ O → O ⊕ T :=
  Sum.elim (Sum.inl ∘ right) (Sum.inr ∘ pos)

def markedWeight (w : O → R) : O ⊕ T → Bool → R :=
  Sum.elim (fun o b => if b then w o else 1) (fun _ b => if b then -1 else 1)

theorem marked_weightedSum (left right : E → O) (pos : O → T) (w : O → R) :
    weightedSum (markedLeft left) (markedRight right pos) (markedWeight w) =
      ∑ x : O → Bool, if independent left right x ∧ (∀ t, ∃ o, pos o = t ∧ x o = true) then
        ∏ o, (if x o then w o else 1) else 0 := by
  let occ (x : O → Bool) (t : T) : Prop := ∃ o, pos o = t ∧ x o = true
  let v (x : O → Bool) (t : T) (y : Bool) : R :=
    if occ x t → y ≠ true then (if y then -1 else 1) else 0
  have hmark (x : O → Bool) : (∑ y : T → Bool, ∏ t, v x t (y t)) = if ∀ t, occ x t then 1 else 0 := by
    rw [← Fintype.prod_sum]
    have hf (t : T) : (∑ y, v x t y) = if occ x t then 1 else 0 := by
      by_cases ht : occ x t <;> simp [v, ht]
    simp only [hf]
    exact Fintype.prod_boole
  let eqv := (Equiv.sumArrowEquivProdArrow O T Bool).symm
  let F (b : O ⊕ T → Bool) := if independent (markedLeft left) (markedRight right pos) b then
    ∏ i, markedWeight w i (b i) else 0
  trans (∑ b, F b)
  · unfold weightedSum F
    congr 1
    ext b
    simp
  rw [← eqv.sum_comp F, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have hi (y : T → Bool) :
      independent (markedLeft left) (markedRight right pos) (eqv (x,y)) ↔
        independent left right x ∧ ∀ t, occ x t → y t ≠ true := by
    change (∀ e : E ⊕ O, _) ↔ _
    rw [Sum.forall]
    change (_ ∧ ∀ o, x o = true → y (pos o) ≠ true) ↔ _
    apply and_congr_right
    intro _
    exact ⟨fun h t ⟨o, he, hx⟩ => he ▸ h o hx, fun h o ho => h _ ⟨o,rfl,ho⟩⟩
  let W := ∏ o, (if x o then w o else 1)
  have hterm (y : T → Bool) :
      F (eqv (x,y)) = if independent left right x then W * ∏ t, v x t (y t) else 0 := by
    simp only [F, hi, Fintype.prod_sum_type, markedWeight, Sum.elim_inl, Sum.elim_inr,
      eqv, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    rw [show (∏ t, v x t (y t)) = if ∀ t, occ x t → y t ≠ true then
        ∏ t, (if y t then (-1:R) else 1) else 0 from Fintype.prod_ite_zero ..]
    split_ifs <;> simp_all [W]
    congr 1
  simp only [hterm]
  by_cases h : independent left right x
  · simp only [h, ite_true, true_and, ← Finset.mul_sum, hmark]
    by_cases hz : ∀ t, occ x t <;> simp [occ] at hz ⊢ <;> simp_all [occ, W]
  · simp [h]

def markedProjection {σ : Type*} (w : O → ProjectionAtom R σ) :
    (O ⊕ T) × Bool → ProjectionAtom R σ
  | (.inl o, true) => w o
  | (.inr _, true) => .inr (-1)
  | (_, false) => .inr 1

theorem project_markedPolynomial {σ : Type*} (left right : E → O)
    (pos : O → T) (w : O → ProjectionAtom R σ) :
    project (markedProjection w) (polynomial R (markedLeft left) (markedRight right pos)) =
      ∑ x : O → Bool, if independent left right x ∧ (∀ t, ∃ o, pos o = t ∧ x o = true) then
        ∏ o, (if x o then atomPolynomial (w o) else 1) else 0 := by
  rw [project_polynomial]
  have hw : (fun (v : O ⊕ T) b => atomPolynomial (markedProjection w (v,b))) =
      markedWeight (fun o => atomPolynomial (w o)) := by
    funext v b
    cases v <;> cases b <;> simp [markedProjection, markedWeight, atomPolynomial]
  rw [hw, marked_weightedSum]

end
end IndependentSetGraph

end S230


namespace S230

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev TourVertex (m : ℕ) := TourOption m ⊕ Fin m
abbrev TourEdge (m : ℕ) := TourOption.Edge m ⊕ TourOption m

def tourLeft (m : ℕ) : TourEdge m → TourVertex m := markedLeft TourOption.left

def tourRight (m : ℕ) : TourEdge m → TourVertex m := markedRight TourOption.right TourOption.pos

theorem tour_no_loops (m : ℕ) (e : TourEdge m) : tourLeft m e ≠ tourRight m e := by
  cases e with
  | inl e => exact fun h => e.property.2.1 (Sum.inl.inj h)
  | inr a => exact Sum.inl_ne_inr

def tourProjection (R : Type*) [CommRing R] (m : ℕ) :
    TourVertex m × Bool → ProjectionAtom R (Fin m × Fin m) :=
  markedProjection (fun a => .inl (a.src, a.dst))

theorem tour_projection (R : Type*) [CommRing R] {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    project (tourProjection R m) (polynomial R (tourLeft m) (tourRight m)) =
      hamiltonianCyclePolynomial R m := by
  rw [tourProjection, tourLeft, tourRight, project_markedPolynomial]
  refine Eq.trans ?_ ((sum_coveringOptions hm (fun a b => MvPolynomial.X (R := R) (a,b))).trans
    (rootedTour_sum_eq_cycles hm (fun a b => MvPolynomial.X (R := R) (a,b))))
  congr 1
  · ext x
    simp
  · funext x
    by_cases h : independent TourOption.left TourOption.right x ∧ coveringOptions x <;>
      simp_all [coveringOptions, atomPolynomial]

theorem tour_option_card_le (m : ℕ) : Fintype.card (TourOption m) ≤ m^3 := by
  have h := Fintype.card_le_of_injective (Subtype.val : TourOption m → _) Subtype.val_injective
  simpa [Fintype.card_prod, pow_succ, Nat.mul_assoc] using h

theorem tour_vertex_card_ge (m : ℕ) : m ≤ Fintype.card (TourVertex m) := by
  simp [TourVertex]

theorem tour_vertex_card_le (m : ℕ) : Fintype.card (TourVertex m) ≤ m^3 + m := by
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.add_le_add_right (tour_option_card_le m) _

theorem tour_edge_card_le (m : ℕ) : Fintype.card (TourEdge m) ≤ m^6 + m^3 := by
  have he := Fintype.card_le_of_injective (Subtype.val : TourOption.Edge m → _) Subtype.val_injective
  rw [Fintype.card_prod] at he
  rw [Fintype.card_sum]
  have h := tour_option_card_le m
  apply Nat.add_le_add _ h
  exact he.trans ((Nat.mul_le_mul h h).trans_eq (by ring))

end
end IndependentSetGraph

end S230


namespace S230

noncomputable section
namespace IndependentSetGraph

open scoped Classical BigOperators

variable {m n : ℕ} {R : Type*} [CommRing R]

def incidence (l r : Fin n → Fin m) (i : Fin m) (e : Fin n) : Prop := l e = i ∨ r e = i

private def edgeTerm (a b c : Bool) : R :=
  if c then (if a || b then 0 else -1) else 1

private theorem sum_edgeTerm (a b : Bool) :
    (∑ c, edgeTerm (R := R) a b c) = if a || b then 1 else 0 := by
  cases a <;> cases b <;> simp [edgeTerm]

private theorem incidenceTerm (l r : Fin n → Fin m) (a : Fin m → Bool) (c : Fin n → Bool) :
    (if IndependentSetGrid.Independent (incidence l r) (a,c) then
      ∏ j, (if c j then (-1:R) else 1) else 0) = ∏ e, edgeTerm (a (l e)) (a (r e)) (c e) := by
  have term (j) : edgeTerm (a (l j)) (a (r j)) (c j) =
      (if c j then (-1:R) else 1) *
        (if c j = true → a (l j) = false ∧ a (r j) = false then 1 else 0) := by
    cases ha : a (l j) <;> cases hb : a (r j) <;> cases hc : c j <;> simp_all [edgeTerm]
  simp_rw [term, Finset.prod_mul_distrib, Fintype.prod_boole]
  have iffcond : IndependentSetGrid.Independent (incidence l r) (a,c) ↔
      ∀ i, c i = true → a (l i) = false ∧ a (r i) = false := by
    constructor
    · intro h e he
      constructor
      · cases ha : a (l e)
        · rfl
        · exact False.elim (h _ _ (Or.inl rfl) ha he)
      · cases ha : a (r e)
        · rfl
        · exact False.elim (h _ _ (Or.inr rfl) ha he)
    · intro h i e hi ha he
      rcases hi with hli | hri
      · exact Bool.noConfusion ((hli ▸ (h e he).1).symm.trans ha)
      · exact Bool.noConfusion ((hri ▸ (h e he).2).symm.trans ha)
  rw [iffcond]
  split <;> simp

theorem generatingSum_incidence (l r : Fin n → Fin m) (w : Fin m → Bool → R) :
    IndependentSetGrid.generatingSum (incidence l r) (fun i b => w i (!b))
      (fun _ b => if b then -1 else 1) = weightedSum l r w := by
  classical
  unfold IndependentSetGrid.generatingSum weightedSum
  rw [Fintype.sum_prod_type]
  let e : (Fin m → Bool) ≃ (Fin m → Bool) := Equiv.piCongrRight (fun _ => Equiv.boolNot)
  have heq : (fun a b : Fin m => Classical.propDecidable (a = b)) = instDecidableEqFin m :=
    Subsingleton.elim _ _
  rw [heq]
  apply Fintype.sum_equiv e
  intro a
  let W := ∏ i, w i (!(a i))
  have row (c : Fin n → Bool) :
      (if IndependentSetGrid.Independent (incidence l r) (a,c) then
        W * ∏ j, (if c j then (-1:R) else 1) else 0) =
        W * ∏ i, edgeTerm (a (l i)) (a (r i)) (c i) := by
    rw [← incidenceTerm l r]
    split <;> simp
  change (∑ c : Fin n → Bool, if IndependentSetGrid.Independent (incidence l r) (a,c) then
    W * ∏ j, (if c j then (-1:R) else 1) else 0) = _
  simp_rw [row, ← Finset.mul_sum, ← Fintype.prod_sum, sum_edgeTerm, Fintype.prod_boole]
  have hgood : (∀ i, (a (l i) || a (r i)) = true) ↔ independent l r (e a) := by
    simp only [independent]
    change _ ↔ ∀ i, (!a (l i)) = true → (!a (r i)) ≠ true
    constructor
    · intro h i
      have hi := h i
      cases hl : a (l i) <;> cases hr : a (r i) <;> simp_all
    · intro h i
      have hi := h i
      cases hl : a (l i) <;> cases hr : a (r i) <;> simp_all
  by_cases hh : independent l r (e a)
  · simp [hgood.mpr hh, hh, W, e]
  · have hbad := fun hc => hh (hgood.mp hc)
    simp only [if_neg hbad, mul_zero, if_neg hh]

variable {V E : Type*} [Fintype V] [Fintype E]

private def endpoint (l : E → V) (j : Fin (Fintype.card E)) : Fin (Fintype.card V) :=
  Fintype.equivFin V (l ((Fintype.equivFin E).symm j))

def numberedIncidence (l r : E → V) := incidence (endpoint l) (endpoint r)

def numberedProjection :
    ((Fin (Fintype.card V) ⊕ Fin (Fintype.card E)) × Bool) → ProjectionAtom R (V × Bool)
  | (.inl i, b) => .inl ((Fintype.equivFin V).symm i, !b)
  | (.inr _, b) => .inr (if b then -1 else 1)

private theorem weightedSum_endpoint (l r : E → V) (w : V → Bool → R) :
    weightedSum (endpoint l) (endpoint r) (fun i => w ((Fintype.equivFin V).symm i)) =
      weightedSum l r w := by
  classical
  let e := Fintype.equivFin V
  let a : (Fin (Fintype.card V) → Bool) ≃ (V → Bool) :=
    e.symm.arrowCongr (Equiv.refl Bool)
  unfold weightedSum
  have hfin : (fun i j : Fin (Fintype.card V) => Classical.propDecidable (i = j)) =
      instDecidableEqFin (Fintype.card V) := Subsingleton.elim _ _
  rw [hfin]
  apply Fintype.sum_equiv a
  intro x
  have hc : independent (endpoint l) (endpoint r) x ↔ independent l r (a x) := by
    change (∀ j, x (e (l ((Fintype.equivFin E).symm j))) = true →
      x (e (r ((Fintype.equivFin E).symm j))) ≠ true) ↔
      (∀ j, x (e (l j)) = true → x (e (r j)) ≠ true)
    constructor
    · intro h j
      simpa using h (Fintype.equivFin E j)
    · intro h j
      exact h ((Fintype.equivFin E).symm j)
  rw [hc]
  split
  · apply Fintype.prod_equiv e.symm
    intro i
    change w (e.symm i) (x i) = w (e.symm i) (x (e (e.symm i)))
    rw [e.apply_symm_apply]
  · rfl

theorem project_numbered_polynomial (l r : E → V) :
    project (numberedProjection (R := R) (V := V) (E := E))
      (IndependentSetGrid.polynomial (numberedIncidence l r)) = polynomial R l r := by
  classical
  have map_eq : ∀ (p : (Fin (Fintype.card V) ⊕ Fin (Fintype.card E)) × Bool →
      ProjectionAtom R (V × Bool)), project p (IndependentSetGrid.polynomial (numberedIncidence l r)) =
      IndependentSetGrid.generatingSum (numberedIncidence l r)
        (fun i b => atomPolynomial (p (.inl i,b))) (fun j b => atomPolynomial (p (.inr j,b))) := by
    intros
    simp [project, IndependentSetGrid.polynomial, IndependentSetGrid.generatingSum,
      map_sum, apply_ite, map_prod]
  rw [map_eq]
  convert (generatingSum_incidence (endpoint l) (endpoint r)
    (fun i b => MvPolynomial.X ((Fintype.equivFin V).symm i,b) :
      Fin (Fintype.card V) → Bool → MvPolynomial (V × Bool) R)).trans
    (weightedSum_endpoint l r (fun i b => MvPolynomial.X (i,b))) using 1
  · apply congrArg
    funext j b
    cases b <;> simp [numberedProjection, atomPolynomial]
  · rfl

end IndependentSetGraph

end

end S230


namespace S230

noncomputable section
section

namespace IndependentSetGraph

theorem project_comp {R σ τ υ : Type*} [CommSemiring R]
    (p : σ → ProjectionAtom R τ) (q : τ → ProjectionAtom R υ) (f : MvPolynomial σ R) :
    project q (project p f) = project (fun x => (p x).elim q Sum.inr) f := by
  unfold project
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  ext x
  cases h : p x <;> simp [atomPolynomial, h]

end IndependentSetGraph

namespace IndependentSetGrid

open IndependentSetGraph
open scoped Classical BigOperators

variable {m n : ℕ} {R : Type*} [CommSemiring R]

def padded (E : Fin m → Fin n → Prop) (t : ℕ) : Fin (m+t) → Fin n → Prop :=
  Fin.append E (fun _ _ => False)

def paddingProjection (m n t : ℕ) : ((Fin (m+t) ⊕ Fin n) × Bool) →
    ProjectionAtom R ((Fin m ⊕ Fin n) × Bool)
  | (.inl i, b) => Fin.append (fun j => Sum.inl (.inl j, b))
      (fun _ => Sum.inr (if b then 0 else 1)) i
  | (.inr j, b) => Sum.inl (.inr j, b)

theorem independent_padded_iff (E : Fin m → Fin n → Prop) (t : ℕ) (b : Bits (m+t) n) :
    Independent (padded E t) b ↔ Independent E (b.1 ∘ Fin.castAdd t, b.2) := by
  constructor
  · intro h i j hij
    exact h (i.castAdd t) j (by simpa [padded] using hij)
  · intro h i
    induction i using Fin.addCases with
    | left i => simpa [padded] using h i
    | right i => simp [padded]

private def extendBits (t : ℕ) (b : Bits m n) : Bits (m+t) n :=
  (Fin.append b.1 (fun _ => false), b.2)

theorem generatingSum_padded (E : Fin m → Fin n → Prop) (t : ℕ)
    (row : Fin m → Bool → R) (col : Fin n → Bool → R) :
    generatingSum (padded E t) (Fin.append row (fun _ b => if b then 0 else 1)) col =
      generatingSum E row col := by
  classical
  symm
  unfold generatingSum
  apply Fintype.sum_of_injective (extendBits t)
  · intro b b' h
    apply Prod.ext
    · funext i
      simpa [extendBits] using congrArg (fun z : Bits (m+t) n => z.1 (i.castAdd t)) h
    · exact congrArg (fun z : Bits (m+t) n => z.2) h
  · intro b hb
    have hbad : ∃ i : Fin t, b.1 (i.natAdd m) = true := by
      by_contra! h
      apply hb
      refine ⟨(b.1 ∘ Fin.castAdd t, b.2), Prod.ext ?_ rfl⟩
      funext i
      induction i using Fin.addCases with
      | left i => simp [extendBits]
      | right i => simpa [extendBits] using (Bool.eq_false_iff.mpr (h i)).symm
    obtain ⟨i, hi⟩ := hbad
    have hprod : (∏ j : Fin (m+t), (Fin.append row (fun _ b => if b then 0 else 1)) j (b.1 j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (i.natAdd m))
      simp [hi]
    simp [hprod]
  · intro b
    rw [independent_padded_iff, Fin.prod_univ_add]
    have hr : (extendBits t b).1 ∘ Fin.castAdd t = b.1 := by ext i; simp [extendBits]
    rw [hr]
    simp [extendBits]

theorem project_padded_polynomial (E : Fin m → Fin n → Prop) (t : ℕ) :
    project (paddingProjection (R := R) m n t) (polynomial (padded E t)) = polynomial E := by
  classical
  unfold project polynomial
  simp only [generatingSum, map_sum, apply_ite, map_prod, map_mul, map_zero, MvPolynomial.aeval_X]
  convert! generatingSum_padded E t (fun i b => MvPolynomial.X (R := R) (Sum.inl i, b))
    (fun j b => MvPolynomial.X (Sum.inr j, b)) using 1
  unfold generatingSum
  apply Finset.sum_congr rfl
  intro b _
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  induction i using Fin.addCases with
  | left i => simp [paddingProjection, atomPolynomial]
  | right i => cases b.1 (i.natAdd m) <;> simp [paddingProjection, atomPolynomial]

end IndependentSetGrid
end

end

end S230

namespace S230
noncomputable section
open scoped Classical BigOperators

abbrev project {σ τ : Type*} (p : σ → τ ⊕ ℂ) (f : MvPolynomial σ ℂ) :
    MvPolynomial τ ℂ := IndependentSetGraph.project p f

lemma project_comp {σ τ υ : Type*} (p : σ → τ ⊕ ℂ) (q : τ → υ ⊕ ℂ)
    (f : MvPolynomial σ ℂ) :
    project q (project p f) = project (fun i => (p i).elim q Sum.inr) f :=
  IndependentSetGraph.project_comp p q f

def hcp (j : ℕ) : MvPolynomial (Fin j × Fin j) ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin j) => σ.IsCycleOn Set.univ),
    ∏ i : Fin j, MvPolynomial.X (i, σ i)

def bipPoly (m k : ℕ) (E : Fin m → Fin k → Bool) :
    MvPolynomial ((Fin m ⊕ Fin k) × Bool) ℂ :=
  ∑ b : (Fin m → Bool) × (Fin k → Bool),
    if ∀ x y, E x y = true → b.1 x = true → b.2 y ≠ true then
      (∏ x, MvPolynomial.X (Sum.inl x, b.1 x)) *
        ∏ y, MvPolynomial.X (Sum.inr y, b.2 y) else 0

lemma graph_hcp_eq (j : ℕ) :
    IndependentSetGraph.hamiltonianCyclePolynomial ℂ j = hcp j := by
  exact (Finset.sum_subtype (p := fun σ : Equiv.Perm (Fin j) => σ.IsCycleOn Set.univ)
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin j) => σ.IsCycleOn Set.univ))
    (fun _ => by simp) (fun σ : Equiv.Perm (Fin j) =>
      ∏ i : Fin j, (MvPolynomial.X (i, σ i) : MvPolynomial (Fin j × Fin j) ℂ))).symm

lemma bipPoly_decide {m k : ℕ} (E : Fin m → Fin k → Prop) :
    bipPoly m k (fun i j => decide (E i j)) =
      IndependentSetGrid.polynomial (R := ℂ) E := by
  simp only [bipPoly, IndependentSetGrid.polynomial, IndependentSetGrid.generatingSum,
    IndependentSetGrid.Independent, decide_eq_true_eq]

lemma hamiltonian_projection (j N : ℕ) (hj : 2 ≤ j) (hN : 4 * j ^ 6 ≤ N) :
    ∃ (m k : ℕ) (E : Fin m → Fin k → Bool)
      (p : ((Fin m ⊕ Fin k) × Bool) → (Fin j × Fin j) ⊕ ℂ),
      m + k = N ∧ project p (bipPoly m k E) = hcp j := by
  let : NeZero j := ⟨by omega⟩
  let V := IndependentSetGraph.TourVertex j
  let F := IndependentSetGraph.TourEdge j
  let a := Fintype.card V
  let b := Fintype.card F
  let t := N - (a + b)
  have hsize : a + b ≤ 4 * j ^ 6 := by
    have hv := IndependentSetGraph.tour_vertex_card_le j
    have he := IndependentSetGraph.tour_edge_card_le j
    have h3 : j ^ 3 ≤ j ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have h1 : j ≤ j ^ 6 := by
      simpa only [pow_one] using
        (Nat.pow_le_pow_right (by omega : 1 ≤ j) (by decide : 1 ≤ 6))
    dsimp only [a, b, V, F]
    nlinarith
  let G := IndependentSetGraph.numberedIncidence
    (IndependentSetGraph.tourLeft j) (IndependentSetGraph.tourRight j)
  let p := IndependentSetGrid.paddingProjection (R := ℂ) a b t
  let q := IndependentSetGraph.numberedProjection (R := ℂ) (V := V) (E := F)
  let w := IndependentSetGraph.tourProjection ℂ j
  refine ⟨a + t, b, fun i e => decide (IndependentSetGrid.padded G t i e),
    fun i => ((p i).elim q Sum.inr).elim w Sum.inr, ?_, ?_⟩
  · dsimp only [t]
    omega
  · rw [bipPoly_decide]
    change IndependentSetGraph.project (fun i => ((p i).elim q Sum.inr).elim w Sum.inr)
      (IndependentSetGrid.polynomial (IndependentSetGrid.padded G t)) = hcp j
    rw [← IndependentSetGraph.project_comp, ← IndependentSetGraph.project_comp]
    rw [show IndependentSetGraph.project p
        (IndependentSetGrid.polynomial (IndependentSetGrid.padded G t)) =
        IndependentSetGrid.polynomial G from IndependentSetGrid.project_padded_polynomial G t]
    rw [show IndependentSetGraph.project q (IndependentSetGrid.polynomial G) =
        IndependentSetGraph.polynomial ℂ (IndependentSetGraph.tourLeft j)
          (IndependentSetGraph.tourRight j) from
          IndependentSetGraph.project_numbered_polynomial _ _]
    exact (IndependentSetGraph.tour_projection ℂ hj).trans (graph_hcp_eq j)

lemma exists_hamiltonian_projection :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧ ∀ (j : ℕ), 2 ≤ j → ∀ N : ℕ, C * j ^ d ≤ N →
      ∃ (m k : ℕ) (E : Fin m → Fin k → Bool)
        (p : ((Fin m ⊕ Fin k) × Bool) → (Fin j × Fin j) ⊕ ℂ),
        m + k = N ∧ project p (bipPoly m k E) = hcp j :=
  ⟨4, 6, by decide, by decide, fun j hj N hN => hamiltonian_projection j N hj hN⟩

end
end S230

namespace S230

open scoped Classical BigOperators
open MvPolynomial

noncomputable section

variable {σ τ : Type*}

def CircuitValid {s : ℕ} (g : Fin s → MvPolynomial σ ℂ) : Prop :=
  ∀ i, ∃ p q : MvPolynomial σ ℂ,
    (p.totalDegree ≤ 1 ∨ ∃ a < i, p = g a) ∧
    (q.totalDegree ≤ 1 ∨ ∃ a < i, q = g a) ∧
    (g i = p + q ∨ g i = p * q)

def CircuitAvailable {s : ℕ} (g : Fin s → MvPolynomial σ ℂ)
    (p : MvPolynomial σ ℂ) : Prop :=
  p.totalDegree ≤ 1 ∨ ∃ i, p = g i

def CircuitExtends {s t : ℕ} (g : Fin s → MvPolynomial σ ℂ)
    (h : Fin t → MvPolynomial σ ℂ) : Prop :=
  ∃ hst : s ≤ t, ∀ i, h (Fin.castLE hst i) = g i

lemma CircuitExtends.refl {s : ℕ} (g : Fin s → MvPolynomial σ ℂ) :
    CircuitExtends g g := ⟨le_rfl, fun _ => rfl⟩

lemma CircuitExtends.trans {s t u : ℕ} {g : Fin s → MvPolynomial σ ℂ}
    {h : Fin t → MvPolynomial σ ℂ} {k : Fin u → MvPolynomial σ ℂ}
    (hgh : CircuitExtends g h) (hhk : CircuitExtends h k) : CircuitExtends g k := by
  obtain ⟨hst, hst'⟩ := hgh
  obtain ⟨htu, htu'⟩ := hhk
  refine ⟨hst.trans htu, ?_⟩
  intro i
  exact (htu' (Fin.castLE hst i)).trans (hst' i)

lemma CircuitExtends.available {s t : ℕ} {g : Fin s → MvPolynomial σ ℂ}
    {h : Fin t → MvPolynomial σ ℂ} (hgh : CircuitExtends g h)
    {p : MvPolynomial σ ℂ} (hp : CircuitAvailable g p) : CircuitAvailable h p := by
  rcases hp with hp | ⟨i, rfl⟩
  · exact Or.inl hp
  · obtain ⟨hst, he⟩ := hgh
    exact Or.inr ⟨Fin.castLE hst i, (he i).symm⟩

def circuitAppend {s : ℕ} (g : Fin s → MvPolynomial σ ℂ)
    (v : MvPolynomial σ ℂ) : Fin (s + 1) → MvPolynomial σ ℂ :=
  fun i => if hi : i.val < s then g ⟨i.val, hi⟩ else v

lemma circuitAppend_old {s : ℕ} (g : Fin s → MvPolynomial σ ℂ)
    (v : MvPolynomial σ ℂ) (i : Fin s) : circuitAppend g v i.castSucc = g i := by
  simp [circuitAppend, i.isLt]

lemma circuitAppend_last {s : ℕ} (g : Fin s → MvPolynomial σ ℂ)
    (v : MvPolynomial σ ℂ) : circuitAppend g v (Fin.last s) = v := by
  simp [circuitAppend]

lemma circuitAppend_extends {s : ℕ} (g : Fin s → MvPolynomial σ ℂ)
    (v : MvPolynomial σ ℂ) : CircuitExtends g (circuitAppend g v) := by
  exact ⟨Nat.le_succ _, fun i => circuitAppend_old g v i⟩

lemma circuitAppend_available {s : ℕ} (g : Fin s → MvPolynomial σ ℂ)
    (v : MvPolynomial σ ℂ) : CircuitAvailable (circuitAppend g v) v :=
  Or.inr ⟨Fin.last s, (circuitAppend_last g v).symm⟩

lemma circuitAppend_valid {s : ℕ} {g : Fin s → MvPolynomial σ ℂ}
    (hg : CircuitValid g) {p q v : MvPolynomial σ ℂ}
    (hp : CircuitAvailable g p) (hq : CircuitAvailable g q)
    (hv : v = p + q ∨ v = p * q) : CircuitValid (circuitAppend g v) := by
  intro i
  by_cases hi : i.val < s
  · obtain ⟨p, q, hp, hq, hop⟩ := hg ⟨i.val, hi⟩
    refine ⟨p, q, ?_, ?_, ?_⟩
    · rcases hp with hp | ⟨a, ha, he⟩
      · exact Or.inl hp
      · exact Or.inr ⟨a.castSucc, ha, he.trans (circuitAppend_old g v a).symm⟩
    · rcases hq with hq | ⟨a, ha, he⟩
      · exact Or.inl hq
      · exact Or.inr ⟨a.castSucc, ha, he.trans (circuitAppend_old g v a).symm⟩
    · simpa only [circuitAppend, dif_pos hi] using hop
  · have hival : i.val = s := by omega
    refine ⟨p, q, ?_, ?_, ?_⟩
    · rcases hp with hp | ⟨a, he⟩
      · exact Or.inl hp
      · refine Or.inr ⟨a.castSucc, ?_, he.trans (circuitAppend_old g v a).symm⟩
        change a.val < i.val
        omega
    · rcases hq with hq | ⟨a, he⟩
      · exact Or.inl hq
      · refine Or.inr ⟨a.castSucc, ?_, he.trans (circuitAppend_old g v a).symm⟩
        change a.val < i.val
        omega
    · simpa only [circuitAppend, dif_neg hi] using hv

inductive CExpr (σ : Type*) where
  | leaf : MvPolynomial σ ℂ → CExpr σ
  | add : CExpr σ → CExpr σ → CExpr σ
  | mul : CExpr σ → CExpr σ → CExpr σ

def CExpr.value : CExpr σ → MvPolynomial σ ℂ
  | .leaf p => p
  | .add p q => p.value + q.value
  | .mul p q => p.value * q.value

def CExpr.cost : CExpr σ → ℕ
  | .leaf _ => 0
  | .add p q => p.cost + q.cost + 1
  | .mul p q => p.cost + q.cost + 1

def CExpr.Valid {s : ℕ} (g : Fin s → MvPolynomial σ ℂ) : CExpr σ → Prop
  | .leaf p => CircuitAvailable g p
  | .add p q => p.Valid g ∧ q.Valid g
  | .mul p q => p.Valid g ∧ q.Valid g

lemma CExpr.Valid.mono {s t : ℕ} {g : Fin s → MvPolynomial σ ℂ}
    {h : Fin t → MvPolynomial σ ℂ} (hgh : CircuitExtends g h)
    {e : CExpr σ} (he : e.Valid g) : e.Valid h := by
  induction e with
  | leaf p => exact hgh.available he
  | add p q hp hq => exact ⟨hp he.1, hq he.2⟩
  | mul p q hp hq => exact ⟨hp he.1, hq he.2⟩

lemma compile_expression (e : CExpr σ) {s : ℕ} (g : Fin s → MvPolynomial σ ℂ)
    (hg : CircuitValid g) (he : e.Valid g) :
    ∃ (t : ℕ) (h : Fin t → MvPolynomial σ ℂ), CircuitValid h ∧
      t ≤ s + e.cost ∧ CircuitExtends g h ∧ CircuitAvailable h e.value := by
  induction e generalizing s with
  | leaf p => exact ⟨s, g, hg, le_rfl, CircuitExtends.refl g, he⟩
  | add p q ihp ihq =>
    obtain ⟨t, h, hh, ht, hgh, hp⟩ := ihp g hg he.1
    obtain ⟨u, k, hk, hu, hhk, hq⟩ := ihq h hh (CExpr.Valid.mono hgh he.2)
    refine ⟨u + 1, circuitAppend k (p.value + q.value),
      circuitAppend_valid hk (hhk.available hp) hq (Or.inl rfl), ?_,
      (hgh.trans hhk).trans (circuitAppend_extends _ _), circuitAppend_available _ _⟩
    change u + 1 ≤ s + (p.cost + q.cost + 1)
    omega
  | mul p q ihp ihq =>
    obtain ⟨t, h, hh, ht, hgh, hp⟩ := ihp g hg he.1
    obtain ⟨u, k, hk, hu, hhk, hq⟩ := ihq h hh (CExpr.Valid.mono hgh he.2)
    refine ⟨u + 1, circuitAppend k (p.value * q.value),
      circuitAppend_valid hk (hhk.available hp) hq (Or.inr rfl), ?_,
      (hgh.trans hhk).trans (circuitAppend_extends _ _), circuitAppend_available _ _⟩
    change u + 1 ≤ s + (p.cost + q.cost + 1)
    omega

lemma compile_family (n : ℕ) {s : ℕ} (g : Fin s → MvPolynomial σ ℂ)
    (hg : CircuitValid g) (f : Fin n → CExpr σ) (hf : ∀ i, (f i).Valid g)
    (B : ℕ) (hB : ∀ i, (f i).cost ≤ B) :
    ∃ (t : ℕ) (h : Fin t → MvPolynomial σ ℂ), CircuitValid h ∧
      t ≤ s + n * B ∧ CircuitExtends g h ∧ ∀ i, CircuitAvailable h (f i).value := by
  induction n generalizing s with
  | zero =>
    exact ⟨s, g, hg, by simp, CircuitExtends.refl g, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨t, h, hh, ht, hgh, hav⟩ :=
      ih g hg (fun i => f i.castSucc) (fun i => hf i.castSucc) (fun i => hB i.castSucc)
    obtain ⟨u, k, hk, hu, hhk, hlast⟩ :=
      compile_expression (f (Fin.last n)) h hh (CExpr.Valid.mono hgh (hf (Fin.last n)))
    refine ⟨u, k, hk, ?_, hgh.trans hhk, ?_⟩
    · have hcost := hB (Fin.last n)
      rw [Nat.succ_mul]
      omega
    · intro i
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast i => exact hhk.available (hav i)

def sumExpression (f : ℕ → CExpr σ) : ℕ → CExpr σ
  | 0 => .leaf 0
  | n + 1 => .add (sumExpression f n) (f n)

lemma sumExpression_value (f : ℕ → CExpr σ) (n : ℕ) :
    (sumExpression f n).value = ∑ i ∈ Finset.range n, (f i).value := by
  induction n with
  | zero => simp [sumExpression, CExpr.value]
  | succ n ih => simp [sumExpression, CExpr.value, ih, Finset.sum_range_succ]

lemma sumExpression_cost (f : ℕ → CExpr σ) (n : ℕ)
    (hf : ∀ i < n, (f i).cost ≤ 1) : (sumExpression f n).cost ≤ 2 * n := by
  induction n with
  | zero => simp [sumExpression, CExpr.cost]
  | succ n ih =>
    have hprev := ih (fun i hi => hf i (by omega))
    have hlast := hf n (by omega)
    change (sumExpression f n).cost + (f n).cost + 1 ≤ 2 * (n + 1)
    omega

lemma sumExpression_valid {s : ℕ} (g : Fin s → MvPolynomial σ ℂ)
    (f : ℕ → CExpr σ) (n : ℕ) (hf : ∀ i < n, (f i).Valid g) :
    (sumExpression f n).Valid g := by
  induction n with
  | zero => exact Or.inl (by simp)
  | succ n ih =>
    exact ⟨ih (fun i hi => hf i (by omega)), hf n (by omega)⟩

lemma component_product (d : ℕ) (p q : MvPolynomial σ ℂ) :
    homogeneousComponent d (p * q) =
      ∑ i ∈ Finset.range (d + 1),
        homogeneousComponent i p * homogeneousComponent (d - i) q := by
  letI : GradedAlgebra (homogeneousSubmodule σ ℂ) := MvPolynomial.gradedAlgebra
  let A := homogeneousSubmodule σ ℂ
  have h (x : MvPolynomial σ ℂ) (j : ℕ) :
      (DirectSum.decompose A x j : MvPolynomial σ ℂ) = homogeneousComponent j x :=
    MvPolynomial.decomposition.decompose'_apply x j
  rw [← h]
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  simp_rw [h]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _

lemma component_degree_le (d : ℕ) (p : MvPolynomial σ ℂ) :
    (homogeneousComponent d p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_le_of_support_subset
  rw [support_homogeneousComponent]
  exact Finset.filter_subset _ _

lemma component_expression {s D : ℕ} (g : Fin s → MvPolynomial σ ℂ)
    (p q v : MvPolynomial σ ℂ) (hv : v = p + q ∨ v = p * q)
    (hp : ∀ k ≤ D, CircuitAvailable g (homogeneousComponent k p))
    (hq : ∀ k ≤ D, CircuitAvailable g (homogeneousComponent k q))
    (k : Fin (D + 1)) :
    ∃ e : CExpr σ, e.Valid g ∧ e.value = homogeneousComponent k.val v ∧
      e.cost ≤ 2 * (D + 1) := by
  rcases hv with rfl | rfl
  · refine ⟨.add (.leaf (homogeneousComponent k.val p))
        (.leaf (homogeneousComponent k.val q)),
      ⟨hp _ (by omega), hq _ (by omega)⟩, ?_, ?_⟩
    · simp [CExpr.value]
    · simp [CExpr.cost]
      omega
  · let f (i : ℕ) : CExpr σ := .mul (.leaf (homogeneousComponent i p))
        (.leaf (homogeneousComponent (k.val - i) q))
    refine ⟨sumExpression f (k.val + 1), ?_, ?_, ?_⟩
    · apply sumExpression_valid
      intro i hi
      exact ⟨hp i (by omega), hq (k.val - i) (by omega)⟩
    · rw [sumExpression_value, component_product]
      rfl
    · exact (sumExpression_cost f (k.val + 1) (fun _ _ => by simp [f, CExpr.cost])).trans
        (Nat.mul_le_mul_left 2 (by omega))

lemma circuit_restrict_valid {s : ℕ} {g : Fin (s + 1) → MvPolynomial σ ℂ}
    (hg : CircuitValid g) : CircuitValid (fun i : Fin s => g i.castSucc) := by
  intro i
  obtain ⟨p, q, hp, hq, he⟩ := hg i.castSucc
  refine ⟨p, q, ?_, ?_, he⟩
  · rcases hp with hp | ⟨a, ha, he⟩
    · exact Or.inl hp
    · have has : a.val < s := by have := i.isLt; change a.val < i.val at ha; omega
      exact Or.inr ⟨⟨a.val, has⟩, ha, he⟩
  · rcases hq with hq | ⟨a, ha, he⟩
    · exact Or.inl hq
    · have has : a.val < s := by have := i.isLt; change a.val < i.val at ha; omega
      exact Or.inr ⟨⟨a.val, has⟩, ha, he⟩

lemma component_available_of_operand {s t D : ℕ}
    {g : Fin (s + 1) → MvPolynomial σ ℂ} {h : Fin t → MvPolynomial σ ℂ}
    (hh : ∀ (i : Fin s) (k : Fin (D + 1)),
      CircuitAvailable h (homogeneousComponent k.val (g i.castSucc)))
    {p : MvPolynomial σ ℂ}
    (hp : p.totalDegree ≤ 1 ∨ ∃ a < Fin.last s, p = g a) :
    ∀ k ≤ D, CircuitAvailable h (homogeneousComponent k p) := by
  intro k hk
  rcases hp with hp | ⟨a, ha, rfl⟩
  · exact Or.inl ((component_degree_le k p).trans hp)
  · have has : a.val < s := ha
    exact hh ⟨a.val, has⟩ ⟨k, by omega⟩

lemma compile_components (D : ℕ) {s : ℕ} (g : Fin s → MvPolynomial σ ℂ)
    (hg : CircuitValid g) :
    ∃ (t : ℕ) (h : Fin t → MvPolynomial σ ℂ), CircuitValid h ∧
      t ≤ ((D + 1) * (2 * (D + 1))) * s ∧
      ∀ (i : Fin s) (k : Fin (D + 1)),
        CircuitAvailable h (homogeneousComponent k.val (g i)) := by
  induction s with
  | zero =>
    refine ⟨0, Fin.elim0, ?_, by simp, fun i => i.elim0⟩
    intro i
    exact i.elim0
  | succ s ih =>
    obtain ⟨t, h, hh, ht, hav⟩ :=
      ih (fun i : Fin s => g i.castSucc) (circuit_restrict_valid hg)
    obtain ⟨p, q, hp, hq, hv⟩ := hg (Fin.last s)
    have hpa := component_available_of_operand hav hp
    have hqa := component_available_of_operand hav hq
    choose e he heq hecost using component_expression h p q (g (Fin.last s)) hv hpa hqa
    obtain ⟨u, k, hk, hu, hhk, hout⟩ :=
      compile_family (D + 1) h hh e he (2 * (D + 1)) hecost
    refine ⟨u, k, hk, ?_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · intro i d
      induction i using Fin.lastCases with
      | last => simpa only [heq] using hout d
      | cast i => exact hhk.available (hav i d)

lemma projected_degree_le (z : σ → τ ⊕ ℂ) (p : MvPolynomial σ ℂ) :
    (aeval (fun i => Sum.elim X C (z i)) p).totalDegree ≤ p.totalDegree := by
  classical
  let f (i : σ) : MvPolynomial τ ℂ := Sum.elim X C (z i)
  have hf (i : σ) : (f i).totalDegree ≤ 1 := by
    rcases hz : z i with x | c <;> simp [f, hz]
  change (aeval f p).totalDegree ≤ p.totalDegree
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial]
  change (C (p.coeff d) * d.prod (fun i k => f i ^ k)).totalDegree ≤ p.totalDegree
  calc
    _ ≤ (C (p.coeff d) : MvPolynomial τ ℂ).totalDegree +
        (d.prod (fun i k => f i ^ k)).totalDegree := totalDegree_mul _ _
    _ = (d.prod (fun i k => f i ^ k)).totalDegree := by simp
    _ ≤ ∑ i ∈ d.support, (f i ^ d i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ d.support, d i := by
      apply Finset.sum_le_sum
      intro i hi
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hf i))
    _ ≤ p.totalDegree := le_totalDegree hd

lemma CircuitValid.projected {s : ℕ} {g : Fin s → MvPolynomial σ ℂ}
    (hg : CircuitValid g) (z : σ → τ ⊕ ℂ) :
    CircuitValid (fun i => aeval (fun x => Sum.elim X C (z x)) (g i)) := by
  intro i
  obtain ⟨p, q, hp, hq, he⟩ := hg i
  refine ⟨aeval (fun x => Sum.elim X C (z x)) p,
    aeval (fun x => Sum.elim X C (z x)) q, ?_, ?_, ?_⟩
  · rcases hp with hp | ⟨a, ha, rfl⟩
    · exact Or.inl ((projected_degree_le z p).trans hp)
    · exact Or.inr ⟨a, ha, rfl⟩
  · rcases hq with hq | ⟨a, ha, rfl⟩
    · exact Or.inl ((projected_degree_le z q).trans hq)
    · exact Or.inr ⟨a, ha, rfl⟩
  · rcases he with he | he
    · exact Or.inl (by dsimp only; rw [he, map_add])
    · exact Or.inr (by dsimp only; rw [he, map_mul])

lemma projected_component_circuit (D : ℕ) {s : ℕ}
    (g : Fin s → MvPolynomial σ ℂ) (hg : CircuitValid g)
    (i : Fin s) (z : σ → τ ⊕ ℂ) :
    ∃ (t : ℕ) (h : Fin t → MvPolynomial τ ℂ), CircuitValid h ∧
      t ≤ 5 * (D + 1) ^ 2 * (s + 1) ∧
      ∃ o, h o = aeval (fun x => Sum.elim X C (z x)) (homogeneousComponent D (g i)) := by
  obtain ⟨t, h, hh, ht, hav⟩ := compile_components D g hg
  let v := homogeneousComponent D (g i)
  have hv : CircuitAvailable h v := hav i ⟨D, by omega⟩
  have hzero : CircuitAvailable h 0 := Or.inl (by simp)
  let k := circuitAppend h v
  have hk : CircuitValid k := circuitAppend_valid hh hv hzero (Or.inl (by simp [v]))
  refine ⟨t + 1, fun j => aeval (fun x => Sum.elim X C (z x)) (k j),
    hk.projected z, ?_, Fin.last t, ?_⟩
  · nlinarith [Nat.zero_le s, Nat.zero_le D]
  · dsimp only
    rw [show k (Fin.last t) = v from circuitAppend_last h v]

end
end S230

noncomputable section

namespace S230

open Filter
open scoped Topology

lemma polynomial_lt_stretched_exp (B : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, B * (n : ℝ) ^ k < (2 : ℝ) ^ ((n : ℝ) ^ r) := by
  have hnlim : Tendsto (fun n : ℕ => (n : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have hlim := (tendsto_exp_mul_div_rpow_atTop ((k : ℝ) / r)
    (Real.log 2) (Real.log_pos (by norm_num))).comp hnlim
  have hb := hlim.eventually (eventually_gt_atTop B)
  filter_upwards [hb, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : ((n : ℝ) ^ r) ^ ((k : ℝ) / r) = (n : ℝ) ^ k := by
    rw [← Real.rpow_mul hn0.le]
    have hexp : r * ((k : ℝ) / r) = k := by field_simp
    rw [hexp, Real.rpow_natCast]
  change B < Real.exp (Real.log 2 * (n : ℝ) ^ r) /
    ((n : ℝ) ^ r) ^ ((k : ℝ) / r) at hn
  rw [he] at hn
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (lt_div_iff₀ (pow_pos hn0 k)).mp hn

lemma polynomial_padding_tendsto {C d : ℕ} (hC : 0 < C) (hd : 0 < d) :
    Tendsto (fun n : ℕ => C * n ^ d) atTop atTop := by
  apply tendsto_atTop_mono (fun n => ?_) tendsto_id
  by_cases hn : n = 0
  · simp [hn]
  calc
    n = n ^ 1 := (pow_one n).symm
    _ ≤ n ^ d := Nat.pow_le_pow_right (by omega) hd
    _ ≤ C * n ^ d := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right (n ^ d) (show 1 ≤ C by omega)

lemma overhead_lt_hard_bound (C d c k : ℕ) (hC : 0 < C) (hd : 0 < d)
    (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      (c : ℝ) * (((C * n ^ d : ℕ) : ℝ) + 1) ^ k *
          ((2 : ℝ) ^ (((C * n ^ d : ℕ) : ℝ) ^ δ) + 1) <
        (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
  let r : ℝ := ε / 2
  let δ : ℝ := r / d
  have hr : 0 < r := by dsimp [r]; positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  let B : ℝ := 2 * c * ((C : ℝ) + 1) ^ k
  have hp := polynomial_lt_stretched_exp B (d * k) hr
  have hnlim : Tendsto (fun n : ℕ => (n : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have hlarge := hnlim.eventually (eventually_gt_atTop ((C : ℝ) ^ δ + 1))
  filter_upwards [hp, hlarge, eventually_ge_atTop (1 : ℕ)] with n hpoly hlarge hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hnR
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hnd : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ hnR
  have hN : (((C * n ^ d : ℕ) : ℝ) + 1) ≤ ((C : ℝ) + 1) * (n : ℝ) ^ d := by
    push_cast
    nlinarith
  have hNk : ((((C * n ^ d : ℕ) : ℝ) + 1) ^ k) ≤
      ((C : ℝ) + 1) ^ k * (n : ℝ) ^ (d * k) := by
    calc
      _ ≤ (((C : ℝ) + 1) * (n : ℝ) ^ d) ^ k := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hNδ : (((C * n ^ d : ℕ) : ℝ) ^ δ) =
      (C : ℝ) ^ δ * (n : ℝ) ^ r := by
    push_cast
    rw [Real.mul_rpow hC0 (pow_nonneg hn0.le d), ← Real.rpow_natCast,
      ← Real.rpow_mul hn0.le]
    have he : (d : ℝ) * δ = r := by dsimp [δ]; field_simp
    rw [he]
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ (((C * n ^ d : ℕ) : ℝ) ^ δ) :=
    Real.one_le_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have ht : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos hn0 r
  have hexp : (n : ℝ) ^ r + (((C * n ^ d : ℕ) : ℝ) ^ δ) < (n : ℝ) ^ ε := by
    rw [hNδ]
    have hh := mul_lt_mul_of_pos_right hlarge ht
    have hs : (n : ℝ) ^ r * (n : ℝ) ^ r = (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn0]
      congr 1
      dsimp [r]
      ring
    rw [hs] at hh
    nlinarith
  calc
    (c : ℝ) * (((C * n ^ d : ℕ) : ℝ) + 1) ^ k *
          ((2 : ℝ) ^ (((C * n ^ d : ℕ) : ℝ) ^ δ) + 1)
        ≤ (c : ℝ) * (((C : ℝ) + 1) ^ k * (n : ℝ) ^ (d * k)) *
          (2 * (2 : ℝ) ^ (((C * n ^ d : ℕ) : ℝ) ^ δ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNk hc0)
              (by linarith) (by positivity) (by positivity)
    _ = (B * (n : ℝ) ^ (d * k)) *
          (2 : ℝ) ^ (((C * n ^ d : ℕ) : ℝ) ^ δ) := by dsimp [B]; ring
    _ < ((2 : ℝ) ^ ((n : ℝ) ^ r)) *
          (2 : ℝ) ^ (((C * n ^ d : ℕ) : ℝ) ^ δ) :=
      mul_lt_mul_of_pos_right hpoly (Real.rpow_pos_of_pos (by norm_num) _)
    _ = (2 : ℝ) ^ ((n : ℝ) ^ r + (((C * n ^ d : ℕ) : ℝ) ^ δ)) :=
      (Real.rpow_add (by norm_num) _ _).symm
    _ < (2 : ℝ) ^ ((n : ℝ) ^ ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp

end S230

end

noncomputable section

open Filter
open scoped Classical BigOperators Topology

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro hhard hsmall
  obtain ⟨ε, A, b, j, f, hε, hA, hb, hj, hf, hsize, hproj, hhard⟩ := hhard
  let C : ℕ := 4 * A ^ 6
  let d : ℕ := b * 6
  let N : ℕ → ℕ := fun n => C * n ^ d
  have hC : 0 < C := by dsimp [C]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨δ, hδ, hcost⟩ := S230.overhead_lt_hard_bound C d 5 2 hC hd (by decide) hε
  have hNlim : Tendsto N atTop atTop := S230.polynomial_padding_tendsto hC hd
  have hsmallN := hNlim.eventually (hsmall δ hδ)
  obtain ⟨n, hnsize, hnsmall, hncost, hnhard⟩ :=
    (hsize.and (hsmallN.and (hcost.and hhard))).exists
  have hgraphsize : 4 * (j n) ^ 6 ≤ N n := by
    calc
      4 * (j n) ^ 6 ≤ 4 * (A * n ^ b) ^ 6 := by gcongr
      _ = N n := by
        dsimp [N, C, d]
        rw [mul_pow, ← pow_mul]
        ring
  obtain ⟨m, k, E, p, hmk, hp⟩ := S230.hamiltonian_projection (j n) (N n) (hj n) hgraphsize
  obtain ⟨q, hq⟩ := hproj n
  change f n = S230.project q (S230.hcp (j n)) at hq
  let z : ((Fin m ⊕ Fin k) × Bool) → (Fin n × Bool) ⊕ ℂ :=
    fun v => (p v).elim q Sum.inr
  have hz : S230.project z (S230.bipPoly m k E) = f n := by
    dsimp only [z]
    rw [← S230.project_comp, hp]
    exact hq.symm
  obtain ⟨s, g, hs, hg, i, hi⟩ := hnsmall m k E hmk
  change S230.CircuitValid g at hg
  change MvPolynomial.homogeneousComponent (N n) (g i) = S230.bipPoly m k E at hi
  obtain ⟨t, h, hh, ht, o, ho⟩ := S230.projected_component_circuit (N n) g hg i z
  change h o = S230.project z (MvPolynomial.homogeneousComponent (N n) (g i)) at ho
  rw [hi, hz] at ho
  have hlower : (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ (t : ℝ) := by
    apply hnhard t h hh
    refine ⟨o, ?_⟩
    rw [ho]
    exact MvPolynomial.homogeneousComponent_eq_self (hf n)
  have htR : (t : ℝ) ≤ 5 * ((N n : ℝ) + 1) ^ 2 * ((s : ℝ) + 1) := by
    exact_mod_cast ht
  have hupper : (t : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
    calc
      (t : ℝ) ≤ 5 * ((N n : ℝ) + 1) ^ 2 * ((s : ℝ) + 1) := htR
      _ ≤ 5 * ((N n : ℝ) + 1) ^ 2 *
          ((2 : ℝ) ^ ((N n : ℝ) ^ δ) + 1) := by gcongr
      _ < (2 : ℝ) ^ ((n : ℝ) ^ ε) := hncost
  exact (not_lt_of_ge hlower) hupper

end
