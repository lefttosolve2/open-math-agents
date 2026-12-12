import OMAStatements.S_mo_495822
import Mathlib

-- Problem: mo-495822
-- Upstream: https://mathoverflow.net/questions/495822
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section

noncomputable section
namespace OMA.Aux_mo_495822

open OMA.S_mo_495822
open scoped unitInterval

variable {M N W V Y : Type} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace W] [TopologicalSpace V] [TopologicalSpace Y]

omit [TopologicalSpace N] [TopologicalSpace W] [TopologicalSpace V] in
private theorem join_eq (b : N → W) (c : N → V) (y : N) :
    left b c (b y) = right b c (c y) :=
  Quot.sound ⟨y, rfl, rfl⟩

private def joinMap {b : N → W} {c : N → V} (l : W → Y) (r : V → Y)
    (hl : Continuous l) (hr : Continuous r) (h : ∀ y, l (b y) = r (c y)) :
    C(JoinSpace b c, Y) := by
  have respect : ∀ s t, seam b c s t → Sum.elim l r s = Sum.elim l r t := by
    rintro _ _ ⟨y, rfl, rfl⟩
    exact h y
  exact ⟨Quot.lift (Sum.elim l r) respect, continuous_quot_lift _ (hl.sumElim hr)⟩

private def torusMap (f : M ≃ₜ M) (l : C(M × I, Y))
    (h : ∀ x, l (x, 0) = l (f x, 1)) : C(Torus f, Y) := by
  have respect : ∀ s t, ends f s t → l s = l t := by
    rintro _ _ ⟨x, rfl, rfl⟩
    exact h x
  exact ⟨Quot.lift l respect, continuous_quot_lift _ l.continuous⟩

theorem homotopyOfLift {X : Type} [TopologicalSpace X]
    (p r : C(X, AddCircle (1 : ℝ))) (u : C(X, ℝ))
    (h : ∀ x, p x - r x = (u x : AddCircle (1 : ℝ))) : p.Homotopic r := by
  refine ⟨{ toFun := fun z => p z.2 - (((z.1 : ℝ) * u z.2 : ℝ) : AddCircle (1 : ℝ))
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · exact (p.continuous.comp continuous_snd).sub
      ((AddCircle.continuous_mk' (1 : ℝ)).comp
        ((continuous_subtype_val.comp continuous_fst).mul
          (u.continuous.comp continuous_snd)))
  · intro x
    change p x - (((0 : ℝ) * u x : ℝ) : AddCircle (1 : ℝ)) = p x
    rw [zero_mul, AddCircle.coe_zero, sub_zero]
  · intro x
    change p x - (((1 : ℝ) * u x : ℝ) : AddCircle (1 : ℝ)) = r x
    rw [one_mul, ← h x, sub_sub_cancel]

theorem compare (f : M ≃ₜ M) (g : N ≃ₜ N)
    (a : M → W) (b : N → W) (c : N → V) (d : M → V)
    (A : JoinSpace b c ≃ₜ M × I) (B : JoinSpace d a ≃ₜ N × I)
    (e : W ≃ₜ W)
    (ha : ∀ x, A (left b c (a x)) = (x, 0))
    (hd : ∀ x, A (right b c (d x)) = (x, 1))
    (hc : ∀ y, B (left d a (c y)) = (y, 0))
    (hb : ∀ y, B (right d a (b y)) = (y, 1))
    (ea : ∀ x, e (a x) = a (f x)) (eb : ∀ y, e (b y) = b (g y)) :
    (∃ k : C(Torus f, Torus g),
      (∀ w, k (q f (A (left b c w))) = q g (B (right d a (e w)))) ∧
      (∀ v, k (q f (A (right b c v))) = q g (B (left d a v)))) ∧
    (∀ k : C(Torus f, Torus g),
      (∀ w, k (q f (A (left b c w))) = q g (B (right d a (e w)))) →
      (∀ v, k (q f (A (right b c v))) = q g (B (left d a v))) →
      ((proj g).comp k).Homotopic (proj f)) := by
  let BW : W → N × I := fun w => B (right d a (e w))
  let BV : V → N × I := fun v => B (left d a v)
  have cBW : Continuous BW :=
    B.continuous.comp ((continuous_quot_mk.comp continuous_inr).comp e.continuous)
  have cBV : Continuous BV := B.continuous.comp (continuous_quot_mk.comp continuous_inl)
  have BWb y : BW (b y) = (g y, 1) := by
    change B (right d a (e (b y))) = _
    rw [eb, hb]
  have BVc y : BV (c y) = (y, 0) := hc y
  have boundary x : BW (a x) = BV (d (f x)) := by
    change B (right d a (e (a x))) = B (left d a (d (f x)))
    rw [ea, join_eq d a]
  have cAW : Continuous (fun w => A (left b c w)) :=
    A.continuous.comp (continuous_quot_mk.comp continuous_inl)
  have cAV : Continuous (fun v => A (right b c v)) :=
    A.continuous.comp (continuous_quot_mk.comp continuous_inr)
  let Ainv : C(M × I, JoinSpace b c) := ⟨A.symm, A.symm.continuous⟩
  have invA (z : JoinSpace b c) : Ainv (A z) = z := A.symm_apply_apply z
  have inv0 x : Ainv (x, 0) = left b c (a x) := by rw [← ha x, invA]
  have inv1 x : Ainv (x, 1) = right b c (d x) := by rw [← hd x, invA]
  have cq : Continuous (q g) := continuous_quot_mk
  constructor
  · let K := joinMap (fun w => q g (BW w)) (fun v => q g (BV v))
        (cq.comp cBW) (cq.comp cBV) (fun y => by
          rw [BWb, BVc]
          exact (Quot.sound (r := ends g) ⟨y, rfl, rfl⟩).symm)
    have hK x : K (Ainv (x, 0)) = K (Ainv (f x, 1)) := by
      rw [inv0, inv1]
      exact congrArg (q g) (boundary x)
    refine ⟨torusMap f (K.comp Ainv) hK, ?_, ?_⟩
    · intro w
      change K (Ainv (A (left b c w))) = _
      rw [invA]
      rfl
    · intro v
      change K (Ainv (A (right b c v))) = _
      rw [invA]
      rfl
  · intro k kw kv
    let l : W → ℝ := fun w => ((BW w).2 : ℝ) - ((A (left b c w)).2 : ℝ) - 1
    let r : V → ℝ := fun v => ((BV v).2 : ℝ) - ((A (right b c v)).2 : ℝ)
    have ct : Continuous (fun z : I => (z : ℝ)) := continuous_subtype_val
    have cl : Continuous l :=
      (((ct.comp continuous_snd).comp cBW).sub
        ((ct.comp continuous_snd).comp cAW)).sub continuous_const
    have cr : Continuous r :=
      ((ct.comp continuous_snd).comp cBV).sub ((ct.comp continuous_snd).comp cAV)
    have hs y : l (b y) = r (c y) := by
      dsimp only [l, r]
      rw [BWb, BVc, join_eq b c]
      change 1 - _ - 1 = 0 - _
      ring
    let U := joinMap l r cl cr hs
    have hU x : U (Ainv (x, 0)) = U (Ainv (f x, 1)) := by
      rw [inv0, inv1]
      change l (a x) = r (d (f x))
      dsimp only [l, r]
      rw [boundary, ha, hd]
      change _ - 0 - 1 = _ - 1
      rw [sub_zero]
    let u := torusMap f (U.comp Ainv) hU
    apply homotopyOfLift _ _ u
    intro z
    refine Quot.inductionOn z ?_
    intro z
    obtain ⟨j, rfl⟩ := A.surjective z
    refine Quot.inductionOn j ?_
    intro s
    cases s with
    | inl w =>
      change proj g (k (q f (A (left b c w)))) - proj f (q f (A (left b c w))) =
        (U (Ainv (A (left b c w))) : AddCircle (1 : ℝ))
      rw [kw, invA]
      change ((BW w).2 : AddCircle (1 : ℝ)) - ((A (left b c w)).2 : AddCircle (1 : ℝ)) =
        (l w : AddCircle (1 : ℝ))
      simp only [l, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    | inr v =>
      change proj g (k (q f (A (right b c v)))) - proj f (q f (A (right b c v))) =
        (U (Ainv (A (right b c v))) : AddCircle (1 : ℝ))
      rw [kv, invA]
      change ((BV v).2 : AddCircle (1 : ℝ)) - ((A (right b c v)).2 : AddCircle (1 : ℝ)) =
        (r v : AddCircle (1 : ℝ))
      rw [show r v = ((BV v).2 : ℝ) - ((A (right b c v)).2 : ℝ) from rfl, AddCircle.coe_sub]

end OMA.Aux_mo_495822

theorem OMA.solution : type_of% @OMA.S_mo_495822.main := by
  constructor
  · intro M N W V _ _ _ _ f g a b c d A B e ha hd hc hb ea eb
    exact OMA.Aux_mo_495822.compare f g a b c d A B e ha hd hc hb ea eb
  · intro X _ p r u h
    exact OMA.Aux_mo_495822.homotopyOfLift p r u h
