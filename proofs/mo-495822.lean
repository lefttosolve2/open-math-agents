import OMAStatements.S_mo_495822
import Mathlib

-- Credit: @pankajarm

open scoped unitInterval

namespace OMA.X495822
open OMA.S_mo_495822

theorem part2 {X : Type} [TopologicalSpace X] (p r : C(X, AddCircle (1 : ℝ))) (u : C(X, ℝ))
    (h : ∀ x, p x - r x = (u x : AddCircle (1 : ℝ))) : p.Homotopic r := by
  refine ⟨{ toFun := fun z => p z.2 - (((z.1 : ℝ) * u z.2 : ℝ) : AddCircle (1 : ℝ))
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · refine (p.continuous.comp continuous_snd).sub ((AddCircle.continuous_mk' (1 : ℝ)).comp ?_)
    exact (continuous_subtype_val.comp continuous_fst).mul (u.continuous.comp continuous_snd)
  · intro x; simp
  · intro x
    simp only [Set.Icc.coe_one, one_mul]
    rw [← h x]; abel

theorem cont_left {N W V : Type} [TopologicalSpace W] [TopologicalSpace V]
    (b : N → W) (c : N → V) : Continuous (left b c) :=
  continuous_quot_mk.comp continuous_inl

theorem cont_right {N W V : Type} [TopologicalSpace W] [TopologicalSpace V]
    (b : N → W) (c : N → V) : Continuous (right b c) :=
  continuous_quot_mk.comp continuous_inr

theorem cont_q {M : Type} [TopologicalSpace M] (f : M ≃ₜ M) : Continuous (q f) :=
  continuous_quot_mk

theorem seam_eq {M W V : Type} (d : M → V) (a : M → W) (x : M) :
    right d a (a x) = left d a (d x) :=
  (Quot.sound ⟨x, rfl, rfl⟩).symm

theorem ends_eq {N : Type} [TopologicalSpace N] (g : N ≃ₜ N) (y : N) :
    q g (g y, 1) = q g (y, 0) :=
  (Quot.sound ⟨y, rfl, rfl⟩).symm

end OMA.X495822

open OMA.X495822 in
theorem OMA.solution : type_of% @OMA.S_mo_495822.main := by
  open OMA.S_mo_495822 in
  refine ⟨?_, fun X _ p r u h => part2 p r u h⟩
  intro M N W V _ _ _ _ f g a b c d A B e hA0 hA1 hB0 hB1 hea heb
  have eA0 : ∀ x, A.symm (x, 0) = left b c (a x) := fun x => by rw [← hA0 x, A.symm_apply_apply]
  have eA1 : ∀ x, A.symm (x, 1) = right b c (d x) := fun x => by rw [← hA1 x, A.symm_apply_apply]
  constructor
  · let Kf : W ⊕ V → Torus g :=
      Sum.elim (fun w => q g (B (right d a (e w)))) (fun v => q g (B (left d a v)))
    have hKf : ∀ s t, seam b c s t → Kf s = Kf t := by
      rintro _ _ ⟨y, rfl, rfl⟩
      simp only [Kf, Sum.elim_inl, Sum.elim_inr, heb, hB0, hB1]
      exact ends_eq g y
    have hKc : Continuous Kf := by
      refine continuous_sum_dom.2 ⟨?_, ?_⟩
      · exact (cont_q g).comp (B.continuous.comp ((cont_right d a).comp e.continuous))
      · exact (cont_q g).comp (B.continuous.comp (cont_left d a))
    let K' : JoinSpace b c → Torus g := Quot.lift Kf hKf
    have hK'c : Continuous K' := continuous_quot_lift _ hKc
    let k0 : M × I → Torus g := fun z => K' (A.symm z)
    have hk0 : ∀ s t, ends f s t → k0 s = k0 t := by
      rintro _ _ ⟨x, rfl, rfl⟩
      simp only [k0, eA0, eA1]
      show q g (B (right d a (e (a x)))) = q g (B (left d a (d (f x))))
      rw [hea, seam_eq]
    refine ⟨⟨Quot.lift k0 hk0, continuous_quot_lift _ (hK'c.comp A.symm.continuous)⟩,
      fun w => ?_, fun v => ?_⟩
    · show K' (A.symm (A (left b c w))) = _
      rw [A.symm_apply_apply]; rfl
    · show K' (A.symm (A (right b c v))) = _
      rw [A.symm_apply_apply]; rfl
  · intro k hk1 hk2
    let Uf : W ⊕ V → ℝ :=
      Sum.elim (fun w => ((B (right d a (e w))).2 : ℝ)) (fun v => ((B (left d a v)).2 : ℝ) + 1)
    have hUf : ∀ s t, seam b c s t → Uf s = Uf t := by
      rintro _ _ ⟨y, rfl, rfl⟩
      simp only [Uf, Sum.elim_inl, Sum.elim_inr, heb, hB0, hB1]
      simp
    have hUc : Continuous Uf := by
      refine continuous_sum_dom.2 ⟨?_, ?_⟩
      · exact continuous_subtype_val.comp (continuous_snd.comp
          (B.continuous.comp ((cont_right d a).comp e.continuous)))
      · exact (continuous_subtype_val.comp (continuous_snd.comp
          (B.continuous.comp (cont_left d a)))).add continuous_const
    let U' : JoinSpace b c → ℝ := Quot.lift Uf hUf
    have hU'c : Continuous U' := continuous_quot_lift _ hUc
    let u0 : M × I → ℝ := fun z => U' (A.symm z) - (z.2 : ℝ)
    have hu0 : ∀ s t, ends f s t → u0 s = u0 t := by
      rintro _ _ ⟨x, rfl, rfl⟩
      simp only [u0, eA0, eA1]
      show ((B (right d a (e (a x)))).2 : ℝ) - ((0 : I) : ℝ) =
        ((B (left d a (d (f x)))).2 : ℝ) + 1 - ((1 : I) : ℝ)
      rw [hea, seam_eq]
      simp
    have hu0c : Continuous u0 :=
      (hU'c.comp A.symm.continuous).sub (continuous_subtype_val.comp continuous_snd)
    let u : C(Torus f, ℝ) := ⟨Quot.lift u0 hu0, continuous_quot_lift _ hu0c⟩
    refine part2 ((proj g).comp k) (proj f) u ?_
    intro z
    induction z using Quot.ind with
    | mk mz =>
      obtain ⟨zz, rfl⟩ := A.surjective mz
      induction zz using Quot.ind with
      | mk s =>
        rcases s with w | v
        · have e1 := hk1 w
          change (proj g) (k (q f (A (left b c w)))) - (proj f) (q f (A (left b c w))) =
            ((U' (A.symm (A (left b c w))) - ((A (left b c w)).2 : ℝ) : ℝ) : AddCircle (1 : ℝ))
          rw [e1, A.symm_apply_apply]
          show (((B (right d a (e w))).2 : ℝ) : AddCircle (1 : ℝ)) - (((A (left b c w)).2 : ℝ) : AddCircle (1 : ℝ)) = _
          rfl
        · have e1 := hk2 v
          change (proj g) (k (q f (A (right b c v)))) - (proj f) (q f (A (right b c v))) =
            ((U' (A.symm (A (right b c v))) - ((A (right b c v)).2 : ℝ) : ℝ) : AddCircle (1 : ℝ))
          rw [e1, A.symm_apply_apply]
          show (((B (left d a v)).2 : ℝ) : AddCircle (1 : ℝ)) - (((A (right b c v)).2 : ℝ) : AddCircle (1 : ℝ)) =
            ((((B (left d a v)).2 : ℝ) + 1 - ((A (right b c v)).2 : ℝ) : ℝ) : AddCircle (1 : ℝ))
          rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_period, add_zero]
