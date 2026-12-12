import OMAStatements.S_mo_237387
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Prod

open OMA.S_mo_237387
open Metric

namespace OMA.P_mo_237387

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem extreme_unit (h : IsStrictlyConvexBall X) {z : X} (hz : ‖z‖ = 1) :
    z ∈ Set.extremePoints ℝ (closedBall (0 : X) 1) := by
  letI : StrictConvexSpace ℝ X :=
    StrictConvexSpace.of_norm_add_ne_two fun _ _ hx hy hne => (h _ _ hx hy hne).ne
  exact StrictConvexSpace.sphere_subset_extremePoints_closedBall 0 one_ne_zero
    (mem_sphere_zero_iff_norm.mpr hz)

theorem norm_eq_one_of_attains {f : X →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1)
    {x : X} (hx : x ∈ closedBall (0 : X) 1) (he : f x = 1) : ‖x‖ = 1 := by
  have hle := f.le_of_opNorm_le hf x
  rw [he, norm_one, one_mul] at hle
  exact le_antisymm (mem_closedBall_zero_iff.mp hx) hle

theorem unique_attainment (h : IsStrictlyConvexBall X) {f : X →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1)
    {x y : X} (hx : x ∈ closedBall (0 : X) 1) (hy : y ∈ closedBall (0 : X) 1)
    (hex : f x = 1) (hey : f y = 1) : x = y := by
  by_contra hne
  have hlt := h x y (norm_eq_one_of_attains hf hx hex) (norm_eq_one_of_attains hf hy hey) hne
  have hle := f.le_of_opNorm_le hf (x + y)
  rw [map_add, hex, hey, one_mul] at hle
  norm_num at hle
  exact (not_lt_of_ge hle) hlt

theorem inner_strict {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsStrictlyConvexBall H := by
  intro x y hx hy hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsub := norm_sub_sq_real x y
  have hadd := norm_add_sq_real x y
  rw [hx, hy] at hsub hadd
  nlinarith [sq_pos_of_pos hpos, norm_nonneg (x + y)]

end OMA.P_mo_237387

open OMA.P_mo_237387

theorem OMA.solution : type_of% @OMA.S_mo_237387.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ _ h
    exact ⟨fun _ => extreme_unit h, fun _ hf _ _ => unique_attainment h hf⟩
  · intro X _ _ hstrict hsmooth F hF hattains
    have hnorm (f : F) : ‖(f : X →L[ℝ] ℝ)‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (extremePoints_subset (hF f.property))
    have hex (f : F) : ∃ x : X, x ∈ closedBall (0 : X) 1 ∧ (f : X →L[ℝ] ℝ) x = 1 :=
      hattains f f.property
    choose x hx hval using hex
    have hunit (f : F) : ‖x f‖ = 1 := norm_eq_one_of_attains (hnorm f) (hx f) (hval f)
    let φ : F → Set.extremePoints ℝ (closedBall (0 : X) 1) :=
      fun f => ⟨x f, extreme_unit hstrict (hunit f)⟩
    have hinj : Function.Injective φ := by
      intro f g he
      have hfg : x f = x g := congrArg Subtype.val he
      apply Subtype.ext
      exact hsmooth (x f) (hunit f) f g (hnorm f) (hnorm g) (hval f)
        (hfg.symm ▸ hval g)
    exact ⟨⟨φ, hinj⟩, fun hnc hc => hnc (hinj.countable)⟩
  · intro H _ _
    refine ⟨inner_strict, ?_⟩
    intro y hy
    refine ⟨extreme_unit inner_strict hy, ?_⟩
    intro x hx
    have hyy : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
    constructor
    · intro hxy
      have hf : ‖innerSL ℝ y‖ ≤ 1 := by rw [innerSL_apply_norm, hy]
      exact unique_attainment inner_strict hf hx (mem_closedBall_zero_iff.mpr hy.le) hxy hyy
    · rintro rfl
      exact hyy
  · refine ⟨ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ, ?_, rfl, ?_⟩
    · norm_num [mem_closedBall_zero_iff, norm_prod_le_iff]
    · intro he
      let a : ℝ × ℝ := (1, 1)
      let b : ℝ × ℝ := (1, -1)
      have ha : a ∈ closedBall (0 : ℝ × ℝ) 1 := by
        norm_num [a, mem_closedBall_zero_iff, norm_prod_le_iff]
      have hb : b ∈ closedBall (0 : ℝ × ℝ) 1 := by
        norm_num [b, mem_closedBall_zero_iff, norm_prod_le_iff]
      have hm : midpoint ℝ a b = ((1 : ℝ), (0 : ℝ)) := by
        rw [midpoint_eq_smul_add]
        apply Prod.ext
        · change (⅟(2 : ℝ)) * (1 + 1) = 1
          norm_num [invOf_eq_inv]
        · change (⅟(2 : ℝ)) * (1 + -1) = 0
          norm_num
      have hs := midpoint_mem_openSegment (𝕜 := ℝ) a b
      rw [hm] at hs
      have h := (mem_extremePoints_iff_left.mp he).2 a ha b hb hs
      have hsnd : (1 : ℝ) = 0 := congrArg Prod.snd h
      exact one_ne_zero hsnd
