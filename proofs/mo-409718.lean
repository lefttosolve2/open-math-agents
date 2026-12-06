import OMAStatements.S_mo_409718
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finite

open Filter Set
open scoped BigOperators Topology

namespace OMA.S_mo_409718

private abbrev H := lp (fun _ : ℕ => ℝ) 2

private noncomputable def weight (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i / 4

private theorem weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight
  positivity

private theorem weight_sum : HasSum weight (1 / 2) := by
  have h := (hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)).div_const 4
  unfold weight
  norm_num at h ⊢
  exact h

private theorem weight_mem : Memℓp weight (1 : ENNReal) := by
  apply memℓp_gen
  simpa [Real.norm_eq_abs, abs_of_pos (weight_pos _)] using weight_sum.summable

private noncomputable def massCenter : StarFree := ⟨weight, weight_mem⟩

private noncomputable def embed : H →ₗ[ℝ] StarFree where
  toFun x := ⟨fun i => weight i * x i, ((weight_mem.const_smul ‖x‖)).mono (fun i => by
    change ‖weight i * x i‖ ≤ ‖x‖ * weight i
    rw [norm_mul, Real.norm_eq_abs (weight i), abs_of_pos (weight_pos i), mul_comm]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) x i) (weight_pos i).le)⟩
  map_add' x y := by ext i; exact mul_add (weight i) (x i) (y i)
  map_smul' c x := by ext i; change _ = c * _; change weight i * (c * x i) = c * (weight i * x i); ring

private theorem embed_inj : Function.Injective embed := by
  intro x y h
  ext i
  exact mul_left_cancel₀ (weight_pos i).ne' (congrArg (fun z : StarFree => z i) h)

private noncomputable def cutoff (n : ℕ) : StarFree →L[ℝ] StarFree :=
  ∑ i ∈ Finset.range n,
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 i).comp
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i)

private theorem cutoff_apply (n : ℕ) (x : StarFree) :
    cutoff n x = ∑ i ∈ Finset.range n, lp.single 1 i (x i) := by
  simp only [cutoff, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

private theorem cutoff_finite (n : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (cutoff n).toLinearMap) := by
  classical
  let s : Finset StarFree := (Finset.range n).image (fun i => lp.single 1 i (1 : ℝ))
  let : FiniteDimensional ℝ (Submodule.span ℝ (s : Set StarFree)) :=
    FiniteDimensional.span_of_finite ℝ s.finite_toSet
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ (s : Set StarFree))
  rintro _ ⟨x, rfl⟩
  change cutoff n x ∈ _
  rw [cutoff_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hs : lp.single 1 i (1 : ℝ) ∈ Submodule.span ℝ (s : Set StarFree) :=
    Submodule.subset_span (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  convert Submodule.smul_mem _ (x i) hs using 1
  rw [← lp.single_smul]
  simp

set_option maxHeartbeats 800000 in
private theorem cutoff_bound (n : ℕ) : ‖cutoff n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [one_mul, cutoff_apply]
  have h := lp.norm_sum_single (p := (1 : ENNReal)) (by norm_num) (fun i => x i) (Finset.range n)
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  rw [h]
  have hx := lp.hasSum_norm (p := (1 : ENNReal)) (by norm_num) x
  simp only [ENNReal.toReal_one, Real.rpow_one] at hx
  exact hx.summable.sum_le_tsum _ (fun _ _ => norm_nonneg _) |>.trans_eq hx.tsum_eq

private theorem cutoff_tendsto (x : StarFree) :
    Tendsto (fun n => cutoff n x) atTop (𝓝 x) := by
  simpa only [cutoff_apply] using (lp.hasSum_single (by norm_num) x).tendsto_sum_nat


private def sphereImage : Set StarFree :=
  (fun x : H => embed x + massCenter) '' {x | ‖x‖ = 1}

private theorem sphereImage_sub : sphereImage ⊆ starWasserstein := by
  rintro _ ⟨x, hx, rfl⟩
  change ‖x‖ = 1 at hx
  have hb (i : ℕ) : |x i| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← hx]
    exact lp.norm_apply_le_norm (by norm_num) x i
  change (∀ i, 0 ≤ weight i * x i + weight i) ∧
    (∑' i, (weight i * x i + weight i)) ≤ 1
  have hcoord (i : ℕ) : 0 ≤ weight i * x i + weight i ∧
      weight i * x i + weight i ≤ 2 * weight i := by
    have hi := abs_le.mp (hb i)
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hi.1 (weight_pos i).le,
      mul_le_mul_of_nonneg_left hi.2 (weight_pos i).le]
  refine ⟨fun i => (hcoord i).1, ?_⟩
  exact ((weight_sum.mul_left 2).summable.of_nonneg_of_le
    (fun i => (hcoord i).1) (fun i => (hcoord i).2)).tsum_le_tsum
    (fun i => (hcoord i).2) (weight_sum.mul_left 2).summable |>.trans_eq
      (by simpa using (weight_sum.mul_left 2).tsum_eq)

private theorem H_not_finite : ¬ FiniteDimensional ℝ H := by
  intro hf
  let e : lp (fun _ : ℕ => ℝ) 0 →ₗ[ℝ] H := lp.linearMapOfLE ℝ _ (by norm_num)
  have he : Function.Injective e := by
    intro x y h
    ext i
    exact congrArg (fun z : H => z i) h
  let : FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 0) := .of_injective e he
  let : Finite ℕ := (lp.zeroBasis (α := ℕ) (𝕜 := ℝ)).linearIndependent.finite
  exact _root_.not_finite ℕ

private theorem affine_const (A : StarFree →ᵃ[ℝ] StarFree)
    (hf : FiniteDimensional ℝ (LinearMap.range A.linear))
    (hmap : MapsTo A sphereImage sphereImage) :
    ∀ z ∈ sphereImage, A z = A massCenter := by
  let F := A.linear.rangeRestrict.comp embed
  have hn : ¬ Function.Injective F := by
    intro hinj
    exact H_not_finite (FiniteDimensional.of_injective F hinj)
  have hker : ∃ v : H, v ≠ 0 ∧ F v = 0 := by
    by_contra! h
    apply hn
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra hne
    exact h (x - y) hne (by rw [map_sub, hxy, sub_self])
  obtain ⟨v, hv, hvF⟩ := hker
  let w : H := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    have hn := norm_pos_iff.mpr hv
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hwF : F w = 0 := by simp [w, hvF]
  have hA (x : H) : A (embed x + massCenter) = A.linear (embed x) + A massCenter :=
    A.map_vadd massCenter (embed x)
  have hcenter : A massCenter ∈ sphereImage := by
    have hh := hmap (show embed w + massCenter ∈ sphereImage from ⟨w, hw, rfl⟩)
    rw [hA, show A.linear (embed w) = 0 from congrArg Subtype.val hwF, zero_add] at hh
    exact hh
  rintro _ ⟨x, hx, rfl⟩
  change ‖x‖ = 1 at hx
  obtain ⟨a, ha, haE⟩ := hmap (show embed x + massCenter ∈ sphereImage from ⟨x, hx, rfl⟩)
  obtain ⟨b, hb, hbE⟩ := hmap (show embed (-x) + massCenter ∈ sphereImage from
    ⟨-x, by simpa only [Set.mem_ofPred_eq, norm_neg] using hx, rfl⟩)
  obtain ⟨c, hc, hcE⟩ := hcenter
  change ‖a‖ = 1 at ha
  change ‖b‖ = 1 at hb
  change ‖c‖ = 1 at hc
  dsimp only at haE hbE hcE
  have hab : a + b = c + c := by
    apply embed_inj
    rw [map_add, map_add]
    rw [hA] at haE hbE
    rw [map_neg, map_neg] at hbE
    exact add_right_cancel (show (embed a + embed b) + (massCenter + massCenter) =
        (embed c + embed c) + (massCenter + massCenter) from by
      calc
        _ = (embed a + massCenter) + (embed b + massCenter) := by abel
        _ = (embed c + massCenter) + (embed c + massCenter) := by
          rw [haE, hbE, hcE]
          abel
        _ = _ := by abel)
  have hsum : ‖a + b‖ = 2 := by
    rw [hab, ← two_smul ℝ c, norm_smul, hc]
    norm_num
  have hdiff := parallelogram_law_with_norm ℝ a b
  rw [hsum, ha, hb] at hdiff
  have hab_eq : a = b := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (a - b)]
  have hac : a = c := by
    rw [← hab_eq, ← two_smul ℝ a, ← two_smul ℝ c] at hab
    exact (smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0)) hab
  rw [← haE, hac, hcE]

end OMA.S_mo_409718

open OMA.S_mo_409718

theorem OMA.solution : type_of% @OMA.S_mo_409718.main := by
  refine ⟨sphereImage, sphereImage_sub,
    ⟨cutoff, cutoff_finite, cutoff_bound, cutoff_tendsto⟩, ?_⟩
  rintro ⟨A, hf, hmap, ht⟩
  let u : H := lp.single 2 0 1
  have hu : ‖u‖ = 1 := by simp [u, lp.norm_single]
  have hp : embed u + massCenter ∈ sphereImage := ⟨u, hu, rfl⟩
  have hm : embed (-u) + massCenter ∈ sphereImage := ⟨-u, by simpa using hu, rfl⟩
  have he := tendsto_nhds_unique (ht _ hp) (show
      Tendsto (fun n => A n (embed u + massCenter)) atTop (𝓝 (embed (-u) + massCenter)) from by
    convert ht _ hm using 1
    ext n
    rw [affine_const (A n) (hf n) (hmap n) _ hp, affine_const (A n) (hf n) (hmap n) _ hm])
  have hv := embed_inj (add_right_cancel he)
  have hv0 := congrArg (fun v : H => v 0) hv
  change u 0 = -(u 0) at hv0
  norm_num [u, lp.coeFn_single] at hv0
