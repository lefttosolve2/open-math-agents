import OMAStatements.S_mo_403485
import Mathlib
open OMA.S_mo_403485 Set
open scoped RealInnerProductSpace
 theorem OMA.solution : type_of% @OMA.S_mo_403485.main := by
  intro K w h
  obtain ⟨hc,hconv,hi,hw,hs⟩ := h
  let u : Plane := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  obtain ⟨a,ha,b,hb,he,_⟩ := hs u hu
  have hab : a ≠ b := by rintro rfl; simp_all
  have opt (c : Plane) (h : c ∈ K) : Optimal K w (Tri a b c) := by
    refine ⟨convexHull_min ?_ hconv, ?_⟩
    · simp [Set.insert_subset_iff, ha, hb, h] 
    · intro L v hv hT
      obtain ⟨p,hp,q,hq,he',hh⟩ := hv.2.2.2.2 u hu
      have incl := (subset_convexHull ℝ ({a,b,c} : Set Plane)).trans hT
      have h1 := (hh a (incl (by simp))).1
      have h2 := (hh b (incl (by simp))).2
      linarith
  let F : Plane →ₗ[ℝ] ℝ := (b 0 - a 0) • (EuclideanSpace.projₗ (𝕜 := ℝ) (i := 1)) - (b 1 - a 1) • (EuclideanSpace.projₗ (𝕜 := ℝ) (i := 0))
  have Fab : F b = F a := by change (b 0-a 0)*b 1-(b 1-a 1)*b 0 = (b 0-a 0)*a 1-(b 1-a 1)*a 0; ring
  have Fn : ∃ z, F z ≠ 0 := by
    by_contra! H
    have h0 := H (EuclideanSpace.single 0 (1:ℝ))
    have h1 := H (EuclideanSpace.single 1 (1:ℝ))
    simp [F, EuclideanSpace.single_apply] at h0 h1
    apply hab
    ext i
    fin_cases i
    · change a 0 = b 0; linarith
    · change a 1 = b 1; linarith
  obtain ⟨z,hz⟩ := Fn
  obtain ⟨x,hx⟩ := hi
  obtain ⟨r,hr,hrK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr (by rintro rfl; simp at hz)
  let t := r / (2 * ‖z‖)
  have ht : 0 < t := by dsimp [t]; positivity
  have hxt : x + t • z ∈ K := by
    apply hrK
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]; field_simp; nlinarith
  obtain ⟨c,hcK,hcF⟩ : ∃ c ∈ K, F c ≠ F a := by
    by_contra! H
    have h1 := H x (interior_subset hx)
    have h2 := H _ hxt
    rw [map_add,map_smul,smul_eq_mul,h1] at h2
    exact (mul_ne_zero ht.ne' hz) (by linarith)
  have nc (p : Plane) (hp : F p ≠ F a) : ¬ Collinear ℝ ({a,b,p} : Set Plane) := by
    intro h
    obtain ⟨s,hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h.mem_affineSpan_of_mem_of_ne (by simp : a ∈ _) (by simp : b ∈ _) (by simp : p ∈ _) hab)
    apply hp
    rw [← hs, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,map_add,map_smul,map_sub,Fab,sub_self,smul_zero,zero_add]
  let d := midpoint ℝ a c
  have hdF : F d = (F a + F c)/2 := by simp [d,midpoint_eq_smul_add,smul_eq_mul]; ring
  refine ⟨a,b,hab,c,d,nc c hcF,nc d (by intro h; apply hcF; linarith),?_,opt c hcK,opt d (hconv.midpoint_mem ha hcK)⟩
  intro e
  have hh : c ∈ Tri a b d := by rw [← e]; apply subset_convexHull; simp
  rcases lt_or_gt_of_ne hcF with hl|hl
  · have H : Tri a b d ⊆ F ⁻¹' Ici (F d) := convexHull_min (by simp [insert_subset_iff,Fab]; linarith) ((convex_Ici _).linear_preimage F)
    have h : F d ≤ F c := H hh
    linarith
  · have H : Tri a b d ⊆ F ⁻¹' Iic (F d) := convexHull_min (by simp [insert_subset_iff,Fab]; linarith) ((convex_Iic _).linear_preimage F)
    have h : F c ≤ F d := H hh
    linarith
