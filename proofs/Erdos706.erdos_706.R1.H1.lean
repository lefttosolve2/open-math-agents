import OMAReductions.R_Erdos706_erdos_706_R1
import Mathlib
open Filter in
theorem OMA.solution : OMA.R_Erdos706_erdos_706_R1.H1 := by
  rintro ⟨C, R₀, h⟩
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop R₀] with r hr
  intro P A hA hpos
  classical
  let e := P.equivFin
  have hinj : Set.InjOn (fun a : ℝ => a ^ 2) (A : Set ℝ) := by
    intro a ha b hb hab
    have h1 := hpos a ha
    have h2 := hpos b hb
    simp only at hab
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have hS : (A.image (fun a : ℝ => a ^ 2)).card = r := by
    rw [Finset.card_image_of_injOn hinj, hA]
  have hSpos : ∀ s ∈ A.image (fun a : ℝ => a ^ 2), 0 < s := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    have := hpos a ha
    positivity
  obtain ⟨col, hcol⟩ := h r hr P.card (fun i => (e.symm i).1 0) (fun i => (e.symm i).1 1)
    (A.image (fun a : ℝ => a ^ 2)) hS hSpos
  have key : (SimpleGraph.DistancePlaneGraph (A : Set ℝ)
      (P : Set (EuclideanSpace ℝ (Fin 2)))).Colorable (Fintype.card (Fin (r ^ C))) := by
    refine (SimpleGraph.Coloring.mk
      (fun v => col (e ⟨v.1, Finset.mem_coe.mp v.2⟩)) ?_).colorable
    intro v w hadj
    apply hcol
    simp only [Equiv.symm_apply_apply]
    have hd : dist v.1 w.1 ∈ A := Finset.mem_coe.mp hadj.2
    refine Finset.mem_image.mpr ⟨dist v.1 w.1, hd, ?_⟩
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
      Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  rw [Fintype.card_fin] at key
  exact key.chromaticNumber_le
