import OMAStatements.S_mo_167745
import Mathlib

open OMA.S_mo_167745

theorem OMA.solution : type_of% @OMA.S_mo_167745.main := by
  intro n f D hf hD x hx
  constructor
  · intro hmin
    have hcont : Continuous f := by
      have := hf.continuousOn_interior
      rw [interior_univ] at this
      exact continuousOn_univ.mp this
    have hSc : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ Set.univ ∧ f p.1 < p.2} :=
      hf.convex_strict_epigraph
    have hSo : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ Set.univ ∧ f p.1 < p.2} := by
      have : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ Set.univ ∧ f p.1 < p.2}
          = {p | f p.1 < p.2} := by ext p; simp
      rw [this]
      exact isOpen_lt (hcont.comp continuous_fst) continuous_snd
    have hTc : Convex ℝ (D ×ˢ Set.Iic (f x)) := hD.prod (convex_Iic _)
    have hdisj : Disjoint {p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ Set.univ ∧ f p.1 < p.2}
        (D ×ˢ Set.Iic (f x)) := by
      rw [Set.disjoint_left]
      rintro ⟨y, t⟩ ⟨-, h1⟩ ⟨h2, h3⟩
      have : f x ≤ f y := hmin h2
      simp only [Set.mem_Iic] at h3
      simp only at h1
      linarith
    obtain ⟨φ, u, hφS, hφT⟩ := geometric_hahn_banach_open hSc hSo hTc hdisj
    have hsplit : ∀ y t, φ (y, t) = φ (y, 0) + φ (0, 1) * t := by
      intro y t
      have : ((y, t) : EuclideanSpace ℝ (Fin n) × ℝ)
          = (y, 0) + t • ((0 : EuclideanSpace ℝ (Fin n)), (1:ℝ)) := by
        ext <;> simp
      rw [this, map_add, map_smul, smul_eq_mul, mul_comm]
    have hT : ∀ y ∈ D, u ≤ φ (y, 0) + φ (0, 1) * f x := by
      intro y hy
      rw [← hsplit]
      exact hφT (y, f x) ⟨hy, by simp⟩
    have hS : ∀ y s, 0 < s → φ (y, 0) + φ (0, 1) * (f y + s) < u := by
      intro y s hs
      rw [← hsplit]
      exact hφS (y, f y + s) ⟨trivial, by simp only; linarith⟩
    have hc : φ (0, 1) < 0 := by
      have h1 := hS x 1 one_pos
      have h2 := hT x hx
      nlinarith
    have hneg : 0 < -φ (0, 1) := by linarith
    have hsub : ∀ y, φ (y, 0) + φ (0, 1) * f y ≤ φ (x, 0) + φ (0, 1) * f x := by
      intro y
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have h1 := hS y (ε / (-φ (0, 1))) (div_pos hε hneg)
      have h2 := hT x hx
      have h3 : φ (0, 1) * (ε / (-φ (0, 1))) = -ε := by
        rw [mul_div_assoc', div_eq_iff hneg.ne']; ring
      nlinarith
    have hnor : ∀ y ∈ D, φ (x, 0) ≤ φ (y, 0) := by
      intro y hy
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have h1 := hS x (ε / (-φ (0, 1))) (div_pos hε hneg)
      have h2 := hT y hy
      have h3 : φ (0, 1) * (ε / (-φ (0, 1))) = -ε := by
        rw [mul_div_assoc', div_eq_iff hneg.ne']; ring
      nlinarith
    have hlin : ∀ y, φ (y - x, 0) = φ (y, 0) - φ (x, 0) := by
      intro y
      have : ((y - x, 0) : EuclideanSpace ℝ (Fin n) × ℝ) = (y, 0) - (x, 0) := by ext <;> simp
      rw [this, map_sub]
    let g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
      (-φ (0, 1))⁻¹ • φ.comp (ContinuousLinearMap.inl ℝ _ ℝ)
    have hg : ∀ z, g z = (-φ (0, 1))⁻¹ * φ (z, 0) := fun z => rfl
    refine ⟨(InnerProductSpace.toDual ℝ _).symm g, fun y => ?_, fun y hy => ?_⟩
    · rw [InnerProductSpace.toDual_symm_apply, hg, hlin]
      have h := hsub y
      have h4 : (-φ (0, 1))⁻¹ * (φ (y, 0) - φ (x, 0))
          ≤ (-φ (0, 1))⁻¹ * ((-φ (0, 1)) * (f y - f x)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hneg.le)
      rw [inv_mul_cancel_left₀ hneg.ne'] at h4
      linarith
    · rw [InnerProductSpace.toDual_symm_apply, hg, hlin]
      have := hnor y hy
      exact mul_nonneg (inv_nonneg.mpr hneg.le) (by linarith)
  · rintro ⟨v, hv, hD'⟩ y hy
    have h1 := hv y
    have h2 := hD' y hy
    show f x ≤ f y
    linarith
