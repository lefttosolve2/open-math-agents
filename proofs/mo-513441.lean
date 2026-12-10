import OMAStatements.S_mo_513441
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_513441 Matrix
open scoped MatrixGroups

variable {ℓ : ℕ}

lemma graph_val (g : GL (Indices ℓ) ℂ) :
    ((graph ℓ g : GL (Indices ℓ) ℂ) : Matrix (Indices ℓ) (Indices ℓ) ℂ) =
      Matrix.J (Fin ℓ) ℂ * ((g⁻¹ : GL (Indices ℓ) ℂ) : Matrix (Indices ℓ) (Indices ℓ) ℂ)ᵀ
        * (-Matrix.J (Fin ℓ) ℂ) := by
  have h1 : ∀ h, ((Matrix.J (Fin ℓ) ℂ).nonsingInvUnit h : Matrix (Indices ℓ) (Indices ℓ) ℂ)
      = Matrix.J (Fin ℓ) ℂ := fun h => rfl
  have h2 : ∀ h, (((Matrix.J (Fin ℓ) ℂ).nonsingInvUnit h)⁻¹ : (Matrix (Indices ℓ) (Indices ℓ) ℂ)ˣ).val
      = -Matrix.J (Fin ℓ) ℂ := fun h => Matrix.J_inv _ _
  simp [graph, MulAut.conj_apply, inverseTranspose, GeneralLinearGroup.mk'', h1, h2]

lemma scalar_val (u : ℂˣ) : ((GeneralLinearGroup.scalar (Indices ℓ) u : GL (Indices ℓ) ℂ) :
      Matrix (Indices ℓ) (Indices ℓ) ℂ) = (u : ℂ) • (1 : Matrix (Indices ℓ) (Indices ℓ) ℂ) := by
  simp [GeneralLinearGroup.coe_scalar, Matrix.smul_one_eq_diagonal]

def symToSL (A : Matrix (Indices ℓ) (Indices ℓ) ℂ) (h : A ∈ symplecticGroup (Fin ℓ) ℂ) :
    SpecialLinearGroup (Indices ℓ) ℂ := ⟨A, SymplecticGroup.det_eq_one h⟩

lemma toGL_symToSL (A : Matrix (Indices ℓ) (Indices ℓ) ℂ) (h : A ∈ symplecticGroup (Fin ℓ) ℂ) :
    ((SpecialLinearGroup.toGL (symToSL A h) : GL (Indices ℓ) ℂ) :
      Matrix (Indices ℓ) (Indices ℓ) ℂ) = A := rfl

lemma alg_aux {n : Type*} [Fintype n] [DecidableEq n] (G H J : Matrix n n ℂ) (u : ℂ)
    (hJ : J * J = -1) (hGH : G * H = 1) (hHG : H * G = 1) :
    J * Hᵀ * (-J) * (u • (1 : Matrix n n ℂ)) = G ↔ G * J * Gᵀ = u • J := by
  have hJ' : ∀ M : Matrix n n ℂ, J * (J * M) = -M := by
    intro M; rw [← Matrix.mul_assoc, hJ]; simp
  have hJ'' : ∀ M : Matrix n n ℂ, M * J * J = -M := by
    intro M; rw [Matrix.mul_assoc, hJ]; simp
  have hT : Hᵀ * Gᵀ = 1 := by rw [← Matrix.transpose_mul, hGH]; simp
  have hT' : Gᵀ * Hᵀ = 1 := by rw [← Matrix.transpose_mul, hHG]; simp
  constructor
  · intro h
    calc G * J * Gᵀ = (J * Hᵀ * (-J) * (u • (1 : Matrix n n ℂ))) * J * Gᵀ := by rw [h]
      _ = u • J := by
        simp [Matrix.mul_assoc, hJ', hT]
  · intro h
    have h3 : G * J = u • (J * Hᵀ) := by
      calc G * J = G * J * Gᵀ * Hᵀ := by rw [Matrix.mul_assoc _ Gᵀ, hT']; simp
        _ = u • (J * Hᵀ) := by rw [h]; simp
    calc J * Hᵀ * (-J) * (u • (1 : Matrix n n ℂ)) = u • ((J * Hᵀ) * (-J)) := by
          simp
      _ = (G * J) * (-J) := by rw [h3]; simp
      _ = G := by simp [hJ'']

lemma graph_scalar_iff (g : GL (Indices ℓ) ℂ) (u : ℂˣ) :
    graph ℓ g * GeneralLinearGroup.scalar (Indices ℓ) u = g ↔
      (g : Matrix (Indices ℓ) (Indices ℓ) ℂ) * Matrix.J (Fin ℓ) ℂ *
        (g : Matrix (Indices ℓ) (Indices ℓ) ℂ)ᵀ = (u : ℂ) • Matrix.J (Fin ℓ) ℂ := by
  rw [Units.ext_iff, Units.val_mul, graph_val, scalar_val]
  exact alg_aux _ _ _ _ (Matrix.J_squared _ _) (by simp) (by simp)

lemma graph_iff (g : GL (Indices ℓ) ℂ) :
    graph ℓ g = g ↔ (g : Matrix (Indices ℓ) (Indices ℓ) ℂ) ∈ symplecticGroup (Fin ℓ) ℂ := by
  have := graph_scalar_iff g 1
  simp only [map_one, mul_one, Units.val_one, one_smul] at this
  rw [this, SymplecticGroup.mem_iff]

lemma mem_tsc (x : SpecialLinearGroup (Indices ℓ) ℂ) :
    x ∈ twistedSimplyConnected ℓ ↔ (x : Matrix (Indices ℓ) (Indices ℓ) ℂ) ∈
      symplecticGroup (Fin ℓ) ℂ :=
  Iff.trans (graph_iff (SpecialLinearGroup.toGL x)) Iff.rfl

def e1 (ℓ : ℕ) : twistedSimplyConnected ℓ ≃* symplecticGroup (Fin ℓ) ℂ where
  toFun g := ⟨(g.1 : Matrix (Indices ℓ) (Indices ℓ) ℂ), (mem_tsc g.1).1 g.2⟩
  invFun s := ⟨symToSL s.1 s.2, (mem_tsc _).2 s.2⟩
  left_inv g := rfl
  right_inv s := rfl
  map_mul' a b := rfl

lemma e2 (ℓ : ℕ) : twistedAdjoint ℓ = projectiveSymplectic ℓ := by
  ext x
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
  have hA : adjointGraph ℓ (ProjGenLinGroup.mk g) = ProjGenLinGroup.mk (graph ℓ g) :=
    ProjGenLinGroup.lift_mk _ _
  have hL : ProjGenLinGroup.mk g ∈ twistedAdjoint ℓ ↔
      ∃ u : ℂˣ, graph ℓ g * GeneralLinearGroup.scalar (Indices ℓ) u = g := by
    change adjointGraph ℓ (ProjGenLinGroup.mk g) = ProjGenLinGroup.mk g ↔ _
    rw [hA, ProjGenLinGroup.mk_eq_mk_iff]
  rw [hL]
  constructor
  · rintro ⟨u, hu⟩
    rw [graph_scalar_iff] at hu
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (u⁻¹ : ℂˣ).val (n := 2) (by norm_num)
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
      exact u.ne_zero hc.symm
    have hcu : c * (c * (u : ℂ)) = 1 := by
      rw [← mul_assoc, ← sq, hc]; simp
    have hmem : (c • (g : Matrix (Indices ℓ) (Indices ℓ) ℂ)) ∈ symplecticGroup (Fin ℓ) ℂ := by
      rw [SymplecticGroup.mem_iff]
      have : c • (g : Matrix (Indices ℓ) (Indices ℓ) ℂ) * Matrix.J (Fin ℓ) ℂ *
          (c • (g : Matrix (Indices ℓ) (Indices ℓ) ℂ))ᵀ = c • (c • ((g : Matrix (Indices ℓ) (Indices ℓ) ℂ) *
            Matrix.J (Fin ℓ) ℂ * (g : Matrix (Indices ℓ) (Indices ℓ) ℂ)ᵀ)) := by
        simp [Matrix.transpose_smul]
      rw [this, hu, smul_smul, smul_smul, mul_assoc, hcu, one_smul]
    refine ⟨⟨c • (g : Matrix (Indices ℓ) (Indices ℓ) ℂ), hmem⟩, ?_⟩
    change ProjGenLinGroup.mk (SpecialLinearGroup.toGL (symToSL _ hmem)) = ProjGenLinGroup.mk g
    rw [eq_comm, ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨Units.mk0 c hc0, ?_⟩
    apply Units.ext
    rw [Units.val_mul, scalar_val, toGL_symToSL]
    simp
  · rintro ⟨s, hs⟩
    change ProjGenLinGroup.mk (SpecialLinearGroup.toGL (symToSL s.1 s.2)) =
      ProjGenLinGroup.mk g at hs
    rw [ProjGenLinGroup.mk_eq_mk_iff] at hs
    obtain ⟨w, hw⟩ := hs
    have hG : (g : Matrix (Indices ℓ) (Indices ℓ) ℂ) = (w : ℂ) • s.1 := by
      rw [← hw, Units.val_mul, scalar_val, toGL_symToSL]
      simp
    refine ⟨w * w, ?_⟩
    rw [graph_scalar_iff, hG]
    have h := SymplecticGroup.mem_iff.1 s.2
    have : (w : ℂ) • s.1 * Matrix.J (Fin ℓ) ℂ * ((w : ℂ) • s.1)ᵀ = (w : ℂ) • ((w : ℂ) •
        (s.1 * Matrix.J (Fin ℓ) ℂ * s.1ᵀ)) := by
      simp [Matrix.transpose_smul]
    rw [this, h, smul_smul]
    simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_513441.main := by
  intro ℓ _
  exact ⟨⟨OMA_Helpers.e1 ℓ⟩, ⟨(MulEquiv.subgroupCongr (OMA_Helpers.e2 ℓ))⟩⟩
