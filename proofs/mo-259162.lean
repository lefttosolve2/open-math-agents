import OMAStatements.S_mo_259162
import Mathlib

namespace OMA.MO259162
open OMA.S_mo_259162 Matrix

noncomputable section

abbrev I2 : Type := Idx 2
abbrev ix : I2 := Sum.inl (Sum.inl 0)
abbrev iy : I2 := Sum.inl (Sum.inl 1)
abbrev it : I2 := Sum.inl (Sum.inr 0)
abbrev ia : I2 := Sum.inr ()

def M3 (a b c : ℝ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks !![0, a; -a, 0] !![b; c] !![b, c] 0

def mkM (a b c t0 t1 t2 : ℝ) : Matrix I2 I2 ℝ :=
  Matrix.fromBlocks (M3 a b c) (Matrix.of fun i (_ : Unit) => Sum.elim ![t0, t1] ![t2] i) 0 0

lemma M3_mem (a b c : ℝ) : M3 a b c ∈ LieAlgebra.Orthogonal.so' (Fin 2) (Fin 1) ℝ := by
  rw [LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  show (M3 a b c)ᵀ * _ = _ * (- M3 a b c)
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [M3, LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]

lemma mkM_mem (a b c t0 t1 t2 : ℝ) : mkM a b c t0 t1 t2 ∈ poincare 2 := by
  refine ⟨fun j => ?_, ?_⟩
  · rcases j with j | j <;> simp [mkM]
  · have : (mkM a b c t0 t1 t2).toBlocks₁₁ = M3 a b c := by simp [mkM]
    rw [this]; exact M3_mem a b c

lemma param_eq (A : Matrix I2 I2 ℝ) (hA : A ∈ poincare 2) :
    A = mkM (A ix iy) (A ix it) (A iy it) (A ix ia) (A iy ia) (A it ia) := by
  obtain ⟨h1, h2⟩ := hA
  rw [LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule] at h2
  change (A.toBlocks₁₁)ᵀ * _ = _ * (- A.toBlocks₁₁) at h2
  have e : ∀ i j, (A.toBlocks₁₁ᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 2) (Fin 1) ℝ) i j
      = (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 2) (Fin 1) ℝ * -A.toBlocks₁₁) i j :=
    fun i j => by rw [h2]
  have e00 := e (Sum.inl 0) (Sum.inl 0)
  have e11 := e (Sum.inl 1) (Sum.inl 1)
  have e22 := e (Sum.inr 0) (Sum.inr 0)
  have e01 := e (Sum.inl 0) (Sum.inl 1)
  have e02 := e (Sum.inl 0) (Sum.inr 0)
  have e12 := e (Sum.inl 1) (Sum.inr 0)
  simp [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_apply, Fintype.sum_sum_type,
    Fin.sum_univ_two, Matrix.toBlocks₁₁] at e00 e11 e22 e01 e02 e12
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> try fin_cases i <;> try fin_cases j
  all_goals simp [mkM, M3, h1]
  all_goals linarith

lemma exists_param (A : poincare 2) : ∃ a b c t0 t1 t2 : ℝ,
    (A : Matrix I2 I2 ℝ) = mkM a b c t0 t1 t2 :=
  ⟨_, _, _, _, _, _, param_eq _ A.2⟩

lemma mkM_lie (a b c t0 t1 t2 a' b' c' s0 s1 s2 : ℝ) :
    ⁅mkM a b c t0 t1 t2, mkM a' b' c' s0 s1 s2⁆ =
      mkM (c' * b - b' * c) (c' * a - a' * c) (a' * b - b' * a)
        (-a' * t1 - b' * t2 + s1 * a + s2 * b) (a' * t0 - c' * t2 - s0 * a + s2 * c)
        (-b' * t0 - c' * t1 + s0 * b + s1 * c) := by
  show mkM a b c t0 t1 t2 * mkM a' b' c' s0 s1 s2 - mkM a' b' c' s0 s1 s2 * mkM a b c t0 t1 t2 = _
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> try fin_cases i <;> try fin_cases j
  all_goals simp [mkM, M3, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  all_goals ring

def fmat (A : Matrix I2 I2 ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![A ix it / 2, (A iy it + A ix iy) / 2, -A iy ia / 2, (A ix ia + A it ia) / 2;
     (A iy it - A ix iy) / 2, -A ix it / 2, (A ix ia - A it ia) / 2, A iy ia / 2;
     0, 0, A ix it / 2, (A iy it + A ix iy) / 2;
     0, 0, (A iy it - A ix iy) / 2, -A ix it / 2]

lemma fmat_mkM (a b c t0 t1 t2 : ℝ) : fmat (mkM a b c t0 t1 t2) =
    !![b / 2, (c + a) / 2, -t1 / 2, (t0 + t2) / 2;
       (c - a) / 2, -b / 2, (t0 - t2) / 2, t1 / 2;
       0, 0, b / 2, (c + a) / 2;
       0, 0, (c - a) / 2, -b / 2] := by
  simp [fmat, mkM, M3]

instance lrm : LieRingModule (poincare 2) (Fin 4 → ℝ) where
  bracket A s := fmat (A : Matrix I2 I2 ℝ) *ᵥ s
  add_lie A B s := by
    show fmat (↑(A + B) : Matrix I2 I2 ℝ) *ᵥ s = fmat ↑A *ᵥ s + fmat ↑B *ᵥ s
    rw [← Matrix.add_mulVec]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [fmat] <;> ring
  lie_add A s t := Matrix.mulVec_add _ _ _
  leibniz_lie A B s := by
    show fmat ↑A *ᵥ (fmat ↑B *ᵥ s) = fmat (↑⁅A, B⁆ : Matrix I2 I2 ℝ) *ᵥ s + fmat ↑B *ᵥ (fmat ↑A *ᵥ s)
    rw [LieSubalgebra.coe_bracket]
    obtain ⟨a, b, c, t0, t1, t2, hA⟩ := exists_param A
    obtain ⟨a', b', c', s0, s1, s2, hB⟩ := exists_param B
    rw [hA, hB, mkM_lie, fmat_mkM, fmat_mkM, fmat_mkM]
    funext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma lie_def' (A : poincare 2) (s : Fin 4 → ℝ) : ⁅A, s⁆ = fmat (A : Matrix I2 I2 ℝ) *ᵥ s := rfl

instance lm : LieModule ℝ (poincare 2) (Fin 4 → ℝ) where
  smul_lie t A s := by
    rw [lie_def', lie_def', ← Matrix.smul_mulVec]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [fmat] <;> ring
  lie_smul t A s := by
    rw [lie_def', lie_def', Matrix.mulVec_smul]

def Γmat (s s' : Fin 4 → ℝ) : Matrix I2 I2 ℝ :=
  mkM (2 * s 2 * s' 2 + 2 * s 3 * s' 3) (-2 * (s 2 * s' 3 + s 3 * s' 2))
    (2 * s 2 * s' 2 - 2 * s 3 * s' 3)
    ((2 * s 2 * s' 0 + 2 * s 0 * s' 2) + (-2 * s 3 * s' 1 - 2 * s 1 * s' 3))
    (-2 * (-(s 2 * s' 1 + s 3 * s' 0) - (s 0 * s' 3 + s 1 * s' 2)))
    ((2 * s 2 * s' 0 + 2 * s 0 * s' 2) - (-2 * s 3 * s' 1 - 2 * s 1 * s' 3))

def Γ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] poincare 2 :=
  LinearMap.mk₂ ℝ (fun s s' => (⟨Γmat s s', mkM_mem _ _ _ _ _ _⟩ : poincare 2))
    (fun s s'' s' => by
      apply Subtype.ext
      show Γmat (s + s'') s' = Γmat s s' + Γmat s'' s'
      ext i j
      rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> try fin_cases i <;> try fin_cases j
      all_goals simp [Γmat, mkM, M3]
      all_goals ring)
    (fun t s s' => by
      apply Subtype.ext
      show Γmat (t • s) s' = t • Γmat s s'
      ext i j
      rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> try fin_cases i <;> try fin_cases j
      all_goals simp [Γmat, mkM, M3]
      all_goals ring)
    (fun s s' s'' => by
      apply Subtype.ext
      show Γmat s (s' + s'') = Γmat s s' + Γmat s s''
      ext i j
      rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> try fin_cases i <;> try fin_cases j
      all_goals simp [Γmat, mkM, M3]
      all_goals ring)
    (fun t s s' => by
      apply Subtype.ext
      show Γmat s (t • s') = t • Γmat s s'
      ext i j
      rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> try fin_cases i <;> try fin_cases j
      all_goals simp [Γmat, mkM, M3]
      all_goals ring)

lemma Γ_coe (s s' : Fin 4 → ℝ) : ((Γ s s' : poincare 2) : Matrix I2 I2 ℝ) = Γmat s s' := rfl

lemma super : IsSuperExtension Γ := by
  refine ⟨fun ψ φ => ?_, fun x ψ φ => ?_, fun ψ φ χ => ?_⟩
  · apply Subtype.ext
    rw [Γ_coe, Γ_coe]
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> try fin_cases i <;> try fin_cases j
    all_goals simp [Γmat, mkM, M3]
    all_goals ring
  · apply Subtype.ext
    show ⁅(x : Matrix I2 I2 ℝ), Γmat ψ φ⁆ = Γmat (fmat ↑x *ᵥ ψ) φ + Γmat ψ (fmat ↑x *ᵥ φ)
    obtain ⟨a, b, c, t0, t1, t2, hx⟩ := exists_param x
    rw [hx, fmat_mkM, Γmat, Γmat, Γmat, mkM_lie]
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> try fin_cases i <;> try fin_cases j
    all_goals simp [mkM, M3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    all_goals ring
  · rw [lie_def', lie_def', lie_def', Γ_coe, Γ_coe, Γ_coe, Γmat, Γmat, Γmat, fmat_mkM, fmat_mkM,
      fmat_mkM]
    funext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma nonzero : ⁅Γ ![0, 0, 1, 0] ![0, 0, 1, 0], (![0, 0, 0, 1] : Fin 4 → ℝ)⁆ ≠ 0 := by
  rw [lie_def', Γ_coe, Γmat, fmat_mkM]
  intro h
  have := congrFun h 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this

end

end OMA.MO259162

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259162.main) := by
  intro h
  exact OMA.MO259162.nonzero (h 2 (Fin 4 → ℝ) OMA.MO259162.Γ OMA.MO259162.super _ _ _)
