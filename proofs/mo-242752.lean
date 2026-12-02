import OMAStatements.S_mo_242752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_242752.main := by
  intro P _ _ _ ι _ _ A _ _
  set v : ι → EuclideanSpace ℝ P := fun i =>
    WithLp.toLp 2 (OMA.S_mo_242752.indicatorVector (A i)) with hv
  have hli : LinearIndependent ℝ v ↔
      LinearIndependent ℝ (OMA.S_mo_242752.indicatorVector ∘ A) := by
    have : OMA.S_mo_242752.indicatorVector ∘ A = (WithLp.linearEquiv 2 ℝ (P → ℝ)) ∘ v := by
      funext i; rfl
    rw [this]
    exact ⟨fun h => h.map' _ (LinearEquiv.ker _), fun h => h.of_comp⟩
  have hg : Matrix.gram ℝ v = (OMA.S_mo_242752.intersectionMatrix A).map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [Matrix.gram, Matrix.of_apply, Matrix.map_apply,
      OMA.S_mo_242752.intersectionMatrix, hv, PiLp.inner_apply,
      OMA.S_mo_242752.indicatorVector]
    simp only [RCLike.inner_apply, conj_trivial, mul_ite, mul_one, mul_zero, ← ite_and]
    rw [Finset.sum_boole]
    simp only [Int.cast_natCast]
    congr 2
    ext p
    simp
  rw [← hli, ← Matrix.det_gram_ne_zero_iff_linearIndependent, hg,
    show (OMA.S_mo_242752.intersectionMatrix A).map (Int.cast : ℤ → ℝ) =
      (Int.castRingHom ℝ).mapMatrix (OMA.S_mo_242752.intersectionMatrix A) from rfl,
    ← RingHom.map_det]
  simp
