import OMAStatements.S_mo_418855
import Mathlib

open Matrix OMA.S_mo_418855

theorem OMA.solution : type_of% @OMA.S_mo_418855.main := by
  intro n hn
  rintro ⟨B, hpos, hinv⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have h10 : i1 ≠ i0 := fun h => h01 h.symm
  let gk : ℤ → SpecialLinearGroup (Fin n) ℤ := fun k =>
    ⟨transvection i0 i1 k, det_transvection_of_ne i0 i1 h01 k⟩
  have hmap : ∀ k : ℤ, ((SpecialLinearGroup.map (Int.castRingHom ℝ) (gk k) :
      SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = transvection i0 i1 (k : ℝ) := by
    intro k
    show (Int.castRingHom ℝ).mapMatrix (transvection i0 i1 (k : ℤ)) = _
    ext a b
    simp [transvection, Matrix.one_apply, Matrix.single_apply]
  have hginv : ∀ k : ℤ, (gk k)⁻¹ = gk (-k) := by
    intro k
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    show transvection i0 i1 (k : ℤ) * transvection i0 i1 (-k : ℤ) = 1
    rw [transvection_mul_transvection_same i0 i1 h01, add_neg_cancel, transvection_zero]
  have hval : ∀ (k : ℤ) (X : Tangent n), ((isotropy (gk k) X : Tangent n) : Matrix (Fin n) (Fin n) ℝ) =
      transvection i0 i1 (k : ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) * transvection i0 i1 (-(k : ℝ)) := by
    intro k X
    show ((SpecialLinearGroup.map (Int.castRingHom ℝ) (gk k) : SpecialLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) *
        (((SpecialLinearGroup.map (Int.castRingHom ℝ) (gk k))⁻¹ : SpecialLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) = _
    rw [← map_inv, hginv, hmap, hmap]
    push_cast
    rfl
  have memT : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.trace = 0 → M ∈ Tangent n := by
    intro M hM
    exact LinearMap.mem_ker.mpr hM
  let a : Tangent n := ⟨single i1 i0 1, memT _ (trace_single_eq_of_ne _ _ _ h10)⟩
  let b : Tangent n := ⟨single i0 i0 1 - single i1 i1 1, memT _ (by
    rw [trace_sub, trace_single_eq_same, trace_single_eq_same, sub_self])⟩
  let c : Tangent n := ⟨single i0 i1 (-1), memT _ (trace_single_eq_of_ne _ _ _ h01)⟩
  have hY : ∀ k : ℤ, isotropy (gk k) a = a + (k : ℝ) • b + ((k : ℝ) ^ 2) • c := by
    intro k
    apply Subtype.ext
    rw [hval]
    simp only [a, b, c, Submodule.coe_add, Submodule.coe_smul, transvection]
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, single_mul_single_same,
      single_mul_single_of_ne (h := h01), single_mul_single_of_ne (h := h10), zero_add, add_zero,
      smul_sub, smul_single]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply]
    split_ifs <;> simp <;> ring
  have hc0 : c ≠ 0 := by
    intro h
    have := congrArg (fun M : Tangent n => (M : Matrix (Fin n) (Fin n) ℝ) i0 i1) h
    simp [c] at this
  have hP : ∀ k : ℤ, (k : ℝ) * (B a b + B b a) + (k : ℝ) ^ 2 * (B b b + B a c + B c a) +
      (k : ℝ) ^ 3 * (B b c + B c b) + (k : ℝ) ^ 4 * B c c = 0 := by
    intro k
    have h := hinv (gk k) a a
    rw [hY] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
    linear_combination h
  have e1 := hP 1
  have e2 := hP (-1)
  have e3 := hP 2
  have e4 := hP (-2)
  push_cast at e1 e2 e3 e4
  have : B c c = 0 := by linarith
  exact absurd this (hpos c hc0).ne'
