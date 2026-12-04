import OMAStatements.S_mo_435102
import Mathlib

open Polynomial OMA.S_mo_435102

theorem OMA.hx3 : x ^ 3 = 0 := by
  have h : AdjoinRoot.mk ((X : ℚ[X]) ^ 3) ((X : ℚ[X]) ^ 3) = 0 := AdjoinRoot.mk_self
  simpa [map_pow, AdjoinRoot.mk_X, x] using h

theorem OMA.hx2 : x ^ 2 ≠ 0 := by
  intro h
  have h' : AdjoinRoot.mk ((X : ℚ[X]) ^ 3) ((X : ℚ[X]) ^ 2) = 0 := by
    simpa [map_pow, AdjoinRoot.mk_X, x] using h
  rw [AdjoinRoot.mk_eq_zero, Polynomial.X_pow_dvd_iff] at h'
  have := h' 2 (by norm_num)
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_435102.main := by
  have hx3 := OMA.hx3
  have e1 : ((X : ℚ[X]) ^ 3).eval₂ (Algebra.ofId ℚ Jet : ℚ →+* Jet) (x + x ^ 2) = 0 := by
    simp only [eval₂_X_pow]
    linear_combination (1 + x) ^ 3 * hx3
  have e2 : ((X : ℚ[X]) ^ 3).eval₂ (Algebra.ofId ℚ Jet : ℚ →+* Jet) (x - x ^ 2) = 0 := by
    simp only [eval₂_X_pow]
    linear_combination (1 - x) ^ 3 * hx3
  let f : Jet →ₐ[ℚ] Jet := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ Jet) (x + x ^ 2) e1
  let g : Jet →ₐ[ℚ] Jet := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ Jet) (x - x ^ 2) e2
  have hf : f x = x + x ^ 2 := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hg : g x = x - x ^ 2 := AdjoinRoot.liftAlgHom_root _ _ _ _
  have h1 : f.comp g = AlgHom.id ℚ Jet := by
    apply AdjoinRoot.algHom_ext
    change f (g x) = x
    rw [hg, map_sub, map_pow, hf]
    linear_combination (-2 - x) * hx3
  have h2 : g.comp f = AlgHom.id ℚ Jet := by
    apply AdjoinRoot.algHom_ext
    change g (f x) = x
    rw [hf, map_add, map_pow, hg]
    linear_combination (-2 + x) * hx3
  let σ : Jet ≃ₐ[ℚ] Jet := AlgEquiv.ofAlgHom f g h1 h2
  have hσ : σ x = x + x ^ 2 := hf
  have part2 : ∀ z : Jet, x ^ 2 * σ z = x ^ 2 * z := by
    intro z
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      have hz : AdjoinRoot.mk ((X : ℚ[X]) ^ 3) p = aeval x p := (AdjoinRoot.aeval_eq p).symm
      rw [hz, ← Polynomial.aeval_algHom_apply, hσ]
      have hd := Polynomial.sub_dvd_eval_sub (x + x ^ 2) x (p.map (algebraMap ℚ Jet))
      rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hd
      obtain ⟨w, hw⟩ := hd
      have : aeval (x + x ^ 2) p = aeval x p + x ^ 2 * w := by
        rw [← sub_eq_iff_eq_add', hw]; ring
      rw [this]
      linear_combination (x * w) * hx3
  refine ⟨σ, hσ, part2, ?_⟩
  intro y hy
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy
  obtain ⟨c, hc⟩ := hy
  have hy' : y = x + x ^ 2 * c := by rw [← hc]; ring
  intro hfix
  have hc2 := part2 c
  have : σ y = y + x ^ 2 := by
    rw [hy', map_add, map_mul, map_pow, hσ]
    linear_combination hc2 + (2 * σ c + x * σ c) * hx3
  exact OMA.hx2 (by rw [hfix] at this; linear_combination -this)
