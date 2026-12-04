import OMAStatements.S_mo_435102
open OMA.S_mo_435102
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_435102.main := by
  have hx3 : x ^ 3 = 0 := by
    change AdjoinRoot.root ((X : ℚ[X]) ^ 3) ^ 3 = 0
    rw [← AdjoinRoot.mk_X, ← map_pow]
    exact AdjoinRoot.mk_self
  have hx2 : x ^ 2 ≠ 0 := by
    intro h
    have hmk : AdjoinRoot.mk ((X : ℚ[X]) ^ 3) ((X : ℚ[X]) ^ 2) = 0 := by
      simpa only [map_pow, AdjoinRoot.mk_X, x] using h
    have hdeg := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp hmk)
      (pow_ne_zero 2 (X_ne_zero : (X : ℚ[X]) ≠ 0))
    norm_num only [natDegree_X_pow] at hdeg
  let subst (z : Jet) (hz : z ^ 3 = 0) : Jet →ₐ[ℚ] Jet :=
    AdjoinRoot.liftAlgHom ((X : ℚ[X]) ^ 3) (Algebra.ofId ℚ Jet) z (by
      simpa only [eval₂_pow, eval₂_X] using hz)
  have subst_x (z : Jet) (hz : z ^ 3 = 0) : subst z hz x = z :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hplus3 : (x + x ^ 2) ^ 3 = 0 := by
    rw [show (x + x ^ 2) ^ 3 = x ^ 3 * (1 + x) ^ 3 by ring, hx3, zero_mul]
  have hminus3 : (x - x ^ 2) ^ 3 = 0 := by
    rw [show (x - x ^ 2) ^ 3 = x ^ 3 * (1 - x) ^ 3 by ring, hx3, zero_mul]
  let f : Jet →ₐ[ℚ] Jet := subst (x + x ^ 2) hplus3
  let g : Jet →ₐ[ℚ] Jet := subst (x - x ^ 2) hminus3
  have hf : f x = x + x ^ 2 := subst_x _ hplus3
  have hg : g x = x - x ^ 2 := subst_x _ hminus3
  have hplus2 : (x + x ^ 2) ^ 2 = x ^ 2 := by
    rw [show (x + x ^ 2) ^ 2 = x ^ 2 + x ^ 3 * (2 + x) by ring, hx3, zero_mul,
      add_zero]
  have hminus2 : (x - x ^ 2) ^ 2 = x ^ 2 := by
    rw [show (x - x ^ 2) ^ 2 = x ^ 2 + x ^ 3 * (x - 2) by ring, hx3, zero_mul,
      add_zero]
  have hfg : f.comp g = AlgHom.id ℚ Jet := by
    apply AdjoinRoot.algHom_ext
    change f (g x) = x
    rw [hg, map_sub, map_pow, hf, hplus2]
    ring
  have hgf : g.comp f = AlgHom.id ℚ Jet := by
    apply AdjoinRoot.algHom_ext
    change g (f x) = x
    rw [hf, map_add, map_pow, hg, hminus2]
    ring
  let I : Ideal Jet := Ideal.span {x ^ 2}
  let q := Ideal.Quotient.mkₐ ℚ I
  have hq : q (x ^ 2) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp)
  have hqcomp : q.comp f = q := by
    apply AdjoinRoot.algHom_ext
    change q (f x) = q x
    rw [hf, map_add, hq, add_zero]
  have hmul (z : Jet) : x ^ 2 * f z = x ^ 2 * z := by
    have hz : q (f z) = q z := DFunLike.congr_fun hqcomp z
    have hmem : f z - z ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (f z - z) = 0
      rw [map_sub, hz, sub_self]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem
    apply sub_eq_zero.mp
    rw [← mul_sub, ha]
    calc
      x ^ 2 * (x ^ 2 * a) = x ^ 3 * (x * a) := by ring
      _ = 0 := by rw [hx3, zero_mul]
  have hf2 : f (x ^ 2) = x ^ 2 := by rw [map_pow, hf, hplus2]
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, hf, hmul, ?_⟩
  intro y hy he
  change f y = y at he
  rw [Ideal.span_singleton_pow] at hy
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hy
  have hy' : y = x + x ^ 2 * a := by
    calc
      y = x + (y - x) := by ring
      _ = x + x ^ 2 * a := by rw [ha]
  have h : x + x ^ 2 + x ^ 2 * a = x + x ^ 2 * a := by
    calc
      _ = f (x + x ^ 2 * a) := by rw [map_add, map_mul, hf, hf2, hmul]
      _ = _ := by rw [← hy', he]
  apply hx2
  linear_combination h
