import OMAStatements.S_mo_480547
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat

open OMA.S_mo_480547

private lemma additive_continuous_linear (f : ℝ →+ ℝ) (hf : Continuous f) (c x : ℝ) :
    f (c * x) = c * f x := by
  have hrat : ∀ q : ℚ, f ((q : ℝ) * x) = (q : ℝ) * f x := by
    intro q
    have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have hmul : (q.den : ℕ) • f ((q : ℝ) * x) = (q.num : ℤ) • f x := by
      rw [← map_nsmul, ← map_zsmul]
      congr 1
      rw [nsmul_eq_mul, zsmul_eq_mul, ← mul_assoc]
      congr 1
      rw [Rat.cast_def]
      field_simp [hden]
    rw [nsmul_eq_mul, zsmul_eq_mul] at hmul
    calc f ((q : ℝ) * x)
        = (q.den : ℝ) * f ((q : ℝ) * x) / (q.den : ℝ) := by field_simp [hden]
      _ = (q.num : ℝ) * f x / (q.den : ℝ) := by rw [hmul]
      _ = (q : ℝ) * f x := by rw [Rat.cast_def]; ring
  have h1 : Continuous (fun t : ℝ => f (t * x)) := hf.comp (continuous_id.mul continuous_const)
  have h2 : Continuous (fun t : ℝ => t * f x) := continuous_id.mul continuous_const
  exact congrFun (Rat.denseRange_cast.equalizer h1 h2 (funext hrat)) c

theorem OMA.solution : type_of% @OMA.S_mo_480547.main := by
  refine ⟨additive_continuous_linear, fun f hf x => ?_⟩
  let g : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp f
  have hg : Continuous g := hf
  have hlin : ∀ t : ℝ, (f t : ℝ) = t * (f 1 : ℝ) := by
    intro t
    have h := additive_continuous_linear g hg t 1
    simpa [g] using h
  have hf1 : f 1 = 0 := by
    by_contra hne
    have hneR : (f 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hsq := hlin (Real.sqrt 2)
    have heq : ((f (Real.sqrt 2) / f 1 : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [hsq]
      field_simp [hneR]
    exact irrational_sqrt_two ⟨f (Real.sqrt 2) / f 1, heq⟩
  have hx : (f x : ℝ) = 0 := by
    rw [hlin x, hf1]
    simp
  exact Rat.cast_eq_zero.mp hx
