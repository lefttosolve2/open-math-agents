-- Credit: @sunidhiashtekar
import OMAReductions.R_arxiv_2209_09843_R3

open Polynomial Finset NumberField

private theorem arithmetic_mean {E : Type} [Field E] [NumberField E]
    (y : E) (hy : y ≠ 0) (hyint : IsIntegral ℤ y) :
    1 ≤ (Algebra.normalizedTrace ℚ E (y^2):ℝ) +
      2 * ((∑ σ : E →ₐ[ℚ] ℂ, (σ y).im ^ 2) / (Module.finrank ℚ E : ℝ)) := by
  classical
  let v (σ : E →ₐ[ℚ] ℂ) := ‖σ y‖ ^ 2
  have vp (σ) : 0 < v σ := pow_pos (norm_pos_iff.mpr ((map_eq_zero σ).not.mpr hy)) 2
  let a : 𝓞 E := ⟨y, hyint⟩
  have an : a ≠ 0 := fun h => hy (congrArg Subtype.val h)
  have normBound : (1:ℝ) ≤ |(Algebra.norm ℚ y : ℝ)| := by
    change (1:ℝ) ≤ |(Algebra.norm ℚ (a:E) : ℝ)|
    rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr an)
  have pn : ∏ σ : E →ₐ[ℚ] ℂ, ‖σ y‖ = |(Algebra.norm ℚ y : ℝ)| := by
    rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings]
    simp [Complex.norm_ratCast]
  have pv : 1 ≤ ∏ σ : E →ₐ[ℚ] ℂ, v σ := by
    simp only [v, Finset.prod_pow, pn]
    nlinarith [sq_nonneg (|(Algebra.norm ℚ y : ℝ)|-1)]
  have logBound := Real.log_nonneg pv
  rw [Real.log_prod (fun σ _ => (vp σ).ne')] at logBound
  have logs := Finset.sum_le_sum (s := (Finset.univ : Finset (E →ₐ[ℚ] ℂ)))
    (fun σ _ => Real.log_le_sub_one_of_pos (vp σ))
  rw [Finset.sum_sub_distrib] at logs
  have sumBound : (Module.finrank ℚ E : ℝ) ≤ ∑ σ, v σ := by
    simpa only [Finset.sum_const,Finset.card_univ,AlgHom.card,nsmul_eq_mul,mul_one]
      using (sub_nonneg.mp (logBound.trans logs))
  have entry (σ : E →ₐ[ℚ] ℂ) : v σ = (σ (y^2)).re + 2*(σ y).im^2 := by
    change ‖σ y‖ ^ 2 = _
    rw [Complex.sq_norm,Complex.normSq_apply, _root_.map_pow, pow_two (σ y),Complex.mul_re]
    ring
  have traceSum := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K:=ℚ) (L:=E) (x:=y^2))
  rw [Complex.re_sum] at traceSum
  change (Algebra.trace ℚ E (y^2):ℝ) = _ at traceSum
  rw [Finset.sum_congr rfl (fun σ _ => entry σ)] at sumBound
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← traceSum] at sumBound
  let n := Module.finrank ℚ E
  have hn : (0:ℝ)<n := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=E)
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, smul_eq_mul]
  push_cast
  change 1 ≤ (n:ℝ)⁻¹ * (Algebra.trace ℚ E (y^2):ℝ) +
    2 * ((∑ σ : E →ₐ[ℚ] ℂ, (σ y).im^2) / (n:ℝ))
  field_simp [hn.ne']
  linarith

theorem OMA.solution : OMA.R_arxiv_2209_09843_R3.H1 := by
  classical
  let RealAlg := algebraicClosure ℚ ℝ
  letI : Algebra.IsIntegral ℚ RealAlg := ⟨fun x =>
    (isIntegral_algebraMap_iff (algebraMap RealAlg ℝ).injective).mp
      (mem_algebraicClosure_iff'.1 x.property)⟩
  intro x hx hi
  let E := IntermediateField.adjoin ℚ ({x} : Set RealAlg)
  let y : E := IntermediateField.AdjoinSimple.gen ℚ x
  letI : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R:=ℚ) x)
  let _ : NumberField E := {}
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hyint : IsIntegral ℤ y :=
    (isIntegral_algebraMap_iff (algebraMap E RealAlg).injective).mp hi
  have ht := Algebra.normalizedTrace_intermediateField ℚ RealAlg (y^2)
  change Algebra.normalizedTrace ℚ RealAlg (x^2) = Algebra.normalizedTrace ℚ E (y^2) at ht
  change 1 ≤ (Algebra.normalizedTrace ℚ RealAlg (x^2):ℝ) + _
  rw [ht]
  exact arithmetic_mean y hy hyint

