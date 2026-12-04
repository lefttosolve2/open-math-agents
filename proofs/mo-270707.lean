import OMAStatements.S_mo_270707

namespace OMA.mo270707

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ### Uniform law facts -/

/-- Sum of `Fin.val` over `Fin D` equals `D * (D - 1) / 2`. -/
lemma sum_val_fin (D : ℕ) (hD : 0 < D) :
    ∑ k : Fin D, ((k : Fin D).val : ℝ) = (D : ℝ) * ((D : ℝ) - 1) / 2 := by
  have hn : (∑ k : Fin D, ((k : Fin D).val : ℕ)) * 2 = D * (D - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => m) D, Finset.sum_range_id_mul_two]
  have hcast : (↑(∑ k : Fin D, ((k : Fin D).val : ℕ)) : ℝ) * 2 = (D : ℝ) * ((D : ℝ) - 1) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hn
    simp only [Nat.cast_mul, Nat.cast_sub (show (1 : ℕ) ≤ D from by omega), Nat.cast_one] at h
    exact h
  rw [← Nat.cast_sum, eq_div_iff two_ne_zero]
  exact hcast

/-- Integral of `val` against the uniform measure on `Fin D` is `(D - 1) / 2`. -/
lemma integral_val_uniform (D : ℕ) (hD : 0 < D) :
    ∫ k, ((k : Fin D).val : ℝ) ∂(uniformOn Set.univ) = ((D : ℝ) - 1) / 2 := by
  have huniv : (uniformOn Set.univ : Measure (Fin D))
      = ((Measure.count (Set.univ : Set (Fin D)) : ℝ≥0∞))⁻¹ • Measure.count := by
    simp [uniformOn, ProbabilityTheory.cond]
  rw [huniv, integral_smul_measure, integral_count]
  have hcnt : (((Measure.count (Set.univ : Set (Fin D)) : ℝ≥0∞))⁻¹).toReal = ((D : ℝ))⁻¹ := by
    rw [ENNReal.toReal_inv, Measure.count_apply_finite (Set.univ : Set (Fin D)) Set.finite_univ]
    simp
  rw [hcnt, sum_val_fin D hD, smul_eq_mul]
  field_simp

end OMA.mo270707

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open OMA.mo270707

/-! ### The solution -/

theorem OMA.solution : type_of% @OMA.S_mo_270707.main := by
  constructor
  · -- Part 1: the anti-concentration bound at the center nD/2
    intro Ω _ P _ n D hn hD X ε hε hlaw hindep
    have hn0r : (0 : ℝ) < n := by exact_mod_cast hn
    have hn0le : (0 : ℝ) ≤ n := hn0r.le
    have hDne : (0 : ℝ) < D := by exact_mod_cast hD
    have hDm1 : (((D - 1 : ℕ) : ℝ)) = (D : ℝ) - 1 := by
      rw [Nat.cast_sub (show (1 : ℕ) ≤ D from by omega)]
      simp
    set S : Ω → ℝ := fun ω => ∑ i : Fin n, ((X i ω).val : ℝ) with hSdef
    show P {ω | |S ω - (n : ℝ) * D / 2| ≤ ε} ≤ ENNReal.ofReal (16 * (ε + (D : ℝ) ^ 2) / n)
    -- measurability of each summand
    have hphi : Measurable (fun k : Fin D => ((k : Fin D).val : ℝ)) := Measurable.of_discrete
    have hgae : ∀ i, AEMeasurable (fun ω => ((X i ω).val : ℝ)) P := fun i =>
      Measurable.comp_aemeasurable' (f := X i) (g := fun k : Fin D => ((k : Fin D).val : ℝ))
        hphi (hlaw i).aemeasurable
    have hgm : ∀ i, AEStronglyMeasurable (fun ω => ((X i ω).val : ℝ)) P := fun i =>
      (hgae i).aestronglyMeasurable
    -- mean of each summand
    have hmean : ∀ i, ∫ ω, ((X i ω).val : ℝ) ∂P = ((D : ℝ) - 1) / 2 := by
      intro i
      have h2 : ∫ ω, ((X i ω).val : ℝ) ∂P
          = ∫ k, ((k : Fin D).val : ℝ) ∂(uniformOn Set.univ) := by
        rw [← (hlaw i).map_eq]
        exact (integral_map (φ := X i) (f := fun k : Fin D => ((k : Fin D).val : ℝ))
          (hlaw i).aemeasurable
          ((Measurable.of_discrete
            (f := fun k : Fin D => ((k : Fin D).val : ℝ))).stronglyMeasurable.aestronglyMeasurable)).symm
      rw [h2, integral_val_uniform D hD]
    -- each summand is L², with variance at most (D/2)²
    have hmem : ∀ i, MemLp (fun ω => ((X i ω).val : ℝ)) 2 P := by
      intro i
      refine MemLp.of_bound (hgm i) ((D : ℝ)) ?_
      filter_upwards with ω
      have hlt : (X i ω).val < D := (X i ω).isLt
      have hx1 : (0 : ℝ) ≤ ((X i ω).val : ℝ) := Nat.cast_nonneg _
      have hx2 : ((X i ω).val : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.le_of_lt hlt
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [hx1, hDne.le]
      · linarith [hx2]
    have hvarle : ∀ i, variance (fun ω => ((X i ω).val : ℝ)) P ≤ ((D : ℝ) / 2) ^ 2 := by
      intro i
      rw [variance_eq_integral (hgae i), hmean i]
      refine le_trans ?_ (by simp : ∫ ω, ((D : ℝ) / 2) ^ 2 ∂P ≤ ((D : ℝ) / 2) ^ 2)
      refine integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun ω => sq_nonneg _) (integrable_const _) ?_
      filter_upwards with ω
      have hlt : (X i ω).val < D := (X i ω).isLt
      have hx0 : (X i ω).val ≤ D - 1 := by omega
      have hx2 : ((X i ω).val : ℝ) ≤ ((D : ℝ) - 1) := by
        have h4 : ((X i ω).val : ℝ) ≤ (((D - 1 : ℕ) : ℝ)) := by exact_mod_cast hx0
        rwa [hDm1] at h4
      exact sq_le_sq' (by linarith) (by linarith)
    -- S is a.e. strongly measurable
    have hY : AEMeasurable (fun (ω : Ω) (i : Fin n) => X i ω) P :=
      aemeasurable_pi_iff.2 fun i => (hlaw i).aemeasurable
    have hSae : AEStronglyMeasurable S P :=
      (Measurable.comp_aemeasurable'
        (f := fun (ω : Ω) (i : Fin n) => X i ω)
        (g := fun v : Fin n → Fin D => ∑ i : Fin n, ((v i).val : ℝ))
        Measurable.of_discrete hY).aestronglyMeasurable
    -- S is L²
    have hSmem : MemLp S 2 P := by
      refine MemLp.of_bound hSae ((n : ℝ) * (D : ℝ)) ?_
      filter_upwards with ω
      simp only [hSdef, Real.norm_eq_abs, abs_le]
      have h0 : (0 : ℝ) ≤ ∑ i : Fin n, ((X i ω).val : ℝ) :=
        Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      have h1 : (∑ i : Fin n, ((X i ω).val : ℝ)) ≤ (n : ℝ) * (D : ℝ) := by
        have h2 : (∑ i : Fin n, ((X i ω).val : ℝ)) ≤ ∑ _i : Fin n, ((D : ℝ)) :=
          Finset.sum_le_sum fun i _ => by exact_mod_cast Nat.le_of_lt (X i ω).isLt
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        exact h2
      constructor
      · linarith [mul_nonneg hn0le hDne.le, h0]
      · linarith [h1]
    -- pairwise independence of the real-valued summands
    have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin n))) fun i j =>
        (fun ω => ((X i ω).val : ℝ)) ⟂ᵢ[P] (fun ω => ((X j ω).val : ℝ)) := by
      intro i _ j _ hij
      exact (hindep i j hij).comp (φ := fun k : Fin D => ((k : Fin D).val : ℝ))
        (ψ := fun k : Fin D => ((k : Fin D).val : ℝ)) Measurable.of_discrete
        Measurable.of_discrete
    -- variance of S
    have hSeq : S = ∑ i ∈ (Finset.univ : Finset (Fin n)), (fun ω => ((X i ω).val : ℝ)) := by
      funext ω
      simp only [hSdef, Finset.sum_apply]
    have hSvar : variance S P ≤ (n : ℝ) * ((D : ℝ) / 2) ^ 2 := by
      have h1 : variance S P = ∑ i : Fin n, variance (fun ω => ((X i ω).val : ℝ)) P := by
        rw [hSeq]
        exact IndepFun.variance_sum (fun i _ => hmem i) hpair
      rw [h1]
      calc ∑ i : Fin n, variance (fun ω => ((X i ω).val : ℝ)) P
          ≤ ∑ _i : Fin n, ((D : ℝ) / 2) ^ 2 := Finset.sum_le_sum fun i _ => hvarle i
        _ = (n : ℝ) * ((D : ℝ) / 2) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- mean of S
    have hSmean : ∫ ω, S ω ∂P = (n : ℝ) * ((D : ℝ) - 1) / 2 := by
      have h1 : ∫ ω, S ω ∂P = ∑ i : Fin n, ∫ ω, ((X i ω).val : ℝ) ∂P := by
        simp only [hSdef]
        rw [integral_finsetSum (f := fun (i : Fin n) ω => ((X i ω).val : ℝ)) (Finset.univ)
          (fun i _ => (hmem i).integrable one_le_two)]
      rw [h1]
      have h2 : (∑ i : Fin n, ∫ ω, ((X i ω).val : ℝ) ∂P)
          = (∑ i : Fin n, ((D : ℝ) - 1) / 2) :=
        Finset.sum_congr rfl fun i _ => hmean i
      rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    -- case split
    by_cases hcase : (n : ℝ) ≤ 16 * ε
    · -- trivial branch: the target is at least 1
      have h1 : P {ω | |S ω - (n : ℝ) * D / 2| ≤ ε} ≤ 1 := prob_le_one
      have hposR : (0 : ℝ) ≤ 16 * (ε + (D : ℝ) ^ 2) / n :=
        div_nonneg (by linarith [hε, sq_nonneg (D : ℝ)]) hn0le
      have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (16 * (ε + (D : ℝ) ^ 2) / n) := by
        rw [ENNReal.le_ofReal_iff_toReal_le ENNReal.one_ne_top hposR]
        simp only [ENNReal.toReal_one]
        have e : (n : ℝ) ≤ 16 * (ε + (D : ℝ) ^ 2) := by
          calc (n : ℝ) ≤ 16 * ε := hcase
            _ ≤ 16 * (ε + (D : ℝ) ^ 2) := by linarith [sq_nonneg (D : ℝ)]
        rw [le_div_iff₀ hn0r, one_mul]
        exact e
      calc P {ω | |S ω - (n : ℝ) * D / 2| ≤ ε} ≤ 1 := h1
        _ ≤ ENNReal.ofReal (16 * (ε + (D : ℝ) ^ 2) / n) := h2
    · -- Chebyshev branch: 16ε < n
      push_neg at hcase
      have hge7 : (7 : ℝ) * n / 16 ≤ (n : ℝ) / 2 - ε := by nlinarith
      have hden : 0 < (n : ℝ) / 2 - ε := by nlinarith
      have hsq : ((7 : ℝ) * n / 16) ^ 2 ≤ ((n : ℝ) / 2 - ε) ^ 2 :=
        sq_le_sq' (by nlinarith) hge7
      have hstep1 : ((n : ℝ) * ((D : ℝ) / 2) ^ 2) * n
          ≤ (16 : ℝ) * ((D : ℝ) ^ 2) * (((7 : ℝ) * n / 16) ^ 2) := by
        nlinarith [sq_nonneg ((n : ℝ) * ((D : ℝ) / 2))]
      have hstep2 : (16 : ℝ) * ((D : ℝ) ^ 2) * (((n : ℝ) / 2 - ε) ^ 2)
          ≤ 16 * (ε + (D : ℝ) ^ 2) * (((n : ℝ) / 2 - ε) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (D : ℝ), hε]) (sq_nonneg _)
      -- event inclusion: near the center implies far from the mean
      have hsub : {ω | |S ω - (n : ℝ) * D / 2| ≤ ε}
          ⊆ {ω | (n : ℝ) / 2 - ε ≤ |S ω - ∫ ω, S ω ∂P|} := by
        intro ω hω
        simp only [Set.mem_setOf_eq] at hω
        have habs := abs_le.mp hω
        have hge : (n : ℝ) * D / 2 - ε ≤ S ω := by linarith [habs.2]
        have e1 : (n : ℝ) * D / 2 - (n : ℝ) * ((D : ℝ) - 1) / 2 = (n : ℝ) / 2 := by ring
        have hlin : (n : ℝ) / 2 - ε ≤ S ω - ∫ ω, S ω ∂P := by linarith [hge, hSmean, e1]
        exact le_trans hlin (le_abs_self (S ω - ∫ ω, S ω ∂P))
      have hprobsub : P {ω | |S ω - (n : ℝ) * D / 2| ≤ ε}
          ≤ P {ω | (n : ℝ) / 2 - ε ≤ |S ω - ∫ ω, S ω ∂P|} := measure_mono hsub
      have hcheb := meas_ge_le_variance_div_sq (X := S) hSmem hden
      refine le_trans hprobsub (le_trans hcheb ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      -- numeric chain: variance / (n/2 - ε)² ≤ 16 (ε + D²) / n
      have hdenpos : (0 : ℝ) < ((n : ℝ) / 2 - ε) ^ 2 := by nlinarith
      have hne2 : (n : ℝ) - ε * 2 ≠ 0 := by
        have h3 : (n : ℝ) - ε * 2 = 2 * ((n : ℝ) / 2 - ε) := by ring
        rw [h3]
        exact ne_of_gt (mul_pos (by norm_num) hden)
      have key : variance S P * n ≤ 16 * (ε + (D : ℝ) ^ 2) * (((n : ℝ) / 2 - ε) ^ 2) := by
        calc variance S P * n
            ≤ ((n : ℝ) * ((D : ℝ) / 2) ^ 2) * n :=
              mul_le_mul_of_nonneg_right hSvar hn0le
          _ ≤ (16 : ℝ) * ((D : ℝ) ^ 2) * (((7 : ℝ) * n / 16) ^ 2) := hstep1
          _ ≤ (16 : ℝ) * ((D : ℝ) ^ 2) * (((n : ℝ) / 2 - ε) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) (sq_nonneg (D : ℝ)))
          _ ≤ 16 * (ε + (D : ℝ) ^ 2) * (((n : ℝ) / 2 - ε) ^ 2) := hstep2
      have hkey' : variance S P * n * ((((n : ℝ) / 2 - ε) ^ 2)⁻¹ * ((n : ℝ))⁻¹)
          ≤ 16 * (ε + (D : ℝ) ^ 2) * (((n : ℝ) / 2 - ε) ^ 2)
              * ((((n : ℝ) / 2 - ε) ^ 2)⁻¹ * ((n : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right key (mul_pos (inv_pos.2 hdenpos) (inv_pos.2 hn0r)).le
      calc variance S P / ((n : ℝ) / 2 - ε) ^ 2
          = variance S P * n * ((((n : ℝ) / 2 - ε) ^ 2)⁻¹ * ((n : ℝ))⁻¹) := by
            field_simp [hne2, hn0r.ne']
        _ ≤ 16 * (ε + (D : ℝ) ^ 2) * (((n : ℝ) / 2 - ε) ^ 2)
              * ((((n : ℝ) / 2 - ε) ^ 2)⁻¹ * ((n : ℝ))⁻¹) := hkey'
        _ = 16 * (ε + (D : ℝ) ^ 2) / n := by
            field_simp [hne2, hn0r.ne']
  · -- Part 2: the counterexample construction for D = 2
    intro n hn
    refine ⟨fun _i ω => ω, fun i => ⟨measurable_id.aemeasurable, ?_⟩, ?_⟩
    · show Measure.map id (uniformOn Set.univ) = uniformOn Set.univ
      exact Measure.map_id
    · have heq : {ω : Fin 2 | (∑ i : Fin n, ((ω : Fin 2).val : ℝ)) = (n : ℝ) * 2 / 2}
          = {(1 : Fin 2)} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        have hv1 : (((1 : Fin 2)).val : ℝ) = 1 := by norm_num
        have h2 : (n : ℝ) * 2 / 2 = (n : ℝ) := by field_simp
        constructor
        · intro h
          have key : (n : ℝ) * ((ω : Fin 2).val : ℝ) = (n : ℝ) * 1 := by rw [h, h2, mul_one]
          have hv : ((ω : Fin 2).val : ℝ) = 1 := mul_left_cancel₀ hne key
          exact Fin.val_injective (by exact_mod_cast hv)
        · intro h
          subst h
          rw [hv1]
          field_simp
      show (uniformOn Set.univ : Measure (Fin 2))
          {ω : Fin 2 | (∑ i : Fin n, ((ω : Fin 2).val : ℝ)) = (n : ℝ) * 2 / 2} = 1 / 2
      rw [heq, uniformOn_univ, Measure.count_singleton, Fintype.card_fin, Nat.cast_two]
