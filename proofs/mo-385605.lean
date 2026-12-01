import OMAStatements.S_mo_385605

-- Problem: The optimality of Kalman filtering
-- Upstream: formal-conjectures statements/mo-385605.lean:0 (declaration OMA.S_mo_385605.main)
-- Credit: @grantfacktor (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_385605.main := by
  intro n p Ω mΩ P hP x Y g hx hY hg hgy
  let mY : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
  have hmY : mY ≤ mΩ := hY.comap_le
  let μ : Fin n → Ω → ℝ := fun i => P[x i | mY]
  let e : Fin n → Ω → ℝ := fun i ω => x i ω - μ i ω
  let d : Fin n → Ω → ℝ := fun i ω => μ i ω - g i (Y ω)
  have hμ_mem : ∀ i, MemLp (μ i) 2 P := fun i => (hx i).condExp one_le_two
  have he_mem : ∀ i, MemLp (e i) 2 P := fun i => (hx i).sub (hμ_mem i)
  have hd_mem : ∀ i, MemLp (d i) 2 P := fun i => (hμ_mem i).sub (hgy i)
  have hd_sm : ∀ j, StronglyMeasurable[mY] (d j) := fun j =>
    stronglyMeasurable_condExp.sub ((hg j).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have horth : ∀ i j, ∫ ω, e i ω * d j ω ∂P = 0 := by
    intro i j
    have hxd_int : Integrable (fun ω => x i ω * d j ω) P := (hx i).integrable_mul (hd_mem j)
    have hμd_int : Integrable (fun ω => μ i ω * d j ω) P := (hμ_mem i).integrable_mul (hd_mem j)
    have hx_int : Integrable (x i) P := (hx i).integrable one_le_two
    have hpull : P[fun ω => x i ω * d j ω | mY] =ᵐ[P] fun ω => μ i ω * d j ω :=
      condExp_mul_of_stronglyMeasurable_right (hd_sm j) hxd_int hx_int
    have heq : ∫ ω, x i ω * d j ω ∂P = ∫ ω, μ i ω * d j ω ∂P := by
      rw [← integral_condExp hmY]
      exact integral_congr_ae hpull
    calc ∫ ω, e i ω * d j ω ∂P
        = ∫ ω, (x i ω * d j ω - μ i ω * d j ω) ∂P := by simp only [e, sub_mul]
      _ = ∫ ω, x i ω * d j ω ∂P - ∫ ω, μ i ω * d j ω ∂P := integral_sub hxd_int hμd_int
      _ = 0 := sub_eq_zero.mpr heq
  have hdiff : (Matrix.of fun i j => ∫ ω, (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)) ∂P)
      - (Matrix.of fun i j => ∫ ω, e i ω * e j ω ∂P)
      = Matrix.of fun i j => ∫ ω, d i ω * d j ω ∂P := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.of_apply]
    have hee : Integrable (fun ω => e i ω * e j ω) P := (he_mem i).integrable_mul (he_mem j)
    have hed : Integrable (fun ω => e i ω * d j ω) P := (he_mem i).integrable_mul (hd_mem j)
    have hde : Integrable (fun ω => d i ω * e j ω) P := (hd_mem i).integrable_mul (he_mem j)
    have hdd : Integrable (fun ω => d i ω * d j ω) P := (hd_mem i).integrable_mul (hd_mem j)
    have h_split : ∀ ω, (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)) =
        e i ω * e j ω + (e i ω * d j ω + (d i ω * e j ω + d i ω * d j ω)) := by
      intro ω
      have hi : x i ω - g i (Y ω) = e i ω + d i ω := by dsimp [e, d]; ring
      have hj : x j ω - g j (Y ω) = e j ω + d j ω := by dsimp [e, d]; ring
      rw [hi, hj]
      ring
    have hde_dd : Integrable (fun ω => d i ω * e j ω + d i ω * d j ω) P := hde.add hdd
    have hed_de_dd : Integrable (fun ω => e i ω * d j ω + (d i ω * e j ω + d i ω * d j ω)) P :=
      hed.add hde_dd
    have h_int : ∫ ω, (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)) ∂P =
        ∫ ω, e i ω * e j ω ∂P + ∫ ω, d i ω * d j ω ∂P := by
      simp_rw [h_split]
      rw [integral_add hee hed_de_dd,
          integral_add hed hde_dd,
          integral_add hde hdd,
          horth i j,
          show ∫ ω, d i ω * e j ω ∂P = 0 by simpa only [mul_comm] using horth j i]
      ring
    linarith
  change ((Matrix.of fun i j => ∫ ω, (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)) ∂P)
      - (Matrix.of fun i j => ∫ ω, e i ω * e j ω ∂P)).PosSemidef
  rw [hdiff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, mul_comm]
  · intro v
    have h_quad : star v ⬝ᵥ (Matrix.mulVec (Matrix.of fun i j => ∫ ω, d i ω * d j ω ∂P) v) =
        ∫ ω, (∑ i, v i * d i ω) ^ 2 ∂P := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply]
      have h_inner : ∀ i, v i * ∑ j, (∫ ω, d i ω * d j ω ∂P) * v j =
          ∑ j, ∫ ω, (v i * d i ω) * (v j * d j ω) ∂P := by
        intro i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_mul_const, ← integral_const_mul]
        congr 1; ext ω; ring
      simp_rw [h_inner]
      have h_int_ij : ∀ i j, Integrable (fun ω => (v i * d i ω) * (v j * d j ω)) P := fun i j =>
        ((hd_mem i).const_mul (v i)).integrable_mul ((hd_mem j).const_mul (v j))
      have h_sum1 : ∀ i, ∑ j, ∫ ω, (v i * d i ω) * (v j * d j ω) ∂P =
          ∫ ω, ∑ j, (v i * d i ω) * (v j * d j ω) ∂P := fun i =>
        (integral_finsetSum Finset.univ fun j _ => h_int_ij i j).symm
      simp_rw [h_sum1]
      rw [← integral_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => h_int_ij i j]
      congr 1; ext ω
      rw [sq, Finset.sum_mul_sum]
    rw [h_quad]
    exact integral_nonneg fun ω => sq_nonneg _
