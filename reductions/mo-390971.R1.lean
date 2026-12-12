import OMAStatements.S_mo_390971

-- Reduction mo-390971.R1 of Positiveness of the largest Lyapunov exponent
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

namespace OMA.R_mo_390971_R1

open OMA.S_mo_390971

/- A uniform lower bound on the residual of finitely supported sequences
   puts the energy off the spectrum and forces positive transfer growth. -/
def H1 : Prop :=
  ∀ (angle energy : ℝ), Irrational angle →
    (∃ δ : ℝ, 0 < δ ∧ ∀ (x : ℝ) (u : ℤ →₀ ℝ),
      δ * (∑' k : ℤ, (u k) ^ 2) ≤
        ∑' k : ℤ, (u (k + 1) + u (k - 1) +
          (2 * Real.cos (2 * Real.pi * (x + (k : ℝ) * angle)) - energy) * u k) ^ 2) →
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      γ ≤ (1 / (n : ℝ)) * (∫ x in (0 : ℝ)..1, Real.log
        ‖((List.range n).reverse.map (fun j : ℕ =>
          (!![energy - 2 * Real.cos (2 * Real.pi * (x + (j : ℝ) * angle)), -1;
             1, 0] : Matrix (Fin 2) (Fin 2) ℝ))).prod‖)

/- The critical almost-Mathieu operator has a common resolvent interval
   immediately to the right of −2, for each irrational frequency. -/
def H2 : Prop :=
  ∀ angle : ℝ, Irrational angle → ∃ ε : ℝ, 0 < ε ∧
    ∀ energy : ℝ, -2 < energy → energy < -2 + ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (x : ℝ) (u : ℤ →₀ ℝ),
        δ * (∑' k : ℤ, (u k) ^ 2) ≤
          ∑' k : ℤ, (u (k + 1) + u (k - 1) +
            (2 * Real.cos (2 * Real.pi * (x + (k : ℝ) * angle)) - energy) * u k) ^ 2

theorem det_step (coupling x : ℝ) (hcoupling : coupling ≠ 0) :
    (cocycleMatrix coupling x).det = 1 := by
  simp only [cocycleMatrix, Matrix.det_fin_two_of]
  field_simp; ring

private theorem det_product (a coupling x : ℝ) (hcoupling : coupling ≠ 0) (n : ℕ) :
    (cocycleProduct a coupling x n).det = 1 := by
  induction n with
  | zero => simp [cocycleProduct]
  | succ n ih => simp [cocycleProduct, Matrix.det_mul, det_step coupling _ hcoupling, ih]

private theorem product_add (a coupling : ℝ) (m n : ℕ) (x : ℝ) :
    cocycleProduct a coupling x (m + n) =
      cocycleProduct a coupling (x + (m : ℝ) * a) n * cocycleProduct a coupling x m := by
  induction n with
  | zero => simp [cocycleProduct]
  | succ n ih =>
    rw [Nat.add_succ, cocycleProduct, cocycleProduct, ih, mul_assoc]
    congr 2
    push_cast
    ring

private theorem step_continuous (coupling : ℝ) : Continuous (cocycleMatrix coupling) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cocycleMatrix] <;> fun_prop

private theorem product_continuous (a coupling : ℝ) (n : ℕ) :
    Continuous (fun x => cocycleProduct a coupling x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ((step_continuous coupling).comp (continuous_id.add continuous_const)).mul ih

private theorem product_periodic (a coupling : ℝ) (n : ℕ) :
    Function.Periodic (fun x => cocycleProduct a coupling x n) 1 := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    change cocycleMatrix coupling (x + 1 + (n : ℝ) * a) * cocycleProduct a coupling (x + 1) n = _
    have hx : cocycleProduct a coupling (x + 1) n = cocycleProduct a coupling x n := ih x
    rw [hx]
    change _ = cocycleMatrix coupling (x + (n : ℝ) * a) * _
    have harg : 2 * Real.pi * (x + 1 + (n : ℝ) * a) =
        2 * Real.pi * (x + (n : ℝ) * a) + 2 * Real.pi := by ring
    simp only [cocycleMatrix, harg, Real.cos_add_two_pi]

private theorem entry_norm_le (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    ‖M i j‖ ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 j 1
  let v : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm (Matrix.mulVec M e)
  have h : (v i : ℝ) = M i j := by
    change (M.mulVec (fun k => e k)) i = _
    simp [Matrix.mulVec, dotProduct, e, PiLp.single_apply, mul_ite]
  have hv : ‖v‖ ≤ ‖M‖ := by
    simpa [v, e, PiLp.norm_single] using M.l2_opNorm_mulVec e
  rw [← h]
  exact (PiLp.norm_apply_le v i).trans hv

private theorem det_one_norm_lower (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1) :
    (1 / 2 : ℝ) ≤ ‖M‖ := by
  have h : 1 ≤ ‖M‖ * ‖M‖ + ‖M‖ * ‖M‖ := calc
    1 = ‖M.det‖ := by simp [hM]
    _ ≤ ‖M 0 0 * M 1 1‖ + ‖M 0 1 * M 1 0‖ := by
      rw [Matrix.det_fin_two]; exact norm_sub_le _ _
    _ ≤ _ := by
      simp only [norm_mul]
      gcongr <;> apply entry_norm_le
  by_contra! hn
  have hm := norm_nonneg M
  nlinarith [mul_nonneg hm (sub_nonneg.mpr hn.le)]

private theorem limit_exists (a coupling : ℝ) (hcoupling : coupling ≠ 0) :
    ∃ L : ℝ, Tendsto (meanLogNorm a coupling) atTop (𝓝 L) := by
  let b : ℕ → ℝ → ℝ := fun n x => Real.log ‖cocycleProduct a coupling x n‖
  let u : ℕ → ℝ := fun n => ∫ x in (0 : ℝ)..1, b n x
  have hpos (n : ℕ) (x : ℝ) : 0 < ‖cocycleProduct a coupling x n‖ :=
    lt_of_lt_of_le (by norm_num) (det_one_norm_lower _ (det_product a coupling x hcoupling n))
  have hcont (n : ℕ) : Continuous (b n) :=
    (product_continuous a coupling n).norm.log fun x => (hpos n x).ne'
  have hsub : Subadditive u := by
    intro m n
    let s : ℝ := (m : ℝ) * a
    have hshift : (∫ x in (0 : ℝ)..1, b n (x + s)) = u n := by
      have hp : Function.Periodic (b n) 1 := fun x => congrArg (fun M => Real.log ‖M‖)
        (product_periodic a coupling n x)
      rw [intervalIntegral.integral_comp_add_right]
      simpa [u, add_comm] using hp.intervalIntegral_add_eq s 0
    have hc : Continuous (fun x => b n (x + s)) :=
      (hcont n).comp (continuous_id.add continuous_const)
    calc
      u (m + n) ≤ ∫ x in (0 : ℝ)..1, (b n (x + s) + b m x) := by
        apply intervalIntegral.integral_mono_on zero_le_one ((hcont _).intervalIntegrable _ _)
          ((hc.add (hcont m)).intervalIntegrable _ _)
        intro x _
        dsimp [b]
        rw [product_add, ← Real.log_mul (hpos n (x + s)).ne' (hpos m x).ne']
        apply Real.log_le_log _ (norm_mul_le _ _)
        rw [← product_add]
        exact hpos (m + n) x
      _ = u m + u n := by
        rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
          ((hcont m).intervalIntegrable _ _), hshift, add_comm]
  have hbound (n : ℕ) : Real.log (1 / 2 : ℝ) ≤ u n := by
    calc
      _ = ∫ _ in (0 : ℝ)..1, Real.log (1 / 2 : ℝ) := by simp
      _ ≤ u n := by
        apply intervalIntegral.integral_mono_on zero_le_one
          (continuous_const.intervalIntegrable _ _) ((hcont n).intervalIntegrable _ _)
        intro x _
        exact Real.log_le_log (by norm_num) (det_one_norm_lower _ (det_product a coupling x hcoupling n))
  have hlog : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hbdd : BddBelow (Set.range fun n : ℕ => u n / (n : ℝ)) := by
    refine ⟨Real.log (1 / 2 : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simpa [hn] using hlog
    have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply (le_div_iff₀ hnp).mpr
    calc
      Real.log (1 / 2 : ℝ) * (n : ℝ) ≤ Real.log (1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonpos_left hn1 hlog
      _ = Real.log (1 / 2 : ℝ) := mul_one _
      _ ≤ u n := hbound n
  refine ⟨hsub.lim, ?_⟩
  change Tendsto (fun n : ℕ => (1 / (n : ℝ)) * u n) atTop (𝓝 hsub.lim)
  simpa only [div_eq_inv_mul, mul_one] using hsub.tendsto_lim hbdd

private theorem transfer_conjugacy (a coupling x : ℝ) (hcoupling : coupling ≠ 0) (n : ℕ) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![coupling, coupling; 0, 1]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![1 / coupling, -1; 0, 1]
    ((List.range n).reverse.map (fun j : ℕ =>
      (!![1 / coupling ^ 2 - 2 - 2 * Real.cos (2 * Real.pi * (x + (j : ℝ) * a)), -1;
         1, 0] : Matrix (Fin 2) (Fin 2) ℝ))).prod = R * cocycleProduct a coupling x n * S := by
  dsimp only
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![coupling, coupling; 0, 1]
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![1 / coupling, -1; 0, 1]
  change _ = R * cocycleProduct a coupling x n * S
  have hRS : R * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, R, Matrix.mul_apply, Fin.sum_univ_two, hcoupling]
  have hcomm (y : ℝ) :
      (!![1 / coupling ^ 2 - 2 - 2 * Real.cos (2 * Real.pi * y), -1; 1, 0] :
        Matrix (Fin 2) (Fin 2) ℝ) * R = R * cocycleMatrix coupling y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, cocycleMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  induction n with
  | zero => simpa [cocycleProduct] using hRS.symm
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.map_append, List.prod_append]
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, ih, cocycleProduct]
    rw [← mul_assoc, ← mul_assoc, hcomm, mul_assoc]
    simp only [mul_assoc]

theorem main : H1 → H2 → type_of% @OMA.S_mo_390971.main := by
  intro growth gap a ha
  obtain ⟨ε, hε, hgap⟩ := gap a ha
  refine ⟨max 1 (1 / ε), by positivity, ?_⟩
  intro coupling hcoupling
  have hcoupling1 : 1 < coupling := (le_max_left _ _).trans_lt hcoupling
  have hp : 0 < coupling := zero_lt_one.trans hcoupling1
  have hεcoupling : 1 < coupling * ε := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hcoupling)
  have hs : (1 / coupling ^ 2 : ℝ) < ε := by
    apply (div_lt_iff₀ (sq_pos_of_pos hp)).mpr
    calc
      1 < coupling * ε := hεcoupling
      _ = 1 * (coupling * ε) := (one_mul _).symm
      _ ≤ coupling * (coupling * ε) :=
        mul_le_mul_of_nonneg_right hcoupling1.le (mul_nonneg hp.le hε.le)
      _ = ε * coupling ^ 2 := by ring
  have hs0 : (0 : ℝ) < 1 / coupling ^ 2 := by positivity
  obtain ⟨γ, hγ, hg⟩ := growth a (1 / coupling ^ 2 - 2) ha
    (hgap _ (by linarith) (by linarith))
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![coupling, coupling; 0, 1]
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![1 / coupling, -1; 0, 1]
  let C : ℝ := ‖R‖ * ‖S‖
  have hC : 0 < C := by
    apply mul_pos <;> rw [norm_pos_iff] <;> intro he
    · have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) he
      norm_num [R] at hh
    · have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) he
      norm_num [S] at hh
  have hSdet : S.det = coupling := by simp [S, Matrix.det_fin_two_of]
  have hRdet : R.det = 1 / coupling := by simp [R, Matrix.det_fin_two_of]
  have hdet (n : ℕ) (x : ℝ) : (R * cocycleProduct a coupling x n * S).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hRdet, det_product a coupling x hp.ne' n, hSdet]
    simp [hp.ne']
  have hlog (n : ℕ) (x : ℝ) :
      Real.log ‖R * cocycleProduct a coupling x n * S‖ ≤
        Real.log C + Real.log ‖cocycleProduct a coupling x n‖ := by
    let M := cocycleProduct a coupling x n
    have hM := det_one_norm_lower M (det_product a coupling x hp.ne' n)
    have hMpos : 0 < ‖M‖ := lt_of_lt_of_le (by norm_num) hM
    have hRMpos : 0 < ‖R * M * S‖ :=
      lt_of_lt_of_le (by norm_num) (det_one_norm_lower _ (hdet n x))
    change Real.log ‖R * M * S‖ ≤ Real.log C + Real.log ‖M‖
    rw [← Real.log_mul hC.ne' hMpos.ne']
    apply Real.log_le_log hRMpos
    dsimp [C]
    calc
      ‖R * M * S‖ ≤ (‖R‖ * ‖M‖) * ‖S‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = _ := by ring
  have hleft (n : ℕ) : Continuous (fun x => Real.log ‖R * cocycleProduct a coupling x n * S‖) := by
    apply ((continuous_const.mul (product_continuous a coupling n)).mul continuous_const).norm.log
    intro x
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (det_one_norm_lower _ (hdet n x))).ne'
  have hright (n : ℕ) : Continuous (fun x => Real.log ‖cocycleProduct a coupling x n‖) :=
    (product_continuous a coupling n).norm.log fun x =>
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (det_one_norm_lower _ (det_product a coupling x hp.ne' n))).ne'
  have hevent : ∀ᶠ n : ℕ in atTop, γ ≤ Real.log C / (n : ℝ) + meanLogNorm a coupling n := by
    filter_upwards [hg] with n hn
    apply hn.trans
    simp_rw [transfer_conjugacy a coupling _ hp.ne' n] at ⊢
    have hi : (∫ x in (0 : ℝ)..1, Real.log ‖R * cocycleProduct a coupling x n * S‖) ≤
        Real.log C + ∫ x in (0 : ℝ)..1, Real.log ‖cocycleProduct a coupling x n‖ := by
      have hc : IntervalIntegrable (fun _ : ℝ => Real.log C) volume 0 1 :=
        continuous_const.intervalIntegrable _ _
      have hr : IntervalIntegrable (fun x : ℝ => Real.log ‖cocycleProduct a coupling x n‖)
          volume 0 1 := (hright n).intervalIntegrable 0 1
      calc
        _ ≤ ∫ x in (0 : ℝ)..1, (Real.log C + Real.log ‖cocycleProduct a coupling x n‖) :=
          intervalIntegral.integral_mono_on zero_le_one ((hleft n).intervalIntegrable _ _)
            (hc.add hr) (fun x _ => hlog n x)
        _ = _ := by rw [intervalIntegral.integral_add hc hr]; simp
    unfold meanLogNorm
    calc
      _ ≤ (1 / (n : ℝ)) * (Real.log C + ∫ x in (0 : ℝ)..1,
          Real.log ‖cocycleProduct a coupling x n‖) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by simp only [div_eq_mul_inv]; ring
  obtain ⟨L, hL⟩ := limit_exists a coupling hp.ne'
  have hvanish : Tendsto (fun n : ℕ => Real.log C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (Real.log C)
  have hγL : γ ≤ L := ge_of_tendsto (by simpa only [zero_add] using hvanish.add hL) hevent
  exact ⟨L, hγ.trans_le hγL, hL⟩

end OMA.R_mo_390971_R1
