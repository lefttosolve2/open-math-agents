import OMAStatements.S_mo_418206

namespace OMA.P_mo_418206

open OMA.S_mo_418206 Filter Metric
open scoped Topology BigOperators

theorem disproof : ¬ (type_of% @OMA.S_mo_418206.main) := by
  rintro ⟨b, a, hb0, hb1, ha1, h⟩
  -- Counterexample: X = lp (fun _ : ℕ => ℝ) 2 (separable Hilbert space), K = closedBall 0 1
  let X := lp (fun _ : ℕ => ℝ) 2
  let K : Set X := Metric.closedBall (0 : X) 1
  have hK_sub : K ⊆ Metric.closedBall (0 : X) 1 := Set.Subset.rfl
  have hK_cl : closure (convexHull ℝ K) = Metric.closedBall (0 : X) 1 := by
    rw [(convex_closedBall (0 : X) 1).convexHull_eq]
    exact isClosed_closedBall.closure_eq
  let τ : ℝ := 1 / 2
  let σ : ℝ := 1 - Real.sqrt (3 / 4)
  have hsqrt_pos : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt1 : Real.sqrt (3 / 4) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    norm_num
  have hτ0 : 0 < τ := by norm_num
  have hτ1 : τ < 1 := by norm_num
  have hσ0 : 0 < σ := by dsimp only [σ]; linarith
  have hσ1 : σ < 1 := by dsimp only [σ]; linarith
  have hiff := h X K hK_sub hK_cl τ σ hτ0 hτ1 hσ0 hσ1
  -- Show NetCondition K τ σ holds on the Hilbert space X
  have hlhs : NetCondition (Metric.closedBall (0 : X) 1) τ σ := by
    intro I _ _ _ u x hu hweak hdist
    -- For every ε > 0, ‖x‖^2 ≤ 3/4 + ε
    have hsq_le : ‖x‖ ^ 2 ≤ 3 / 4 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      let φ : X →L[ℝ] ℝ := InnerProductSpace.toDual ℝ X x
      have htend : Tendsto (fun i => inner ℝ x (u i)) atTop (𝓝 (inner ℝ x x)) := hweak φ
      have hev : ∀ᶠ i in atTop, inner ℝ x x - ε / 2 < inner ℝ x (u i) :=
        htend.eventually (Ioi_mem_nhds (by linarith))
      obtain ⟨i, hi⟩ := hev.exists
      have hu_norm : ‖u i‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu i
      have hd_norm : τ ≤ ‖u i - x‖ := hdist i
      have hpyth : ‖u i - x‖ ^ 2 = ‖u i‖ ^ 2 - 2 * inner ℝ x (u i) + ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]
      have hxx : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
      rw [hxx] at hi
      have h1 : (1 / 4 : ℝ) ≤ ‖u i - x‖ ^ 2 := by
        have : (1 / 2 : ℝ) ^ 2 ≤ ‖u i - x‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hd_norm 2
        linarith
      have h2 : ‖u i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u i)]
      linarith
    have h1mσ : 1 - σ = Real.sqrt (3 / 4) := by dsimp only [σ]; ring
    rw [h1mσ]
    exact Real.le_sqrt_of_sq_le hsq_le
  -- Show ¬ NetCondition K (b * τ) (a * σ)
  have hrhs : NetCondition K (b * τ) (a * σ) := hiff.mp hlhs
  -- Construct orthonormal sequence e_k in lp (fun _ : ℕ => ℝ) 2
  let e : ℕ → X := fun k => lp.single 2 k (1 : ℝ)
  have he_norm : ∀ k, ‖e k‖ = 1 := fun k => by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
    rw [tsum_eq_single k]
    · simp [e, lp.single_apply]
    · intro m hm
      simp [e, lp.single_apply, hm]
  have he_orth : ∀ j k, j ≠ k → inner ℝ (e j) (e k) = 0 := by
    intro j k hjk
    change ∑' m, inner ℝ (e j m) (e k m) = 0
    have hzero : (fun m => inner ℝ (e j m) (e k m)) = fun _ => (0 : ℝ) := by
      funext m
      dsimp only [e]
      by_cases hmj : m = j
      · subst hmj
        have hmk : m ≠ k := hjk
        simp [lp.single_apply, hmk]
      · simp [lp.single_apply, hmj]
    rw [hzero, tsum_zero]
  let x : X := Real.sqrt (3 / 4) • e 0
  let u : ℕ → X := fun n => x + (1 / 2 : ℝ) • e (n + 1)
  have hu_mem : ∀ n : ℕ, u n ∈ K := by
    intro n
    simp only [K, Metric.mem_closedBall, dist_zero_right]
    have horth : inner ℝ x ((1 / 2 : ℝ) • e (n + 1)) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, he_orth 0 (n + 1) (Nat.succ_ne_zero n).symm,
        mul_zero, mul_zero]
    have hsq : ‖u n‖ ^ 2 = 1 := by
      dsimp only [u]
      rw [norm_add_sq_real, horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hsqrt_pos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), he_norm 0, he_norm (n + 1),
        mul_one, mul_one, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (u n)]
  have hu_weak : ∀ φ : X →L[ℝ] ℝ, Tendsto (fun n => φ (u n)) atTop (𝓝 (φ x)) := by
    intro φ
    let y : X := (InnerProductSpace.toDual ℝ X).symm φ
    have hφ_eq : ∀ z : X, φ z = inner ℝ y z := fun z =>
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := X) (y := φ) (x := z)).symm
    have he_tend : Tendsto (fun n : ℕ => φ (e (n + 1))) atTop (𝓝 0) := by
      have hcoeff : ∀ n : ℕ, φ (e (n + 1)) = y (n + 1) := by
        intro n
        rw [hφ_eq]
        change ∑' m, inner ℝ (y m) (e (n + 1) m) = y (n + 1)
        rw [tsum_eq_single (n + 1)]
        · simp [e, lp.single_apply]
        · intro m hm
          simp [e, lp.single_apply, hm]
      simp_rw [hcoeff]
      have hmem := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      have hsq0 : Tendsto (fun n : ℕ => ‖y (n + 1)‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
        hmem.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
      have hnorm0 : Tendsto (fun n : ℕ => |y (n + 1)|) atTop (𝓝 0) := by
        have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (y (n + 1) ^ 2)) atTop (𝓝 0) := by
          simpa [Real.norm_eq_abs, Real.rpow_two] using hsq0.sqrt
        exact hsqrt.congr fun n => Real.sqrt_sq_eq_abs (y (n + 1))
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hnorm0)
    have hstep : (fun n : ℕ => φ (u n)) = fun n => φ x + (1 / 2 : ℝ) * φ (e (n + 1)) := by
      funext n
      simp [u, map_add, map_smul, smul_eq_mul]
    rw [hstep]
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul he_tend)
  have hu_dist : ∀ n : ℕ, b * τ ≤ ‖u n - x‖ := by
    intro n
    have hsub : u n - x = (1 / 2 : ℝ) • e (n + 1) := by simp [u]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      he_norm (n + 1), mul_one]
    dsimp only [τ]
    nlinarith
  have hle := hrhs ℕ u x hu_mem hu_weak hu_dist
  have hx_norm : ‖x‖ = Real.sqrt (3 / 4) := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsqrt_pos, he_norm 0, mul_one]
  rw [hx_norm] at hle
  dsimp only [σ] at hle
  nlinarith

end OMA.P_mo_418206

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418206.main) :=
  OMA.P_mo_418206.disproof
