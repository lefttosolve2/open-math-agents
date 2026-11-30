-- Adapted from lefttosolve2/open-math-agents#129549 (Apache-2.0); modified.
import OMAStatements.S_mo_166080

-- Problem: mo-166080 (statement written in this run, statements/mo-166080.lean)
-- Credit: @julianibarz

open scoped ENNReal Topology

namespace OMA.BowProof

open S_mo_166080

private def oscillation (n : ℕ) (x y : X) (f : X → ℝ) : ℝ :=
  S n f x - S n f y

private theorem oscillation_add (n : ℕ) (x y : X) (f g : X → ℝ) :
    oscillation n x y (f + g) = oscillation n x y f + oscillation n x y g := by
  simp only [oscillation, S, Pi.add_apply, Finset.sum_add_distrib]
  abel

private theorem oscillation_smul (n : ℕ) (x y : X) (c : ℝ) (f : X → ℝ) :
    oscillation n x y (c • f) = c * oscillation n x y f := by
  simp only [oscillation, S, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub]

private theorem sup_bound (f : X → ℝ) (x : X) : ‖f x‖ₑ ≤ supE f :=
  le_iSup (fun x => ‖f x‖ₑ) x

private theorem var_bound (f : X → ℝ) (n : ℕ) (x y : X) (h : close n x y) :
    ‖oscillation n x y f‖ₑ ≤ var f := by
  unfold var
  exact le_iSup_of_le n (le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le h le_rfl)))

private theorem sup_le_bowNorm (f : X → ℝ) : supE f ≤ bowNorm f := by
  rw [bowNorm, two_mul]
  exact le_self_add.trans le_self_add

private theorem var_le_bowNorm (f : X → ℝ) : var f ≤ bowNorm f :=
  le_add_self

private theorem sup_add_le (f g : X → ℝ) : supE (f + g) ≤ supE f + supE g := by
  refine iSup_le fun x => ?_
  exact (enorm_add_le (f x) (g x)).trans (add_le_add (sup_bound f x) (sup_bound g x))

private theorem var_add_le (f g : X → ℝ) : var (f + g) ≤ var f + var g := by
  refine iSup_le fun n => iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_
  change ‖oscillation n x y (f + g)‖ₑ ≤ _
  rw [oscillation_add]
  exact (enorm_add_le _ _).trans (add_le_add (var_bound f n x y h) (var_bound g n x y h))

private theorem sup_smul (c : ℝ) (f : X → ℝ) : supE (c • f) = ‖c‖ₑ * supE f := by
  simp only [supE, Pi.smul_apply, enorm_smul, ENNReal.mul_iSup]

private theorem var_smul (c : ℝ) (f : X → ℝ) : var (c • f) = ‖c‖ₑ * var f := by
  change (⨆ (n : ℕ) (x : X) (y : X) (_ : close n x y), ‖oscillation n x y (c • f)‖ₑ) =
    ‖c‖ₑ * ⨆ (n : ℕ) (x : X) (y : X) (_ : close n x y), ‖oscillation n x y f‖ₑ
  simp only [oscillation_smul, enorm_mul, ENNReal.mul_iSup]

private theorem bow_zero : (0 : X → ℝ) ∈ Bow := by
  refine ⟨continuous_const, ?_⟩
  simp [var, S]

private theorem bow_add {f g : X → ℝ} (hf : f ∈ Bow) (hg : g ∈ Bow) : f + g ∈ Bow :=
  ⟨hf.1.add hg.1, (var_add_le f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

private theorem bow_smul (c : ℝ) {f : X → ℝ} (hf : f ∈ Bow) : c • f ∈ Bow := by
  refine ⟨hf.1.const_smul c, ?_⟩
  rw [var_smul]
  exact ENNReal.mul_lt_top (by simp) hf.2

private theorem bowNorm_finite {f : X → ℝ} (hf : f ∈ Bow) : bowNorm f < ⊤ := by
  let F : C(X, ℝ) := ⟨f, hf.1⟩
  have hs : supE f ≤ ENNReal.ofReal ‖F‖ := by
    refine iSup_le fun x => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (F.norm_coe_le_norm x)
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) (hs.trans_lt ENNReal.ofReal_lt_top), hf.2⟩

private theorem bowNorm_add_le (f g : X → ℝ) : bowNorm (f + g) ≤ bowNorm f + bowNorm g := by
  calc
    bowNorm (f + g) ≤ 2 * (supE f + supE g) + (var f + var g) :=
      add_le_add (mul_le_mul_of_nonneg_left (sup_add_le f g) bot_le) (var_add_le f g)
    _ = bowNorm f + bowNorm g := by
      simp only [bowNorm, mul_add]
      ac_rfl

private theorem bowNorm_smul (c : ℝ) (f : X → ℝ) :
    bowNorm (c • f) = ‖c‖ₑ * bowNorm f := by
  simp only [bowNorm, sup_smul, var_smul, mul_add]
  rw [mul_left_comm]

private theorem bowNorm_definite (f : X → ℝ) (hf : bowNorm f = 0) : f = 0 := by
  funext x
  have hx := (sup_bound f x).trans (sup_le_bowNorm f)
  rw [hf, le_zero_iff, enorm_eq_zero] at hx
  exact hx

open Filter

private theorem oscillation_tendsto {u : ℕ → X → ℝ} {f : X → ℝ}
    (h : ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x)))
    (n : ℕ) (x y : X) :
    Tendsto (fun m => oscillation n x y (u m)) atTop (𝓝 (oscillation n x y f)) := by
  have hs (z : X) : Tendsto (fun m => S n (u m) z) atTop (𝓝 (S n f z)) :=
    tendsto_finsetSum _ (fun j _ => h (T^[j] z))
  exact (hs x).sub (hs y)

private theorem bow_complete (u : ℕ → X → ℝ) (hu : ∀ k, u k ∈ Bow)
    (hC : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ m ≥ K,
      bowNorm (u k - u m) < ENNReal.ofReal ε) :
    ∃ f ∈ Bow, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
      bowNorm (u k - f) < ENNReal.ofReal ε := by
  let U (k : ℕ) : C(X, ℝ) := ⟨u k, (hu k).1⟩
  have hU : CauchySeq U := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hhalf : 0 < ε / 2 := by positivity
    obtain ⟨K, hK⟩ := hC (ε / 2) hhalf
    refine ⟨K, fun k hk m hm => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    refine (ContinuousMap.dist_le hhalf.le).mpr fun x => ?_
    change dist (u k x) (u m x) ≤ ε / 2
    rw [Real.dist_eq, ← ENNReal.ofReal_le_ofReal_iff hhalf.le, ← Real.enorm_eq_ofReal_abs]
    exact ((sup_bound (u k - u m) x).trans (sup_le_bowNorm _)).trans (hK k hk m hm).le
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hU
  let f : X → ℝ := F
  have hpoint (k : ℕ) (x : X) :
      Tendsto (fun m => (u k - u m) x) atTop (𝓝 ((u k - f) x)) := by
    have hx : Tendsto (fun m => u m x) atTop (𝓝 (f x)) :=
      (continuous_eval_const x).continuousAt.tendsto.comp hF
    exact tendsto_const_nhds.sub hx
  have hlimit : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
      bowNorm (u k - f) < ENNReal.ofReal ε := by
    intro ε hε
    let δ := ε / 4
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨K, hK⟩ := hC δ hδ
    refine ⟨K, fun k hk => ?_⟩
    have hs : supE (u k - f) ≤ ENNReal.ofReal δ := by
      refine iSup_le fun x => le_of_tendsto (hpoint k x).enorm ?_
      exact eventually_atTop.mpr ⟨K, fun m hm =>
        ((sup_bound (u k - u m) x).trans (sup_le_bowNorm _)).trans (hK k hk m hm).le⟩
    have hv : var (u k - f) ≤ ENNReal.ofReal δ := by
      refine iSup_le fun n => iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_
      change ‖oscillation n x y (u k - f)‖ₑ ≤ ENNReal.ofReal δ
      refine le_of_tendsto (oscillation_tendsto (hpoint k) n x y).enorm ?_
      exact eventually_atTop.mpr ⟨K, fun m hm =>
        ((var_bound (u k - u m) n x y h).trans (var_le_bowNorm _)).trans (hK k hk m hm).le⟩
    calc
      bowNorm (u k - f) ≤ 2 * ENNReal.ofReal δ + ENNReal.ofReal δ :=
        add_le_add (mul_le_mul_of_nonneg_left hs bot_le) hv
      _ = ENNReal.ofReal (δ + δ + δ) := by
        rw [two_mul, ENNReal.ofReal_add (add_nonneg hδ.le hδ.le) hδ.le,
          ENNReal.ofReal_add hδ.le hδ.le]
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by dsimp [δ]; linarith)
  obtain ⟨K, hK⟩ := hlimit 1 zero_lt_one
  have hdiff : u K - f ∈ Bow :=
    ⟨(hu K).1.sub F.continuous,
      (var_le_bowNorm _).trans_lt ((hK K le_rfl).trans ENNReal.ofReal_lt_top)⟩
  have hrecover : u K + (-1 : ℝ) • (u K - f) = f := by
    funext x
    change u K x + (-1) * (u K x - f x) = f x
    ring
  exact ⟨f, hrecover ▸ bow_add (hu K) (bow_smul (-1) hdiff), hlimit⟩

end OMA.BowProof

open OMA.BowProof in
theorem OMA.solution : type_of% @OMA.S_mo_166080.main := by
  exact ⟨⟨bow_zero, fun _ hf _ hg => bow_add hf hg, fun c _ hf => bow_smul c hf⟩,
    ⟨fun _ hf => bowNorm_finite hf, bowNorm_add_le, bowNorm_smul, bowNorm_definite⟩,
    bow_complete⟩
