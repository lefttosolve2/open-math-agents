import OMAStatements.S_mo_439503

-- Problem: MathOverflow 439503 — Exponential-sum discrepancy of lattice cones
-- Upstream: statements/mo-439503.lean (declaration OMA.S_mo_439503.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

open MeasureTheory

namespace MO439503Proof

open OMA.S_mo_439503

/-- Ring homomorphism `ℤ[i] →+* ZMod 5` sending `i ↦ 2` (since `2² = -1` mod 5). -/
def toZMod5 : GaussianInt →+* ZMod 5 where
  toFun z := (z.re : ZMod 5) + 2 * (z.im : ZMod 5)
  map_one' := by decide
  map_mul' a b := by
    change (((a.re * b.re + (-1) * a.im * b.im : ℤ) : ZMod 5) +
        2 * ((a.re * b.im + a.im * b.re : ℤ) : ZMod 5)) =
      ((a.re : ZMod 5) + 2 * (a.im : ZMod 5)) * ((b.re : ZMod 5) + 2 * (b.im : ZMod 5))
    push_cast
    have h5 : (5 : ZMod 5) = 0 := by decide
    linear_combination -(a.im : ZMod 5) * (b.im : ZMod 5) * h5
  map_zero' := by decide
  map_add' a b := by
    change (((a.re + b.re : ℤ) : ZMod 5) + 2 * ((a.im + b.im : ℤ) : ZMod 5)) =
      ((a.re : ZMod 5) + 2 * (a.im : ZMod 5)) + ((b.re : ZMod 5) + 2 * (b.im : ZMod 5))
    push_cast
    ring

def zPow (k j : ℕ) : GaussianInt :=
  (⟨2, 1⟩ : GaussianInt) ^ j * (⟨2, -1⟩ : GaussianInt) ^ (k - j)

lemma zsqrtd_norm_pow (z : GaussianInt) (n : ℕ) :
    Zsqrtd.norm (z ^ n) = (Zsqrtd.norm z) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; decide
  | succ n ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

lemma zPow_norm (k j : ℕ) (hj : j ≤ k) :
    (zPow k j).re ^ 2 + (zPow k j).im ^ 2 = (5 : ℤ) ^ k := by
  have hnorm : Zsqrtd.norm (zPow k j) = (5 : ℤ) ^ k := by
    dsimp only [zPow]
    rw [Zsqrtd.norm_mul, zsqrtd_norm_pow, zsqrtd_norm_pow]
    have h1 : Zsqrtd.norm (⟨2, 1⟩ : GaussianInt) = 5 := by decide
    have h2 : Zsqrtd.norm (⟨2, -1⟩ : GaussianInt) = 5 := by decide
    rw [h1, h2, ← pow_add, Nat.add_sub_of_le hj]
  rw [← hnorm, Zsqrtd.norm_def]
  ring

lemma zPow_inj (k : ℕ) : Function.Injective (fun j : Fin (k + 1) => zPow k j.val) := by
  intro j₁ j₂ heq
  by_contra hne
  wlog hlt : j₁.val < j₂.val generalizing j₁ j₂
  · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h.symm)))
  have hj1 : j₁.val ≤ k := Nat.le_of_lt_succ j₁.isLt
  have hj2 : j₂.val ≤ k := Nat.le_of_lt_succ j₂.isLt
  set d := j₂.val - j₁.val
  have hd : 1 ≤ d := by omega
  have hsub1 : k - j₁.val = (k - j₂.val) + d := by omega
  have hadd2 : j₂.val = j₁.val + d := by omega
  have heq' : (⟨2, 1⟩ : GaussianInt) ^ j₁.val * ((⟨2, -1⟩ : GaussianInt) ^ (k - j₂.val) *
      (⟨2, -1⟩ : GaussianInt) ^ d) =
      ((⟨2, 1⟩ : GaussianInt) ^ j₁.val * (⟨2, 1⟩ : GaussianInt) ^ d) *
      (⟨2, -1⟩ : GaussianInt) ^ (k - j₂.val) := by
    have h1 : zPow k j₁.val = (⟨2, 1⟩ : GaussianInt) ^ j₁.val *
        ((⟨2, -1⟩ : GaussianInt) ^ (k - j₂.val) * (⟨2, -1⟩ : GaussianInt) ^ d) := by
      dsimp only [zPow]
      rw [hsub1, pow_add]
    have h2 : zPow k j₂.val = ((⟨2, 1⟩ : GaussianInt) ^ j₁.val * (⟨2, 1⟩ : GaussianInt) ^ d) *
        (⟨2, -1⟩ : GaussianInt) ^ (k - j₂.val) := by
      dsimp only [zPow]
      rw [hadd2, pow_add]
    rw [← h1, ← h2]
    exact heq
  have hne1 : (⟨2, 1⟩ : GaussianInt) ^ j₁.val ≠ 0 := pow_ne_zero _ (by decide)
  have hne2 : (⟨2, -1⟩ : GaussianInt) ^ (k - j₂.val) ≠ 0 := pow_ne_zero _ (by decide)
  have hpow : (⟨2, -1⟩ : GaussianInt) ^ d = (⟨2, 1⟩ : GaussianInt) ^ d := by
    have hmul : ((⟨2, 1⟩ : GaussianInt) ^ j₁.val * (⟨2, -1⟩ : GaussianInt) ^ (k - j₂.val)) *
        (⟨2, -1⟩ : GaussianInt) ^ d =
        ((⟨2, 1⟩ : GaussianInt) ^ j₁.val * (⟨2, -1⟩ : GaussianInt) ^ (k - j₂.val)) *
        (⟨2, 1⟩ : GaussianInt) ^ d := by
      calc _ = (⟨2, 1⟩ : GaussianInt) ^ j₁.val * ((⟨2, -1⟩ : GaussianInt) ^ (k - j₂.val) *
              (⟨2, -1⟩ : GaussianInt) ^ d) := by ring
        _ = ((⟨2, 1⟩ : GaussianInt) ^ j₁.val * (⟨2, 1⟩ : GaussianInt) ^ d) *
              (⟨2, -1⟩ : GaussianInt) ^ (k - j₂.val) := heq'
        _ = _ := by ring
    exact mul_left_cancel₀ (mul_ne_zero hne1 hne2) hmul
  have hmod := congrArg toZMod5 hpow
  rw [map_pow, map_pow] at hmod
  have hv1 : toZMod5 ⟨2, -1⟩ = (0 : ZMod 5) := by decide
  have hv2 : toZMod5 ⟨2, 1⟩ = (4 : ZMod 5) := by decide
  rw [hv1, hv2, zero_pow (by omega)] at hmod
  have h40 : (4 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h4ne : (4 : ZMod 5) ^ d ≠ 0 := pow_ne_zero d h40
  exact h4ne hmod.symm

lemma card_shell_ge (k : ℕ) : k + 1 ≤ 4 * (shell (1, 0) (0, 1) (5 ^ k)).card := by
  let g : Fin (k + 1) → ZPoint := fun j => (|(zPow k j.val).re|, |(zPow k j.val).im|)
  have hg_mem : ∀ j : Fin (k + 1), g j ∈ shell (1, 0) (0, 1) (5 ^ k) := by
    intro j
    have hnorm : (zPow k j.val).re ^ 2 + (zPow k j.val).im ^ 2 = (5 : ℤ) ^ k :=
      zPow_norm k j.val (Nat.le_of_lt_succ j.isLt)
    have habs_sq : |(zPow k j.val).re| ^ 2 + |(zPow k j.val).im| ^ 2 = ((5 ^ k : ℕ) : ℤ) := by
      rw [sq_abs, sq_abs, Nat.cast_pow, Nat.cast_ofNat]
      exact hnorm
    have hx_le : |(zPow k j.val).re| ≤ ((5 ^ k : ℕ) : ℤ) + 1 := by
      have hsq : |(zPow k j.val).re| ^ 2 ≤ ((5 ^ k : ℕ) : ℤ) := by nlinarith [sq_nonneg |(zPow k j.val).im|]
      nlinarith [abs_nonneg (zPow k j.val).re]
    have hy_le : |(zPow k j.val).im| ≤ ((5 ^ k : ℕ) : ℤ) + 1 := by
      have hsq : |(zPow k j.val).im| ^ 2 ≤ ((5 ^ k : ℕ) : ℤ) := by nlinarith [sq_nonneg |(zPow k j.val).re|]
      nlinarith [abs_nonneg (zPow k j.val).im]
    simp only [shell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by linarith [abs_nonneg (zPow k j.val).re], hx_le⟩,
      ⟨by linarith [abs_nonneg (zPow k j.val).im], hy_le⟩⟩, habs_sq, ?_⟩
    refine ⟨(|(zPow k j.val).re| : ℝ), (|(zPow k j.val).im| : ℝ),
      by exact_mod_cast abs_nonneg _, by exact_mod_cast abs_nonneg _, ?_, ?_⟩
    · dsimp only [g, loc]; simp
    · dsimp only [g, loc]; simp
  have hfiber : ∀ p ∈ shell (1, 0) (0, 1) (5 ^ k),
      (Finset.univ.filter fun j : Fin (k + 1) => g j = p).card ≤ 4 := by
    intro p _
    let box : Finset GaussianInt :=
      {⟨p.1, p.2⟩, ⟨p.1, -p.2⟩, ⟨-p.1, p.2⟩, ⟨-p.1, -p.2⟩}
    have hbox_card : box.card ≤ 4 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
      refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
      simp
    have hsub : (Finset.univ.filter fun j : Fin (k + 1) => g j = p).image (fun j => zPow k j.val) ⊆ box := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨j, hj, rfl⟩ := hz
      rw [Finset.mem_filter] at hj
      have h1 : |(zPow k j.val).re| = p.1 := congrArg Prod.fst hj.2
      have h2 : |(zPow k j.val).im| = p.2 := congrArg Prod.snd hj.2
      rcases abs_eq (by linarith [abs_nonneg (zPow k j.val).re] : 0 ≤ p.1) |>.mp h1 with hre | hre <;>
      rcases abs_eq (by linarith [abs_nonneg (zPow k j.val).im] : 0 ≤ p.2) |>.mp h2 with him | him
      · simp [box]; left; ext <;> assumption
      · simp [box]; right; left; ext <;> assumption
      · simp [box]; right; right; left; ext <;> assumption
      · simp [box]; right; right; right; ext <;> assumption
    have hinj : Set.InjOn (fun j : Fin (k + 1) => zPow k j.val)
        (Finset.univ.filter fun j : Fin (k + 1) => g j = p) :=
      fun _ _ _ _ h => zPow_inj k h
    rw [← Finset.card_image_of_injOn hinj]
    exact le_trans (Finset.card_le_card hsub) hbox_card
  have hcount : k + 1 = ∑ p ∈ shell (1, 0) (0, 1) (5 ^ k),
      (Finset.univ.filter fun j : Fin (k + 1) => g j = p).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := g) (fun j _ => hg_mem j), Finset.card_fin]
  rw [hcount]
  calc ∑ p ∈ shell (1, 0) (0, 1) (5 ^ k), (Finset.univ.filter fun j : Fin (k + 1) => g j = p).card
      ≤ ∑ _p ∈ shell (1, 0) (0, 1) (5 ^ k), 4 := Finset.sum_le_sum hfiber
    _ = 4 * (shell (1, 0) (0, 1) (5 ^ k)).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma phase_odd_eq_neg_one {z : ZPoint} (hodd : Odd (z.1 ^ 2 + z.2 ^ 2)) :
    phase (1 / 2) (1 / 2) (loc z) = -1 := by
  have hsum_odd : Odd (z.1 + z.2) := by
    obtain ⟨m, hm⟩ := hodd
    refine ⟨(z.1 + z.2 - 1) / 2, ?_⟩
    have hpar : (z.1 + z.2) % 2 = 1 := by
      have h1 : (z.1 ^ 2 + z.2 ^ 2) % 2 = 1 := by omega
      have h2 : (z.1 * z.1) % 2 = z.1 % 2 := by
        have := Int.emod_two_eq_zero_or_one z.1
        rcases this with h | h <;> simp [Int.mul_emod, h]
      have h3 : (z.2 * z.2) % 2 = z.2 % 2 := by
        have := Int.emod_two_eq_zero_or_one z.2
        rcases this with h | h <;> simp [Int.mul_emod, h]
      rw [sq, sq, Int.add_emod, h2, h3] at h1
      rw [Int.add_emod]
      exact h1
    omega
  obtain ⟨m, hm⟩ := hsum_odd
  dsimp only [phase, loc]
  have h0 : (![(z.1 : ℝ), (z.2 : ℝ)] : Fin 2 → ℝ) 0 = (z.1 : ℝ) := rfl
  have h1 : (![(z.1 : ℝ), (z.2 : ℝ)] : Fin 2 → ℝ) 1 = (z.2 : ℝ) := rfl
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((1 / 2 : ℝ) : ℂ) * ((z.1 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * ((z.2 : ℝ) : ℂ))) = -1
  have hexp : 2 * (Real.pi : ℂ) * Complex.I *
      (((1 / 2 : ℝ) : ℂ) * ((z.1 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * ((z.2 : ℝ) : ℂ)) =
      ((2 * m + 1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    have hz : ((z.1 : ℝ) : ℂ) + ((z.2 : ℝ) : ℂ) = ((2 * m + 1 : ℤ) : ℂ) := by
      have : (z.1 : ℂ) + (z.2 : ℂ) = ((2 * m + 1 : ℤ) : ℂ) := by exact_mod_cast hm
      simpa using this
    push_cast at hz ⊢
    linear_combination (Real.pi : ℂ) * Complex.I * hz
  rw [hexp]
  push_cast
  have : ((2 : ℂ) * (m : ℂ) + 1) * ((Real.pi : ℂ) * Complex.I) =
      (Real.pi : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma norm_shellSum_five_pow (k : ℕ) :
    ‖shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) (5 ^ k)‖ =
      ((shell (1, 0) (0, 1) (5 ^ k)).card : ℝ) := by
  have hodd5 : Odd ((5 ^ k : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact Odd.pow ⟨2, by norm_num⟩
  have hsum : shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) (5 ^ k) =
      -((shell (1, 0) (0, 1) (5 ^ k)).card : ℂ) := by
    dsimp only [shellSum]
    calc ∑ z ∈ shell (1, 0) (0, 1) (5 ^ k), phase (1 / 2) (1 / 2) (loc z)
        = ∑ _z ∈ shell (1, 0) (0, 1) (5 ^ k), (-1 : ℂ) := by
            refine Finset.sum_congr rfl fun z hz => ?_
            simp only [shell, Finset.mem_filter] at hz
            exact phase_odd_eq_neg_one (hz.2.1.symm ▸ hodd5)
      _ = -((shell (1, 0) (0, 1) (5 ^ k)).card : ℂ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [hsum, norm_neg, Complex.norm_natCast]

lemma norm_phase_one (a b : ℝ) (x : E) : ‖phase a b x‖ = 1 := by
  dsimp only [phase]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (x 0 : ℝ) + (b : ℂ) * (x 1 : ℝ))).re = 0 := by
    simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

lemma cone_quadrant_eq : cone (1, 0) (0, 1) = {x : E | 0 ≤ x 0 ∧ 0 ≤ x 1} := by
  ext x
  simp only [cone, Set.mem_setOf_eq, Int.cast_one, mul_one, Int.cast_zero, mul_zero, add_zero, zero_add]
  constructor
  · rintro ⟨a, b, ha, hb, hx0, hx1⟩
    exact ⟨hx0.symm ▸ ha, hx1.symm ▸ hb⟩
  · rintro ⟨hx0, hx1⟩
    exact ⟨x 0, x 1, hx0, hx1, rfl, rfl⟩

lemma isClosed_cone_quadrant : IsClosed (cone (1, 0) (0, 1)) := by
  rw [cone_quadrant_eq]
  have h0 : Continuous fun x : E => x 0 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous fun x : E => x 1 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  exact (isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)

lemma continuous_phase (a b : ℝ) : Continuous (phase a b) := by
  unfold phase
  have h0 : Continuous fun x : E => x 0 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous fun x : E => x 1 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  exact Complex.continuous_exp.comp
    (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp h0)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp h1))))

lemma integral_diff_le (a b : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ‖regionIntegral (1, 0) (0, 1) a b (m : ℝ) -
      regionIntegral (1, 0) (0, 1) a b ((m : ℝ) - 1 / 4)‖ ≤ 1 := by
  set r1 : ℝ := Real.sqrt (m : ℝ)
  set r2 : ℝ := Real.sqrt ((m : ℝ) - 1 / 4)
  set S1 : Set E := cone (1, 0) (0, 1) ∩ Metric.closedBall 0 r1
  set S2 : Set E := cone (1, 0) (0, 1) ∩ Metric.closedBall 0 r2
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr2_nonneg : 0 ≤ r2 := Real.sqrt_nonneg _
  have hr1_nonneg : 0 ≤ r1 := Real.sqrt_nonneg _
  have hr21 : r2 ≤ r1 := Real.sqrt_le_sqrt (by linarith)
  have hS21 : S2 ⊆ S1 := fun x hx => ⟨hx.1, Metric.closedBall_subset_closedBall hr21 hx.2⟩
  have hS1_meas : MeasurableSet S1 := isClosed_cone_quadrant.measurableSet.inter measurableSet_closedBall
  have hS2_meas : MeasurableSet S2 := isClosed_cone_quadrant.measurableSet.inter measurableSet_closedBall
  have hS1_comp : IsCompact S1 :=
    (isCompact_closedBall (0 : E) r1).of_isClosed_subset
      (isClosed_cone_quadrant.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hint1 : IntegrableOn (phase a b) S1 volume :=
    (continuous_phase a b).continuousOn.integrableOn_compact hS1_comp
  have hunion : S1 = S2 ∪ (S1 \ S2) := (Set.union_sdiff_cancel hS21).symm
  have hsplit : regionIntegral (1, 0) (0, 1) a b (m : ℝ) =
      regionIntegral (1, 0) (0, 1) a b ((m : ℝ) - 1 / 4) + ∫ x in S1 \ S2, phase a b x := by
    dsimp only [regionIntegral]
    change ∫ x in S1, phase a b x = (∫ x in S2, phase a b x) + ∫ x in S1 \ S2, phase a b x
    conv_lhs => rw [hunion]
    exact setIntegral_union disjoint_sdiff_self_right (hS1_meas.diff hS2_meas)
      (hint1.mono_set hS21) (hint1.mono_set Set.sdiff_subset)
  rw [hsplit, add_sub_cancel_left]
  have hdiff_sub : S1 \ S2 ⊆ Metric.closedBall (0 : E) r1 \ Metric.closedBall (0 : E) r2 := by
    intro x hx
    refine ⟨hx.1.2, ?_⟩
    intro hmem
    exact hx.2 ⟨hx.1.1, hmem⟩
  have hvol_diff_lt : volume (S1 \ S2) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans Set.inter_subset_right)) measure_closedBall_lt_top
  have hnorm_le : ‖∫ x in S1 \ S2, phase a b x‖ ≤ (1 : ℝ) * (volume (S1 \ S2)).toReal :=
    norm_setIntegral_le_of_norm_le_const hvol_diff_lt (fun x _ => (norm_phase_one a b x).le)
  rw [one_mul] at hnorm_le
  have hvol_ball : ∀ r : ℝ, 0 ≤ r →
      volume (Metric.closedBall (0 : E) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    intro r hr
    rw [EuclideanSpace.volume_closedBall]
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    rw [hcard]
    have hgamma : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
      have : ((2 : ℕ) : ℝ) / 2 + 1 = 2 := by norm_num
      rw [this, Real.Gamma_two]
    rw [hgamma, div_one, Real.sq_sqrt Real.pi_pos.le,
      ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]
  have hvol_ann : volume (Metric.closedBall (0 : E) r1 \ Metric.closedBall (0 : E) r2) =
      ENNReal.ofReal (Real.pi / 4) := by
    rw [measure_sdiff (Metric.closedBall_subset_closedBall hr21) measurableSet_closedBall.nullMeasurableSet
      (measure_closedBall_lt_top.ne),
      hvol_ball r1 hr1_nonneg, hvol_ball r2 hr2_nonneg,
      ← ENNReal.ofReal_sub _ (mul_nonneg Real.pi_pos.le (sq_nonneg r2))]
    have hr1sq : r1 ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
    have hr2sq : r2 ^ 2 = (m : ℝ) - 1 / 4 := Real.sq_sqrt (by linarith)
    rw [hr1sq, hr2sq]
    congr 1
    ring
  have hvol_le : volume (S1 \ S2) ≤ ENNReal.ofReal (Real.pi / 4) :=
    hvol_ann ▸ measure_mono hdiff_sub
  have htoReal_le : (volume (S1 \ S2)).toReal ≤ Real.pi / 4 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  linarith [Real.pi_lt_four]

end MO439503Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439503.main) := by
  intro h
  have hhalf : ∀ k : ℤ, (1 / 2 : ℝ) ≠ (k : ℝ) := by
    intro k hk
    have h2 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
    have h2z : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega
  obtain ⟨K, hK⟩ := h (1, 0) (0, 1) (by decide) (1 / 2) (1 / 2) hhalf hhalf
  set k : ℕ := 4 * (Nat.ceil (2 * max K 0) + 2)
  set m : ℕ := 5 ^ k
  have hm1 : 1 ≤ m := Nat.one_le_pow k 5 (by decide)
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  set s1 : ℝ := (m : ℝ)
  set s2 : ℝ := (m : ℝ) - 1 / 4
  have hs1 : 0 ≤ s1 := by dsimp only [s1]; linarith
  have hs2 : 0 ≤ s2 := by dsimp only [s2]; linarith
  have hfl1 : ⌊s1⌋₊ = m := Nat.floor_natCast m
  have hfl2 : ⌊s2⌋₊ = m - 1 := by
    rw [Nat.floor_eq_iff hs2]
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub hm1
    rw [hcast]
    dsimp only [s2]
    constructor <;> linarith
  have hB1 := hK s1 hs1
  have hB2 := hK s2 hs2
  have hI := MO439503Proof.integral_diff_le (1 / 2) (1 / 2) m hm1
  have hsum_diff :
      (∑ i ∈ Finset.range (⌊s1⌋₊ + 1), OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) i) -
      (∑ i ∈ Finset.range (⌊s2⌋₊ + 1), OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) i) =
      OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) m := by
    rw [hfl1, hfl2, Nat.sub_add_cancel hm1, Finset.sum_range_succ, add_sub_cancel_left]
  have hdecomp :
      OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) m =
      (((∑ i ∈ Finset.range (⌊s1⌋₊ + 1), OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) i) -
        OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s1) -
       ((∑ i ∈ Finset.range (⌊s2⌋₊ + 1), OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) i) -
        OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s2)) +
      (OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s1 -
       OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s2) := by
    rw [← hsum_diff]
    ring
  have hnorm_upper : ‖OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) m‖ ≤ 2 * K + 1 := by
    rw [hdecomp]
    calc ‖(((∑ i ∈ Finset.range (⌊s1⌋₊ + 1), OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) i) -
            OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s1) -
           ((∑ i ∈ Finset.range (⌊s2⌋₊ + 1), OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) i) -
            OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s2)) +
          (OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s1 -
           OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s2)‖
        ≤ ‖((∑ i ∈ Finset.range (⌊s1⌋₊ + 1), OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) i) -
            OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s1) -
           ((∑ i ∈ Finset.range (⌊s2⌋₊ + 1), OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) i) -
            OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s2)‖ +
          ‖OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s1 -
           OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s2‖ := norm_add_le _ _
      _ ≤ (‖(∑ i ∈ Finset.range (⌊s1⌋₊ + 1), OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) i) -
            OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s1‖ +
           ‖(∑ i ∈ Finset.range (⌊s2⌋₊ + 1), OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) i) -
            OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s2‖) +
          ‖OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s1 -
           OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s2‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (K + K) + 1 := add_le_add (add_le_add hB1 hB2) hI
      _ = 2 * K + 1 := by ring
  have hcard : ((k + 1 : ℕ) : ℝ) ≤ 4 * ((OMA.S_mo_439503.shell (1, 0) (0, 1) m).card : ℝ) := by
    exact_mod_cast MO439503Proof.card_shell_ge k
  have hnorm_eq := MO439503Proof.norm_shellSum_five_pow k
  have hceil : 2 * max K 0 ≤ (Nat.ceil (2 * max K 0) : ℝ) := Nat.le_ceil _
  have hk_cast : (k : ℝ) = 4 * ((Nat.ceil (2 * max K 0) : ℝ) + 2) := by
    dsimp only [k]
    push_cast
    ring
  have hKmax : K ≤ max K 0 := le_max_left K 0
  push_cast at hcard
  linarith
