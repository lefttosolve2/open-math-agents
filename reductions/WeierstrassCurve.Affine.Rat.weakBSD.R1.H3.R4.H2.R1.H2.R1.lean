import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1

/-!
# Decoupling first-layer 2-descent finiteness from the critical Taylor jet

Assuming finiteness of the 2-descent quotient (H1) and 2-torsion of the
Tate-Shafarevich group (H2), the dyadic descent product X(n) has an eventual
geometric growth exponent q with positive normalized limit c. The non-summability
of X(n) / 2^(k*n) for every vanishing Taylor jet of length k then reduces to a
single finite Taylor jet non-vanishing test at index j <= q (H3).
-/
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H2_R1

open Filter Asymptotics
open scoped Topology

private theorem normalized_descent_layers {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : Finite (A ⧸ (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range))
    (hB : Finite {x : B // (2 : ℕ) • x = 0}) :
    let X := fun n : ℕ =>
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) *
      Nat.card {x : B // (2 ^ n : ℕ) • x = 0}
    ∃ (q : ℕ) (c : ℝ), 0 < c ∧
      Tendsto (fun n : ℕ => (X n : ℝ) / ((2 : ℝ) ^ q) ^ n) atTop (𝓝 c) := by
  intro X
  obtain ⟨a, i, ha⟩ := OMA.BSDLayerArithmetic.quotient_two_pow_growth hA
  obtain ⟨b, j, hb⟩ := OMA.BSDLayerArithmetic.torsion_two_pow_growth hB
  refine ⟨a + b, OMA.BSDAsymptotic.normalized_limit_of_eventual_recurrence (by positivity) ?_⟩
  refine ⟨max i j, fun n hn => ?_⟩
  obtain ⟨hA₀, hAstep⟩ := ha n ((le_max_left _ _).trans hn)
  obtain ⟨hB₀, hBstep⟩ := hb n ((le_max_right _ _).trans hn)
  refine ⟨Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mul_ne_zero hA₀ hB₀)), ?_⟩
  have hrec : X (n + 1) = 2 ^ (a + b) * X n := by
    dsimp only [X]
    rw [hAstep, hBstep, pow_add]
    ring
  exact_mod_cast hrec

private theorem summable_at_dyadic_scale_iff {X : ℕ → ℕ} {q : ℕ} {c : ℝ}
    (hc : 0 < c) (hX : Tendsto (fun n : ℕ => (X n : ℝ) / ((2 : ℝ) ^ q) ^ n) atTop (𝓝 c))
    (b : ℕ) : Summable (fun n : ℕ => (X n : ℝ) / ((2 : ℝ) ^ b) ^ n) ↔ q < b := by
  let r : ℝ := (2 : ℝ) ^ q / 2 ^ b
  have hr : 0 < r := by dsimp [r]; positivity
  have hratio : Tendsto (fun n : ℕ => ((X n : ℝ) / ((2 : ℝ) ^ b) ^ n) / r ^ n) atTop (𝓝 c) := by
    convert hX using 1
    funext n
    dsimp [r]
    rw [div_pow]
    field_simp
  have htheta : (fun n : ℕ => (X n : ℝ) / ((2 : ℝ) ^ b) ^ n) =Θ[atTop] (fun n : ℕ => r ^ n) :=
    (isTheta_of_div_tendsto_nhds_ne_zero hratio hc.«ne'»).symm
  rw [htheta.summable_iff_nat, summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg hr.«le»]
  dsimp [r]
  rw [div_lt_one (by positivity), pow_lt_pow_iff_right₀ (by norm_num)]

/-- Weak Mordell-Weil finiteness for multiplication by 2. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range)

/-- Finiteness of the 2-torsion of the Tate-Shafarevich group. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Non-vanishing of the Taylor jet up to the dyadic descent growth exponent. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    let X := fun n : ℕ ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
        Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ (q : ℕ) (c : ℝ), 0 < c →
      Tendsto (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ) ^ q) ^ n) atTop (𝓝 c) →
      ∃ j ≤ q, iteratedDeriv j L 1 ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1.H2 := by
  intro hmw hsha hjet E inst L hL X k hvan
  obtain ⟨q, c, hc, hscale⟩ := normalized_descent_layers (hmw E) (hsha E)
  obtain ⟨j, hjq, hjne⟩ := hjet E L hL q c hc hscale
  have hkj : k ≤ j := not_lt.«mp» fun hlt => hjne (hvan j hlt)
  have hkq : k ≤ q := le_trans hkj hjq
  rw [summable_at_dyadic_scale_iff hc hscale k]
  exact not_lt.mpr hkq

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H2_R1
