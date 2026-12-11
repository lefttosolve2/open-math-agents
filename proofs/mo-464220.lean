import OMAStatements.S_mo_464220

/-!
# Disproof of MathOverflow 464220

We construct a compact connected complex 2-manifold `HopfX` (the resonant primary Hopf surface
`(ℂ² \ {0}) / ⟨g⟩` where `g(z₀, z₁) = (z₀/4 + z₁²/8, z₁/2)`) and its compact connected complex
1-submanifold `EllY ≃ ℂ* / ⟨1/4⟩` embedded as `ι([z₀]) = [z₀, 0]`.

1. Because `Dg(z₀, 0) = diag(1/4, 1/2)` is diagonal along `{z₁ = 0}`, the coordinate projection
   `(v₀, v₁) ↦ v₀` descends to a holomorphic vector bundle morphism `p : ι*(TX) → TY` with
   `p ∘ dι = id_{TY}`, so `0 → TY → TX|_Y → N_Y → 0` splits holomorphically.
2. Any holomorphic retraction `r : U → Y` on an open neighborhood `U` of `ι(Y)` induces a
   holomorphic function `Ψ(z₁, w) = log(R(z₁, w))` on `{1/9 < ‖z₁‖ < 2} × {‖w‖ < δ}` with
   `Ψ(z₁, 0) = 0` satisfying `Ψ(z₁, w) = log(1 + w² / (2 z₁)) + Ψ(z₁/4 + w²/8, w/2)`.
   Extracting the `w²` Fourier coefficient `c₂(z₁)` yields
   `z₁ c₂(z₁) = 1/2 + (z₁/4) c₂(z₁/4)` for `‖z₁‖ = 1`, whereas Fubini + circle-average invariance
   gives `∫₀^{2π} e^{iα} c₂(e^{iα}) dα = ∫₀^{2π} (e^{iα}/4) c₂(e^{iα}/4) dα`, contradicting `π ≠ 0`.
-/

namespace OMA.P_mo_464220

noncomputable section

open Manifold ContDiff Topology MeasureTheory Filter Classical
open scoped Real

abbrev E2 := Fin 2 → ℂ
abbrev E1 := Fin 1 → ℂ
abbrev I2 : ModelWithCorners ℂ E2 E2 := 𝓘(ℂ, E2)
abbrev I1 : ModelWithCorners ℂ E1 E1 := 𝓘(ℂ, E1)

/-! ## Section 1: Resonant Hopf action on `ℂ² \ {0}` and `ℂ \ {0}` -/

abbrev C2Star : Type := { z : E2 // z ≠ 0 }
abbrev C1Star : Type := { z : E1 // z ≠ 0 }

def gFun (n : ℤ) (z : E2) : E2 :=
  fun i =>
    if i = 0 then (2 : ℂ) ^ (-2 * n) * (z 0 + (n : ℂ) / 2 * (z 1) ^ 2)
    else (2 : ℂ) ^ (-n) * z 1

def hFun (n : ℤ) (z : E1) : E1 :=
  fun _ => (2 : ℂ) ^ (-2 * n) * z 0

def incE (z : E1) : E2 :=
  fun i => if i = 0 then z 0 else 0

def pairE (z₁ w : ℂ) : E2 :=
  fun i => if i = 0 then z₁ else w

@[simp] lemma gFun_apply_zero (n : ℤ) (z : E2) :
    gFun n z 0 = (2 : ℂ) ^ (-2 * n) * (z 0 + (n : ℂ) / 2 * (z 1) ^ 2) := rfl

@[simp] lemma gFun_apply_one (n : ℤ) (z : E2) :
    gFun n z 1 = (2 : ℂ) ^ (-n) * z 1 := rfl

@[simp] lemma hFun_apply_zero (n : ℤ) (z : E1) :
    hFun n z 0 = (2 : ℂ) ^ (-2 * n) * z 0 := rfl

@[simp] lemma incE_apply_zero (z : E1) : incE z 0 = z 0 := rfl
@[simp] lemma incE_apply_one (z : E1) : incE z 1 = 0 := rfl
@[simp] lemma pairE_apply_zero (z₁ w : ℂ) : pairE z₁ w 0 = z₁ := rfl
@[simp] lemma pairE_apply_one (z₁ w : ℂ) : pairE z₁ w 1 = w := rfl

lemma e2_eq_iff (u v : E2) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1

lemma e1_eq_iff (u v : E1) : u = v ↔ u 0 = v 0 := by
  constructor
  · rintro rfl; rfl
  · intro h0
    funext i
    fin_cases i
    exact h0

lemma gFun_zero (z : E2) : gFun 0 z = z := by
  rw [e2_eq_iff]
  simp [gFun]

lemma gFun_add (m n : ℤ) (z : E2) : gFun m (gFun n z) = gFun (m + n) z := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [e2_eq_iff]
  constructor
  · simp only [gFun_apply_zero, gFun_apply_one, Int.cast_add]
    have hsq : ((2 : ℂ) ^ (-n) * z 1) ^ 2 = (2 : ℂ) ^ (-2 * n) * (z 1) ^ 2 := by
      rw [mul_pow, ← zpow_natCast ((2 : ℂ) ^ (-n)) 2, ← zpow_mul]
      have hmul : -n * ((2 : ℕ) : ℤ) = -2 * n := by push_cast; ring
      rw [hmul]
    rw [hsq]
    have hpow : (2 : ℂ) ^ (-2 * m) * (2 : ℂ) ^ (-2 * n) = (2 : ℂ) ^ (-2 * (m + n)) := by
      rw [← zpow_add₀ h2]; congr 1; ring
    calc
      (2 : ℂ) ^ (-2 * m) *
          ((2 : ℂ) ^ (-2 * n) * (z 0 + (n : ℂ) / 2 * z 1 ^ 2) +
            (m : ℂ) / 2 * ((2 : ℂ) ^ (-2 * n) * z 1 ^ 2))
        = ((2 : ℂ) ^ (-2 * m) * (2 : ℂ) ^ (-2 * n)) *
            (z 0 + ((m : ℂ) + (n : ℂ)) / 2 * z 1 ^ 2) := by ring
      _ = (2 : ℂ) ^ (-2 * (m + n)) * (z 0 + ((m : ℂ) + (n : ℂ)) / 2 * z 1 ^ 2) := by
            rw [hpow]
  · simp only [gFun_apply_one]
    rw [← mul_assoc, ← zpow_add₀ h2]
    congr 2; ring

lemma gFun_zero_vec (n : ℤ) : gFun n 0 = 0 := by
  rw [e2_eq_iff]; simp [gFun]

lemma gFun_ne_zero (n : ℤ) {z : E2} (hz : z ≠ 0) : gFun n z ≠ 0 := by
  intro h
  have h0 := gFun_add (-n) n z
  rw [h, gFun_zero_vec, neg_add_cancel, gFun_zero] at h0
  exact hz h0.symm

lemma hFun_zero (z : E1) : hFun 0 z = z := by
  rw [e1_eq_iff]; simp [hFun]

lemma hFun_add (m n : ℤ) (z : E1) : hFun m (hFun n z) = hFun (m + n) z := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [e1_eq_iff]
  simp only [hFun_apply_zero, ← mul_assoc, ← zpow_add₀ h2]
  congr 2; ring

lemma hFun_zero_vec (n : ℤ) : hFun n 0 = 0 := by
  rw [e1_eq_iff]; simp [hFun]

lemma hFun_ne_zero (n : ℤ) {z : E1} (hz : z ≠ 0) : hFun n z ≠ 0 := by
  intro h
  have h0 := hFun_add (-n) n z
  rw [h, hFun_zero_vec, neg_add_cancel, hFun_zero] at h0
  exact hz h0.symm

lemma gFun_incE (n : ℤ) (z : E1) : gFun n (incE z) = incE (hFun n z) := by
  rw [e2_eq_iff]; simp [gFun, hFun, incE]

lemma incE_ne_zero {z : E1} (hz : z ≠ 0) : incE z ≠ 0 := by
  intro h
  apply hz
  rw [e1_eq_iff]
  have := congrFun h 0
  simpa [incE] using this

lemma gFun_contDiff (n : ℤ) : ContDiff ℂ ω (gFun n) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · change ContDiff ℂ ω fun z : E2 =>
      (2 : ℂ) ^ (-2 * n) * (z 0 + (n : ℂ) / 2 * (z 1) ^ 2)
    exact contDiff_const.mul
      ((contDiff_apply ℂ ℂ 0).add (contDiff_const.mul ((contDiff_apply ℂ ℂ 1).pow 2)))
  · change ContDiff ℂ ω fun z : E2 => (2 : ℂ) ^ (-n) * z 1
    exact contDiff_const.mul (contDiff_apply ℂ ℂ 1)

lemma hFun_contDiff (n : ℤ) : ContDiff ℂ ω (hFun n) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  exact contDiff_const.mul (contDiff_apply ℂ ℂ 0)

def incCLM : E1 →L[ℂ] E2 :=
  ContinuousLinearMap.pi fun i =>
    if i = 0 then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0 else 0

def projCLM : E2 →L[ℂ] E1 :=
  ContinuousLinearMap.pi fun _ =>
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0

def diagCLM (n : ℤ) : E2 →L[ℂ] E2 :=
  ContinuousLinearMap.pi fun i =>
    if i = 0 then (2 : ℂ) ^ (-2 * n) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0
    else (2 : ℂ) ^ (-n) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1

def scaleCLM (n : ℤ) : E1 →L[ℂ] E1 :=
  (2 : ℂ) ^ (-2 * n) • ContinuousLinearMap.id ℂ E1

lemma incCLM_apply (z : E1) : incCLM z = incE z := by
  rw [e2_eq_iff]; simp [incCLM, incE]

lemma projCLM_comp_incCLM : projCLM.comp incCLM = ContinuousLinearMap.id ℂ E1 := by
  ext z i
  fin_cases i
  simp [projCLM, incCLM]

lemma projCLM_comp_diagCLM (n : ℤ) :
    projCLM.comp (diagCLM n) = ((2 : ℂ) ^ (-2 * n)) • projCLM := by
  ext z i
  fin_cases i
  simp [projCLM, diagCLM]

lemma hasFDerivAt_gFun_zero (n : ℤ) (z : E2) (hz1 : z 1 = 0) :
    HasFDerivAt (gFun n) (diagCLM n) z := by
  unfold diagCLM
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · have hp0 : HasFDerivAt (fun w : E2 => w 0)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt
    have hp1 : HasFDerivAt (fun w : E2 => w 1)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt
    have hsq : HasFDerivAt (fun w : E2 => (w 1) ^ 2) (0 : E2 →L[ℂ] ℂ) z := by
      have h := hp1.pow 2
      have hclm : ((2 : ℕ) • z 1 ^ (2 - 1)) •
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) = 0 := by
        ext v; simp [hz1]
      rw [hclm] at h; exact h
    have hsum : HasFDerivAt (fun w : E2 => w 0 + (n : ℂ) / 2 * (w 1) ^ 2)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0) z := by
      have h := hp0.add (hsq.const_mul ((n : ℂ) / 2))
      have hclm : (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0) +
          ((n : ℂ) / 2) • (0 : E2 →L[ℂ] ℂ) =
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 := by
        ext v; simp
      rw [hclm] at h; exact h
    simpa [gFun, diagCLM] using hsum.const_mul ((2 : ℂ) ^ (-2 * n))
  · have hp1 : HasFDerivAt (fun w : E2 => w 1)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt
    simpa [gFun, diagCLM] using hp1.const_mul ((2 : ℂ) ^ (-n))

lemma hasFDerivAt_hFun (n : ℤ) (z : E1) : HasFDerivAt (hFun n) (scaleCLM n) z := by
  have heq : hFun n = fun w : E1 => scaleCLM n w := by
    funext w
    rw [e1_eq_iff]
    simp [hFun, scaleCLM]
  rw [heq]
  exact (scaleCLM n).hasFDerivAt

/-! ## Section 2: Weighted norms, shells, proper discontinuity, and quotients -/

def rho2 (z : E2) : ℝ := ‖z 0‖ + ‖z 1‖ ^ 2
def rho1 (z : E1) : ℝ := ‖z 0‖

lemma rho2_continuous : Continuous rho2 :=
  ((continuous_apply 0).norm).add (((continuous_apply 1).norm).pow 2)

lemma rho1_continuous : Continuous rho1 :=
  (continuous_apply 0).norm

lemma rho2_nonneg (z : E2) : 0 ≤ rho2 z := by
  unfold rho2; positivity

lemma rho2_pos {z : E2} (hz : z ≠ 0) : 0 < rho2 z := by
  by_contra h
  have hle : rho2 z ≤ 0 := not_lt.mp h
  have h0 : ‖z 0‖ = 0 := by
    have : 0 ≤ ‖z 0‖ := norm_nonneg _
    have : 0 ≤ ‖z 1‖ ^ 2 := sq_nonneg _
    unfold rho2 at hle; linarith
  have h1 : ‖z 1‖ = 0 := by
    have : 0 ≤ ‖z 0‖ := norm_nonneg _
    have hsq : ‖z 1‖ ^ 2 ≤ 0 := by unfold rho2 at hle; linarith
    have : ‖z 1‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sq_eq_zero_iff.mp this
  apply hz
  rw [e2_eq_iff]
  exact ⟨norm_eq_zero.mp h0, norm_eq_zero.mp h1⟩

lemma rho1_pos {z : E1} (hz : z ≠ 0) : 0 < rho1 z := by
  unfold rho1
  exact norm_pos_iff.mpr fun h => hz ((e1_eq_iff z 0).mpr h)

lemma rho2_incE (z : E1) : rho2 (incE z) = rho1 z := by
  simp [rho2, rho1, incE]

lemma rho2_gFun_one_le (z : E2) : rho2 (gFun 1 z) ≤ (3 / 8 : ℝ) * rho2 z := by
  unfold rho2
  simp only [gFun_apply_zero, gFun_apply_one, Int.cast_one]
  have h1 : (2 : ℂ) ^ (-2 * (1 : ℤ)) = (1 / 4 : ℂ) := by norm_num
  have h2 : (2 : ℂ) ^ (-(1 : ℤ)) = (1 / 2 : ℂ) := by norm_num
  rw [h1, h2]
  have hA : ‖(1 / 4 : ℂ) * (z 0 + 1 / 2 * z 1 ^ 2)‖ ≤
      (1 / 4 : ℝ) * ‖z 0‖ + (1 / 8 : ℝ) * ‖z 1‖ ^ 2 := by
    calc
      ‖(1 / 4 : ℂ) * (z 0 + 1 / 2 * z 1 ^ 2)‖
        = (1 / 4 : ℝ) * ‖z 0 + 1 / 2 * z 1 ^ 2‖ := by
            rw [norm_mul]; norm_num
      _ ≤ (1 / 4 : ℝ) * (‖z 0‖ + ‖(1 / 2 : ℂ) * z 1 ^ 2‖) := by
            gcongr; exact norm_add_le _ _
      _ = (1 / 4 : ℝ) * ‖z 0‖ + (1 / 8 : ℝ) * ‖z 1‖ ^ 2 := by
            rw [norm_mul, norm_pow]; norm_num; ring
  have hB : ‖(1 / 2 : ℂ) * z 1‖ ^ 2 = (1 / 4 : ℝ) * ‖z 1‖ ^ 2 := by
    rw [norm_mul]; norm_num; ring
  have h0 : 0 ≤ ‖z 0‖ := norm_nonneg _
  linarith

lemma rho2_gFun_one_ge (z : E2) : (1 / 8 : ℝ) * rho2 z ≤ rho2 (gFun 1 z) := by
  unfold rho2
  simp only [gFun_apply_zero, gFun_apply_one, Int.cast_one]
  have h1 : (2 : ℂ) ^ (-2 * (1 : ℤ)) = (1 / 4 : ℂ) := by norm_num
  have h2 : (2 : ℂ) ^ (-(1 : ℤ)) = (1 / 2 : ℂ) := by norm_num
  rw [h1, h2]
  have htri : ‖z 0‖ ≤ ‖z 0 + (1 / 2 : ℂ) * z 1 ^ 2‖ + (1 / 2 : ℝ) * ‖z 1‖ ^ 2 := by
    have h := norm_add_le (z 0 + (1 / 2 : ℂ) * z 1 ^ 2) (-(1 / 2 : ℂ) * z 1 ^ 2)
    have heq : z 0 + (1 / 2 : ℂ) * z 1 ^ 2 + -(1 / 2 : ℂ) * z 1 ^ 2 = z 0 := by ring
    rw [heq, norm_mul, norm_pow] at h
    norm_num at h
    exact h
  have hA : (1 / 4 : ℝ) * ‖z 0‖ - (1 / 8 : ℝ) * ‖z 1‖ ^ 2 ≤
      ‖(1 / 4 : ℂ) * (z 0 + 1 / 2 * z 1 ^ 2)‖ := by
    rw [norm_mul]; norm_num; linarith
  have hB : ‖(1 / 2 : ℂ) * z 1‖ ^ 2 = (1 / 4 : ℝ) * ‖z 1‖ ^ 2 := by
    rw [norm_mul]; norm_num; ring
  have h0 : 0 ≤ ‖z 0‖ := norm_nonneg _
  linarith

lemma rho2_gFun_nat_le : ∀ (k : ℕ) (z : E2), rho2 (gFun k z) ≤ (3 / 8 : ℝ) ^ k * rho2 z
  | 0, z => by simp [gFun_zero]
  | k + 1, z => by
      have hstep : gFun (↑(k + 1) : ℤ) z = gFun 1 (gFun (↑k : ℤ) z) := by
        rw [gFun_add]; congr 1; push_cast; ring
      rw [hstep]
      calc
        rho2 (gFun 1 (gFun k z)) ≤ (3 / 8 : ℝ) * rho2 (gFun k z) := rho2_gFun_one_le _
        _ ≤ (3 / 8 : ℝ) * ((3 / 8 : ℝ) ^ k * rho2 z) := by
              gcongr; exact rho2_gFun_nat_le k z
        _ = (3 / 8 : ℝ) ^ (k + 1) * rho2 z := by ring

lemma rho2_gFun_nat_ge : ∀ (k : ℕ) (z : E2), (1 / 8 : ℝ) ^ k * rho2 z ≤ rho2 (gFun k z)
  | 0, z => by simp [gFun_zero]
  | k + 1, z => by
      have hstep : gFun (↑(k + 1) : ℤ) z = gFun 1 (gFun (↑k : ℤ) z) := by
        rw [gFun_add]; congr 1; push_cast; ring
      rw [hstep]
      calc
        (1 / 8 : ℝ) ^ (k + 1) * rho2 z = (1 / 8 : ℝ) * ((1 / 8 : ℝ) ^ k * rho2 z) := by ring
        _ ≤ (1 / 8 : ℝ) * rho2 (gFun k z) := by gcongr; exact rho2_gFun_nat_ge k z
        _ ≤ rho2 (gFun 1 (gFun k z)) := rho2_gFun_one_ge _

lemma rho2_gFun_neg_nat_ge (k : ℕ) (z : E2) :
    (8 / 3 : ℝ) ^ k * rho2 z ≤ rho2 (gFun (-(k : ℤ)) z) := by
  have h := rho2_gFun_nat_le k (gFun (-(k : ℤ)) z)
  rw [gFun_add, add_neg_cancel, gFun_zero] at h
  have hmul : (8 / 3 : ℝ) ^ k * ((3 / 8 : ℝ) ^ k) = 1 := by
    rw [← mul_pow]; norm_num
  have h1 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (8 / 3 : ℝ) ^ k)
  rw [← mul_assoc, hmul, one_mul] at h1
  exact h1

lemma rho1_hFun (n : ℤ) (z : E1) : rho1 (hFun n z) = (2 : ℝ) ^ (-2 * n) * rho1 z := by
  unfold rho1
  simp only [hFun_apply_zero, norm_mul, norm_zpow]
  norm_num

def shell2 (r : ℝ) : Set E2 := { w : E2 | (2 / 3 : ℝ) * r < rho2 w ∧ rho2 w < (3 / 2 : ℝ) * r }
def shell1 (r : ℝ) : Set E1 := { w : E1 | (2 / 3 : ℝ) * r < rho1 w ∧ rho1 w < (3 / 2 : ℝ) * r }

lemma isOpen_shell2 (r : ℝ) : IsOpen (shell2 r) :=
  (isOpen_lt continuous_const rho2_continuous).inter (isOpen_lt rho2_continuous continuous_const)

lemma isOpen_shell1 (r : ℝ) : IsOpen (shell1 r) :=
  (isOpen_lt continuous_const rho1_continuous).inter (isOpen_lt rho1_continuous continuous_const)

lemma mem_shell2_self {z : E2} (hz : z ≠ 0) : z ∈ shell2 (rho2 z) := by
  have h := rho2_pos hz; exact ⟨by linarith, by linarith⟩

lemma mem_shell1_self {z : E1} (hz : z ≠ 0) : z ∈ shell1 (rho1 z) := by
  have h := rho1_pos hz; exact ⟨by linarith, by linarith⟩

lemma shell2_ne_zero {r : ℝ} (hr : 0 < r) {w : E2} (hw : w ∈ shell2 r) : w ≠ 0 := by
  intro h0
  have : rho2 w = 0 := by simp [h0, rho2]
  linarith [hw.1]

lemma shell1_ne_zero {r : ℝ} (hr : 0 < r) {w : E1} (hw : w ∈ shell1 r) : w ≠ 0 := by
  intro h0
  have : rho1 w = 0 := by simp [h0, rho1]
  linarith [hw.1]

lemma shell2_disjoint {r : ℝ} (hr : 0 < r) {w : E2} (hw : w ∈ shell2 r) {n : ℤ}
    (hgn : gFun n w ∈ shell2 r) : n = 0 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) :=
      ⟨(-n - 1).toNat, by omega⟩
    rw [hk] at hgn
    have hge := rho2_gFun_neg_nat_ge (k + 1) w
    have hpow : (8 / 3 : ℝ) ≤ (8 / 3 : ℝ) ^ (k + 1) := by
      have : (1 : ℝ) ≤ (8 / 3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ]; nlinarith
    have h1 : (8 / 3 : ℝ) * rho2 w ≤ rho2 (gFun (-((k + 1 : ℕ) : ℤ)) w) := by
      nlinarith [rho2_nonneg w]
    linarith [hw.1, hgn.2]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) :=
      ⟨(n - 1).toNat, by omega⟩
    rw [hk] at hgn
    have hle := rho2_gFun_nat_le (k + 1) w
    have hpow : (3 / 8 : ℝ) ^ (k + 1) ≤ (3 / 8 : ℝ) := by
      have : (3 / 8 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [pow_succ]; nlinarith
    have h1 : rho2 (gFun ((k + 1 : ℕ) : ℤ) w) ≤ (3 / 8 : ℝ) * rho2 w := by
      nlinarith [rho2_nonneg w]
    linarith [hw.2, hgn.1]

lemma shell1_disjoint {r : ℝ} (hr : 0 < r) {w : E1} (hw : w ∈ shell1 r) {n : ℤ}
    (hgn : hFun n w ∈ shell1 r) : n = 0 := by
  have hw2 : incE w ∈ shell2 r := by simpa [shell2, shell1, rho2_incE] using hw
  have hgn2 : gFun n (incE w) ∈ shell2 r := by
    rw [gFun_incE]; simpa [shell2, shell1, rho2_incE] using hgn
  exact shell2_disjoint hr hw2 hgn2

def hopfSetoid : Setoid C2Star where
  r a b := ∃ n : ℤ, gFun n a.1 = b.1
  iseqv :=
    { refl := fun a => ⟨0, gFun_zero a.1⟩
      symm := fun ⟨n, hn⟩ => ⟨-n, by rw [← hn, gFun_add, neg_add_cancel, gFun_zero]⟩
      trans := fun ⟨n, hn⟩ ⟨m, hm⟩ => ⟨m + n, by rw [← gFun_add, hn, hm]⟩ }

def HopfX : Type := Quotient hopfSetoid
def piX : C2Star → HopfX := Quotient.mk hopfSetoid

instance : TopologicalSpace HopfX := instTopologicalSpaceQuotient

def ellSetoid : Setoid C1Star where
  r a b := ∃ n : ℤ, hFun n a.1 = b.1
  iseqv :=
    { refl := fun a => ⟨0, hFun_zero a.1⟩
      symm := fun ⟨n, hn⟩ => ⟨-n, by rw [← hn, hFun_add, neg_add_cancel, hFun_zero]⟩
      trans := fun ⟨n, hn⟩ ⟨m, hm⟩ => ⟨m + n, by rw [← hFun_add, hn, hm]⟩ }

def EllY : Type := Quotient ellSetoid
def piY : C1Star → EllY := Quotient.mk ellSetoid

instance : TopologicalSpace EllY := instTopologicalSpaceQuotient

lemma piX_eq_iff (a b : C2Star) : piX a = piX b ↔ ∃ n : ℤ, gFun n a.1 = b.1 :=
  Quotient.eq (r := hopfSetoid)

lemma piY_eq_iff (a b : C1Star) : piY a = piY b ↔ ∃ n : ℤ, hFun n a.1 = b.1 :=
  Quotient.eq (r := ellSetoid)

lemma continuous_gFun_sub (n : ℤ) :
    Continuous (fun z : C2Star => (⟨gFun n z.1, gFun_ne_zero n z.2⟩ : C2Star)) :=
  ((gFun_contDiff n).continuous.comp continuous_subtype_val).subtype_mk _

lemma continuous_hFun_sub (n : ℤ) :
    Continuous (fun z : C1Star => (⟨hFun n z.1, hFun_ne_zero n z.2⟩ : C1Star)) :=
  ((hFun_contDiff n).continuous.comp continuous_subtype_val).subtype_mk _

lemma isOpenMap_piX : IsOpenMap piX := by
  intro U hU
  change IsOpen (piX ⁻¹' (piX '' U))
  have hpre : piX ⁻¹' (piX '' U) =
      ⋃ n : ℤ, (fun z : C2Star => (⟨gFun n z.1, gFun_ne_zero n z.2⟩ : C2Star)) ⁻¹' U := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, piX_eq_iff]
    constructor
    · rintro ⟨w, hw, n, hn⟩
      refine ⟨-n, ?_⟩
      have : (⟨gFun (-n) z.1, gFun_ne_zero (-n) z.2⟩ : C2Star) = w := by
        apply Subtype.ext
        change gFun (-n) z.1 = w.1
        rw [← hn, gFun_add, neg_add_cancel, gFun_zero]
      rwa [this]
    · rintro ⟨n, hn⟩
      exact ⟨⟨gFun n z.1, gFun_ne_zero n z.2⟩, hn, -n, by rw [gFun_add, neg_add_cancel, gFun_zero]⟩
  rw [hpre]
  exact isOpen_iUnion fun n => hU.preimage (continuous_gFun_sub n)

lemma isOpenMap_piY : IsOpenMap piY := by
  intro U hU
  change IsOpen (piY ⁻¹' (piY '' U))
  have hpre : piY ⁻¹' (piY '' U) =
      ⋃ n : ℤ, (fun z : C1Star => (⟨hFun n z.1, hFun_ne_zero n z.2⟩ : C1Star)) ⁻¹' U := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, piY_eq_iff]
    constructor
    · rintro ⟨w, hw, n, hn⟩
      refine ⟨-n, ?_⟩
      have : (⟨hFun (-n) z.1, hFun_ne_zero (-n) z.2⟩ : C1Star) = w := by
        apply Subtype.ext
        change hFun (-n) z.1 = w.1
        rw [← hn, hFun_add, neg_add_cancel, hFun_zero]
      rwa [this]
    · rintro ⟨n, hn⟩
      exact ⟨⟨hFun n z.1, hFun_ne_zero n z.2⟩, hn, -n, by rw [hFun_add, neg_add_cancel, hFun_zero]⟩
  rw [hpre]
  exact isOpen_iUnion fun n => hU.preimage (continuous_hFun_sub n)

/-! ## Section 3: Compact, Hausdorff, second-countable, connected instances -/

lemma exists_orbit_in_compact2 (z : C2Star) :
    ∃ n : ℤ, (1 / 8 : ℝ) ≤ rho2 (gFun n z.1) ∧ rho2 (gFun n z.1) ≤ 1 := by
  have hpos : 0 < rho2 z.1 := rho2_pos z.2
  have hlim1 : Tendsto (fun k : ℕ => (3 / 8 : ℝ) ^ k * rho2 z.1) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (3 / 8 : ℝ) < 1)).mul_const (rho2 z.1)
  obtain ⟨k₁, hk₁⟩ := (hlim1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  have hlim2 : Tendsto (fun k : ℕ => (3 / 8 : ℝ) ^ k / rho2 z.1) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (3 / 8 : ℝ) < 1)).div_const (rho2 z.1)
  obtain ⟨k₂, hk₂⟩ := (hlim2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  have hgt : 1 < rho2 (gFun (-(k₂ : ℤ)) z.1) := by
    have hge := rho2_gFun_neg_nat_ge k₂ z.1
    have hmul : (3 / 8 : ℝ) ^ k₂ * (8 / 3 : ℝ) ^ k₂ = 1 := by rw [← mul_pow]; norm_num
    have hlt : (3 / 8 : ℝ) ^ k₂ < rho2 z.1 := (div_lt_one hpos).mp hk₂
    have h1 : 1 < (8 / 3 : ℝ) ^ k₂ * rho2 z.1 := by
      have := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < (8 / 3 : ℝ) ^ k₂)
      linarith
    linarith
  have hle : rho2 (gFun (k₁ : ℤ) z.1) ≤ 1 :=
    le_trans (rho2_gFun_nat_le k₁ z.1) (le_of_lt hk₁)
  classical
  have hex : ∃ j : ℕ, rho2 (gFun ((j : ℤ) - (k₂ : ℤ)) z.1) ≤ 1 :=
    ⟨k₁ + k₂, by push_cast; simpa [add_sub_cancel_right] using hle⟩
  let j₀ := Nat.find hex
  have hj₀_le : rho2 (gFun ((j₀ : ℤ) - (k₂ : ℤ)) z.1) ≤ 1 := Nat.find_spec hex
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have heq : j₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [heq] at hj₀_le
    simp only [Nat.cast_zero, zero_sub] at hj₀_le
    linarith
  have hprev : 1 < rho2 (gFun (((j₀ - 1 : ℕ) : ℤ) - (k₂ : ℤ)) z.1) :=
    not_le.mp (Nat.find_min hex (Nat.sub_lt hj₀_pos zero_lt_one))
  refine ⟨(j₀ : ℤ) - (k₂ : ℤ), ?_, hj₀_le⟩
  have hstep : gFun ((j₀ : ℤ) - (k₂ : ℤ)) z.1 =
      gFun 1 (gFun (((j₀ - 1 : ℕ) : ℤ) - (k₂ : ℤ)) z.1) := by
    rw [gFun_add]; congr 1; omega
  rw [hstep]
  linarith [rho2_gFun_one_ge (gFun (((j₀ - 1 : ℕ) : ℤ) - (k₂ : ℤ)) z.1)]

instance : CompactSpace HopfX := by
  let K : Set E2 := { z : E2 | (1 / 8 : ℝ) ≤ rho2 z ∧ rho2 z ≤ 1 }
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const rho2_continuous).inter
      (isClosed_le rho2_continuous continuous_const)
  have hK_sub : K ⊆ Metric.closedBall (0 : E2) 1 := by
    intro z hz
    dsimp only [K, Set.mem_ofPred_eq, rho2] at hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · change ‖z 0‖ ≤ 1
      have : 0 ≤ ‖z 1‖ ^ 2 := sq_nonneg _
      linarith [hz.2]
    · change ‖z 1‖ ≤ 1
      have : 0 ≤ ‖z 0‖ := norm_nonneg _
      have hsq : ‖z 1‖ ^ 2 ≤ 1 := by linarith [hz.2]
      nlinarith [norm_nonneg (z 1)]
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : E2) 1).of_isClosed_subset hK_closed hK_sub
  let K' : Set C2Star := Subtype.val ⁻¹' K
  have hK'_compact : IsCompact K' := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have hEq : Subtype.val '' K' = K := by
      ext z
      simp only [K', Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun h0 => by simp [K, rho2, h0] at h; linarith, h⟩⟩
    rw [hEq]; exact hK_compact
  rw [← isCompact_univ_iff]
  have hsurj : piX '' K' = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    obtain ⟨n, hn1, hn2⟩ := exists_orbit_in_compact2 z
    refine ⟨⟨gFun n z.1, gFun_ne_zero n z.2⟩, ⟨hn1, hn2⟩, ?_⟩
    exact (piX_eq_iff _ _).mpr ⟨-n, by rw [gFun_add, neg_add_cancel, gFun_zero]⟩
  rw [← hsurj]
  exact hK'_compact.image continuous_quot_mk

instance : CompactSpace EllY := by
  let K : Set E1 := { z : E1 | (1 / 8 : ℝ) ≤ rho1 z ∧ rho1 z ≤ 1 }
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const rho1_continuous).inter
      (isClosed_le rho1_continuous continuous_const)
  have hK_sub : K ⊆ Metric.closedBall (0 : E1) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i; exact hz.2
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : E1) 1).of_isClosed_subset hK_closed hK_sub
  let K' : Set C1Star := Subtype.val ⁻¹' K
  have hK'_compact : IsCompact K' := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have hEq : Subtype.val '' K' = K := by
      ext z
      simp only [K', Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun h0 => by simp [K, rho1, h0] at h; linarith, h⟩⟩
    rw [hEq]; exact hK_compact
  rw [← isCompact_univ_iff]
  have hsurj : piY '' K' = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨z, rfl⟩ := Quotient.exists_rep y
    obtain ⟨n, hn1, hn2⟩ := exists_orbit_in_compact2 ⟨incE z.1, incE_ne_zero z.2⟩
    rw [gFun_incE, rho2_incE] at hn1 hn2
    refine ⟨⟨hFun n z.1, hFun_ne_zero n z.2⟩, ⟨hn1, hn2⟩, ?_⟩
    exact (piY_eq_iff _ _).mpr ⟨-n, by rw [hFun_add, neg_add_cancel, hFun_zero]⟩
  rw [← hsurj]
  exact hK'_compact.image continuous_quot_mk

instance : T2Space HopfX := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  obtain ⟨w, rfl⟩ := Quotient.exists_rep y
  have hne : ∀ n : ℤ, gFun n w.1 ≠ z.1 := by
    intro n hn
    exact hxy ((piX_eq_iff z w).mpr ⟨-n, by rw [← hn, gFun_add, neg_add_cancel, gFun_zero]⟩)
  have hzpos : 0 < rho2 z.1 := rho2_pos z.2
  have hwpos : 0 < rho2 w.1 := rho2_pos w.2
  have hlim1 : Tendsto (fun k : ℕ => (3 / 8 : ℝ) ^ k * ((3 / 2 : ℝ) * rho2 w.1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (3 / 8 : ℝ) < 1)).mul_const _
  obtain ⟨k₁, hk₁⟩ :=
    (hlim1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 / 3) * rho2 z.1))).exists
  have hlim2 : Tendsto (fun k : ℕ => (3 / 8 : ℝ) ^ k * ((3 / 2 : ℝ) * rho2 z.1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (3 / 8 : ℝ) < 1)).mul_const _
  obtain ⟨k₂, hk₂⟩ :=
    (hlim2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 / 3) * rho2 w.1))).exists
  let N : ℕ := max k₁ k₂
  have hsep : ∀ n : ℤ, ∃ U V : Set E2, IsOpen U ∧ IsOpen V ∧ z.1 ∈ U ∧ w.1 ∈ V ∧
      ∀ v ∈ V, gFun n v ∉ U := by
    intro n
    obtain ⟨U, V', hU, hV', hzU, hwV', hdisj⟩ := t2_separation (hne n).symm
    refine ⟨U, gFun n ⁻¹' V', hU, hV'.preimage (gFun_contDiff n).continuous, hzU, hwV', ?_⟩
    intro v hv hgu
    exact Set.disjoint_left.mp hdisj hgu hv
  choose Un Vn hUn hVn hzUn hwVn hdisj_n using hsep
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let U : Set E2 := shell2 (rho2 z.1) ∩ ⋂ n ∈ S, Un n
  let V : Set E2 := shell2 (rho2 w.1) ∩ ⋂ n ∈ S, Vn n
  have hU_open : IsOpen U :=
    (isOpen_shell2 _).inter (isOpen_biInter_finset fun n _ => hUn n)
  have hV_open : IsOpen V :=
    (isOpen_shell2 _).inter (isOpen_biInter_finset fun n _ => hVn n)
  have hzU : z.1 ∈ U := ⟨mem_shell2_self z.2, Set.mem_iInter₂.mpr fun n _ => hzUn n⟩
  have hwV : w.1 ∈ V := ⟨mem_shell2_self w.2, Set.mem_iInter₂.mpr fun n _ => hwVn n⟩
  refine ⟨piX '' (Subtype.val ⁻¹' U), piX '' (Subtype.val ⁻¹' V),
    isOpenMap_piX _ (hU_open.preimage continuous_subtype_val),
    isOpenMap_piX _ (hV_open.preimage continuous_subtype_val),
    ⟨z, hzU, rfl⟩, ⟨w, hwV, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, haU, rfl⟩ ⟨b, hbV, hba⟩
  obtain ⟨n, hn⟩ := (piX_eq_iff b a).mp hba
  by_cases hnS : n ∈ S
  · exact hdisj_n n b.1 (Set.mem_iInter₂.mp hbV.2 n hnS) (hn ▸ Set.mem_iInter₂.mp haU.2 n hnS)
  · simp only [S, Finset.mem_Icc, not_and_or, not_le] at hnS
    rcases hnS with hlt | hgt
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) ∧ k₂ ≤ k :=
        ⟨(-n).toNat, by omega, by omega⟩
      have hgn : gFun (k : ℤ) a.1 = b.1 := by
        rw [← hn, hk.1, gFun_add, add_neg_cancel, gFun_zero]
      have hpow : (3 / 8 : ℝ) ^ k ≤ (3 / 8 : ℝ) ^ k₂ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk.2
      have h1 : rho2 b.1 ≤ (3 / 8 : ℝ) ^ k * rho2 a.1 := hgn ▸ rho2_gFun_nat_le k a.1
      have h2 : (3 / 8 : ℝ) ^ k * rho2 a.1 ≤ (3 / 8 : ℝ) ^ k₂ * ((3 / 2 : ℝ) * rho2 z.1) := by
        nlinarith [haU.1.2, rho2_nonneg a.1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) k]
      linarith [hbV.1.1, hk₂]
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (k : ℤ) ∧ k₁ ≤ k :=
        ⟨n.toNat, by omega, by omega⟩
      have hpow : (3 / 8 : ℝ) ^ k ≤ (3 / 8 : ℝ) ^ k₁ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk.2
      have h1 : rho2 a.1 ≤ (3 / 8 : ℝ) ^ k * rho2 b.1 :=
        (hk.1 ▸ hn) ▸ rho2_gFun_nat_le k b.1
      have h2 : (3 / 8 : ℝ) ^ k * rho2 b.1 ≤ (3 / 8 : ℝ) ^ k₁ * ((3 / 2 : ℝ) * rho2 w.1) := by
        nlinarith [hbV.1.2, rho2_nonneg b.1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) k]
      linarith [haU.1.1, hk₁]

instance : T2Space EllY := by
  let ι0 : EllY → HopfX :=
    Quotient.lift (fun z : C1Star => piX ⟨incE z.1, incE_ne_zero z.2⟩) fun a b ⟨n, hn⟩ =>
      (piX_eq_iff _ _).mpr ⟨n, by rw [gFun_incE, hn]⟩
  have hinc_cont : Continuous incE := by
    have hEq : incE = fun z => incCLM z := funext fun z => (incCLM_apply z).symm
    rw [hEq]; exact incCLM.continuous
  have hcont : Continuous ι0 :=
    continuous_coinduced_dom.mpr
      (continuous_quotient_mk'.comp ((hinc_cont.comp continuous_subtype_val).subtype_mk _))
  have hinj : Function.Injective ι0 := by
    intro y₁ y₂ h
    obtain ⟨a, rfl⟩ := Quotient.exists_rep y₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y₂
    obtain ⟨n, hn⟩ := (piX_eq_iff _ _).mp h
    rw [gFun_incE] at hn
    refine (piY_eq_iff a b).mpr ⟨n, (e1_eq_iff _ _).mpr ?_⟩
    simpa [incE] using congrFun hn 0
  exact T2Space.of_injective_continuous hinj hcont

lemma secondCountable_of_open_surj {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [SecondCountableTopology α] {f : α → β} (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_surj : Function.Surjective f) : SecondCountableTopology β := by
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis α
  refine TopologicalSpace.IsTopologicalBasis.secondCountableTopology (b := (f '' ·) '' B) ?_
    (hB_count.image _)
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨u, huB, rfl⟩
    exact hf_open u (hB_basis.isOpen huB)
  · intro y U hyU hU
    obtain ⟨x, rfl⟩ := hf_surj y
    obtain ⟨u, huB, hxu, hu_sub⟩ := hB_basis.mem_nhds_iff.mp ((hU.preimage hf_cont).mem_nhds hyU)
    exact ⟨f '' u, ⟨u, huB, rfl⟩, ⟨x, hxu, rfl⟩, Set.image_subset_iff.mpr hu_sub⟩

instance : SecondCountableTopology HopfX :=
  secondCountable_of_open_surj continuous_quot_mk isOpenMap_piX Quotient.mk_surjective

instance : SecondCountableTopology EllY :=
  secondCountable_of_open_surj continuous_quot_mk isOpenMap_piY Quotient.mk_surjective

lemma connectedSpace_of_compl_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : 1 < Module.rank ℝ E) : ConnectedSpace { x : E // x ≠ 0 } := by
  have hc : IsConnected ({(0 : E)}ᶜ : Set E) := isConnected_compl_singleton_of_one_lt_rank hr 0
  exact isConnected_iff_connectedSpace.mp hc

instance : ConnectedSpace C2Star := by
  refine connectedSpace_of_compl_singleton ?_
  have hfin : Module.finrank ℝ E2 = 4 := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  rw [← Module.finrank_eq_rank, hfin]; norm_num

instance : ConnectedSpace C1Star := by
  refine connectedSpace_of_compl_singleton ?_
  have hfin : Module.finrank ℝ E1 = 2 := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  rw [← Module.finrank_eq_rank, hfin]; norm_num

instance : ConnectedSpace HopfX := by
  have hc : IsConnected (Set.univ : Set HopfX) := by
    have hsurj : Function.Surjective piX := Quotient.mk_surjective
    rw [← hsurj.range_eq, ← Set.image_univ]
    exact isConnected_univ.image piX continuous_quotient_mk'.continuousOn
  exact connectedSpace_iff_univ.mpr hc

instance : ConnectedSpace EllY := by
  have hc : IsConnected (Set.univ : Set EllY) := by
    have hsurj : Function.Surjective piY := Quotient.mk_surjective
    rw [← hsurj.range_eq, ← Set.image_univ]
    exact isConnected_univ.image piY continuous_quotient_mk'.continuousOn
  exact connectedSpace_iff_univ.mpr hc

/-! ## Section 4: Complex manifold structures on `HopfX` and `EllY` -/

noncomputable def hopfChart (z : C2Star) : OpenPartialHomeomorph HopfX E2 :=
  let src : Set HopfX := piX '' (Subtype.val ⁻¹' shell2 (rho2 z.1))
  let tgt : Set E2 := shell2 (rho2 z.1)
  have hsrc_open : IsOpen src :=
    isOpenMap_piX _ ((isOpen_shell2 _).preimage continuous_subtype_val)
  have htgt_open : IsOpen tgt := isOpen_shell2 _
  have hpos : 0 < rho2 z.1 := rho2_pos z.2
  have huniq : ∀ {w₁ w₂ : E2} (hw₁ : w₁ ∈ tgt) (hw₂ : w₂ ∈ tgt),
      piX ⟨w₁, shell2_ne_zero hpos hw₁⟩ = piX ⟨w₂, shell2_ne_zero hpos hw₂⟩ → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ hEq
    obtain ⟨n, hn⟩ := (piX_eq_iff _ _).mp hEq
    have hn0 : n = 0 := shell2_disjoint hpos hw₁ (hn ▸ hw₂)
    rw [hn0, gFun_zero] at hn; exact hn
  { toFun := fun x =>
      if hx : x ∈ src then
        (Classical.choose (show ∃ w : C2Star, w.1 ∈ tgt ∧ piX w = x from hx)).1
      else 0
    invFun := fun w => if hw : w ≠ 0 then piX ⟨w, hw⟩ else piX z
    source := src
    target := tgt
    map_source' := fun x hx => by
      simp only [dif_pos hx]
      exact (Classical.choose_spec (show ∃ w : C2Star, w.1 ∈ tgt ∧ piX w = x from hx)).1
    map_target' := fun w hw => by
      have hw0 : w ≠ 0 := shell2_ne_zero hpos hw
      simp only [dif_pos hw0]
      exact ⟨⟨w, hw0⟩, hw, rfl⟩
    left_inv' := fun x hx => by
      simp only [dif_pos hx]
      have hspec := Classical.choose_spec (show ∃ w : C2Star, w.1 ∈ tgt ∧ piX w = x from hx)
      have hw0 : (Classical.choose (show ∃ w : C2Star, w.1 ∈ tgt ∧ piX w = x from hx)).1 ≠ 0 :=
        (Classical.choose (show ∃ w : C2Star, w.1 ∈ tgt ∧ piX w = x from hx)).2
      simp only [dif_pos hw0, Subtype.coe_eta]
      exact hspec.2
    right_inv' := fun w hw => by
      have hw0 : w ≠ 0 := shell2_ne_zero hpos hw
      have hx : piX ⟨w, hw0⟩ ∈ src := ⟨⟨w, hw0⟩, hw, rfl⟩
      simp only [dif_pos hw0, dif_pos hx]
      have hspec := Classical.choose_spec
        (show ∃ u : C2Star, u.1 ∈ tgt ∧ piX u = piX ⟨w, hw0⟩ from hx)
      exact huniq hspec.1 hw hspec.2
    open_source := hsrc_open
    open_target := htgt_open
    continuousOn_toFun := by
      rw [continuousOn_open_iff hsrc_open]
      intro V hV
      have hpre : src ∩ (fun x =>
          if hx : x ∈ src then
            (Classical.choose (show ∃ w : C2Star, w.1 ∈ tgt ∧ piX w = x from hx)).1
          else 0) ⁻¹' V = piX '' (Subtype.val ⁻¹' (V ∩ tgt)) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨hx, hV'⟩
          simp only [dif_pos hx] at hV'
          have hspec := Classical.choose_spec (show ∃ w : C2Star, w.1 ∈ tgt ∧ piX w = x from hx)
          exact ⟨_, ⟨hV', hspec.1⟩, hspec.2⟩
        · rintro ⟨u, ⟨huV, hut⟩, rfl⟩
          have hx : piX u ∈ src := ⟨u, hut, rfl⟩
          refine ⟨hx, ?_⟩
          simp only [dif_pos hx]
          have hspec := Classical.choose_spec (show ∃ w : C2Star, w.1 ∈ tgt ∧ piX w = piX u from hx)
          have heq := huniq hspec.1 hut hspec.2
          rwa [heq]
      rw [hpre]
      exact isOpenMap_piX _ ((hV.inter htgt_open).preimage continuous_subtype_val)
    continuousOn_invFun := by
      rw [continuousOn_open_iff htgt_open]
      intro V hV
      have hpre : tgt ∩ (fun w => if hw : w ≠ 0 then piX ⟨w, hw⟩ else piX z) ⁻¹' V =
          Subtype.val '' ((piX ⁻¹' V) ∩ (Subtype.val ⁻¹' tgt)) := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨hwt, hwV⟩
          have hw0 : w ≠ 0 := shell2_ne_zero hpos hwt
          simp only [dif_pos hw0] at hwV
          exact ⟨⟨w, hw0⟩, ⟨hwV, hwt⟩, rfl⟩
        · rintro ⟨u, ⟨huV, hut⟩, rfl⟩
          exact ⟨hut, by simpa [dif_pos u.2] using huV⟩
      rw [hpre]
      have hsub_open : IsOpen ((piX ⁻¹' V) ∩ (Subtype.val ⁻¹' tgt)) :=
        (hV.preimage continuous_quot_mk).inter (htgt_open.preimage continuous_subtype_val)
      have hoe : Topology.IsOpenEmbedding (Subtype.val : C2Star → E2) :=
        isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      exact hoe.isOpenMap _ hsub_open }

lemma hopfChart_target (z : C2Star) : (hopfChart z).target = shell2 (rho2 z.1) := rfl

lemma hopfChart_source (z : C2Star) :
    (hopfChart z).source = piX '' (Subtype.val ⁻¹' shell2 (rho2 z.1)) := rfl

lemma hopfChart_symm_apply (z : C2Star) {w : E2} (hw : w ≠ 0) :
    (hopfChart z).symm w = piX ⟨w, hw⟩ := by
  change (if hw' : w ≠ 0 then piX ⟨w, hw'⟩ else piX z) = piX ⟨w, hw⟩
  simp [dif_pos hw]

lemma hopfChart_apply_piX (z w : C2Star) (hw : w.1 ∈ shell2 (rho2 z.1)) :
    hopfChart z (piX w) = w.1 := by
  have h := (hopfChart z).right_inv hw
  rwa [hopfChart_symm_apply z w.2] at h

lemma hopfChart_transition_locally_gFun (z₁ z₂ : C2Star) {w₀ : E2}
    (hw₀ : w₀ ∈ ((hopfChart z₁).symm.trans (hopfChart z₂)).source) :
    ∃ n : ℤ, ∀ᶠ w in 𝓝 w₀, hopfChart z₂ ((hopfChart z₁).symm w) = gFun n w := by
  have h1 : w₀ ∈ shell2 (rho2 z₁.1) := hw₀.1
  have h2 : (hopfChart z₁).symm w₀ ∈ (hopfChart z₂).source := hw₀.2
  have hw0 : w₀ ≠ 0 := shell2_ne_zero (rho2_pos z₁.2) h1
  rw [hopfChart_symm_apply z₁ hw0] at h2
  rcases h2 with ⟨u, hu, hpi⟩
  obtain ⟨n, hn⟩ := (piX_eq_iff ⟨w₀, hw0⟩ u).mp hpi.symm
  refine ⟨n, ?_⟩
  let O : Set E2 := shell2 (rho2 z₁.1) ∩ gFun n ⁻¹' shell2 (rho2 z₂.1)
  have hO_open : IsOpen O :=
    (isOpen_shell2 _).inter ((isOpen_shell2 _).preimage (gFun_contDiff n).continuous)
  have hw₀O : w₀ ∈ O := ⟨h1, by simpa [hn] using hu⟩
  filter_upwards [hO_open.mem_nhds hw₀O] with w hw
  have hw_ne : w ≠ 0 := shell2_ne_zero (rho2_pos z₁.2) hw.1
  rw [hopfChart_symm_apply z₁ hw_ne]
  have hEq : piX ⟨w, hw_ne⟩ = piX ⟨gFun n w, gFun_ne_zero n hw_ne⟩ :=
    (piX_eq_iff _ _).mpr ⟨n, rfl⟩
  rw [hEq]
  exact hopfChart_apply_piX z₂ ⟨gFun n w, gFun_ne_zero n hw_ne⟩ hw.2

noncomputable instance : ChartedSpace E2 HopfX where
  atlas := Set.range hopfChart
  chartAt x := hopfChart x.out
  mem_chart_source x := ⟨x.out, mem_shell2_self x.out.2, Quotient.out_eq x⟩
  chart_mem_atlas x := ⟨x.out, rfl⟩

instance : HasGroupoid HopfX (contDiffGroupoid ω I2) := by
  refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
  rcases he₁ with ⟨z₁, rfl⟩
  rcases he₂ with ⟨z₂, rfl⟩
  refine ⟨?_, ?_⟩
  · intro w₀ hw₀
    obtain ⟨n, hev⟩ := hopfChart_transition_locally_gFun z₁ z₂ hw₀.1
    exact ((gFun_contDiff n).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro w₀ hw₀
    have hw₀' : w₀ ∈ ((hopfChart z₂).symm.trans (hopfChart z₁)).source := by
      have h := hw₀.1
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target,
        OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target,
        Set.mem_inter_iff, Set.mem_preimage] at h ⊢
      tauto
    obtain ⟨n, hev⟩ := hopfChart_transition_locally_gFun z₂ z₁ hw₀'
    exact ((gFun_contDiff n).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

instance : IsManifold I2 ω HopfX := ⟨⟩

noncomputable def ellChart (z : C1Star) : OpenPartialHomeomorph EllY E1 :=
  let src : Set EllY := piY '' (Subtype.val ⁻¹' shell1 (rho1 z.1))
  let tgt : Set E1 := shell1 (rho1 z.1)
  have hsrc_open : IsOpen src :=
    isOpenMap_piY _ ((isOpen_shell1 _).preimage continuous_subtype_val)
  have htgt_open : IsOpen tgt := isOpen_shell1 _
  have hpos : 0 < rho1 z.1 := rho1_pos z.2
  have huniq : ∀ {w₁ w₂ : E1} (hw₁ : w₁ ∈ tgt) (hw₂ : w₂ ∈ tgt),
      piY ⟨w₁, shell1_ne_zero hpos hw₁⟩ = piY ⟨w₂, shell1_ne_zero hpos hw₂⟩ → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ hEq
    obtain ⟨n, hn⟩ := (piY_eq_iff _ _).mp hEq
    have hn0 : n = 0 := shell1_disjoint hpos hw₁ (hn ▸ hw₂)
    rw [hn0, hFun_zero] at hn; exact hn
  { toFun := fun y =>
      if hy : y ∈ src then
        (Classical.choose (show ∃ w : C1Star, w.1 ∈ tgt ∧ piY w = y from hy)).1
      else 0
    invFun := fun w => if hw : w ≠ 0 then piY ⟨w, hw⟩ else piY z
    source := src
    target := tgt
    map_source' := fun y hy => by
      simp only [dif_pos hy]
      exact (Classical.choose_spec (show ∃ w : C1Star, w.1 ∈ tgt ∧ piY w = y from hy)).1
    map_target' := fun w hw => by
      have hw0 : w ≠ 0 := shell1_ne_zero hpos hw
      simp only [dif_pos hw0]
      exact ⟨⟨w, hw0⟩, hw, rfl⟩
    left_inv' := fun y hy => by
      simp only [dif_pos hy]
      have hspec := Classical.choose_spec (show ∃ w : C1Star, w.1 ∈ tgt ∧ piY w = y from hy)
      have hw0 := (Classical.choose (show ∃ w : C1Star, w.1 ∈ tgt ∧ piY w = y from hy)).2
      simp only [dif_pos hw0, Subtype.coe_eta]
      exact hspec.2
    right_inv' := fun w hw => by
      have hw0 : w ≠ 0 := shell1_ne_zero hpos hw
      have hy : piY ⟨w, hw0⟩ ∈ src := ⟨⟨w, hw0⟩, hw, rfl⟩
      simp only [dif_pos hw0, dif_pos hy]
      have hspec := Classical.choose_spec
        (show ∃ u : C1Star, u.1 ∈ tgt ∧ piY u = piY ⟨w, hw0⟩ from hy)
      exact huniq hspec.1 hw hspec.2
    open_source := hsrc_open
    open_target := htgt_open
    continuousOn_toFun := by
      rw [continuousOn_open_iff hsrc_open]
      intro V hV
      have hpre : src ∩ (fun y =>
          if hy : y ∈ src then
            (Classical.choose (show ∃ w : C1Star, w.1 ∈ tgt ∧ piY w = y from hy)).1
          else 0) ⁻¹' V = piY '' (Subtype.val ⁻¹' (V ∩ tgt)) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨hy, hV'⟩
          simp only [dif_pos hy] at hV'
          have hspec := Classical.choose_spec (show ∃ w : C1Star, w.1 ∈ tgt ∧ piY w = y from hy)
          exact ⟨_, ⟨hV', hspec.1⟩, hspec.2⟩
        · rintro ⟨u, ⟨huV, hut⟩, rfl⟩
          have hy : piY u ∈ src := ⟨u, hut, rfl⟩
          refine ⟨hy, ?_⟩
          simp only [dif_pos hy]
          have hspec := Classical.choose_spec (show ∃ w : C1Star, w.1 ∈ tgt ∧ piY w = piY u from hy)
          have heq := huniq hspec.1 hut hspec.2
          rwa [heq]
      rw [hpre]
      exact isOpenMap_piY _ ((hV.inter htgt_open).preimage continuous_subtype_val)
    continuousOn_invFun := by
      rw [continuousOn_open_iff htgt_open]
      intro V hV
      have hpre : tgt ∩ (fun w => if hw : w ≠ 0 then piY ⟨w, hw⟩ else piY z) ⁻¹' V =
          Subtype.val '' ((piY ⁻¹' V) ∩ (Subtype.val ⁻¹' tgt)) := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨hwt, hwV⟩
          have hw0 : w ≠ 0 := shell1_ne_zero hpos hwt
          simp only [dif_pos hw0] at hwV
          exact ⟨⟨w, hw0⟩, ⟨hwV, hwt⟩, rfl⟩
        · rintro ⟨u, ⟨huV, hut⟩, rfl⟩
          exact ⟨hut, by simpa [dif_pos u.2] using huV⟩
      rw [hpre]
      have hsub_open : IsOpen ((piY ⁻¹' V) ∩ (Subtype.val ⁻¹' tgt)) :=
        (hV.preimage continuous_quot_mk).inter (htgt_open.preimage continuous_subtype_val)
      have hoe : Topology.IsOpenEmbedding (Subtype.val : C1Star → E1) :=
        isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      exact hoe.isOpenMap _ hsub_open }

lemma ellChart_target (z : C1Star) : (ellChart z).target = shell1 (rho1 z.1) := rfl

lemma ellChart_source (z : C1Star) :
    (ellChart z).source = piY '' (Subtype.val ⁻¹' shell1 (rho1 z.1)) := rfl

lemma ellChart_symm_apply (z : C1Star) {w : E1} (hw : w ≠ 0) :
    (ellChart z).symm w = piY ⟨w, hw⟩ := by
  change (if hw' : w ≠ 0 then piY ⟨w, hw'⟩ else piY z) = piY ⟨w, hw⟩
  simp [dif_pos hw]

lemma ellChart_apply_piY (z w : C1Star) (hw : w.1 ∈ shell1 (rho1 z.1)) :
    ellChart z (piY w) = w.1 := by
  have h := (ellChart z).right_inv hw
  rwa [ellChart_symm_apply z w.2] at h

lemma ellChart_transition_locally_hFun (z₁ z₂ : C1Star) {w₀ : E1}
    (hw₀ : w₀ ∈ ((ellChart z₁).symm.trans (ellChart z₂)).source) :
    ∃ n : ℤ, ∀ᶠ w in 𝓝 w₀, ellChart z₂ ((ellChart z₁).symm w) = hFun n w := by
  have h1 : w₀ ∈ shell1 (rho1 z₁.1) := hw₀.1
  have h2 : (ellChart z₁).symm w₀ ∈ (ellChart z₂).source := hw₀.2
  have hw0 : w₀ ≠ 0 := shell1_ne_zero (rho1_pos z₁.2) h1
  rw [ellChart_symm_apply z₁ hw0] at h2
  rcases h2 with ⟨u, hu, hpi⟩
  obtain ⟨n, hn⟩ := (piY_eq_iff ⟨w₀, hw0⟩ u).mp hpi.symm
  refine ⟨n, ?_⟩
  let O : Set E1 := shell1 (rho1 z₁.1) ∩ hFun n ⁻¹' shell1 (rho1 z₂.1)
  have hO_open : IsOpen O :=
    (isOpen_shell1 _).inter ((isOpen_shell1 _).preimage (hFun_contDiff n).continuous)
  have hw₀O : w₀ ∈ O := ⟨h1, by simpa [hn] using hu⟩
  filter_upwards [hO_open.mem_nhds hw₀O] with w hw
  have hw_ne : w ≠ 0 := shell1_ne_zero (rho1_pos z₁.2) hw.1
  rw [ellChart_symm_apply z₁ hw_ne]
  have hEq : piY ⟨w, hw_ne⟩ = piY ⟨hFun n w, hFun_ne_zero n hw_ne⟩ :=
    (piY_eq_iff _ _).mpr ⟨n, rfl⟩
  rw [hEq]
  exact ellChart_apply_piY z₂ ⟨hFun n w, hFun_ne_zero n hw_ne⟩ hw.2

noncomputable instance : ChartedSpace E1 EllY where
  atlas := Set.range ellChart
  chartAt y := ellChart y.out
  mem_chart_source y := ⟨y.out, mem_shell1_self y.out.2, Quotient.out_eq y⟩
  chart_mem_atlas y := ⟨y.out, rfl⟩

instance : HasGroupoid EllY (contDiffGroupoid ω I1) := by
  refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
  rcases he₁ with ⟨z₁, rfl⟩
  rcases he₂ with ⟨z₂, rfl⟩
  refine ⟨?_, ?_⟩
  · intro w₀ hw₀
    obtain ⟨n, hev⟩ := ellChart_transition_locally_hFun z₁ z₂ hw₀.1
    exact ((hFun_contDiff n).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro w₀ hw₀
    have hw₀' : w₀ ∈ ((ellChart z₂).symm.trans (ellChart z₁)).source := by
      have h := hw₀.1
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target,
        OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target,
        Set.mem_inter_iff, Set.mem_preimage] at h ⊢
      tauto
    obtain ⟨n, hev⟩ := ellChart_transition_locally_hFun z₂ z₁ hw₀'
    exact ((hFun_contDiff n).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

instance : IsManifold I1 ω EllY := ⟨⟩

/-! ## Section 5: The submanifold embedding `ι : EllY → HopfX` and normal bundle splitting -/

def iota : EllY → HopfX :=
  Quotient.lift (fun z : C1Star => piX ⟨incE z.1, incE_ne_zero z.2⟩) fun a b ⟨n, hn⟩ =>
    (piX_eq_iff _ _).mpr ⟨n, by rw [gFun_incE, hn]⟩

lemma iota_piY (z : C1Star) : iota (piY z) = piX ⟨incE z.1, incE_ne_zero z.2⟩ := rfl

lemma iota_continuous : Continuous iota := by
  have hinc_cont : Continuous incE := by
    have hEq : incE = fun z => incCLM z := funext fun z => (incCLM_apply z).symm
    rw [hEq]; exact incCLM.continuous
  exact continuous_coinduced_dom.mpr
    (continuous_quotient_mk'.comp ((hinc_cont.comp continuous_subtype_val).subtype_mk _))

lemma iota_injective : Function.Injective iota := by
  intro y₁ y₂ h
  obtain ⟨a, rfl⟩ := Quotient.exists_rep y₁
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y₂
  obtain ⟨n, hn⟩ := (piX_eq_iff _ _).mp h
  rw [gFun_incE] at hn
  refine (piY_eq_iff a b).mpr ⟨n, (e1_eq_iff _ _).mpr ?_⟩
  simpa [incE] using congrFun hn 0

lemma iota_isClosedEmbedding : Topology.IsClosedEmbedding iota :=
  iota_continuous.isClosedEmbedding iota_injective

lemma iota_shift_exists (y : EllY) : ∃ n : ℤ, incE (hFun n y.out.1) = (iota y).out.1 := by
  have houtY : piY y.out = y := Quotient.out_eq y
  have houtX : piX (iota y).out = iota y := Quotient.out_eq (iota y)
  have hpi : piX ⟨incE y.out.1, incE_ne_zero y.out.2⟩ = piX (iota y).out := by
    calc
      piX ⟨incE y.out.1, incE_ne_zero y.out.2⟩ = iota (piY y.out) := rfl
      _ = iota y := by rw [houtY]
      _ = piX (iota y).out := houtX.symm
  obtain ⟨n, hn⟩ := (piX_eq_iff _ _).mp hpi
  exact ⟨n, by rwa [gFun_incE] at hn⟩

noncomputable def iotaShift (y : EllY) : ℤ :=
  Classical.choose (iota_shift_exists y)

lemma iotaShift_spec (y : EllY) : incE (hFun (iotaShift y) y.out.1) = (iota y).out.1 :=
  Classical.choose_spec (iota_shift_exists y)

lemma iota_written_eventually (y : EllY) :
    ∀ᶠ u in 𝓝 (chartAt E1 y y),
      writtenInExtChartAt I1 I2 y iota u = ((2 : ℂ) ^ (-2 * iotaShift y)) • incCLM u := by
  have hy_eq : chartAt E1 y y = y.out.1 :=
    (congrArg (ellChart y.out) (Quotient.out_eq y).symm).trans
      (ellChart_apply_piY y.out y.out (mem_shell1_self y.out.2))
  have hrho : rho2 (iota y).out.1 = rho1 (hFun (iotaShift y) y.out.1) := by
    rw [← iotaShift_spec y, rho2_incE]
  let O : Set E1 :=
    shell1 (rho1 y.out.1) ∩ hFun (iotaShift y) ⁻¹' shell1 (rho1 (hFun (iotaShift y) y.out.1))
  have hO_open : IsOpen O :=
    (isOpen_shell1 _).inter ((isOpen_shell1 _).preimage (hFun_contDiff (iotaShift y)).continuous)
  have hyO : chartAt E1 y y ∈ O := by
    rw [hy_eq]
    exact ⟨mem_shell1_self y.out.2, mem_shell1_self (hFun_ne_zero _ y.out.2)⟩
  filter_upwards [hO_open.mem_nhds hyO] with u hu
  have hu0 : u ≠ 0 := shell1_ne_zero (rho1_pos y.out.2) hu.1
  have hmem2 : incE (hFun (iotaShift y) u) ∈ shell2 (rho2 (iota y).out.1) := by
    rw [hrho]
    simpa [shell2, shell1, rho2_incE] using hu.2
  change hopfChart (iota y).out (iota ((ellChart y.out).symm u)) =
    ((2 : ℂ) ^ (-2 * iotaShift y)) • incCLM u
  rw [ellChart_symm_apply y.out hu0, iota_piY]
  have hpi : piX ⟨incE u, incE_ne_zero hu0⟩ =
      piX ⟨incE (hFun (iotaShift y) u), incE_ne_zero (hFun_ne_zero _ hu0)⟩ :=
    (piX_eq_iff _ _).mpr ⟨iotaShift y, gFun_incE _ _⟩
  rw [hpi, hopfChart_apply_piX (iota y).out _ hmem2]
  rw [e2_eq_iff]
  simp [incE, hFun, incCLM]

lemma iota_contMDiff : ContMDiff I1 I2 ω iota := by
  intro y
  rw [contMDiffAt_iff]
  refine ⟨iota_continuous.continuousAt, ?_⟩
  have hlin : ContDiffAt ℂ ω (fun u : E1 => ((2 : ℂ) ^ (-2 * iotaShift y)) • incCLM u)
      (extChartAt I1 y y) :=
    (((2 : ℂ) ^ (-2 * iotaShift y)) • incCLM).contDiff.contDiffAt
  have hev := iota_written_eventually y
  exact (hlin.congr_of_eventuallyEq hev).contDiffWithinAt

lemma mfderiv_iota (y : EllY) :
    mfderiv I1 I2 iota y = ((2 : ℂ) ^ (-2 * iotaShift y)) • incCLM := by
  have hmd : MDifferentiableAt I1 I2 iota y :=
    (iota_contMDiff y).mdifferentiableAt (by simp)
  have hfd : fderivWithin ℂ (writtenInExtChartAt I1 I2 y iota) (Set.range I1)
      (extChartAt I1 y y) = ((2 : ℂ) ^ (-2 * iotaShift y)) • incCLM := by
    have hrange : Set.range I1 = Set.univ := by simp [I1]
    rw [hrange, fderivWithin_univ]
    have hlin : HasFDerivAt (fun u : E1 => ((2 : ℂ) ^ (-2 * iotaShift y)) • incCLM u)
        (((2 : ℂ) ^ (-2 * iotaShift y)) • incCLM) (extChartAt I1 y y) :=
      (((2 : ℂ) ^ (-2 * iotaShift y)) • incCLM).hasFDerivAt
    exact (hlin.congr_of_eventuallyEq (iota_written_eventually y)).fderiv
  let A : E1 →L[ℂ] E2 :=
    fderivWithin ℂ (writtenInExtChartAt I1 I2 y iota) (Set.range I1) (extChartAt I1 y y)
  let B : TangentSpace I1 y →L[ℂ] TangentSpace I2 (iota y) := A
  have hite : (if MDifferentiableAt I1 I2 iota y then B else 0) =
      ((2 : ℂ) ^ (-2 * iotaShift y)) • incCLM := by
    rw [if_pos hmd]
    exact hfd
  exact hite

lemma mfderiv_iota_injective (y : EllY) : Function.Injective (mfderiv I1 I2 iota y) := by
  rw [mfderiv_iota y]
  intro u v huv
  have h2 : (2 : ℂ) ^ (-2 * iotaShift y) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h0 : (2 : ℂ) ^ (-2 * iotaShift y) * u 0 = (2 : ℂ) ^ (-2 * iotaShift y) * v 0 :=
    congrFun huv 0
  exact (e1_eq_iff u v).mpr (mul_left_cancel₀ h2 h0)

lemma hFun_shift_inj {z : E1} (hz : z ≠ 0) {a b : ℤ} (h : hFun a z = hFun b z) : a = b := by
  have hz0 : z 0 ≠ 0 := fun h0 => hz ((e1_eq_iff z 0).mpr h0)
  have h0 : (2 : ℂ) ^ (-2 * a) = (2 : ℂ) ^ (-2 * b) :=
    mul_right_cancel₀ hz0 (congrFun h 0)
  have hnorm : (2 : ℝ) ^ (-2 * a) = (2 : ℝ) ^ (-2 * b) := by
    have := congrArg (fun c : ℂ => ‖c‖) h0
    simpa [norm_zpow] using this
  have hinj := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnorm
  omega

lemma normalBundleSeqSplits_iota : OMA.S_mo_464220.NormalBundleSeqSplits 2 1 iota := by
  let p : (y : EllY) → TangentSpace I2 (iota y) →L[ℂ] TangentSpace I1 y :=
    fun y => ((2 : ℂ) ^ (2 * iotaShift y)) • projCLM
  refine ⟨p, ?_, ?_⟩
  · intro y
    rw [mfderiv_iota y]
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    apply ContinuousLinearMap.ext
    intro v
    funext i
    fin_cases i
    change (2 : ℂ) ^ (2 * iotaShift y) * ((2 : ℂ) ^ (-2 * iotaShift y) * v 0) = v 0
    rw [← mul_assoc, ← zpow_add₀ h2]
    simp
  · intro y₀
    have hev : inTangentCoordinates I2 I1 iota id p y₀ =ᶠ[𝓝 y₀] fun _ => p y₀ := by
      have hrho0 : rho2 (iota y₀).out.1 = rho1 (hFun (iotaShift y₀) y₀.out.1) := by
        rw [← iotaShift_spec y₀, rho2_incE]
      have hy0_eq : chartAt E1 y₀ y₀ = y₀.out.1 :=
        (congrArg (ellChart y₀.out) (Quotient.out_eq y₀).symm).trans
          (ellChart_apply_piY y₀.out y₀.out (mem_shell1_self y₀.out.2))
      let W₀ : Set EllY :=
        (chartAt E1 y₀).source ∩
          (iota ⁻¹' (chartAt E2 (iota y₀)).source) ∩
          {y : EllY | hFun (iotaShift y₀) (chartAt E1 y₀ y) ∈
            shell1 (rho1 (hFun (iotaShift y₀) y₀.out.1))}
      have hW₀_nhds : W₀ ∈ 𝓝 y₀ := by
        have h1 : (chartAt E1 y₀).source ∈ 𝓝 y₀ :=
          (chartAt E1 y₀).open_source.mem_nhds (mem_chart_source E1 y₀)
        have h2 : iota ⁻¹' (chartAt E2 (iota y₀)).source ∈ 𝓝 y₀ :=
          ((chartAt E2 (iota y₀)).open_source.preimage iota_continuous).mem_nhds
            (mem_chart_source E2 (iota y₀))
        have h3 : {y : EllY | hFun (iotaShift y₀) (chartAt E1 y₀ y) ∈
            shell1 (rho1 (hFun (iotaShift y₀) y₀.out.1))} ∈ 𝓝 y₀ := by
          have hcont : ContinuousAt (fun y => hFun (iotaShift y₀) (chartAt E1 y₀ y)) y₀ :=
            ((hFun_contDiff (iotaShift y₀)).continuous.continuousAt).comp
              ((chartAt E1 y₀).continuousAt (mem_chart_source E1 y₀))
          exact hcont.preimage_mem_nhds ((isOpen_shell1 _).mem_nhds
            (by rw [hy0_eq]; exact mem_shell1_self (hFun_ne_zero _ y₀.out.2)))
        exact Filter.inter_mem (Filter.inter_mem h1 h2) h3
      filter_upwards [hW₀_nhds] with y hy
      have hy_src : y ∈ (chartAt E1 y₀).source := hy.1.1
      have hiy_src : iota y ∈ (chartAt E2 (iota y₀)).source := hy.1.2
      have hsh : hFun (iotaShift y₀) (chartAt E1 y₀ y) ∈
          shell1 (rho1 (hFun (iotaShift y₀) y₀.out.1)) := hy.2
      rw [inTangentCoordinates_eq iota id p hiy_src hy_src]
      rw [tangentBundleCore_coordChange_achart, tangentBundleCore_coordChange_achart]
      have hrange1 : Set.range I1 = Set.univ := by simp [I1]
      have hrange2 : Set.range I2 = Set.univ := by simp [I2]
      rw [hrange1, hrange2, fderivWithin_univ, fderivWithin_univ]
      -- Compute the `Y` coordinate change derivative: `scaleCLM m`
      have hy_out_eq : chartAt E1 y y = y.out.1 :=
        (congrArg (ellChart y.out) (Quotient.out_eq y).symm).trans
          (ellChart_apply_piY y.out y.out (mem_shell1_self y.out.2))
      have hwY : y.out.1 ∈ ((ellChart y.out).symm.trans (ellChart y₀.out)).source := by
        change y.out.1 ∈ (ellChart y.out).target ∧
          (ellChart y.out).symm y.out.1 ∈ (ellChart y₀.out).source
        refine ⟨mem_shell1_self y.out.2, ?_⟩
        have houtY : piY y.out = y := Quotient.out_eq y
        rw [ellChart_symm_apply y.out y.out.2, houtY]
        exact hy_src
      obtain ⟨m, hm_ev⟩ := ellChart_transition_locally_hFun y.out y₀.out hwY
      have hm_val : hFun m y.out.1 = chartAt E1 y₀ y := by
        have hself := hm_ev.self_of_nhds
        have houtY : piY y.out = y := Quotient.out_eq y
        rw [ellChart_symm_apply y.out y.out.2, houtY] at hself
        exact hself.symm
      have hdY : fderiv ℂ (↑(extChartAt I1 y₀) ∘ ↑(extChartAt I1 y).symm) (extChartAt I1 y y) =
          scaleCLM m := by
        have hch : extChartAt I1 y y = y.out.1 := hy_out_eq
        rw [hch]
        exact ((hasFDerivAt_hFun m y.out.1).congr_of_eventuallyEq hm_ev).fderiv
      -- Compute `chartAt E2 (iota y₀) (iota y)` explicitly: its 2nd coordinate is `0`!
      have hiy_val : chartAt E2 (iota y₀) (iota y) =
          incE (hFun (iotaShift y₀) (chartAt E1 y₀ y)) := by
        have hne : chartAt E1 y₀ y ≠ 0 :=
          shell1_ne_zero (rho1_pos y₀.out.2) ((chartAt E1 y₀).map_source hy_src)
        have hpiY : piY ⟨chartAt E1 y₀ y, hne⟩ = y := by
          have h := (chartAt E1 y₀).left_inv hy_src
          rwa [← ellChart_symm_apply y₀.out hne]
        have hpiX : iota y =
            piX ⟨incE (hFun (iotaShift y₀) (chartAt E1 y₀ y)),
              incE_ne_zero (hFun_ne_zero _ hne)⟩ := by
          conv_lhs => rw [← hpiY]
          rw [iota_piY]
          exact (piX_eq_iff _ _).mpr ⟨iotaShift y₀, gFun_incE _ _⟩
        rw [hpiX]
        have hmem2 : incE (hFun (iotaShift y₀) (chartAt E1 y₀ y)) ∈
            shell2 (rho2 (iota y₀).out.1) := by
          rw [hrho0]; simpa [shell2, shell1, rho2_incE] using hsh
        exact hopfChart_apply_piX (iota y₀).out _ hmem2
      -- Compute the `X` coordinate change derivative: `diagCLM k`
      let wX : E2 := chartAt E2 (iota y₀) (iota y)
      have hwX : wX ∈ ((hopfChart (iota y₀).out).symm.trans (hopfChart (iota y).out)).source := by
        refine ⟨(chartAt E2 (iota y₀)).map_source hiy_src, ?_⟩
        change (chartAt E2 (iota y₀)).symm (chartAt E2 (iota y₀) (iota y)) ∈
          (chartAt E2 (iota y)).source
        rw [(chartAt E2 (iota y₀)).left_inv hiy_src]
        exact mem_chart_source E2 (iota y)
      obtain ⟨k, hk_ev⟩ := hopfChart_transition_locally_gFun (iota y₀).out (iota y).out hwX
      have hk_val : gFun k wX = (iota y).out.1 := by
        have hself := hk_ev.self_of_nhds
        change hopfChart (iota y).out ((chartAt E2 (iota y₀)).symm wX) = gFun k wX at hself
        rw [(chartAt E2 (iota y₀)).left_inv hiy_src] at hself
        have hiy_out : hopfChart (iota y).out (iota y) = (iota y).out.1 :=
          (congrArg (hopfChart (iota y).out) (Quotient.out_eq (iota y)).symm).trans
            (hopfChart_apply_piX (iota y).out (iota y).out (mem_shell2_self (iota y).out.2))
        rw [hiy_out] at hself
        exact hself.symm
      have hwX1 : wX 1 = 0 := by simp [wX, hiy_val]
      have hdX : fderiv ℂ (↑(extChartAt I2 (iota y)) ∘ ↑(extChartAt I2 (iota y₀)).symm)
          (extChartAt I2 (iota y₀) (iota y)) = diagCLM k :=
        ((hasFDerivAt_gFun_zero k wX hwX1).congr_of_eventuallyEq hk_ev).fderiv
      -- Compare integer shifts: `k + iotaShift y₀ + m = iotaShift y`
      have hshift : k + iotaShift y₀ + m = iotaShift y := by
        have hEq : incE (hFun (k + iotaShift y₀ + m) y.out.1) =
            incE (hFun (iotaShift y) y.out.1) := by
          rw [iotaShift_spec y, ← hk_val]
          simp only [wX, hiy_val, ← hm_val, gFun_incE, hFun_add]
          congr 2; ring
        exact hFun_shift_inj y.out.2 ((e1_eq_iff _ _).mpr (by simpa [incE] using congrFun hEq 0))
      -- Multiply the three linear maps: constant `p y₀`!
      dsimp only [id_eq]
      rw [hdY, hdX]
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      ext v i
      fin_cases i
      simp only [ContinuousLinearMap.comp_apply, smul_apply, p, scaleCLM,
        projCLM, diagCLM, ContinuousLinearMap.id_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      have hpow : (2 : ℂ) ^ (-2 * m) * ((2 : ℂ) ^ (2 * iotaShift y) * (2 : ℂ) ^ (-2 * k)) =
          (2 : ℂ) ^ (2 * iotaShift y₀) := by
        rw [← zpow_add₀ h2, ← zpow_add₀ h2]
        congr 1; omega
      calc
        (2 : ℂ) ^ (-2 * m) * ((2 : ℂ) ^ (2 * iotaShift y) * ((2 : ℂ) ^ (-2 * k) * v 0))
          = ((2 : ℂ) ^ (-2 * m) * ((2 : ℂ) ^ (2 * iotaShift y) * (2 : ℂ) ^ (-2 * k))) * v 0 := by
              ring
        _ = (2 : ℂ) ^ (2 * iotaShift y₀) * v 0 := by rw [hpow]
    exact contMDiffAt_const.congr_of_eventuallyEq hev

/-! ## Section 6: Analytic obstruction — no holomorphic neighborhood retraction exists -/

lemma complex_log_mul_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (a * b) = Complex.log a + Complex.log b := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have ha1 : a.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have ha2 : -(Real.pi / 2) < a.arg := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl ha)
  have hb1 : b.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have hb2 : -(Real.pi / 2) < b.arg := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hb)
  exact Complex.log_mul ha0 hb0 ⟨by linarith, by linarith⟩

lemma norm_log_one_add_sub_self_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - u‖ ≤ 2 * ‖u‖ ^ 2 := by
  let f : ℝ → ℂ := fun t => Complex.log (1 + (t : ℂ) * u) - (t : ℂ) * u
  let f' : ℝ → ℂ := fun t => (1 + (t : ℂ) * u)⁻¹ * u - u
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc 0 1) t := by
    intro t ht
    have hre : 0 < (1 + (t : ℂ) * u).re := by
      have htu : ‖(t : ℂ) * u‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg u]
      have hre_le : |((t : ℂ) * u).re| ≤ 1 / 2 :=
        le_trans (Complex.abs_re_le_norm _) htu
      have hge : -(1 / 2 : ℝ) ≤ ((t : ℂ) * u).re := (abs_le.mp hre_le).1
      simp only [Complex.add_re, Complex.one_re]; linarith
    have hslit : 1 + (t : ℂ) * u ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) + z * u) u (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const u).const_add (1 : ℂ)
    have h2 : HasDerivAt (fun s : ℝ => Complex.log (1 + (s : ℂ) * u))
        ((1 + (t : ℂ) * u)⁻¹ * u) t := by
      have h2c := (Complex.hasDerivAt_log hslit).comp (t : ℂ) h1
      simpa [Function.comp_def] using h2c.comp_ofReal
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
    exact (h2.sub h3).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f' t‖ ≤ 2 * ‖u‖ ^ 2 := by
    intro t ht
    have htu : ‖(t : ℂ) * u‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg u]
    have hden : (1 / 2 : ℝ) ≤ ‖1 + (t : ℂ) * u‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * u))
      simp only [sub_neg_eq_add, norm_neg, norm_one] at h
      linarith
    have hne : (1 : ℂ) + (t : ℂ) * u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hden; linarith
    have hEq : f' t = -((t : ℂ) * u ^ 2) * (1 + (t : ℂ) * u)⁻¹ := by
      dsimp only [f']
      field_simp [hne]; ring
    rw [hEq, norm_mul, norm_neg, norm_mul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    have hinv : ‖1 + (t : ℂ) * u‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have htu2 : t * ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [ht.2, sq_nonneg ‖u‖]
    calc
      t * ‖u‖ ^ 2 * ‖1 + (t : ℂ) * u‖⁻¹ ≤ ‖u‖ ^ 2 * 2 :=
        mul_le_mul htu2 hinv (by positivity) (sq_nonneg _)
      _ = 2 * ‖u‖ ^ 2 := by ring
  have hmain := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [f] using hmain

lemma circle_avg_const {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    {a b : ℝ} (ha : a ∈ Set.Ioo r₁ r₂) (hb : b ∈ Set.Ioo r₁ r₂) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((b : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let A : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hg_c2 : ContDiffOn ℂ ω g A := hg.contDiffOn hA_open
  have hg'_cont : ContinuousOn (deriv g) A := by
    have h1 := hg_c2.continuousOn_fderivWithin hA_open.uniqueDiffOn (by simp)
    refine ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.comp_continuousOn h1).congr
      fun z hz => ?_
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
    rw [fderivWithin_of_isOpen hA_open hz]
    rfl
  let F : ℝ → ℂ := fun r =>
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hF_deriv : ∀ r ∈ Set.Ioo r₁ r₂, HasDerivAt F 0 r := by
    intro r hr
    let ε := min (r - r₁) (r₂ - r) / 2
    have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr hr.1) (sub_pos.mpr hr.2))
    have hlo : r₁ < r - ε := by
      have h1 : min (r - r₁) (r₂ - r) ≤ r - r₁ := min_le_left _ _
      dsimp only [ε]; linarith [hr.1]
    have hhi : r + ε < r₂ := by
      have h2 : min (r - r₁) (r₂ - r) ≤ r₂ - r := min_le_right _ _
      dsimp only [ε]; linarith [hr.2]
    let s : Set ℝ := Set.Ioo (r - ε) (r + ε)
    have hs_nhds : s ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
    have hsub_K : ∀ x ∈ Set.Icc (r - ε) (r + ε), ∀ θ : ℝ,
        (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ A := by
      intro x hx θ
      have hx_pos : 0 < x := by linarith [hx.1, hlo, hr₁]
      have hnorm : ‖(x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = x := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx_pos),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by rw [hnorm]; linarith [hx.1, hlo], by rw [hnorm]; linarith [hx.2, hhi]⟩
    let K : Set ℂ := {z : ℂ | r - ε ≤ ‖z‖ ∧ ‖z‖ ≤ r + ε}
    have hK_compact : IsCompact K := by
      refine (isCompact_closedBall (0 : ℂ) (r + ε)).of_isClosed_subset ?_ ?_
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      · intro z hz; rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2
    have hK_sub : K ⊆ A := fun z hz => ⟨by linarith [hz.1, hlo], by linarith [hz.2, hhi]⟩
    obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hg'_cont.mono hK_sub)
    let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hFeq : ∀ x : ℝ, F x = ∫ θ, g ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∂μ :=
      fun x => intervalIntegral.integral_of_le h2pi
    let G : ℝ → ℝ → ℂ := fun x θ => g ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    let G' : ℝ → ℝ → ℂ := fun x θ =>
      deriv g ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I)
    have hG_cont : ∀ x ∈ s, Continuous (G x) := by
      intro x hx
      refine ContinuousOn.comp_continuous hg.continuousOn
        (continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)) ?_
      intro θ; exact hsub_K x ⟨le_of_lt hx.1, le_of_lt hx.2⟩ θ
    have hG'_cont : Continuous (G' r) := by
      have h1 : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.mul continuous_const).cexp
      have h2 : Continuous (fun θ : ℝ =>
          deriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        ContinuousOn.comp_continuous hg'_cont (continuous_const.mul h1) fun θ =>
          hsub_K r ⟨by linarith, by linarith⟩ θ
      exact h2.mul h1
    have : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := G) (F' := G')
      (bound := fun _ => max M 0) (x₀ := r) hs_nhds
      (Filter.eventually_of_mem hs_nhds fun x hx => (hG_cont x hx).aestronglyMeasurable)
      ((hG_cont r ⟨by linarith, by linarith⟩).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)
      hG'_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ x hx => by
        dsimp only [G']
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hx_pos : 0 < x := by linarith [hx.1, hlo, hr₁]
        have hmemK : (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ K := by
          have hnorm : ‖(x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = x := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx_pos),
              Complex.norm_exp_ofReal_mul_I, mul_one]
          exact ⟨by rw [hnorm]; exact le_of_lt hx.1, by rw [hnorm]; exact le_of_lt hx.2⟩
        exact le_trans (hM _ hmemK) (le_max_left M 0))
      (integrable_const _)
      (Filter.Eventually.of_forall fun θ x hx => by
        have hmemA := hsub_K x ⟨le_of_lt hx.1, le_of_lt hx.2⟩ θ
        have hgd : HasDerivAt g (deriv g ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          (hg.differentiableAt (hA_open.mem_nhds hmemA)).hasDerivAt
        have hlin : HasDerivAt (fun z : ℂ => z * Complex.exp ((θ : ℂ) * Complex.I))
            (Complex.exp ((θ : ℂ) * Complex.I)) (x : ℂ) := by
          simpa using (hasDerivAt_id (x : ℂ)).mul_const _
        exact (hgd.comp (x : ℂ) hlin).comp_ofReal)
    have hderiv_eq : HasDerivAt F (∫ θ in (0 : ℝ)..(2 * Real.pi), G' r θ) r := by
      have heq : F = fun x => ∫ θ, G x θ ∂μ := funext hFeq
      rw [heq, intervalIntegral.integral_of_le h2pi]
      exact hdom.2
    have hr_pos : 0 < r := lt_of_le_of_lt hr₁ hr.1
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    let H : ℝ → ℂ := fun θ => ((Complex.I * (r : ℂ))⁻¹) * G r θ
    have hH_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt H (G' r θ) θ := by
      intro θ _
      have hmemA := hsub_K r ⟨by linarith, by linarith⟩ θ
      have hgd : HasDerivAt g (deriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        (hg.differentiableAt (hA_open.mem_nhds hmemA)).hasDerivAt
      have hexp : HasDerivAt (fun z : ℂ => (r : ℂ) * Complex.exp (z * Complex.I))
          ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) (θ : ℂ) := by
        have h1 : HasDerivAt (fun z : ℂ => z * Complex.I) Complex.I (θ : ℂ) := by
          simpa using (hasDerivAt_id (θ : ℂ)).mul_const Complex.I
        exact ((Complex.hasDerivAt_exp _).comp (θ : ℂ) h1).const_mul (r : ℂ)
      have hcomp := ((hgd.comp (θ : ℂ) hexp).comp_ofReal).const_mul ((Complex.I * (r : ℂ))⁻¹)
      have hsimp : (Complex.I * (r : ℂ))⁻¹ *
          (deriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))) = G' r θ := by
        dsimp only [G']
        field_simp [hI_ne, hr_ne]
      rw [hsimp] at hcomp
      exact hcomp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
      (hG'_cont.intervalIntegrable 0 (2 * Real.pi))
    have hzero : H (2 * Real.pi) - H 0 = 0 := by
      simp only [H, G, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, sub_self]
    rw [hftc, hzero] at hderiv_eq
    exact hderiv_eq
  refine Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo r₁ r₂)
    (fun r hr => (hF_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => ?_) ha hb
  rw [fderivWithin_of_isOpen isOpen_Ioo hr, (hF_deriv r hr).hasFDerivAt.fderiv]
  simp

def annOpen : Set ℂ := {z₁ : ℂ | (1 / 9 : ℝ) < ‖z₁‖ ∧ ‖z₁‖ < 2}

lemma isOpen_annOpen : IsOpen annOpen :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma pairE_ne_zero {z₁ : ℂ} (hz₁ : z₁ ≠ 0) (w : ℂ) : pairE z₁ w ≠ 0 :=
  fun h0 => hz₁ (by simpa [pairE] using congrFun h0 0)

lemma fun1_ne_zero {z₁ : ℂ} (hz₁ : z₁ ≠ 0) : (fun _ : Fin 1 => z₁) ≠ 0 :=
  fun h0 => hz₁ (by simpa using congrFun h0 0)

def Pmap (z₁ w : ℂ) : HopfX :=
  if hz : z₁ ≠ 0 then piX ⟨pairE z₁ w, pairE_ne_zero hz w⟩
  else piX ⟨pairE 1 0, pairE_ne_zero one_ne_zero 0⟩

def ellChartC (z₁ : ℂ) : OpenPartialHomeomorph EllY E1 :=
  if hz : z₁ ≠ 0 then ellChart ⟨fun _ => z₁, fun1_ne_zero hz⟩
  else ellChart ⟨fun _ => 1, fun1_ne_zero one_ne_zero⟩

lemma ellChartC_eq {z₁ : ℂ} (hz : z₁ ≠ 0) :
    ellChartC z₁ = ellChart ⟨fun _ => z₁, fun1_ne_zero hz⟩ := by
  simp [ellChartC, dif_pos hz]

lemma mdifferentiableAt_Pmap (z₁ w : ℂ) (hz₁ : z₁ ≠ 0) :
    MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) I2 (fun p : ℂ × ℂ => Pmap p.1 p.2) (z₁, w) := by
  have hpair_cont : ContinuousAt (fun p : ℂ × ℂ => pairE p.1 p.2) (z₁, w) :=
    (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd).continuousAt
  let z0 : C2Star := ⟨pairE z₁ w, pairE_ne_zero hz₁ w⟩
  have hP_cont : ContinuousAt (fun p : ℂ × ℂ => Pmap p.1 p.2) (z₁, w) := by
    have hev : (fun p : ℂ × ℂ => Pmap p.1 p.2) =ᶠ[𝓝 (z₁, w)]
        fun p => (hopfChart z0).symm (pairE p.1 p.2) := by
      have hopen : IsOpen {p : ℂ × ℂ | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
      filter_upwards [hopen.mem_nhds hz₁] with p hp
      simp only [Pmap, dif_pos hp, hopfChart_symm_apply z0 (pairE_ne_zero hp p.2)]
    exact (ContinuousAt.comp (x := (z₁, w)) (f := fun p : ℂ × ℂ => pairE p.1 p.2)
      (g := (hopfChart z0).symm) ((hopfChart z0).symm.continuousAt (mem_shell2_self z0.2))
      hpair_cont).congr_of_eventuallyEq hev
  rw [mdifferentiableAt_iff]
  refine ⟨hP_cont, ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℂ, ℂ × ℂ) I2 (z₁, w) (fun p : ℂ × ℂ => Pmap p.1 p.2)
      =ᶠ[𝓝 (z₁, w)] fun p : ℂ × ℂ =>
        hopfChart (Pmap z₁ w).out ((hopfChart z0).symm (pairE p.1 p.2)) := by
    have hopen : IsOpen {p : ℂ × ℂ | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    filter_upwards [hopen.mem_nhds hz₁] with p hp
    change hopfChart (Pmap z₁ w).out (Pmap p.1 p.2) =
      hopfChart (Pmap z₁ w).out ((hopfChart z0).symm (pairE p.1 p.2))
    simp only [Pmap, dif_pos hp, hopfChart_symm_apply z0 (pairE_ne_zero hp p.2)]
  have hw0 : z0.1 ∈ ((hopfChart z0).symm.trans (hopfChart (Pmap z₁ w).out)).source := by
    change z0.1 ∈ (hopfChart z0).target ∧
      (hopfChart z0).symm z0.1 ∈ (hopfChart (Pmap z₁ w).out).source
    refine ⟨mem_shell2_self z0.2, ?_⟩
    rw [hopfChart_symm_apply z0 z0.2]
    have hEq : piX z0 = Pmap z₁ w := by simp [Pmap, dif_pos hz₁, z0]
    rw [hEq]
    exact mem_chart_source E2 (Pmap z₁ w)
  obtain ⟨n, hn_ev⟩ := hopfChart_transition_locally_gFun z0 (Pmap z₁ w).out hw0
  have hev2 : writtenInExtChartAt 𝓘(ℂ, ℂ × ℂ) I2 (z₁, w) (fun p : ℂ × ℂ => Pmap p.1 p.2)
      =ᶠ[𝓝 (z₁, w)] fun p : ℂ × ℂ => gFun n (pairE p.1 p.2) := by
    filter_upwards [hev, hpair_cont.preimage_mem_nhds hn_ev] with p hp1 hp2
    exact hp1.trans hp2
  have hdiff : DifferentiableAt ℂ (fun p : ℂ × ℂ => gFun n (pairE p.1 p.2)) (z₁, w) := by
    have hp_diff : DifferentiableAt ℂ (fun p : ℂ × ℂ => pairE p.1 p.2) (z₁, w) :=
      differentiableAt_pi.mpr fun i => by
        fin_cases i
        · exact differentiableAt_fst
        · exact differentiableAt_snd
    exact ((gFun_contDiff n).differentiable (by simp)).differentiableAt.comp (z₁, w) hp_diff
  exact (hdiff.congr_of_eventuallyEq hev2).differentiableWithinAt

lemma hopf_retract_lift {U : Set HopfX} (hU_open : IsOpen U) (hU_sub : Set.range iota ⊆ U)
    {r : HopfX → EllY} (hr_mdiff : MDifferentiableOn I2 I1 r U) (hr_ret : ∀ y, r (iota y) = y) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ ∃ Ψ : ℂ → ℂ → ℂ,
      (∀ z₁ ∈ annOpen, Ψ z₁ 0 = 0) ∧
      (∀ z₁ ∈ annOpen, ∀ w : ℂ, ‖w‖ < δ → DifferentiableAt ℂ (Function.uncurry Ψ) (z₁, w)) ∧
      (∀ z₁ w : ℂ, ‖z₁‖ = 1 → ‖w‖ < δ →
        Ψ z₁ w = Complex.log (1 + w ^ 2 / (2 * z₁)) + Ψ (z₁ / 4 + w ^ 2 / 8) (w / 2)) := by
  let R : ℂ → ℂ → ℂ := fun z₁ w => (ellChartC z₁ (r (Pmap z₁ w))) 0 / z₁
  let Ψ : ℂ → ℂ → ℂ := fun z₁ w => Complex.log (R z₁ w)
  have hrP_mdiff : ∀ z₁ w : ℂ, z₁ ≠ 0 → Pmap z₁ w ∈ U →
      MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) I1 (fun p : ℂ × ℂ => r (Pmap p.1 p.2)) (z₁, w) := by
    intro z₁ w hz₁ hPU
    exact ((hr_mdiff (Pmap z₁ w) hPU).mdifferentiableAt (hU_open.mem_nhds hPU)).comp
      (z₁, w) (mdifferentiableAt_Pmap z₁ w hz₁)
  have hchart_rP_diff : ∀ z₀ z₁ w : ℂ, z₀ ≠ 0 → z₁ ≠ 0 → Pmap z₁ w ∈ U →
      r (Pmap z₁ w) ∈ (ellChartC z₀).source →
      DifferentiableAt ℂ (fun p : ℂ × ℂ => (ellChartC z₀ (r (Pmap p.1 p.2))) 0) (z₁, w) := by
    intro z₀ z₁ w hz₀ hz₁ hPU hsrc
    have hmd := hrP_mdiff z₁ w hz₁ hPU
    rw [mdifferentiableAt_iff] at hmd
    have hcont_rP : ContinuousAt (fun p : ℂ × ℂ => r (Pmap p.1 p.2)) (z₁, w) := hmd.1
    have hdiff_w : DifferentiableAt ℂ
        (writtenInExtChartAt 𝓘(ℂ, ℂ × ℂ) I1 (z₁, w) (fun p : ℂ × ℂ => r (Pmap p.1 p.2)))
        (z₁, w) := by
      have h := hmd.2
      have hrng : Set.range (𝓘(ℂ, ℂ × ℂ)) = Set.univ := by simp
      rwa [hrng, differentiableWithinAt_univ] at h
    let y₀ : EllY := r (Pmap z₁ w)
    let cz₀ : C1Star := ⟨fun _ => z₀, fun1_ne_zero hz₀⟩
    have hmem_tr : (chartAt E1 y₀ y₀) ∈ ((ellChart y₀.out).symm.trans (ellChart cz₀)).source := by
      change chartAt E1 y₀ y₀ ∈ (ellChart y₀.out).target ∧
        (ellChart y₀.out).symm (chartAt E1 y₀ y₀) ∈ (ellChart cz₀).source
      refine ⟨(chartAt E1 y₀).map_source (mem_chart_source E1 y₀), ?_⟩
      change (chartAt E1 y₀).symm (chartAt E1 y₀ y₀) ∈ (ellChart cz₀).source
      rw [(chartAt E1 y₀).left_inv (mem_chart_source E1 y₀)]
      rwa [ellChartC_eq hz₀] at hsrc
    obtain ⟨k, hk_ev⟩ := ellChart_transition_locally_hFun y₀.out cz₀ hmem_tr
    have hev : (fun p : ℂ × ℂ => ellChartC z₀ (r (Pmap p.1 p.2))) =ᶠ[𝓝 (z₁, w)]
        fun p => hFun k (writtenInExtChartAt 𝓘(ℂ, ℂ × ℂ) I1 (z₁, w)
          (fun q : ℂ × ℂ => r (Pmap q.1 q.2)) p) := by
      have hnhds1 : {p : ℂ × ℂ | r (Pmap p.1 p.2) ∈ (chartAt E1 y₀).source} ∈ 𝓝 (z₁, w) :=
        hcont_rP.preimage_mem_nhds ((chartAt E1 y₀).open_source.mem_nhds (mem_chart_source E1 y₀))
      have hnhds2 : {p : ℂ × ℂ | chartAt E1 y₀ (r (Pmap p.1 p.2)) ∈
          {u : E1 | ellChart cz₀ ((ellChart y₀.out).symm u) = hFun k u}} ∈ 𝓝 (z₁, w) := by
        have hc_ch : ContinuousAt (chartAt E1 y₀) (r (Pmap z₁ w)) :=
          (chartAt E1 y₀).continuousAt (mem_chart_source E1 y₀)
        exact (ContinuousAt.comp (f := fun p : ℂ × ℂ => r (Pmap p.1 p.2)) (g := chartAt E1 y₀)
          hc_ch hcont_rP).preimage_mem_nhds hk_ev
      filter_upwards [hnhds1, hnhds2] with p hp1 hp2
      rw [ellChartC_eq hz₀]
      change ellChart cz₀ (r (Pmap p.1 p.2)) = hFun k (chartAt E1 y₀ (r (Pmap p.1 p.2)))
      have hinv : (ellChart y₀.out).symm (chartAt E1 y₀ (r (Pmap p.1 p.2))) = r (Pmap p.1 p.2) :=
        (chartAt E1 y₀).left_inv hp1
      conv_lhs => rw [← hinv]
      exact hp2
    have hdiff_E1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => ellChartC z₀ (r (Pmap p.1 p.2)))
        (z₁, w) := by
      have hcomp :=
        ((hFun_contDiff k).differentiable (by simp)).differentiableAt.comp (z₁, w) hdiff_w
      exact hcomp.congr_of_eventuallyEq hev
    exact (differentiableAt_pi.mp hdiff_E1) 0
  -- Uniform `δ > 0` on compact annulus `K_A = {1/10 ≤ ‖z₁‖ ≤ 5/2}`
  let K_A : Set ℂ := {z₁ : ℂ | (1 / 10 : ℝ) ≤ ‖z₁‖ ∧ ‖z₁‖ ≤ (5 / 2 : ℝ)}
  have hKA_compact : IsCompact K_A :=
    (isCompact_closedBall (0 : ℂ) (5 / 2)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2)
  have hloc : ∀ z₁ ∈ K_A, ∃ η > 0, ∀ z' ∈ Metric.ball z₁ η, ∀ w ∈ Metric.ball (0 : ℂ) η,
      Pmap z' w ∈ U ∧ r (Pmap z' w) ∈ (ellChartC z').source ∧ ‖R z' w - 1‖ < (1 / 4 : ℝ) := by
    intro z₁ hz₁
    have hz₁_pos : (0 : ℝ) < ‖z₁‖ := by linarith [hz₁.1]
    have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.mp hz₁_pos
    have hP0 : Pmap z₁ 0 = iota (piY ⟨fun _ => z₁, fun1_ne_zero hz₁_ne⟩) := by
      simp only [Pmap, dif_pos hz₁_ne, iota_piY]
      congr 1
    have hP0U : Pmap z₁ 0 ∈ U := hU_sub ⟨piY ⟨fun _ => z₁, fun1_ne_zero hz₁_ne⟩, hP0.symm⟩
    have hr0 : r (Pmap z₁ 0) = piY ⟨fun _ => z₁, fun1_ne_zero hz₁_ne⟩ := by
      rw [hP0]; exact hr_ret _
    have hsrc0 : r (Pmap z₁ 0) ∈ (ellChartC z₁).source := by
      rw [ellChartC_eq hz₁_ne, hr0]
      exact ⟨⟨fun _ => z₁, fun1_ne_zero hz₁_ne⟩, mem_shell1_self (fun1_ne_zero hz₁_ne), rfl⟩
    have hval0 : (ellChartC z₁ (r (Pmap z₁ 0))) 0 = z₁ := by
      rw [ellChartC_eq hz₁_ne, hr0, ellChart_apply_piY _ _ (mem_shell1_self (fun1_ne_zero hz₁_ne))]
    have hcont_P : ContinuousAt (fun p : ℂ × ℂ => Pmap p.1 p.2) (z₁, 0) :=
      (mdifferentiableAt_Pmap z₁ 0 hz₁_ne).continuousAt
    have hcont_rP : ContinuousAt (fun p : ℂ × ℂ => r (Pmap p.1 p.2)) (z₁, 0) :=
      (hrP_mdiff z₁ 0 hz₁_ne hP0U).continuousAt
    have hcont_u : ContinuousAt (fun p : ℂ × ℂ => (ellChartC z₁ (r (Pmap p.1 p.2))) 0) (z₁, 0) :=
      (hchart_rP_diff z₁ z₁ 0 hz₁_ne hz₁_ne hP0U hsrc0).continuousAt
    have hnhds_u : {p : ℂ × ℂ | ‖(ellChartC z₁ (r (Pmap p.1 p.2))) 0 - z₁‖ < ‖z₁‖ / 12} ∈
        𝓝 (z₁, (0 : ℂ)) := by
      have hb : Metric.ball z₁ (‖z₁‖ / 12) ∈ 𝓝 ((ellChartC z₁ (r (Pmap z₁ 0))) 0) := by
        rw [hval0]; exact Metric.ball_mem_nhds z₁ (by linarith)
      exact Filter.mem_of_superset (hcont_u.preimage_mem_nhds hb) fun p hp => by
        simpa [Metric.mem_ball, Complex.dist_eq] using hp
    have hnhds : {p : ℂ × ℂ | Pmap p.1 p.2 ∈ U ∧ r (Pmap p.1 p.2) ∈ (ellChartC z₁).source ∧
        ‖(ellChartC z₁ (r (Pmap p.1 p.2))) 0 - z₁‖ < ‖z₁‖ / 12} ∈ 𝓝 (z₁, (0 : ℂ)) :=
      Filter.inter_mem (hcont_P.preimage_mem_nhds (hU_open.mem_nhds hP0U))
        (Filter.inter_mem
          (hcont_rP.preimage_mem_nhds ((ellChartC z₁).open_source.mem_nhds hsrc0)) hnhds_u)
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨ε, hε_pos, hε⟩ := hnhds
    refine ⟨min ε (‖z₁‖ / 12), lt_min hε_pos (by linarith), fun z' hz' w hw => ?_⟩
    have hz'_dist : ‖z' - z₁‖ < ‖z₁‖ / 12 := by
      have := lt_of_lt_of_le (Metric.mem_ball.mp hz') (min_le_right _ _)
      rwa [Complex.dist_eq] at this
    have hp_ball : (z', w) ∈ Metric.ball (z₁, (0 : ℂ)) ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hz') (min_le_left _ _))
        (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))
    obtain ⟨hPU, hsrc1, hu_dist⟩ := hε hp_ball
    have hz'_norm_ge : (11 / 12 : ℝ) * ‖z₁‖ < ‖z'‖ := by
      have h := norm_sub_norm_le z₁ z'; rw [norm_sub_rev] at h; linarith
    have hz'_pos : 0 < ‖z'‖ := by linarith
    have hz'_ne : z' ≠ 0 := norm_pos_iff.mp hz'_pos
    let u : ℂ := (ellChartC z₁ (r (Pmap z' w))) 0
    have hu_z' : ‖u - z'‖ < ‖z'‖ / 4 := by
      have htri : ‖u - z'‖ ≤ ‖u - z₁‖ + ‖z₁ - z'‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_add_le (u - z₁) (z₁ - z')
      rw [norm_sub_rev z₁ z'] at htri; linarith
    have hu_shell : (fun _ : Fin 1 => u) ∈ shell1 (rho1 (fun _ : Fin 1 => z')) := by
      have hlo : (3 / 4 : ℝ) * ‖z'‖ < ‖u‖ := by
        have h := norm_sub_norm_le z' u; rw [norm_sub_rev] at h; linarith
      have hhi : ‖u‖ < (5 / 4 : ℝ) * ‖z'‖ := by
        have h := norm_add_le (u - z') z'; simp only [sub_add_cancel] at h; linarith
      exact ⟨by unfold rho1; linarith, by unfold rho1; linarith⟩
    have hu_ne : u ≠ 0 := by
      have : (3 / 4 : ℝ) * ‖z'‖ < ‖u‖ := by
        have h := norm_sub_norm_le z' u; rw [norm_sub_rev] at h; linarith
      exact norm_pos_iff.mp (by linarith)
    have hpi_u : piY ⟨fun _ => u, fun1_ne_zero hu_ne⟩ = r (Pmap z' w) := by
      have hinv := (ellChartC z₁).left_inv hsrc1
      rw [ellChartC_eq hz₁_ne] at hinv
      have hEqE1 : ellChart ⟨fun _ => z₁, fun1_ne_zero hz₁_ne⟩ (r (Pmap z' w)) = fun _ => u := by
        rw [e1_eq_iff]; simp [u, ellChartC_eq hz₁_ne]
      rw [hEqE1, ellChart_symm_apply _ (fun1_ne_zero hu_ne)] at hinv
      exact hinv
    have hsrc' : r (Pmap z' w) ∈ (ellChartC z').source := by
      rw [ellChartC_eq hz'_ne, ← hpi_u]
      exact ⟨⟨fun _ => u, fun1_ne_zero hu_ne⟩, hu_shell, rfl⟩
    have hval' : (ellChartC z' (r (Pmap z' w))) 0 = u := by
      rw [ellChartC_eq hz'_ne, ← hpi_u, ellChart_apply_piY _ _ hu_shell]
    refine ⟨hPU, hsrc', ?_⟩
    show ‖(ellChartC z' (r (Pmap z' w))) 0 / z' - 1‖ < 1 / 4
    rw [hval', div_sub_one hz'_ne, norm_div, div_lt_iff₀ hz'_pos]
    linarith
  choose η hη_pos hη using hloc
  obtain ⟨t, ht_sub⟩ := hKA_compact.elim_finite_subcover
    (fun z : K_A => Metric.ball z.1 (η z.1 z.2)) (fun _ => Metric.isOpen_ball)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hη_pos z hz)⟩)
  have ht_ne : t.Nonempty := by
    by_contra hempty
    have h1 : (1 : ℂ) ∈ K_A := ⟨by norm_num, by norm_num⟩
    have := ht_sub h1
    simp [Finset.not_nonempty_iff_eq_empty.mp hempty] at this
  let δ : ℝ := min (1 / 16 : ℝ) (t.inf' ht_ne fun z => η z.1 z.2)
  have hδ_pos : 0 < δ := lt_min (by norm_num)
    ((Finset.lt_inf'_iff ht_ne).mpr fun z _ => hη_pos z.1 z.2)
  have hδ_le : δ ≤ 1 / 16 := min_le_left _ _
  have hunif : ∀ z₁ ∈ K_A, ∀ w : ℂ, ‖w‖ < δ →
      Pmap z₁ w ∈ U ∧ r (Pmap z₁ w) ∈ (ellChartC z₁).source ∧ ‖R z₁ w - 1‖ < (1 / 4 : ℝ) := by
    intro z₁ hz₁ w hw
    have hmem := ht_sub hz₁
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨z, hz_t, hz₁_ball⟩ := hmem
    have hδ_le_z : δ ≤ η z.1 z.2 := le_trans (min_le_right _ _) (Finset.inf'_le _ hz_t)
    have hw_ball : w ∈ Metric.ball (0 : ℂ) (η z.1 z.2) := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hw hδ_le_z
    exact hη z.1 z.2 z₁ hz₁_ball w hw_ball
  have hR_re_pos : ∀ z₁ ∈ K_A, ∀ w : ℂ, ‖w‖ < δ → (3 / 4 : ℝ) < (R z₁ w).re := by
    intro z₁ hz₁ w hw
    have h := (hunif z₁ hz₁ w hw).2.2
    have hge := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) h)).1
    simp only [Complex.sub_re, Complex.one_re] at hge; linarith
  have hR_piY : ∀ z₁ ∈ K_A, ∀ w : ℂ, ‖w‖ < δ →
      ∃ hne : (fun _ : Fin 1 => z₁ * R z₁ w) ≠ 0,
        piY ⟨fun _ => z₁ * R z₁ w, hne⟩ = r (Pmap z₁ w) := by
    intro z₁ hz₁ w hw
    have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.mp (by linarith [hz₁.1])
    have hsrc := (hunif z₁ hz₁ w hw).2.1
    have hre := hR_re_pos z₁ hz₁ w hw
    have hR_ne : R z₁ w ≠ 0 := fun h0 => by simp [h0] at hre; linarith
    have hmul_ne : z₁ * R z₁ w ≠ 0 := mul_ne_zero hz₁_ne hR_ne
    refine ⟨fun1_ne_zero hmul_ne, ?_⟩
    have hinv := (ellChartC z₁).left_inv hsrc
    rw [ellChartC_eq hz₁_ne] at hinv
    have hEqE1 : ellChart ⟨fun _ => z₁, fun1_ne_zero hz₁_ne⟩ (r (Pmap z₁ w)) =
        fun _ => z₁ * R z₁ w := by
      rw [e1_eq_iff]; simp only [R, ellChartC_eq hz₁_ne, mul_div_cancel₀ _ hz₁_ne]
    rw [hEqE1, ellChart_symm_apply _ (fun1_ne_zero hmul_ne)] at hinv
    exact hinv
  have hA_sub : annOpen ⊆ K_A := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine ⟨δ, hδ_pos, hδ_le, Ψ, ?_, ?_, ?_⟩
  · -- `Ψ z₁ 0 = 0`
    intro z₁ hz₁
    have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.mp (by linarith [hz₁.1])
    have hP0 : Pmap z₁ 0 = iota (piY ⟨fun _ => z₁, fun1_ne_zero hz₁_ne⟩) := by
      simp only [Pmap, dif_pos hz₁_ne, iota_piY]
      congr 1
    have hr0 : r (Pmap z₁ 0) = piY ⟨fun _ => z₁, fun1_ne_zero hz₁_ne⟩ := by rw [hP0]; exact hr_ret _
    have hR1 : R z₁ 0 = 1 := by
      dsimp only [R]
      rw [ellChartC_eq hz₁_ne, hr0,
        ellChart_apply_piY _ _ (mem_shell1_self (fun1_ne_zero hz₁_ne)), div_self hz₁_ne]
    simp [Ψ, hR1]
  · -- `DifferentiableAt ℂ (Function.uncurry Ψ) (z₁, w)`
    intro z₁ hz₁ w hw
    have hz₁K : z₁ ∈ K_A := hA_sub hz₁
    have hz₁_pos : 0 < ‖z₁‖ := by linarith [hz₁.1]
    have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.mp hz₁_pos
    obtain ⟨hPU, hsrc, hRbd⟩ := hunif z₁ hz₁K w hw
    have hdiff_u := hchart_rP_diff z₁ z₁ w hz₁_ne hz₁_ne hPU hsrc
    have hcont_rP : ContinuousAt (fun p : ℂ × ℂ => r (Pmap p.1 p.2)) (z₁, w) :=
      (hrP_mdiff z₁ w hz₁_ne hPU).continuousAt
    have hev_R : Function.uncurry R =ᶠ[𝓝 (z₁, w)]
        fun p : ℂ × ℂ => (ellChartC z₁ (r (Pmap p.1 p.2))) 0 / p.1 := by
      have hopen1 : {p : ℂ × ℂ | p.1 ∈ annOpen ∧ ‖p.2‖ < δ} ∈ 𝓝 (z₁, w) :=
        (isOpen_annOpen.prod (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz₁, hw⟩
      have hopen2 : {p : ℂ × ℂ | r (Pmap p.1 p.2) ∈ (ellChartC z₁).source} ∈ 𝓝 (z₁, w) :=
        hcont_rP.preimage_mem_nhds ((ellChartC z₁).open_source.mem_nhds hsrc)
      have hopen3 : {p : ℂ × ℂ |
          (2 / 3 : ℝ) * ‖p.1‖ < ‖(ellChartC z₁ (r (Pmap p.1 p.2))) 0‖ ∧
          ‖(ellChartC z₁ (r (Pmap p.1 p.2))) 0‖ < (3 / 2 : ℝ) * ‖p.1‖} ∈ 𝓝 (z₁, w) := by
        have hlo0 : (2 / 3 : ℝ) * ‖z₁‖ < ‖(ellChartC z₁ (r (Pmap z₁ w))) 0‖ := by
          have h1 : ‖(ellChartC z₁ (r (Pmap z₁ w))) 0 / z₁ - 1‖ < 1 / 4 := hRbd
          rw [div_sub_one hz₁_ne, norm_div, div_lt_iff₀ hz₁_pos] at h1
          have h2 := norm_sub_norm_le z₁ ((ellChartC z₁ (r (Pmap z₁ w))) 0)
          rw [norm_sub_rev] at h2; linarith
        have hhi0 : ‖(ellChartC z₁ (r (Pmap z₁ w))) 0‖ < (3 / 2 : ℝ) * ‖z₁‖ := by
          have h1 : ‖(ellChartC z₁ (r (Pmap z₁ w))) 0 / z₁ - 1‖ < 1 / 4 := hRbd
          rw [div_sub_one hz₁_ne, norm_div, div_lt_iff₀ hz₁_pos] at h1
          have h2 := norm_add_le ((ellChartC z₁ (r (Pmap z₁ w))) 0 - z₁) z₁
          simp only [sub_add_cancel] at h2; linarith
        have hc1 : ContinuousAt (fun p : ℂ × ℂ => (2 / 3 : ℝ) * ‖p.1‖) (z₁, w) :=
          continuousAt_const.mul (continuous_fst.norm.continuousAt)
        have hc2 : ContinuousAt (fun p : ℂ × ℂ => ‖(ellChartC z₁ (r (Pmap p.1 p.2))) 0‖) (z₁, w) :=
          hdiff_u.continuousAt.norm
        have hc3 : ContinuousAt (fun p : ℂ × ℂ => (3 / 2 : ℝ) * ‖p.1‖) (z₁, w) :=
          continuousAt_const.mul (continuous_fst.norm.continuousAt)
        have hlt1 : {p : ℂ × ℂ | (2 / 3 : ℝ) * ‖p.1‖ < ‖(ellChartC z₁ (r (Pmap p.1 p.2))) 0‖} ∈
            𝓝 (z₁, w) := by
          have hsub := (hc2.sub hc1).preimage_mem_nhds (Ioi_mem_nhds (sub_pos.mpr hlo0))
          exact Filter.mem_of_superset hsub fun p hp => by
            change (0 : ℝ) < ‖(ellChartC z₁ (r (Pmap p.1 p.2))) 0‖ - (2 / 3 : ℝ) * ‖p.1‖ at hp
            exact sub_pos.mp hp
        have hlt2 : {p : ℂ × ℂ | ‖(ellChartC z₁ (r (Pmap p.1 p.2))) 0‖ < (3 / 2 : ℝ) * ‖p.1‖} ∈
            𝓝 (z₁, w) := by
          have hsub := (hc3.sub hc2).preimage_mem_nhds (Ioi_mem_nhds (sub_pos.mpr hhi0))
          exact Filter.mem_of_superset hsub fun p hp => by
            change (0 : ℝ) < (3 / 2 : ℝ) * ‖p.1‖ - ‖(ellChartC z₁ (r (Pmap p.1 p.2))) 0‖ at hp
            exact sub_pos.mp hp
        exact Filter.inter_mem hlt1 hlt2
      filter_upwards [hopen1, hopen2, hopen3] with p hp1 hp2 hp3
      have hp1_ne : p.1 ≠ 0 := norm_pos_iff.mp (by linarith [hp1.1.1])
      let u : ℂ := (ellChartC z₁ (r (Pmap p.1 p.2))) 0
      have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith [hp3.1, norm_pos_iff.mpr hp1_ne])
      have hinv := (ellChartC z₁).left_inv hp2
      rw [ellChartC_eq hz₁_ne] at hinv
      have hEqE1 : ellChart ⟨fun _ => z₁, fun1_ne_zero hz₁_ne⟩ (r (Pmap p.1 p.2)) = fun _ => u := by
        rw [e1_eq_iff]; simp [u, ellChartC_eq hz₁_ne]
      rw [hEqE1, ellChart_symm_apply _ (fun1_ne_zero hu_ne)] at hinv
      have hu_sh : (fun _ : Fin 1 => u) ∈ shell1 (rho1 (fun _ : Fin 1 => p.1)) :=
        ⟨hp3.1, hp3.2⟩
      have hval' : (ellChartC p.1 (r (Pmap p.1 p.2))) 0 = u := by
        rw [ellChartC_eq hp1_ne, ← hinv, ellChart_apply_piY _ _ hu_sh]
      show (ellChartC p.1 (r (Pmap p.1 p.2))) 0 / p.1 = u / p.1
      rw [hval']
    have hfst : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1) (z₁, w) := differentiableAt_fst
    have hinv : DifferentiableAt ℂ (fun p : ℂ × ℂ => (p.1)⁻¹) (z₁, w) :=
      (hasDerivAt_inv hz₁_ne).differentiableAt.comp (z₁, w) hfst
    have hR_diff : DifferentiableAt ℂ (Function.uncurry R) (z₁, w) :=
      (hdiff_u.mul hinv).congr_of_eventuallyEq (by
        filter_upwards [hev_R] with p hp
        rw [hp, div_eq_mul_inv]; rfl)
    have hslit : R z₁ w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hR_re_pos z₁ hz₁K w hw]))
    exact (Complex.hasDerivAt_log hslit).differentiableAt.comp (z₁, w) hR_diff
  · -- Functional equation for `‖z₁‖ = 1` and `‖w‖ < δ`
    intro z₁ w hz₁ hw
    have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hz₁K : z₁ ∈ K_A := ⟨by linarith, by linarith⟩
    let z₁' : ℂ := z₁ / 4 + w ^ 2 / 8
    let w' : ℂ := w / 2
    have hz₁4_norm : ‖z₁ / 4‖ = 1 / 4 := by rw [norm_div, hz₁]; norm_num
    have hw2_le : ‖w ^ 2 / 8‖ < (1 / 1000 : ℝ) := by
      rw [norm_div, norm_pow]; norm_num
      have : ‖w‖ < 1 / 16 := lt_of_lt_of_le hw hδ_le
      nlinarith [norm_nonneg w]
    have hz₁'_norm_lo : (1 / 4 - 1 / 1000 : ℝ) < ‖z₁'‖ := by
      have h := norm_sub_norm_le (z₁ / 4) (-(w ^ 2 / 8))
      simp only [sub_neg_eq_add, norm_neg, hz₁4_norm] at h; linarith
    have hz₁'_norm_hi : ‖z₁'‖ < (1 / 4 + 1 / 1000 : ℝ) := by
      have h := norm_add_le (z₁ / 4) (w ^ 2 / 8)
      rw [hz₁4_norm] at h; linarith
    have hz₁'K : z₁' ∈ K_A := ⟨by linarith, by linarith⟩
    have hz₁'_ne : z₁' ≠ 0 := norm_pos_iff.mp (by linarith)
    have hw'_lt : ‖w'‖ < δ := by
      rw [norm_div]; norm_num; linarith [norm_nonneg w]
    have hP_eq : Pmap z₁ w = Pmap z₁' w' := by
      simp only [Pmap, dif_pos hz₁_ne, dif_pos hz₁'_ne, piX_eq_iff]
      refine ⟨1, (e2_eq_iff _ _).mpr ⟨?_, ?_⟩⟩
      · simp only [gFun_apply_zero, pairE_apply_zero, pairE_apply_one, Int.cast_one]
        have : (2 : ℂ) ^ (-2 * (1 : ℤ)) = (1 / 4 : ℂ) := by norm_num
        rw [this]; dsimp only [z₁']; ring
      · simp only [gFun_apply_one, pairE_apply_one]
        have : (2 : ℂ) ^ (-(1 : ℤ)) = (1 / 2 : ℂ) := by norm_num
        rw [this]; dsimp only [w']; ring
    obtain ⟨hne1, hpi1⟩ := hR_piY z₁ hz₁K w hw
    obtain ⟨hne2, hpi2⟩ := hR_piY z₁' hz₁'K w' hw'_lt
    have hpi_eq : piY ⟨fun _ => z₁ * R z₁ w, hne1⟩ = piY ⟨fun _ => z₁' * R z₁' w', hne2⟩ := by
      rw [hpi1, hpi2, hP_eq]
    obtain ⟨k, hk⟩ := (piY_eq_iff _ _).mp hpi_eq
    have hk0 : (2 : ℂ) ^ (-2 * k) * (z₁ * R z₁ w) = z₁' * R z₁' w' := congrFun hk 0
    have hR1_lo : (3 / 4 : ℝ) < ‖R z₁ w‖ := by
      have := (hunif z₁ hz₁K w hw).2.2
      have h := norm_sub_norm_le (1 : ℂ) (R z₁ w); rw [norm_sub_rev, norm_one] at h; linarith
    have hR1_hi : ‖R z₁ w‖ < (5 / 4 : ℝ) := by
      have := (hunif z₁ hz₁K w hw).2.2
      have h := norm_add_le (R z₁ w - 1) 1; simp only [sub_add_cancel, norm_one] at h; linarith
    have hR2_lo : (3 / 4 : ℝ) < ‖R z₁' w'‖ := by
      have := (hunif z₁' hz₁'K w' hw'_lt).2.2
      have h := norm_sub_norm_le (1 : ℂ) (R z₁' w'); rw [norm_sub_rev, norm_one] at h; linarith
    have hR2_hi : ‖R z₁' w'‖ < (5 / 4 : ℝ) := by
      have := (hunif z₁' hz₁'K w' hw'_lt).2.2
      have h := norm_add_le (R z₁' w' - 1) 1; simp only [sub_add_cancel, norm_one] at h; linarith
    have hk_norm : (2 : ℝ) ^ (-2 * k) * ‖R z₁ w‖ = ‖z₁'‖ * ‖R z₁' w'‖ := by
      have := congrArg (fun c : ℂ => ‖c‖) hk0
      simpa [norm_mul, norm_zpow, hz₁] using this
    have hk_eq : k = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (-2 * k) :=
          one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have hLHS : (3 / 4 : ℝ) < (2 : ℝ) ^ (-2 * k) * ‖R z₁ w‖ := by nlinarith
        have hRHS : ‖z₁'‖ * ‖R z₁' w'‖ < (1 / 2 : ℝ) := by nlinarith
        linarith
      · have hpow : (2 : ℝ) ^ (-2 * k) ≤ (1 / 16 : ℝ) := by
          have h1 : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
            have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
              (show (4 : ℤ) ≤ 2 * k by omega)
            norm_num at h2; exact h2
          rw [show -2 * k = -(2 * k) by ring, zpow_neg, inv_le_comm₀ (by positivity) (by norm_num)]
          norm_num; exact h1
        have hLHS : (2 : ℝ) ^ (-2 * k) * ‖R z₁ w‖ ≤ (5 / 64 : ℝ) := by nlinarith
        have hRHS : (1 / 8 : ℝ) < ‖z₁'‖ * ‖R z₁' w'‖ := by nlinarith
        linarith
    subst hk_eq
    have hpow1 : (2 : ℂ) ^ (-2 * (1 : ℤ)) = (1 / 4 : ℂ) := by norm_num
    rw [hpow1] at hk0
    have hR_eq : R z₁ w = (1 + w ^ 2 / (2 * z₁)) * R z₁' w' := by
      have hz4 : z₁ / 4 ≠ 0 := div_ne_zero hz₁_ne (by norm_num)
      have h1 : (z₁ / 4) * R z₁ w = (z₁ / 4) * ((1 + w ^ 2 / (2 * z₁)) * R z₁' w') := by
        calc
          (z₁ / 4) * R z₁ w = (1 / 4 : ℂ) * (z₁ * R z₁ w) := by ring
          _ = z₁' * R z₁' w' := hk0
          _ = (z₁ / 4) * ((1 + w ^ 2 / (2 * z₁)) * R z₁' w') := by
                dsimp only [z₁']; field_simp [hz₁_ne]; ring
      exact mul_left_cancel₀ hz4 h1
    have hre_fac : 0 < (1 + w ^ 2 / (2 * z₁)).re := by
      have hnorm : ‖w ^ 2 / (2 * z₁)‖ < (1 / 100 : ℝ) := by
        rw [norm_div, norm_pow, norm_mul, hz₁]; norm_num
        have : ‖w‖ < 1 / 16 := lt_of_lt_of_le hw hδ_le
        nlinarith [norm_nonneg w]
      have hre := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) hnorm)).1
      simp only [Complex.add_re, Complex.one_re]; linarith
    have hre_R2 : 0 < (R z₁' w').re := by linarith [hR_re_pos z₁' hz₁'K w' hw'_lt]
    dsimp only [Ψ]
    rw [hR_eq, complex_log_mul_of_re_pos hre_fac hre_R2]

def c2Fun (Ψ : ℂ → ℂ → ℂ) (z₁ : ℂ) (ρ : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2) *
        Ψ z₁ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

lemma c2Fun_const {δ : ℝ} {Ψ : ℂ → ℂ → ℂ}
    (hΨ_diff : ∀ z₁ ∈ annOpen, ∀ w : ℂ, ‖w‖ < δ →
      DifferentiableAt ℂ (Function.uncurry Ψ) (z₁, w))
    {z₁ : ℂ} (hz₁ : z₁ ∈ annOpen) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) δ) (hρ₂ : ρ₂ ∈ Set.Ioo (0 : ℝ) δ) :
    c2Fun Ψ z₁ ρ₁ = c2Fun Ψ z₁ ρ₂ := by
  dsimp only [c2Fun]
  congr 1
  have hg : DifferentiableOn ℂ (fun w : ℂ => (w⁻¹ ^ 2) * Ψ z₁ w)
      {w : ℂ | (0 : ℝ) < ‖w‖ ∧ ‖w‖ < δ} := by
    intro w hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw.1
    have h1 : DifferentiableAt ℂ (fun v : ℂ => v⁻¹ ^ 2) w :=
      (differentiableAt_id.inv hw_ne).pow 2
    have h2 : DifferentiableAt ℂ (fun v : ℂ => Ψ z₁ v) w := by
      have h := (hΨ_diff z₁ hz₁ w hw.2).comp w
        ((differentiableAt_const z₁).prodMk differentiableAt_id)
      exact h
    exact (h1.mul h2).differentiableWithinAt
  exact circle_avg_const le_rfl hg hρ₁ hρ₂

lemma hopf_retract_c2_eq {δ : ℝ} (hδ_pos : 0 < δ) {Ψ : ℂ → ℂ → ℂ}
    (hΨ_zero : ∀ z₁ ∈ annOpen, Ψ z₁ 0 = 0)
    (hΨ_diff : ∀ z₁ ∈ annOpen, ∀ w : ℂ, ‖w‖ < δ →
      DifferentiableAt ℂ (Function.uncurry Ψ) (z₁, w))
    (hfunc : ∀ z₁ w : ℂ, ‖z₁‖ = 1 → ‖w‖ < δ →
      Ψ z₁ w = Complex.log (1 + w ^ 2 / (2 * z₁)) + Ψ (z₁ / 4 + w ^ 2 / 8) (w / 2))
    {z₁ : ℂ} (hz₁ : ‖z₁‖ = 1) :
    z₁ * c2Fun Ψ z₁ (δ / 2) = (1 / 2 : ℂ) + (z₁ / 4) * c2Fun Ψ (z₁ / 4) (δ / 2) := by
  have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hz₁A : z₁ ∈ annOpen := ⟨by linarith, by linarith⟩
  have hz₁4_norm : ‖z₁ / 4‖ = 1 / 4 := by rw [norm_div, hz₁]; norm_num
  have hz₁4A : z₁ / 4 ∈ annOpen := ⟨by linarith, by linarith⟩
  have hΨ_cont : ContinuousOn (Function.uncurry Ψ) (annOpen ×ˢ Metric.ball (0 : ℂ) δ) := by
    intro p hp
    have hlt : ‖p.2‖ < δ := by simpa [Metric.mem_ball] using hp.2
    exact (hΨ_diff p.1 hp.1 p.2 hlt).continuousAt.continuousWithinAt
  have hΨ_diff_z : ∀ w : ℂ, ‖w‖ < δ → DifferentiableOn ℂ (fun z => Ψ z w) annOpen := by
    intro w hw z hz
    have h := (hΨ_diff z hz w hw).comp z
      ((differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const (𝕜 := ℂ) w))
    exact h.differentiableWithinAt
  suffices h : c2Fun Ψ z₁ (δ / 2) = (2 * z₁)⁻¹ + (1 / 4 : ℂ) * c2Fun Ψ (z₁ / 4) (δ / 2) by
    rw [h]; field_simp [hz₁_ne]
  apply eq_of_forall_dist_le
  intro ε hε
  rw [Complex.dist_eq]
  -- Compactness of `S = Metric.sphere (z₁ / 4) (1 / 16)` gives `ρ₀` with `‖Ψ(ξ, v)‖ ≤ ε / 16`
  let S : Set ℂ := Metric.sphere (z₁ / 4) (1 / 16 : ℝ)
  have hS_sub : S ⊆ annOpen := by
    intro ξ hξ
    rw [Metric.mem_sphere, Complex.dist_eq] at hξ
    have hlo : (3 / 16 : ℝ) ≤ ‖ξ‖ := by
      have := norm_sub_norm_le (z₁ / 4) ξ; rw [norm_sub_rev, hz₁4_norm] at this; linarith
    have hhi : ‖ξ‖ ≤ (5 / 16 : ℝ) := by
      have := norm_add_le (ξ - z₁ / 4) (z₁ / 4)
      simp only [sub_add_cancel, hz₁4_norm] at this; linarith
    exact ⟨by linarith, by linarith⟩
  have hS_small : ∃ ρ₀ ∈ Set.Ioo (0 : ℝ) δ,
      ∀ ξ ∈ S, ∀ v : ℂ, ‖v‖ ≤ ρ₀ / 2 → ‖Ψ ξ v‖ ≤ ε / 16 := by
    have hpt : ∀ ξ ∈ S, ∃ η > 0, ∀ ξ' ∈ Metric.ball ξ η, ∀ v ∈ Metric.ball (0 : ℂ) η,
        ‖Ψ ξ' v‖ < ε / 16 := by
      intro ξ hξ
      have hξA : ξ ∈ annOpen := hS_sub hξ
      have hcont := (hΨ_diff ξ hξA 0 (by simpa using hδ_pos)).continuousAt
      have h0 : Function.uncurry Ψ (ξ, (0 : ℂ)) = 0 := hΨ_zero ξ hξA
      have hb : Metric.ball (0 : ℂ) (ε / 16) ∈ 𝓝 (Function.uncurry Ψ (ξ, (0 : ℂ))) := by
        rw [h0]; exact Metric.ball_mem_nhds 0 (by positivity)
      have hnhds : {p : ℂ × ℂ | ‖Function.uncurry Ψ p‖ < ε / 16} ∈ 𝓝 (ξ, (0 : ℂ)) :=
        Filter.mem_of_superset (hcont.preimage_mem_nhds hb) fun p hp => by
          simpa [Metric.mem_ball, dist_zero_right] using hp
      rw [Metric.mem_nhds_iff] at hnhds
      obtain ⟨η, hη_pos, hη⟩ := hnhds
      refine ⟨η, hη_pos, fun ξ' hξ' v hv => ?_⟩
      exact hη (show (ξ', v) ∈ Metric.ball (ξ, (0 : ℂ)) η by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (Metric.mem_ball.mp hξ') (Metric.mem_ball.mp hv))
    choose η hη_pos hη using hpt
    obtain ⟨s, hs⟩ := (isCompact_sphere (z₁ / 4) (1 / 16)).elim_finite_subcover
      (fun x : S => Metric.ball x.1 (η x.1 x.2)) (fun _ => Metric.isOpen_ball)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hη_pos x hx)⟩)
    have hs_ne : s.Nonempty := by
      by_contra hempty
      have hmem : z₁ / 4 + (1 / 16 : ℂ) ∈ S := by
        rw [Metric.mem_sphere, Complex.dist_eq]; simp
      have := hs hmem
      simp [Finset.not_nonempty_iff_eq_empty.mp hempty] at this
    let ηmin := s.inf' hs_ne fun x => η x.1 x.2
    have hηmin : 0 < ηmin := (Finset.lt_inf'_iff hs_ne).mpr fun x _ => hη_pos x.1 x.2
    let ρ₀ := min (δ / 2) ηmin
    have hρ₀_mem : ρ₀ ∈ Set.Ioo (0 : ℝ) δ :=
      ⟨lt_min (half_pos hδ_pos) hηmin, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)⟩
    refine ⟨ρ₀, hρ₀_mem, fun ξ hξ v hv => ?_⟩
    have hmem := hs hξ
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨x, hx_s, hξ_ball⟩ := hmem
    have hη_le : ηmin ≤ η x.1 x.2 := Finset.inf'_le _ hx_s
    have hv_ball : v ∈ Metric.ball (0 : ℂ) (η x.1 x.2) := by
      rw [Metric.mem_ball, dist_zero_right]
      have : ρ₀ ≤ ηmin := min_le_right _ _
      linarith
    exact le_of_lt (hη x.1 x.2 ξ hξ_ball v hv_ball)
  obtain ⟨ρ₀, hρ₀, hΨ_S⟩ := hS_small
  let ρ : ℝ := min ρ₀ (min (Real.sqrt (ε / 2)) (1 / 16))
  have hρ_pos : 0 < ρ :=
    lt_min hρ₀.1 (lt_min (Real.sqrt_pos.mpr (by positivity)) (by norm_num))
  have hρ_lt_δ : ρ < δ := lt_of_le_of_lt (min_le_left _ _) hρ₀.2
  have hρ_le_ρ0 : ρ ≤ ρ₀ := min_le_left _ _
  have hρ_sq_le : ρ ^ 2 ≤ ε / 2 := by
    have h1 : ρ ≤ Real.sqrt (ε / 2) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 := mul_self_le_mul_self (le_of_lt hρ_pos) h1
    rwa [← sq, Real.mul_self_sqrt (by positivity)] at h2
  have hρ_le_16 : ρ ≤ 1 / 16 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hc1 : c2Fun Ψ z₁ (δ / 2) = c2Fun Ψ z₁ ρ :=
    c2Fun_const hΨ_diff hz₁A ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩ ⟨hρ_pos, hρ_lt_δ⟩
  have hc4 : c2Fun Ψ (z₁ / 4) (δ / 2) = c2Fun Ψ (z₁ / 4) (ρ / 2) :=
    c2Fun_const hΨ_diff hz₁4A ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
      ⟨half_pos hρ_pos, lt_trans (half_lt_self hρ_pos) hρ_lt_δ⟩
  let wOf : ℝ → ℂ := fun θ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hwOf_norm : ∀ θ : ℝ, ‖wOf θ‖ = ρ := fun θ => by
    simp [wOf, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
      Complex.norm_exp_ofReal_mul_I]
  have hwOf_ne : ∀ θ : ℝ, wOf θ ≠ 0 :=
    fun θ => norm_pos_iff.mp (by rw [hwOf_norm]; exact hρ_pos)
  have hinv2_mul : ∀ θ : ℝ, (wOf θ)⁻¹ ^ 2 * (wOf θ) ^ 2 = 1 := fun θ => by
    rw [← mul_pow, inv_mul_cancel₀ (hwOf_ne θ), one_pow]
  have hconst_int : ((2 * Real.pi : ℂ)⁻¹) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (wOf θ)⁻¹ ^ 2 * ((wOf θ) ^ 2 / (2 * z₁)) = (2 * z₁)⁻¹ := by
    have hpt : ∀ θ : ℝ, (wOf θ)⁻¹ ^ 2 * ((wOf θ) ^ 2 / (2 * z₁)) = (2 * z₁)⁻¹ := fun θ => by
      rw [div_eq_mul_inv, ← mul_assoc, hinv2_mul θ, one_mul]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const, Complex.real_smul]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast; field_simp [h2pi]; ring
  have hquarter_eq : (1 / 4 : ℂ) * c2Fun Ψ (z₁ / 4) (ρ / 2) =
      ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (wOf θ)⁻¹ ^ 2 * Ψ (z₁ / 4) (wOf θ / 2) := by
    dsimp only [c2Fun]
    rw [← mul_assoc, mul_comm (1 / 4 : ℂ), mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hhalf : ((ρ / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = wOf θ / 2 := by
      dsimp only [wOf]; push_cast; ring
    rw [hhalf]
    have hsq : (1 / 4 : ℂ) * ((wOf θ / 2)⁻¹ ^ 2) = (wOf θ)⁻¹ ^ 2 := by
      have := hwOf_ne θ; field_simp [this]; ring
    rw [← mul_assoc, hsq]
  have hcont_w : Continuous wOf :=
    continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)
  have hcont_inv2 : Continuous (fun θ : ℝ => (wOf θ)⁻¹ ^ 2) :=
    (hcont_w.inv₀ hwOf_ne).pow 2
  have hInt_L : IntervalIntegrable
      (fun θ : ℝ => (wOf θ)⁻¹ ^ 2 * Complex.log (1 + (wOf θ) ^ 2 / (2 * z₁)))
      volume 0 (2 * Real.pi) := by
    refine (hcont_inv2.mul ?_).intervalIntegrable 0 (2 * Real.pi)
    refine ContinuousOn.comp_continuous
      (fun u hu => (Complex.hasDerivAt_log hu).continuousAt.continuousWithinAt)
      (continuous_const.add ((hcont_w.pow 2).div_const (2 * z₁))) fun θ => ?_
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
      have hn : ‖(wOf θ) ^ 2 / (2 * z₁)‖ < 1 / 100 := by
        rw [norm_div, norm_pow, hwOf_norm, norm_mul, hz₁]; norm_num; nlinarith
      have hre := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) hn)).1
      simp only [Complex.add_re, Complex.one_re]; linarith))
  have hInt_shift : IntervalIntegrable
      (fun θ : ℝ => (wOf θ)⁻¹ ^ 2 * Ψ (z₁ / 4 + (wOf θ) ^ 2 / 8) (wOf θ / 2))
      volume 0 (2 * Real.pi) := by
    refine (hcont_inv2.mul ?_).intervalIntegrable 0 (2 * Real.pi)
    refine hΨ_cont.comp_continuous
      ((continuous_const.add ((hcont_w.pow 2).div_const 8)).prodMk (hcont_w.div_const 2))
      fun θ => ⟨?_, ?_⟩
    · have hw2 : ‖(wOf θ) ^ 2 / 8‖ < 1 / 1000 := by
        rw [norm_div, norm_pow, hwOf_norm]; norm_num; nlinarith
      have hlo : (1 / 4 - 1 / 1000 : ℝ) < ‖z₁ / 4 + (wOf θ) ^ 2 / 8‖ := by
        have h := norm_sub_norm_le (z₁ / 4) (-((wOf θ) ^ 2 / 8))
        simp only [sub_neg_eq_add, norm_neg, hz₁4_norm] at h; linarith
      have hhi : ‖z₁ / 4 + (wOf θ) ^ 2 / 8‖ < (1 / 4 + 1 / 1000 : ℝ) := by
        have h := norm_add_le (z₁ / 4) ((wOf θ) ^ 2 / 8); rw [hz₁4_norm] at h; linarith
      dsimp only [Pi.add_apply, Pi.pow_apply]
      exact ⟨by linarith, by linarith⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_div, hwOf_norm]; norm_num; linarith
  have hInt_base : IntervalIntegrable
      (fun θ : ℝ => (wOf θ)⁻¹ ^ 2 * Ψ (z₁ / 4) (wOf θ / 2)) volume 0 (2 * Real.pi) := by
    refine (hcont_inv2.mul ?_).intervalIntegrable 0 (2 * Real.pi)
    refine hΨ_cont.comp_continuous (continuous_const.prodMk (hcont_w.div_const 2)) fun θ =>
      ⟨hz₁4A, by rw [Metric.mem_ball, dist_zero_right, norm_div, hwOf_norm]; norm_num; linarith⟩
  have hInt_const : IntervalIntegrable
      (fun θ : ℝ => (wOf θ)⁻¹ ^ 2 * ((wOf θ) ^ 2 / (2 * z₁))) volume 0 (2 * Real.pi) :=
    (hcont_inv2.mul ((hcont_w.pow 2).div_const _)).intervalIntegrable 0 (2 * Real.pi)
  let errF : ℝ → ℂ := fun θ =>
    (wOf θ)⁻¹ ^ 2 *
      ((Complex.log (1 + (wOf θ) ^ 2 / (2 * z₁)) - (wOf θ) ^ 2 / (2 * z₁)) +
       (Ψ (z₁ / 4 + (wOf θ) ^ 2 / 8) (wOf θ / 2) - Ψ (z₁ / 4) (wOf θ / 2)))
  have hdiff_eq : c2Fun Ψ z₁ (δ / 2) - ((2 * z₁)⁻¹ + (1 / 4 : ℂ) * c2Fun Ψ (z₁ / 4) (δ / 2)) =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (0 : ℝ)..(2 * Real.pi), errF θ := by
    rw [hc1, hc4, hquarter_eq, ← hconst_int]
    have hc2_split : c2Fun Ψ z₁ ρ = ((2 * Real.pi : ℂ)⁻¹) *
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
            (wOf θ)⁻¹ ^ 2 * Complex.log (1 + (wOf θ) ^ 2 / (2 * z₁))) +
         (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (wOf θ)⁻¹ ^ 2 * Ψ (z₁ / 4 + (wOf θ) ^ 2 / 8) (wOf θ / 2))) := by
      dsimp only [c2Fun]
      congr 1
      rw [← intervalIntegral.integral_add hInt_L hInt_shift]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [hfunc z₁ (wOf θ) hz₁ (by rw [hwOf_norm]; exact hρ_lt_δ), mul_add]
    rw [hc2_split]
    have hcomb :
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
            (wOf θ)⁻¹ ^ 2 * Complex.log (1 + (wOf θ) ^ 2 / (2 * z₁))) -
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (wOf θ)⁻¹ ^ 2 * ((wOf θ) ^ 2 / (2 * z₁)))) +
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
            (wOf θ)⁻¹ ^ 2 * Ψ (z₁ / 4 + (wOf θ) ^ 2 / 8) (wOf θ / 2)) -
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (wOf θ)⁻¹ ^ 2 * Ψ (z₁ / 4) (wOf θ / 2))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), errF θ := by
      rw [← intervalIntegral.integral_sub hInt_L hInt_const,
          ← intervalIntegral.integral_sub hInt_shift hInt_base,
          ← intervalIntegral.integral_add (hInt_L.sub hInt_const) (hInt_shift.sub hInt_base)]
      exact intervalIntegral.integral_congr fun θ _ => by dsimp only [errF]; ring
    rw [← hcomb]; ring
  have hpt_bd : ∀ θ : ℝ, ‖errF θ‖ ≤ ε := by
    intro θ
    have hu_norm : ‖(wOf θ) ^ 2 / (2 * z₁)‖ = ρ ^ 2 / 2 := by
      rw [norm_div, norm_pow, hwOf_norm, norm_mul, hz₁]; norm_num
    have hE1 : ‖Complex.log (1 + (wOf θ) ^ 2 / (2 * z₁)) - (wOf θ) ^ 2 / (2 * z₁)‖ ≤
        (1 / 2 : ℝ) * ρ ^ 4 := by
      have hle := norm_log_one_add_sub_self_le (u := (wOf θ) ^ 2 / (2 * z₁))
        (by rw [hu_norm]; nlinarith)
      rw [hu_norm] at hle; linarith
    let h : ℂ := (wOf θ) ^ 2 / 8
    let v : ℂ := wOf θ / 2
    have hh_norm : ‖h‖ = ρ ^ 2 / 8 := by
      dsimp only [h]; rw [norm_div, norm_pow, hwOf_norm]; norm_num
    have hv_norm : ‖v‖ = ρ / 2 := by
      dsimp only [v]; rw [norm_div, hwOf_norm]; norm_num
    have hv_lt : ‖v‖ < δ := by rw [hv_norm]; linarith
    have hcb_sub : Metric.closedBall (z₁ / 4) (1 / 16 : ℝ) ⊆ annOpen := by
      intro ξ hξ
      rw [Metric.mem_closedBall, Complex.dist_eq] at hξ
      have hlo : (3 / 16 : ℝ) ≤ ‖ξ‖ := by
        have := norm_sub_norm_le (z₁ / 4) ξ; rw [norm_sub_rev, hz₁4_norm] at this; linarith
      have hhi : ‖ξ‖ ≤ (5 / 16 : ℝ) := by
        have := norm_add_le (ξ - z₁ / 4) (z₁ / 4)
        simp only [sub_add_cancel, hz₁4_norm] at this; linarith
      exact ⟨by linarith, by linarith⟩
    have hdiff_v := hΨ_diff_z v hv_lt
    have hC1 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (c := z₁ / 4) (R := 1 / 16) (w := z₁ / 4 + h) (f := fun ξ => Ψ ξ v)
      Set.countable_empty
      (by rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, hh_norm]; nlinarith)
      (hdiff_v.continuousOn.mono hcb_sub)
      (fun ξ hξ => hdiff_v.differentiableAt
        (isOpen_annOpen.mem_nhds (hcb_sub (Metric.ball_subset_closedBall hξ.1))))
    have hC2 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (c := z₁ / 4) (R := 1 / 16) (w := z₁ / 4) (f := fun ξ => Ψ ξ v)
      Set.countable_empty
      (Metric.mem_ball_self (by norm_num))
      (hdiff_v.continuousOn.mono hcb_sub)
      (fun ξ hξ => hdiff_v.differentiableAt
        (isOpen_annOpen.mem_nhds (hcb_sub (Metric.ball_subset_closedBall hξ.1))))
    have hsub_C : (2 * (Real.pi : ℂ) * Complex.I) * (Ψ (z₁ / 4 + h) v - Ψ (z₁ / 4) v) =
        ∮ ξ in C(z₁ / 4, 1 / 16), ((ξ - (z₁ / 4 + h))⁻¹ - (ξ - z₁ / 4)⁻¹) * Ψ ξ v := by
      have hint1 : CircleIntegrable (fun ξ => (ξ - (z₁ / 4 + h))⁻¹ • Ψ ξ v) (z₁ / 4) (1 / 16) := by
        refine ContinuousOn.circleIntegrable (by norm_num) ?_
        refine ContinuousOn.smul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
          (hdiff_v.continuousOn.mono (fun ξ hξ => hcb_sub (Metric.sphere_subset_closedBall hξ)))
        intro ξ hξ h0
        dsimp only [Pi.sub_apply, id_eq] at h0
        rw [Metric.mem_sphere, Complex.dist_eq] at hξ
        have : ξ - z₁ / 4 = h := by linear_combination h0
        rw [this, hh_norm] at hξ; nlinarith
      have hint2 : CircleIntegrable (fun ξ => (ξ - z₁ / 4)⁻¹ • Ψ ξ v) (z₁ / 4) (1 / 16) := by
        refine ContinuousOn.circleIntegrable (by norm_num) ?_
        refine ContinuousOn.smul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
          (hdiff_v.continuousOn.mono (fun ξ hξ => hcb_sub (Metric.sphere_subset_closedBall hξ)))
        intro ξ hξ h0
        dsimp only [Pi.sub_apply, id_eq] at h0
        rw [Metric.mem_sphere, Complex.dist_eq] at hξ
        rw [h0, norm_zero] at hξ; norm_num at hξ
      have hsub := congrArg₂ (· - ·) hC1 hC2
      rw [← circleIntegral.integral_sub hint1 hint2] at hsub
      simp only [smul_eq_mul] at hsub
      rw [← mul_sub] at hsub
      refine hsub.symm.trans (circleIntegral.integral_congr (by norm_num) fun ξ _ => ?_)
      ring
    have hcirc_bd : ‖∮ ξ in C(z₁ / 4, 1 / 16),
        ((ξ - (z₁ / 4 + h))⁻¹ - (ξ - z₁ / 4)⁻¹) * Ψ ξ v‖ ≤
        2 * Real.pi * (1 / 16 : ℝ) * (512 * (ρ ^ 2 / 8) * (ε / 16)) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const (by norm_num) fun ξ hξ => ?_
      have hξS : ξ ∈ S := hξ
      rw [Metric.mem_sphere, Complex.dist_eq] at hξ
      have hne1 : ξ - (z₁ / 4 + h) ≠ 0 := by
        intro h0
        have : ξ - z₁ / 4 = h := by linear_combination h0
        rw [this, hh_norm] at hξ; nlinarith
      have hne2 : ξ - z₁ / 4 ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hξ; norm_num at hξ
      have hdiff_inv : (ξ - (z₁ / 4 + h))⁻¹ - (ξ - z₁ / 4)⁻¹ =
          h * ((ξ - (z₁ / 4 + h)) * (ξ - z₁ / 4))⁻¹ := by
        apply mul_right_cancel₀ (mul_ne_zero hne1 hne2)
        rw [sub_mul, inv_mul_cancel_left₀ hne1, mul_assoc,
          inv_mul_cancel₀ (mul_ne_zero hne1 hne2), mul_one, mul_comm (ξ - (z₁ / 4 + h)),
          ← mul_assoc, inv_mul_cancel₀ hne2, one_mul]
        ring
      have hden1 : (1 / 32 : ℝ) ≤ ‖ξ - (z₁ / 4 + h)‖ := by
        have : ξ - (z₁ / 4 + h) = (ξ - z₁ / 4) - h := by ring
        rw [this]
        have := norm_sub_norm_le (ξ - z₁ / 4) h
        rw [hξ, hh_norm] at this; nlinarith
      rw [hdiff_inv, norm_mul, norm_mul, norm_inv, norm_mul, hξ, hh_norm]
      have hinv_bd : (‖ξ - (z₁ / 4 + h)‖ * (1 / 16 : ℝ))⁻¹ ≤ 512 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      have hΨ_bd : ‖Ψ ξ v‖ ≤ ε / 16 := hΨ_S ξ hξS v (by rw [hv_norm]; linarith)
      have h1 : (ρ ^ 2 / 8) * (‖ξ - (z₁ / 4 + h)‖ * (1 / 16 : ℝ))⁻¹ ≤ (ρ ^ 2 / 8) * 512 :=
        mul_le_mul_of_nonneg_left hinv_bd (by positivity)
      have h2 := mul_le_mul h1 hΨ_bd (norm_nonneg _) (by positivity)
      linarith
    have hE2 : ‖Ψ (z₁ / 4 + h) v - Ψ (z₁ / 4) v‖ ≤ (1 / 4 : ℝ) * ρ ^ 2 * ε := by
      have h1 : ‖(2 * (Real.pi : ℂ) * Complex.I) * (Ψ (z₁ / 4 + h) v - Ψ (z₁ / 4) v)‖ =
          (2 * Real.pi) * ‖Ψ (z₁ / 4 + h) v - Ψ (z₁ / 4) v‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
        norm_num
      rw [hsub_C] at h1
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      nlinarith [hcirc_bd]
    dsimp only [errF]
    rw [norm_mul, norm_pow, norm_inv, hwOf_norm]
    have htri := norm_add_le
      (Complex.log (1 + (wOf θ) ^ 2 / (2 * z₁)) - (wOf θ) ^ 2 / (2 * z₁))
      (Ψ (z₁ / 4 + (wOf θ) ^ 2 / 8) (wOf θ / 2) - Ψ (z₁ / 4) (wOf θ / 2))
    have hsum_bd : ‖Complex.log (1 + (wOf θ) ^ 2 / (2 * z₁)) - (wOf θ) ^ 2 / (2 * z₁) +
        (Ψ (z₁ / 4 + (wOf θ) ^ 2 / 8) (wOf θ / 2) - Ψ (z₁ / 4) (wOf θ / 2))‖ ≤
        (1 / 2 : ℝ) * ρ ^ 4 + (1 / 4 : ℝ) * ρ ^ 2 * ε := by
      linarith [hE1, hE2]
    calc
      (ρ⁻¹) ^ 2 * ‖Complex.log (1 + (wOf θ) ^ 2 / (2 * z₁)) - (wOf θ) ^ 2 / (2 * z₁) +
          (Ψ (z₁ / 4 + (wOf θ) ^ 2 / 8) (wOf θ / 2) - Ψ (z₁ / 4) (wOf θ / 2))‖
        ≤ (ρ⁻¹) ^ 2 * ((1 / 2 : ℝ) * ρ ^ 4 + (1 / 4 : ℝ) * ρ ^ 2 * ε) :=
            mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = (1 / 2 : ℝ) * ρ ^ 2 + (1 / 4 : ℝ) * ε := by field_simp [ne_of_gt hρ_pos]
      _ ≤ ε := by linarith [hρ_sq_le]
  rw [hdiff_eq, norm_mul, norm_inv, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hnorm2]
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 2 * Real.pi) (C := ε) fun θ _ => hpt_bd θ
  rw [sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hint_bd
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  calc
    (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), errF θ‖
      ≤ (2 * Real.pi)⁻¹ * (ε * (2 * Real.pi)) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = ε := by field_simp [ne_of_gt h2pi_pos]

lemma hopf_retract_contradiction {δ : ℝ} (hδ_pos : 0 < δ) {Ψ : ℂ → ℂ → ℂ}
    (hΨ_diff : ∀ z₁ ∈ annOpen, ∀ w : ℂ, ‖w‖ < δ →
      DifferentiableAt ℂ (Function.uncurry Ψ) (z₁, w))
    (hc2_eq : ∀ z₁ : ℂ, ‖z₁‖ = 1 →
      z₁ * c2Fun Ψ z₁ (δ / 2) = (1 / 2 : ℂ) + (z₁ / 4) * c2Fun Ψ (z₁ / 4) (δ / 2)) :
    False := by
  have hΨ_cont : ContinuousOn (Function.uncurry Ψ) (annOpen ×ˢ Metric.ball (0 : ℂ) δ) := by
    intro p hp
    have hlt : ‖p.2‖ < δ := by simpa [Metric.mem_ball] using hp.2
    exact (hΨ_diff p.1 hp.1 p.2 hlt).continuousAt.continuousWithinAt
  have hΨ_diff_z : ∀ w : ℂ, ‖w‖ < δ → DifferentiableOn ℂ (fun z => Ψ z w) annOpen := by
    intro w hw z hz
    have h := (hΨ_diff z hz w hw).comp z
      ((differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const (𝕜 := ℂ) w))
    exact h.differentiableWithinAt
  let ρf : ℝ := δ / 2
  have hρf_pos : 0 < ρf := half_pos hδ_pos
  have hρf_lt : ρf < δ := half_lt_self hδ_pos
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hF_int : ∀ r₀ ∈ Set.Ioo (1 / 9 : ℝ) 2,
      Integrable (Function.uncurry fun α θ : ℝ =>
        ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          ((((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2) *
            Ψ ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
              ((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) (μ.prod μ) := by
    intro r₀ hr₀
    have hr₀_pos : 0 < r₀ := lt_trans (by norm_num) hr₀.1
    have hc1 : Continuous (fun p : ℝ × ℝ => (r₀ : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)) :=
      continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).cexp
    have hc2 : Continuous (fun p : ℝ × ℝ => (ρf : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
      continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).cexp
    have hc2_ne : ∀ p : ℝ × ℝ, (ρf : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ≠ 0 := fun p =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρf_pos)) (Complex.exp_ne_zero _)
    have hcΨ : Continuous (fun p : ℝ × ℝ =>
        Ψ ((r₀ : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I))
          ((ρf : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) := by
      refine hΨ_cont.comp_continuous (hc1.prodMk hc2) fun p => ⟨?_, ?_⟩
      · have hn : ‖(r₀ : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)‖ = r₀ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₀_pos),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨by rw [hn]; exact hr₀.1, by rw [hn]; exact hr₀.2⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hρf_pos), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρf_lt
    have hcont : Continuous (Function.uncurry fun α θ : ℝ =>
        ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          ((((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2) *
            Ψ ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
              ((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
      hc1.mul (((hc2.inv₀ hc2_ne).pow 2).mul hcΨ)
    have hK_comp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    have hsub_prod : Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆
        Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    rw [show μ.prod μ = (volume.prod volume).restrict
        (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) from
      Measure.prod_restrict _ _]
    exact (hcont.continuousOn.integrableOn_compact hK_comp).mono_set hsub_prod
  have hfubini : ∀ r₀ ∈ Set.Ioo (1 / 9 : ℝ) 2,
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          c2Fun Ψ ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ρf =
      ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2) *
            ∫ α in (0 : ℝ)..(2 * Real.pi),
              ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
                Ψ ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
                  ((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro r₀ hr₀
    let F2 : ℝ → ℝ → ℂ := fun α θ =>
      ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
        ((((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2) *
          Ψ ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
            ((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    have hswap := MeasureTheory.integral_integral_swap (hF_int r₀ hr₀)
    calc
      ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
            c2Fun Ψ ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ρf
        = ((2 * Real.pi : ℂ)⁻¹) * ∫ α, (∫ θ, F2 α θ ∂μ) ∂μ := by
            rw [intervalIntegral.integral_of_le h2pi_nonneg, ← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
            dsimp only [c2Fun, F2]
            rw [intervalIntegral.integral_of_le h2pi_nonneg, mul_left_comm,
              ← MeasureTheory.integral_const_mul]
      _ = ((2 * Real.pi : ℂ)⁻¹) * ∫ θ, (∫ α, F2 α θ ∂μ) ∂μ := by rw [hswap]
      _ = ((2 * Real.pi : ℂ)⁻¹) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2) *
                ∫ α in (0 : ℝ)..(2 * Real.pi),
                  ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
                    Ψ ((r₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
                      ((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            congr 1
            rw [intervalIntegral.integral_of_le h2pi_nonneg]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
            dsimp only
            rw [intervalIntegral.integral_of_le h2pi_nonneg, ← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
            dsimp only [F2]; ring
  have h4' : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; rfl
  have hEq_int :
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((α : ℂ) * Complex.I) * c2Fun Ψ (Complex.exp ((α : ℂ) * Complex.I)) ρf =
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((1 / 4 : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          c2Fun Ψ ((1 / 4 : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ρf := by
    have h1 := hfubini 1 ⟨by norm_num, by norm_num⟩
    have h4 := hfubini (1 / 4) ⟨by norm_num, by norm_num⟩
    simp only [Complex.ofReal_one, one_mul] at h1
    rw [h4'] at h4
    rw [h1, h4]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 1
    have hw_lt : ‖(ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρf_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρf_lt
    have hg : DifferentiableOn ℂ
        (fun z₁ : ℂ => z₁ * Ψ z₁ ((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) annOpen :=
      differentiableOn_id.mul (hΨ_diff_z _ hw_lt)
    have hc := circle_avg_const (by norm_num : (0 : ℝ) ≤ 1 / 9) hg
      (a := 1) (b := 1 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    simpa [h4'] using hc
  have hInt_rhs : IntervalIntegrable
      (fun α : ℝ => ((1 / 4 : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
        c2Fun Ψ ((1 / 4 : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ρf) volume 0 (2 * Real.pi) := by
    have h1 := (hF_int (1 / 4) ⟨by norm_num, by norm_num⟩).integral_prod_left.const_mul
      ((2 * Real.pi : ℂ)⁻¹)
    have hEq_f : (fun α : ℝ => ((1 / 4 : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          c2Fun Ψ ((1 / 4 : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ρf) =
        fun α : ℝ => ((2 * Real.pi : ℂ)⁻¹) * ∫ θ,
          (((1 / 4 : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
            ((((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2) *
              Ψ (((1 / 4 : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
                ((ρf : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∂μ := by
      funext α
      dsimp only [c2Fun]
      rw [h4', intervalIntegral.integral_of_le h2pi_nonneg, mul_left_comm,
        ← MeasureTheory.integral_const_mul]
    rw [hEq_f]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi_nonneg).mpr h1
  have hDiff_pi :
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((α : ℂ) * Complex.I) * c2Fun Ψ (Complex.exp ((α : ℂ) * Complex.I)) ρf =
      (Real.pi : ℂ) +
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((1 / 4 : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
            c2Fun Ψ ((1 / 4 : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ρf := by
    have h1 : (∫ α in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℂ)) = (Real.pi : ℂ) := by
      rw [intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
    rw [← h1, ← intervalIntegral.integral_add intervalIntegrable_const hInt_rhs]
    refine intervalIntegral.integral_congr fun α _ => ?_
    have hnorm : ‖Complex.exp ((α : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I α
    have heq := hc2_eq (Complex.exp ((α : ℂ) * Complex.I)) hnorm
    simpa [ρf, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using heq
  have hpi0 : (Real.pi : ℂ) = 0 := by
    have := hEq_int.symm.trans hDiff_pi
    linear_combination -this
  exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi0)

lemma not_hasHolomorphicNeighborhoodRetract_iota :
    ¬ OMA.S_mo_464220.HasHolomorphicNeighborhoodRetract 2 1 iota := by
  rintro ⟨U, hU_open, hU_sub, r, hr_mdiff, hr_ret⟩
  obtain ⟨δ, hδ_pos, _, Ψ, hΨ_zero, hΨ_diff, hfunc⟩ :=
    hopf_retract_lift hU_open hU_sub hr_mdiff hr_ret
  exact hopf_retract_contradiction hδ_pos hΨ_diff
    (fun z₁ hz₁ => hopf_retract_c2_eq hδ_pos hΨ_zero hΨ_diff hfunc hz₁)

end

end OMA.P_mo_464220

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464220.main) := fun h =>
  OMA.P_mo_464220.not_hasHolomorphicNeighborhoodRetract_iota
    (h 2 1 OMA.P_mo_464220.HopfX OMA.P_mo_464220.EllY OMA.P_mo_464220.iota
      OMA.P_mo_464220.iota_isClosedEmbedding OMA.P_mo_464220.iota_contMDiff
      OMA.P_mo_464220.mfderiv_iota_injective OMA.P_mo_464220.normalBundleSeqSplits_iota)
