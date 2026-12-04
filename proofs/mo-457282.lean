import OMAStatements.S_mo_457282
import Mathlib

open MeasureTheory Set
open scoped ContDiff

namespace ZetaAux

/-- smooth profile, positive exactly on `(0,1)` -/
noncomputable def Q (y : ℝ) : ℝ := expNegInvGlue y * expNegInvGlue (1 - y)

lemma Q_contDiff : ContDiff ℝ ∞ Q :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma Q_eq_zero {y : ℝ} (hy : y ∉ Ioo (0:ℝ) 1) : Q y = 0 := by
  unfold Q
  rw [mem_Ioo, not_and_or] at hy
  rcases hy with h | h
  · rw [expNegInvGlue.zero_of_nonpos (not_lt.mp h), zero_mul]
  · rw [expNegInvGlue.zero_of_nonpos (by linarith [not_lt.mp h] : 1 - y ≤ 0), mul_zero]

lemma Q_pos {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : 0 < Q y :=
  mul_pos (expNegInvGlue.pos_of_pos hy.1) (expNegInvGlue.pos_of_pos (by linarith [hy.2]))

/-- bump supported in `[a, a + h]` -/
noncomputable def bump (a h : ℝ) (x : ℝ) : ℝ := Q ((x - a) / h)

lemma bump_contDiff (a h : ℝ) : ContDiff ℝ ∞ (bump a h) :=
  Q_contDiff.comp ((contDiff_id.sub contDiff_const).div_const h)

lemma bump_eq_zero {a h x : ℝ} (hh : 0 < h) (hx : x ∉ Icc a (a + h)) : bump a h x = 0 := by
  apply Q_eq_zero
  rintro ⟨h1, h2⟩
  apply hx
  constructor
  · have := (div_pos_iff_of_pos_right hh).mp h1; linarith
  · rw [div_lt_one hh] at h2; linarith

lemma bump_pos {a h x : ℝ} (hh : 0 < h) (hx : x ∈ Ioo a (a + h)) : 0 < bump a h x := by
  apply Q_pos
  constructor
  · exact div_pos (by linarith [hx.1]) hh
  · rw [div_lt_one hh]; linarith [hx.2]

lemma tsupport_bump {a h : ℝ} (hh : 0 < h) : tsupport (bump a h) ⊆ Icc a (a + h) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hc
  exact hx (bump_eq_zero hh hc)

lemma deriv_bump (a h x : ℝ) : deriv (bump a h) x = deriv Q ((x - a) / h) / h := by
  have hQ : HasDerivAt Q (deriv Q ((x - a) / h)) ((x - a) / h) :=
    ((Q_contDiff.differentiable (by simp)) _).hasDerivAt
  have hin : HasDerivAt (fun x => (x - a) / h) (1 / h) x :=
    ((hasDerivAt_id x).sub_const a).div_const h
  have := hQ.comp x hin
  rw [show bump a h = Q ∘ (fun x => (x - a) / h) from rfl, this.deriv]
  ring

/-- integration by parts against a test function supported in `(0,1)` -/
lemma ibp {u φ : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ Ioo (0:ℝ) 1) :
    ∫ x in Ioo (0:ℝ) 1, u x * deriv φ x = -∫ x in Ioo (0:ℝ) 1, deriv u x * φ x := by
  have h0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hsupp h).1)
  have h1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hsupp h).2)
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun x _ => ((hu.differentiable (by simp)) x).hasDerivAt)
    (fun x _ => ((hφ.differentiable (by simp)) x).hasDerivAt)
    ((hu.continuous_deriv (by simp)).intervalIntegrable 0 1)
    ((hφ.continuous_deriv (by simp)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, h0, h1] at key
  simpa using key

lemma sq_sum_of_disjoint {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  by_cases hz : ∀ i ∈ s, f i = 0
  · rw [Finset.sum_eq_zero hz, Finset.sum_eq_zero (fun i hi => by simp [hz i hi])]; simp
  · push Not at hz
    obtain ⟨i0, hi0, hne⟩ := hz
    have h1 : ∑ i ∈ s, f i = f i0 := Finset.sum_eq_single_of_mem i0 hi0 (fun j hj hji => by
      by_contra hc; exact hji (h j hj i0 hi0 hc hne))
    have h2 : ∑ i ∈ s, f i ^ 2 = f i0 ^ 2 := Finset.sum_eq_single_of_mem i0 hi0 (fun j hj hji => by
      by_contra hc; exact hji (h j hj i0 hi0 (fun h0 => hc (by simp [h0])) hne))
    rw [h1, h2]

/-! The pieces. -/

noncomputable def aB (k : ℕ) : ℝ := 1 / 2 + 2 / 2 ^ (k + 3)
noncomputable def hB (k : ℕ) : ℝ := 1 / 2 ^ (k + 3)
noncomputable def ρ (k : ℕ) : ℝ := 1 / 4 ^ (k + 2)

lemma hB_pos (k : ℕ) : 0 < hB k := by unfold hB; positivity
lemma ρ_pos (k : ℕ) : 0 < ρ k := by unfold ρ; positivity

lemma ρ_le (k : ℕ) : ρ k ≤ 1 / 16 := by
  unfold ρ
  have : (16:ℝ) ≤ 4 ^ (k + 2) := by
    calc (16:ℝ) = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

lemma aB_gt (k : ℕ) : 1 / 2 < aB k := by
  unfold aB
  have : (0:ℝ) < 2 / 2 ^ (k + 3) := by positivity
  linarith

lemma aB_hB_le (k : ℕ) : aB k + hB k ≤ 7 / 8 := by
  unfold aB hB
  have : (8:ℝ) ≤ 2 ^ (k + 3) := by
    calc (8:ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (k + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have : 2 / (2:ℝ) ^ (k + 3) + 1 / 2 ^ (k + 3) ≤ 3 / 8 := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

/-- the closed region carrying the `k`-th function -/
def Reg (k : ℕ) : Set ℝ := Icc (aB k) (aB k + hB k) ∪ Icc (ρ k) (ρ k + ρ k)

lemma reg_closed (k : ℕ) : IsClosed (Reg k) := isClosed_Icc.union isClosed_Icc

lemma reg_sub (k : ℕ) {x : ℝ} (hx : x ∈ Reg k) : x ∈ Ioo (0:ℝ) 1 := by
  rcases hx with hx | hx
  · exact ⟨by linarith [aB_gt k, hx.1], by linarith [aB_hB_le k, hx.2]⟩
  · exact ⟨by linarith [ρ_pos k, hx.1], by linarith [ρ_le k, hx.2]⟩

lemma body_unique {j k : ℕ} (hjk : j < k) {x : ℝ} (hj : x ∈ Icc (aB j) (aB j + hB j))
    (hk : x ∈ Icc (aB k) (aB k + hB k)) : False := by
  unfold aB hB at *
  have hP : (0:ℝ) < 2 ^ (j + 3) := by positivity
  have hQ : 2 * (2:ℝ) ^ (j + 3) ≤ 2 ^ (k + 3) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e1 : 2 / (2:ℝ) ^ (j + 3) ≤ x - 1 / 2 := by linarith [hj.1]
  have e2 : x - 1 / 2 ≤ 3 / (2:ℝ) ^ (k + 3) := by
    have h3 : (2:ℝ) / 2 ^ (k + 3) + 1 / 2 ^ (k + 3) = 3 / 2 ^ (k + 3) := by ring
    linarith [hk.2]
  have e3 : 2 / (2:ℝ) ^ (j + 3) ≤ 3 / (2:ℝ) ^ (k + 3) := e1.trans e2
  rw [div_le_div_iff₀ hP (by positivity)] at e3
  linarith

lemma tail_unique {j k : ℕ} (hjk : j < k) {x : ℝ} (hj : x ∈ Icc (ρ j) (ρ j + ρ j))
    (hk : x ∈ Icc (ρ k) (ρ k + ρ k)) : False := by
  unfold ρ at *
  have hP : (0:ℝ) < 4 ^ (j + 2) := by positivity
  have hQ : 4 * (4:ℝ) ^ (j + 2) ≤ 4 ^ (k + 2) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e3 : 1 / (4:ℝ) ^ (j + 2) ≤ 2 / (4:ℝ) ^ (k + 2) := by
    have h3 : (1:ℝ) / 4 ^ (k + 2) + 1 / 4 ^ (k + 2) = 2 / 4 ^ (k + 2) := by ring
    linarith [hj.1, hk.2]
  rw [div_le_div_iff₀ hP (by positivity)] at e3
  linarith

lemma reg_unique {j k : ℕ} {x : ℝ} (hj : x ∈ Reg j) (hk : x ∈ Reg k) : j = k := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rcases hj with hj | hj <;> rcases hk with hk | hk
    · exact body_unique h hj hk
    · linarith [aB_gt j, hj.1, hk.2, ρ_le k]
    · linarith [aB_gt k, hk.1, hj.2, ρ_le j]
    · exact tail_unique h hj hk
  · rcases hj with hj | hj <;> rcases hk with hk | hk
    · exact body_unique h hk hj
    · linarith [aB_gt j, hj.1, hk.2, ρ_le k]
    · linarith [aB_gt k, hk.1, hj.2, ρ_le j]
    · exact tail_unique h hk hj


noncomputable def B (k : ℕ) : ℝ → ℝ := bump (aB k) (hB k)
noncomputable def T (k : ℕ) : ℝ → ℝ := bump (ρ k) (ρ k)

noncomputable def Ein : ℝ := ∫ y, y ^ 2 * deriv Q (y - 1) ^ 2
noncomputable def mass : ℝ := ∫ y, Q (y - 1) ^ 2
noncomputable def β (k : ℕ) : ℝ := ∫ x, x ^ 2 * deriv (B k) x ^ 2
noncomputable def μB (k : ℕ) : ℝ := ∫ x, B k x ^ 2
noncomputable def M (k : ℕ) : ℝ := β k / (ρ k * mass) + 1
noncomputable def U (k : ℕ) : ℝ → ℝ := fun x => B k x + M k * T k x
noncomputable def C0 : ℝ := 2 * Ein / mass + 1

lemma B_contDiff (k : ℕ) : ContDiff ℝ ∞ (B k) := bump_contDiff _ _
lemma T_contDiff (k : ℕ) : ContDiff ℝ ∞ (T k) := bump_contDiff _ _
lemma U_contDiff (k : ℕ) : ContDiff ℝ ∞ (U k) :=
  (B_contDiff k).add (contDiff_const.mul (T_contDiff k))

lemma B_ne {k : ℕ} {x : ℝ} (h : B k x ≠ 0) : x ∈ Icc (aB k) (aB k + hB k) := by
  by_contra hc; exact h (bump_eq_zero (hB_pos k) hc)

lemma T_ne {k : ℕ} {x : ℝ} (h : T k x ≠ 0) : x ∈ Icc (ρ k) (ρ k + ρ k) := by
  by_contra hc; exact h (bump_eq_zero (ρ_pos k) hc)

lemma dB_ne {k : ℕ} {x : ℝ} (h : deriv (B k) x ≠ 0) : x ∈ Icc (aB k) (aB k + hB k) :=
  tsupport_bump (hB_pos k) (support_deriv_subset h)

lemma dT_ne {k : ℕ} {x : ℝ} (h : deriv (T k) x ≠ 0) : x ∈ Icc (ρ k) (ρ k + ρ k) :=
  tsupport_bump (ρ_pos k) (support_deriv_subset h)

lemma body_tail {j k : ℕ} {x : ℝ} (h1 : x ∈ Icc (aB j) (aB j + hB j))
    (h2 : x ∈ Icc (ρ k) (ρ k + ρ k)) : False := by
  linarith [aB_gt j, h1.1, h2.2, ρ_le k]

lemma U_ne {k : ℕ} {x : ℝ} (h : U k x ≠ 0) : x ∈ Reg k := by
  by_cases hB : B k x = 0
  · have : T k x ≠ 0 := by intro hT; apply h; simp [U, hB, hT]
    exact Or.inr (T_ne this)
  · exact Or.inl (B_ne hB)

lemma tsupport_U (k : ℕ) : tsupport (U k) ⊆ Reg k :=
  closure_minimal (fun _ hx => U_ne hx) (reg_closed k)

lemma dU_ne {k : ℕ} {x : ℝ} (h : deriv (U k) x ≠ 0) : x ∈ Reg k :=
  tsupport_U k (support_deriv_subset h)

lemma deriv_U (k : ℕ) (x : ℝ) : deriv (U k) x = deriv (B k) x + M k * deriv (T k) x := by
  have hB : HasDerivAt (B k) (deriv (B k) x) x :=
    (((B_contDiff k).differentiable (by simp)) x).hasDerivAt
  have hT : HasDerivAt (T k) (deriv (T k) x) x :=
    (((T_contDiff k).differentiable (by simp)) x).hasDerivAt
  exact (hB.add (hT.const_mul (M k))).deriv

lemma BT_zero (k : ℕ) (x : ℝ) : B k x * T k x = 0 := by
  by_contra h
  rcases mul_ne_zero_iff.mp h with ⟨h1, h2⟩
  exact body_tail (B_ne h1) (T_ne h2)

lemma dBT_zero (k : ℕ) (x : ℝ) : deriv (B k) x * deriv (T k) x = 0 := by
  by_contra h
  rcases mul_ne_zero_iff.mp h with ⟨h1, h2⟩
  exact body_tail (dB_ne h1) (dT_ne h2)

lemma integrable_of_vanish {F : ℝ → ℝ} (hF : Continuous F) (h : ∀ x, x ∉ Icc (0:ℝ) 1 → F x = 0) :
    Integrable F :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc h)

lemma out_reg {k : ℕ} {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : x ∉ Reg k :=
  fun h => hx (Ioo_subset_Icc_self (reg_sub k h))

lemma B_cont (k : ℕ) : Continuous (B k) := (B_contDiff k).continuous
lemma T_cont (k : ℕ) : Continuous (T k) := (T_contDiff k).continuous
lemma dB_cont (k : ℕ) : Continuous (deriv (B k)) := (B_contDiff k).continuous_deriv (by simp)
lemma dT_cont (k : ℕ) : Continuous (deriv (T k)) := (T_contDiff k).continuous_deriv (by simp)

lemma B_out {k : ℕ} {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : B k x = 0 := by
  by_contra h; exact out_reg hx (Or.inl (B_ne h))
lemma T_out {k : ℕ} {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : T k x = 0 := by
  by_contra h; exact out_reg hx (Or.inr (T_ne h))
lemma dB_out {k : ℕ} {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : deriv (B k) x = 0 := by
  by_contra h; exact out_reg hx (Or.inl (dB_ne h))
lemma dT_out {k : ℕ} {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : deriv (T k) x = 0 := by
  by_contra h; exact out_reg hx (Or.inr (dT_ne h))

/-! scaling of the tails -/

lemma T_eq (k : ℕ) (x : ℝ) : T k x = Q (x / ρ k - 1) := by
  unfold T bump; congr 1; field_simp [(ρ_pos k).ne']

lemma dT_eq (k : ℕ) (x : ℝ) : deriv (T k) x = deriv Q (x / ρ k - 1) / ρ k := by
  unfold T; rw [deriv_bump]; congr 2; field_simp [(ρ_pos k).ne']

lemma T_mass (k : ℕ) : ∫ x, T k x ^ 2 = ρ k * mass := by
  have := Measure.integral_comp_div (fun y => Q (y - 1) ^ 2) (ρ k)
  simp only [T_eq]
  rw [this, abs_of_pos (ρ_pos k), smul_eq_mul, mass]

lemma T_energy (k : ℕ) : ∫ x, x ^ 2 * deriv (T k) x ^ 2 = ρ k * Ein := by
  have := Measure.integral_comp_div (fun y => y ^ 2 * deriv Q (y - 1) ^ 2) (ρ k)
  have hfun : (fun x => x ^ 2 * deriv (T k) x ^ 2) =
      fun x => (x / ρ k) ^ 2 * deriv Q (x / ρ k - 1) ^ 2 := by
    funext x; rw [dT_eq]; field_simp [(ρ_pos k).ne']
  rw [hfun, this, abs_of_pos (ρ_pos k), smul_eq_mul, Ein]

lemma mass_pos : 0 < mass := by
  have hc : Continuous fun y => Q (y - 1) ^ 2 :=
    (Q_contDiff.continuous.comp (continuous_id.sub continuous_const)).pow 2
  have hint : Integrable fun y => Q (y - 1) ^ 2 := by
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_Icc (a := (1:ℝ)) (b := 2))
    intro y hy
    rw [Q_eq_zero]; · simp
    rintro ⟨h1, h2⟩; exact hy ⟨by linarith, by linarith⟩
  unfold mass
  rw [integral_pos_iff_support_of_nonneg (fun y => sq_nonneg _) hint]
  have hsub : Ioo (1:ℝ) 2 ⊆ Function.support fun y => Q (y - 1) ^ 2 := by
    intro y hy
    have := Q_pos (y := y - 1) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp only [Function.mem_support]; positivity
  have : volume (Ioo (1:ℝ) 2) = 1 := by simp [Real.volume_Ioo]; norm_num
  calc (0 : ENNReal) < 1 := by norm_num
    _ = volume (Ioo (1:ℝ) 2) := this.symm
    _ ≤ _ := measure_mono hsub

lemma Ein_nonneg : 0 ≤ Ein := integral_nonneg (fun y => by positivity)

lemma C0_pos : 0 < C0 := by
  unfold C0; have := mass_pos; have := Ein_nonneg; positivity


lemma U_sq (k : ℕ) (x : ℝ) : U k x ^ 2 = B k x ^ 2 + M k ^ 2 * T k x ^ 2 := by
  have h := BT_zero k x
  calc U k x ^ 2 = B k x ^ 2 + 2 * M k * (B k x * T k x) + M k ^ 2 * T k x ^ 2 := by
        simp only [U]; ring
    _ = _ := by rw [h]; ring

lemma dU_sq (k : ℕ) (x : ℝ) : x ^ 2 * deriv (U k) x ^ 2 =
    x ^ 2 * deriv (B k) x ^ 2 + M k ^ 2 * (x ^ 2 * deriv (T k) x ^ 2) := by
  have h := dBT_zero k x
  rw [deriv_U]
  calc x ^ 2 * (deriv (B k) x + M k * deriv (T k) x) ^ 2
      = x ^ 2 * deriv (B k) x ^ 2 + 2 * M k * x ^ 2 * (deriv (B k) x * deriv (T k) x)
        + M k ^ 2 * (x ^ 2 * deriv (T k) x ^ 2) := by ring
    _ = _ := by rw [h]; ring

lemma iB2 (k : ℕ) : Integrable (fun x => B k x ^ 2) :=
  integrable_of_vanish ((B_cont k).pow 2) (fun x hx => by simp [B_out hx])
lemma iT2 (k : ℕ) : Integrable (fun x => T k x ^ 2) :=
  integrable_of_vanish ((T_cont k).pow 2) (fun x hx => by simp [T_out hx])
lemma idB2 (k : ℕ) : Integrable (fun x => x ^ 2 * deriv (B k) x ^ 2) :=
  integrable_of_vanish ((continuous_pow 2).mul ((dB_cont k).pow 2)) (fun x hx => by simp [dB_out hx])
lemma idT2 (k : ℕ) : Integrable (fun x => x ^ 2 * deriv (T k) x ^ 2) :=
  integrable_of_vanish ((continuous_pow 2).mul ((dT_cont k).pow 2)) (fun x hx => by simp [dT_out hx])

lemma U_energy (k : ℕ) : ∫ x, x ^ 2 * deriv (U k) x ^ 2 = β k + M k ^ 2 * (ρ k * Ein) := by
  simp_rw [dU_sq]
  rw [integral_add (idB2 k) ((idT2 k).const_mul _), integral_const_mul, T_energy]
  rfl

lemma U_mass (k : ℕ) : ∫ x, U k x ^ 2 = μB k + M k ^ 2 * (ρ k * mass) := by
  simp_rw [U_sq]
  rw [integral_add (iB2 k) ((iT2 k).const_mul _), integral_const_mul, T_mass]
  rfl

lemma U_ineq (k : ℕ) : ∫ x, x ^ 2 * deriv (U k) x ^ 2 ≤ C0 * ∫ x, U k x ^ 2 := by
  rw [U_energy, U_mass]
  have hm := mass_pos
  have hE := Ein_nonneg
  have hρ := ρ_pos k
  have hβ : 0 ≤ β k := integral_nonneg (fun x => by positivity)
  have hμ : 0 ≤ μB k := integral_nonneg (fun x => by positivity)
  have hq : 0 ≤ β k / (ρ k * mass) := by positivity
  have hM1 : 1 ≤ M k := by unfold M; linarith
  have hMm : β k ≤ M k * (ρ k * mass) := by
    unfold M; rw [add_mul, div_mul_cancel₀ _ (by positivity)]; nlinarith [mul_pos hρ hm]
  have h1 : M k * (ρ k * mass) ≤ M k ^ 2 * (ρ k * mass) := by
    have : M k ≤ M k ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hC : C0 * mass = 2 * Ein + mass := by unfold C0; field_simp
  have h2 : C0 * (μB k + M k ^ 2 * (ρ k * mass)) =
      C0 * μB k + 2 * (M k ^ 2 * (ρ k * Ein)) + M k ^ 2 * (ρ k * mass) := by
    have : C0 * (M k ^ 2 * (ρ k * mass)) = M k ^ 2 * ρ k * (C0 * mass) := by ring
    rw [mul_add, this, hC]; ring
  have h3 : 0 ≤ C0 * μB k := mul_nonneg C0_pos.le hμ
  have hX : 0 ≤ M k ^ 2 * (ρ k * Ein) := by positivity
  rw [h2]; linarith

lemma U_zero_out {k : ℕ} {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) : U k x = 0 := by
  by_contra h; exact hx (reg_sub k (U_ne h))

lemma dU_zero_out {k : ℕ} {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) : deriv (U k) x = 0 := by
  by_contra h; exact hx (reg_sub k (dU_ne h))

lemma U_ineq_set (k : ℕ) :
    ∫ x in Ioo (0:ℝ) 1, x ^ 2 * deriv (U k) x ^ 2 ≤ C0 * ∫ x in Ioo (0:ℝ) 1, U k x ^ 2 := by
  have e1 : ∫ x in Ioo (0:ℝ) 1, x ^ 2 * deriv (U k) x ^ 2 = ∫ x, x ^ 2 * deriv (U k) x ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [dU_zero_out hx])
  have e2 : ∫ x in Ioo (0:ℝ) 1, U k x ^ 2 = ∫ x, U k x ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [U_zero_out hx])
  rw [e1, e2]; exact U_ineq k

lemma U_cont (k : ℕ) : Continuous (U k) := (U_contDiff k).continuous
lemma dU_cont (k : ℕ) : Continuous (deriv (U k)) := (U_contDiff k).continuous_deriv (by simp)

lemma iU2 (k : ℕ) : Integrable (fun x => U k x ^ 2) :=
  integrable_of_vanish ((U_cont k).pow 2)
    (fun x hx => by simp [U_zero_out (fun h => hx (Ioo_subset_Icc_self h))])
lemma idU2 (k : ℕ) : Integrable (fun x => x ^ 2 * deriv (U k) x ^ 2) :=
  integrable_of_vanish ((continuous_pow 2).mul ((dU_cont k).pow 2))
    (fun x hx => by simp [dU_zero_out (fun h => hx (Ioo_subset_Icc_self h))])

lemma u_contDiff (s : Finset ℕ) (c : ℕ → ℝ) : ContDiff ℝ ∞ (fun x => ∑ i ∈ s, c i * U i x) :=
  ContDiff.sum (fun i _ => contDiff_const.mul (U_contDiff i))

lemma deriv_u (s : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) :
    deriv (fun x => ∑ i ∈ s, c i * U i x) x = ∑ i ∈ s, c i * deriv (U i) x := by
  have := HasDerivAt.fun_sum (u := s) (A := fun i y => c i * U i y)
    (A' := fun i => c i * deriv (U i) x) (x := x)
    (fun i _ => ((((U_contDiff i).differentiable (by simp)) x).hasDerivAt).const_mul (c i))
  exact this.deriv

lemma u_sq (s : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (∑ i ∈ s, c i * U i x) ^ 2 = ∑ i ∈ s, c i ^ 2 * U i x ^ 2 := by
  rw [sq_sum_of_disjoint]
  · simp only [mul_pow]
  · intro i _ j _ hi hj
    exact reg_unique (U_ne (right_ne_zero_of_mul hi)) (U_ne (right_ne_zero_of_mul hj))

lemma du_sq (s : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) :
    x ^ 2 * (∑ i ∈ s, c i * deriv (U i) x) ^ 2 =
      ∑ i ∈ s, c i ^ 2 * (x ^ 2 * deriv (U i) x ^ 2) := by
  rw [sq_sum_of_disjoint, Finset.mul_sum]
  · exact Finset.sum_congr rfl (fun i _ => by ring)
  · intro i _ j _ hi hj
    exact reg_unique (dU_ne (right_ne_zero_of_mul hi)) (dU_ne (right_ne_zero_of_mul hj))

lemma u_ineq (s : Finset ℕ) (c : ℕ → ℝ) :
    ∫ x in Ioo (0:ℝ) 1, x ^ 2 * deriv (fun x => ∑ i ∈ s, c i * U i x) x ^ 2 ≤
      C0 * ∫ x in Ioo (0:ℝ) 1, (∑ i ∈ s, c i * U i x) ^ 2 := by
  simp_rw [deriv_u, du_sq, u_sq]
  rw [integral_finsetSum _ (fun i _ => ((idU2 i).const_mul _).integrableOn),
    integral_finsetSum _ (fun i _ => ((iU2 i).const_mul _).integrableOn), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_const_mul, integral_const_mul]
  calc c i ^ 2 * ∫ x in Ioo (0:ℝ) 1, x ^ 2 * deriv (U i) x ^ 2
      ≤ c i ^ 2 * (C0 * ∫ x in Ioo (0:ℝ) 1, U i x ^ 2) :=
        mul_le_mul_of_nonneg_left (U_ineq_set i) (sq_nonneg _)
    _ = C0 * (c i ^ 2 * ∫ x in Ioo (0:ℝ) 1, U i x ^ 2) := by ring

lemma u_inH (s : Finset ℕ) (c : ℕ → ℝ) :
    OMA.S_mo_457282.InH (fun x => ∑ i ∈ s, c i * U i x)
      (deriv (fun x => ∑ i ∈ s, c i * U i x)) := by
  have hu := u_contDiff s c
  have hcu : Continuous (fun x => ∑ i ∈ s, c i * U i x) := hu.continuous
  have hcd : Continuous (deriv (fun x => ∑ i ∈ s, c i * U i x)) := hu.continuous_deriv (by simp)
  refine ⟨hcu.locallyIntegrable.locallyIntegrableOn _, hcd.locallyIntegrable.locallyIntegrableOn _,
    fun φ hφ _ hsupp => ibp hu hφ hsupp, ?_, ?_⟩
  · exact (((continuous_pow 2).mul (hcd.pow 2)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact ((hcu.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self

lemma hypW : ∀ u ∈ Submodule.span ℝ (Set.range U), ∃ v, OMA.S_mo_457282.InH u v ∧
    ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * v x ^ 2 ≤ C0 * ∫ x in Ioo (0 : ℝ) 1, u x ^ 2 := by
  intro u hu
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
  have hEq : (c.sum fun i a => a • U i) = fun x => ∑ i ∈ c.support, c i * U i x := by
    funext x; simp [Finsupp.sum, Finset.sum_apply]
  rw [hEq]
  exact ⟨_, u_inH c.support c, u_ineq c.support c⟩

lemma indep (N : ℕ) (c : Fin (N + 1) → ℝ) (hc : c ≠ 0)
    (hae : ∀ᵐ x ∂(volume.restrict (Ioo (1 / 2 : ℝ) 1)), ∑ i, c i * U i x = 0) : False := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hc
  have hsub : Ioo (aB i0) (aB i0 + hB i0) ⊆ Ioo (1 / 2 : ℝ) 1 := fun x hx =>
    ⟨by linarith [aB_gt i0, hx.1], by linarith [aB_hB_le i0, hx.2]⟩
  have hae' : ∀ᵐ x ∂(volume.restrict (Ioo (aB i0) (aB i0 + hB i0))), ∑ i, c i * U i x = 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub hae
  have hmem : ∀ᵐ x ∂(volume.restrict (Ioo (aB i0) (aB i0 + hB i0))),
      x ∈ Ioo (aB i0) (aB i0 + hB i0) := ae_restrict_mem measurableSet_Ioo
  have hne : volume.restrict (Ioo (aB i0) (aB i0 + hB i0)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simp [hB_pos i0]
  have := ae_neBot.2 hne
  obtain ⟨x, hxI, hx0⟩ := (hmem.and hae').exists
  have hreg : x ∈ Reg i0 := Or.inl (Ioo_subset_Icc_self hxI)
  have hsum : ∑ i, c i * U i x = c i0 * U i0 x := by
    apply Finset.sum_eq_single_of_mem i0 (Finset.mem_univ _)
    intro j _ hj
    have : U j x = 0 := by
      by_contra h
      exact hj (Fin.ext (reg_unique (U_ne h) hreg))
    simp [this]
  have hT : T i0 x = 0 :=
    bump_eq_zero (ρ_pos i0) (fun h => body_tail (Ioo_subset_Icc_self hxI) h)
  have hBpos : 0 < B i0 x := bump_pos (hB_pos i0) hxI
  rw [hsum] at hx0
  simp only [U, hT, mul_zero, add_zero] at hx0
  rcases mul_eq_zero.mp hx0 with h | h
  · exact hi0 h
  · linarith

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457282.main) := by
  intro H
  obtain ⟨N, hN⟩ := H ZetaAux.C0 ZetaAux.C0_pos (Submodule.span ℝ (Set.range ZetaAux.U))
    ZetaAux.hypW (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc, hae⟩ := hN (fun i => ZetaAux.U i) (fun i => Submodule.subset_span ⟨i, rfl⟩)
  exact ZetaAux.indep N c hc hae
