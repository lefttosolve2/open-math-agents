import OMAStatements.S_mo_450690
import Mathlib

open OMA.S_mo_450690 MeasureTheory

-- Counterexample: one state of cost 0 and K^2 states of cost w (m = 1), with lam = K = 10^12.
-- Then Hq <= 24 (the Gibbs measure is concentrated on the cheap state for most w), while
-- Ha >= log (integral of Z) >= log (K / 2) > 24.

noncomputable def OMA.cA (N : ℕ) : Fin (N + 1) → Fin 1 → ℝ := fun x _ => if x = 0 then 0 else 1

theorem OMA.aux_Jnn (N : ℕ) (x : Fin (N + 1)) (w : Fin 1 → ℝ) (hw : w ∈ cube 1) :
    0 ≤ J (OMA.cA N) x w := by
  have hw0 : 0 ≤ w 0 := hw.1 0
  simp only [J, Fin.sum_univ_one, OMA.cA]
  split_ifs
  · simp
  · simpa using hw0

theorem OMA.aux_sum (N : ℕ) (w : Fin 1 → ℝ) (F : ℝ → ℝ) :
    ∑ x : Fin (N + 1), F (J (OMA.cA N) x w) = F 0 + N * F (w 0) := by
  have h0 : J (OMA.cA N) 0 w = 0 := by
    simp only [J, Fin.sum_univ_one, OMA.cA]
    simp
  have hs : ∀ i : Fin N, J (OMA.cA N) i.succ w = w 0 := by
    intro i
    simp only [J, Fin.sum_univ_one, OMA.cA]
    simp [Fin.succ_ne_zero]
  rw [Fin.sum_univ_succ, h0]
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem OMA.aux_Z (N : ℕ) (L : ℝ) (w : Fin 1 → ℝ) :
    Z (OMA.cA N) L w = 1 + N * Real.exp (-L * w 0) := by
  have h := OMA.aux_sum N w (fun j => Real.exp (-L * j))
  rw [mul_zero, Real.exp_zero] at h
  exact h

theorem OMA.aux_T (N : ℕ) (L : ℝ) (w : Fin 1 → ℝ) (D : ℝ) (hD : 0 < D) :
    ∑ x : Fin (N + 1), Real.exp (-L * J (OMA.cA N) x w) / D *
        Real.log (Real.exp (-L * J (OMA.cA N) x w) / D) =
      -((1 + N * Real.exp (-L * w 0)) / D * Real.log D +
        L * w 0 * (N * Real.exp (-L * w 0)) / D) := by
  rw [OMA.aux_sum N w (fun j => Real.exp (-L * j) / D * Real.log (Real.exp (-L * j) / D)),
    mul_zero, Real.exp_zero, Real.log_div one_ne_zero hD.ne',
    Real.log_div (Real.exp_ne_zero _) hD.ne', Real.log_one, Real.log_exp]
  field_simp
  ring

theorem OMA.aux_hq (N : ℕ) (L : ℝ) (w : Fin 1 → ℝ) :
    ∑ x, gibbs (OMA.cA N) L x w * Real.log (gibbs (OMA.cA N) L x w) =
      -(Real.log (1 + N * Real.exp (-L * w 0)) +
        L * w 0 * (N * Real.exp (-L * w 0)) / (1 + N * Real.exp (-L * w 0))) := by
  have hpos : (0 : ℝ) < 1 + N * Real.exp (-L * w 0) := by positivity
  have hT := OMA.aux_T N L w (1 + N * Real.exp (-L * w 0)) hpos
  rw [div_self hpos.ne', one_mul] at hT
  simp only [gibbs, OMA.aux_Z]
  exact hT

theorem OMA.aux_ha (N : ℕ) (L C : ℝ) (hCdef : (∫ v in cube 1, Z (OMA.cA N) L v) = C)
    (hC : 0 < C) (w : Fin 1 → ℝ) :
    ∑ x, gibbs (OMA.cA N) L x w * nu (OMA.cA N) L w *
        Real.log (gibbs (OMA.cA N) L x w * nu (OMA.cA N) L w) =
      -((1 + N * Real.exp (-L * w 0)) / C * Real.log C +
        L * w 0 * (N * Real.exp (-L * w 0)) / C) := by
  have hne : Z (OMA.cA N) L w ≠ 0 := by
    rw [OMA.aux_Z]
    positivity
  have e : ∀ x, gibbs (OMA.cA N) L x w * nu (OMA.cA N) L w =
      Real.exp (-L * J (OMA.cA N) x w) / C := by
    intro x
    simp only [gibbs, nu, hCdef]
    exact div_mul_div_cancel₀ hne
  simp only [e]
  exact OMA.aux_T N L w C hC

theorem OMA.aux_R1 (K L t : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    Real.log (1 + K ^ 2 * Real.exp (-L * t)) +
      L * t * (K ^ 2 * Real.exp (-L * t)) / (1 + K ^ 2 * Real.exp (-L * t)) ≤
      6 * K * Real.exp (-(L / 4) * t) := by
  have hs0 : 0 < Real.exp (-(L / 4) * t) := Real.exp_pos _
  have hq : Real.exp (-L * t) = Real.exp (-(L / 4) * t) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hLt : 0 ≤ L * t := mul_nonneg hL ht
  have hs1 : Real.exp (-(L / 4) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hxs : L / 4 * t * Real.exp (-(L / 4) * t) ≤ 1 := by
    have h1 := Real.add_one_le_exp (L / 4 * t)
    have h2 : Real.exp (L / 4 * t) * Real.exp (-(L / 4) * t) = 1 := by
      rw [← Real.exp_add, show L / 4 * t + -(L / 4) * t = 0 by ring, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : L / 4 * t ≤ Real.exp (L / 4 * t)) hs0.le]
  rw [hq]
  generalize Real.exp (-(L / 4) * t) = s at hs0 hs1 hxs ⊢
  have e : K ^ 2 * s ^ 4 = (K * s ^ 2) ^ 2 := by ring
  rw [e]
  have hr : 0 ≤ K * s ^ 2 := by positivity
  have hKs : 0 ≤ K * s := mul_nonneg hK hs0.le
  generalize hrdef : K * s ^ 2 = r at hr ⊢
  have ha : Real.log (1 + r ^ 2) ≤ 2 * r := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have h1 := Real.add_one_le_exp r
    have h2 : Real.exp (2 * r) = Real.exp r * Real.exp r := by
      rw [← Real.exp_add, two_mul]
    rw [h2]
    nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ r + 1) h1]
  have hb : r ^ 2 / (1 + r ^ 2) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hr (by nlinarith [sq_nonneg (r - 1)] : (0 : ℝ) ≤ r ^ 2 - r + 1)]
  have hc : L * t * r ^ 2 / (1 + r ^ 2) ≤ L * t * r := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hb hLt
  have hd : L * t * r ≤ 4 * K * s := by
    rw [← hrdef]
    nlinarith [mul_le_mul_of_nonneg_left hxs hKs]
  have he : 2 * r ≤ 2 * K * s := by
    rw [← hrdef]
    nlinarith [mul_le_mul_of_nonneg_left hs1 hKs]
  linarith

theorem OMA.aux_mono (f g : (Fin 1 → ℝ) → ℝ) (hf : ∀ w ∈ cube 1, 0 ≤ f w) (hg : Continuous g)
    (hfg : ∀ w ∈ cube 1, f w ≤ g w) : (∫ w in cube 1, f w) ≤ ∫ w in cube 1, g w := by
  have hm : MeasurableSet (cube 1) := measurableSet_Icc
  have hi : IntegrableOn g (cube 1) := hg.integrableOn_Icc
  exact MeasureTheory.integral_mono_of_nonneg (MeasureTheory.ae_restrict_of_forall_mem hm hf) hi
    (MeasureTheory.ae_restrict_of_forall_mem hm hfg)

theorem OMA.aux_int (c : ℝ) (hc : c ≠ 0) :
    c * (∫ w in cube 1, Real.exp (-c * w 0)) = 1 - Real.exp (-c) := by
  have h1 := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (fun t : ℝ => Real.exp (-c * t))
    (Set.Icc 0 1)
  have h3 : ∀ w : Fin 1 → ℝ, (MeasurableEquiv.funUnique (Fin 1) ℝ) w = w 0 := fun w =>
    congrArg w (Subsingleton.elim _ _)
  have h2 : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1) = cube 1 := by
    ext w
    have h3' := h3 w
    constructor
    · intro hw
      have hw' : 0 ≤ w 0 ∧ w 0 ≤ 1 := by
        rw [← h3']
        exact hw
      show w ∈ Set.Icc (0 : Fin 1 → ℝ) 1
      exact ⟨fun i => by have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hw'.1,
        fun i => by have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hw'.2⟩
    · intro hw
      show (MeasurableEquiv.funUnique (Fin 1) ℝ) w ∈ Set.Icc (0 : ℝ) 1
      rw [h3']
      exact ⟨hw.1 0, hw.2 0⟩
  rw [h2] at h1
  simp only [h3] at h1
  have h1' : (∫ w in cube 1, Real.exp (-c * w 0)) =
      ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (-c * y) := by
    convert h1
  rw [h1', MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (neg_ne_zero.2 hc), integral_exp]
  simp only [smul_eq_mul, mul_one, mul_zero, Real.exp_zero, inv_neg]
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination (1 - Real.exp (-c)) * hcc

theorem OMA.aux_HqB (N : ℕ) (K : ℝ) (hN : (N : ℝ) = K ^ 2) (hK : 1 ≤ K) :
    Hq (OMA.cA N) K ≤ 24 := by
  have hK0 : 0 < K := by linarith
  have h1 : Hq (OMA.cA N) K = ∫ w in cube 1, (Real.log (1 + K ^ 2 * Real.exp (-K * w 0)) +
      K * w 0 * (K ^ 2 * Real.exp (-K * w 0)) / (1 + K ^ 2 * Real.exp (-K * w 0))) := by
    unfold Hq
    simp only [OMA.aux_hq, hN]
    rw [MeasureTheory.integral_neg, neg_neg]
  have h2 : (∫ w in cube 1, (Real.log (1 + K ^ 2 * Real.exp (-K * w 0)) +
      K * w 0 * (K ^ 2 * Real.exp (-K * w 0)) / (1 + K ^ 2 * Real.exp (-K * w 0)))) ≤
      ∫ w in cube 1, 6 * K * Real.exp (-(K / 4) * w 0) := by
    apply OMA.aux_mono
    · intro w hw
      exact add_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
        (div_nonneg (mul_nonneg (mul_nonneg hK0.le (hw.1 0)) (by positivity)) (by positivity))
    · fun_prop
    · intro w hw
      exact OMA.aux_R1 K K (w 0) hK0.le hK0.le (hw.1 0)
  have hI := OMA.aux_int (K / 4) (by positivity)
  rw [MeasureTheory.integral_const_mul] at h2
  have he := Real.exp_pos (-(K / 4))
  rw [h1]
  generalize (∫ w in cube 1, Real.exp (-(K / 4) * w 0)) = I at h2 hI
  have h3 : 6 * K * I = 24 * (1 - Real.exp (-(K / 4))) := by linear_combination 24 * hI
  linarith

theorem OMA.aux_HaB (N : ℕ) (K : ℝ) (hN : (N : ℝ) = K ^ 2) (hK : 2 ≤ K) :
    Real.log (K / 2) ≤ Ha (OMA.cA N) K := by
  have hK0 : 0 < K := by linarith
  obtain ⟨C, hCdef⟩ : ∃ C, (∫ v in cube 1, Z (OMA.cA N) K v) = C := ⟨_, rfl⟩
  have hZc : Continuous fun v : Fin 1 → ℝ => Z (OMA.cA N) K v := by
    simp only [OMA.aux_Z]
    fun_prop
  have hC1 : K / 2 ≤ C := by
    have h1 : (∫ v in cube 1, (N : ℝ) * Real.exp (-K * v 0)) ≤
        ∫ v in cube 1, Z (OMA.cA N) K v := by
      apply OMA.aux_mono
      · intro v _
        positivity
      · exact hZc
      · intro v _
        rw [OMA.aux_Z]
        linarith
    rw [MeasureTheory.integral_const_mul, hN, hCdef] at h1
    have hI := OMA.aux_int K hK0.ne'
    have hE1 : Real.exp (-K) * Real.exp K = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hE2 := Real.add_one_le_exp K
    have hE3 := Real.exp_pos (-K)
    have hE : Real.exp (-K) ≤ 1 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ Real.exp K) hE3.le]
    generalize (∫ v in cube 1, Real.exp (-K * v 0)) = I at h1 hI
    have h3 : K ^ 2 * I = K - K * Real.exp (-K) := by linear_combination K * hI
    nlinarith [mul_le_mul_of_nonneg_left hE hK0.le]
  have hC0 : 0 < C := by linarith
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg (by linarith)
  have h2 : Ha (OMA.cA N) K = ∫ w in cube 1, ((1 + N * Real.exp (-K * w 0)) / C * Real.log C +
      K * w 0 * (N * Real.exp (-K * w 0)) / C) := by
    unfold Ha
    simp only [OMA.aux_ha N K C hCdef hC0]
    rw [MeasureTheory.integral_neg, neg_neg]
  have h3 : (∫ w in cube 1, (1 + (N : ℝ) * Real.exp (-K * w 0)) / C * Real.log C) ≤
      ∫ w in cube 1, ((1 + N * Real.exp (-K * w 0)) / C * Real.log C +
        K * w 0 * (N * Real.exp (-K * w 0)) / C) := by
    apply OMA.aux_mono
    · intro w _
      exact mul_nonneg (div_nonneg (by positivity) hC0.le) hlogC
    · fun_prop
    · intro w hw
      exact le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (mul_nonneg hK0.le (hw.1 0)) (by positivity)) hC0.le)
  have h4 : (∫ w in cube 1, (1 + (N : ℝ) * Real.exp (-K * w 0)) / C * Real.log C) =
      Real.log C := by
    have h5 : (∫ w in cube 1, (1 + (N : ℝ) * Real.exp (-K * w 0))) = C := by
      rw [← hCdef]
      simp only [OMA.aux_Z]
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_div, h5, div_self hC0.ne',
      one_mul]
  have h6 := Real.log_le_log (by positivity : (0 : ℝ) < K / 2) hC1
  rw [h2]
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450690.main) := by
  intro h
  have hNK : ((10 ^ 24 : ℕ) : ℝ) = ((10 : ℝ) ^ 12) ^ 2 := by norm_num
  have key := h (Fin (10 ^ 24 + 1)) 1 (OMA.cA (10 ^ 24))
    (fun x w hw => OMA.aux_Jnn (10 ^ 24) x w hw) ((10 : ℝ) ^ 12) (by positivity)
  have h1 := OMA.aux_HqB (10 ^ 24) ((10 : ℝ) ^ 12) hNK (by norm_num)
  have h2 := OMA.aux_HaB (10 ^ 24) ((10 : ℝ) ^ 12) hNK (by norm_num)
  have h3 : (24 : ℝ) < Real.log ((10 : ℝ) ^ 12 / 2) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h4 : Real.exp 24 = Real.exp 1 ^ 24 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h5 : Real.exp 1 ^ 24 < 3 ^ 24 :=
      pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
    have h6 : (3 : ℝ) ^ 24 < (10 : ℝ) ^ 12 / 2 := by norm_num
    rw [h4]
    exact lt_trans h5 h6
  exact lt_irrefl _ (lt_of_lt_of_le h3 (h2.trans (key.trans h1)))
