import OMAStatements.S_mo_381228
import Mathlib
open MeasureTheory ProbabilityTheory Real
namespace OMA.X_mo_381228

noncomputable def ee (x : ℝ) : ℝ := Real.exp (-(1/2) * x ^ 2)

lemma int_pow_ee (m : ℕ) : Integrable (fun x : ℝ => x ^ m * ee x) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) (s := (m : ℝ)) (by
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  simpa [ee, Real.rpow_natCast] using this

lemma ibp (m : ℕ) : ∫ x : ℝ, x ^ (m + 2) * ee x = (m + 1) * ∫ x : ℝ, x ^ m * ee x := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x ^ (m + 1)) (u' := fun x => (m + 1 : ℝ) * x ^ m)
    (v := fun x => - ee x) (v' := fun x => x * ee x)
    (fun x _ => by
      exact (hasDerivAt_pow (m + 1) x).congr_deriv (by push_cast; simp))
    (fun x _ => by
      have h1 : HasDerivAt (fun x : ℝ => -(1/2) * x ^ 2) (-(1/2) * (2 * x)) x := by
        have := (hasDerivAt_pow 2 x).const_mul (-(1/2) : ℝ)
        simpa using this
      have h2 := (h1.exp).neg
      exact h2.congr_deriv (by simp only [ee]; ring))
    (by
      have := int_pow_ee (m + 2)
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring)
    (by
      have := (int_pow_ee m).const_mul (-(m + 1 : ℝ))
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring)
    (by
      have := (int_pow_ee (m + 1)).neg
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply, Pi.neg_apply]; ring)
  have e1 : (fun x : ℝ => x ^ (m + 1) * (x * ee x)) = fun x => x ^ (m + 2) * ee x := by
    funext x; ring
  have e2 : (fun x : ℝ => (m + 1 : ℝ) * x ^ m * -ee x) = fun x => -((m + 1 : ℝ) * (x ^ m * ee x)) := by
    funext x; ring
  simp only [e1, e2, integral_neg, neg_neg, integral_const_mul] at h
  exact h

lemma int_ee : ∫ x : ℝ, x ^ 0 * ee x = Real.sqrt (2 * Real.pi) := by
  simp only [pow_zero, one_mul, ee]
  rw [integral_gaussian]; congr 1; field_simp

lemma mom (p : ℕ) : ∫ x, x ^ p ∂(gaussianReal 0 1) = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ p * ee x := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num), ← integral_const_mul]
  congr 1; funext x
  simp [gaussianPDFReal_def, ee, smul_eq_mul]; ring_nf

lemma m0 : ∫ x, x ^ 0 ∂(gaussianReal 0 1) = 1 := by
  rw [mom, int_ee]; have : 0 < Real.sqrt (2 * Real.pi) := by positivity
  field_simp

lemma i2 : ∫ x : ℝ, x ^ 2 * ee x = Real.sqrt (2 * Real.pi) := by
  have h0 := ibp 0
  norm_num at h0
  rw [h0]; simpa using int_ee

lemma i4 : ∫ x : ℝ, x ^ 4 * ee x = 3 * Real.sqrt (2 * Real.pi) := by
  have h1 := ibp 2
  norm_num at h1
  rw [h1, i2]

lemma m2 : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  rw [mom, i2]; have : 0 < Real.sqrt (2 * Real.pi) := by positivity
  field_simp

lemma m4 : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  rw [mom, i4]
  have : 0 < Real.sqrt (2 * Real.pi) := by positivity
  field_simp

noncomputable abbrev P (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1

lemma intp (p : ℕ) : Integrable (fun x : ℝ => x ^ p) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (p : NNReal)).integrable_norm_pow' (p := p)
  refine h.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp [norm_pow]

lemma prod_mom {n : ℕ} (e : Fin n → ℕ) :
    ∫ ω, ∏ i, ω i ^ e i ∂(P n) = ∏ i, ∫ x, x ^ e i ∂(gaussianReal 0 1) :=
  integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ e i)

lemma prod_int {n : ℕ} (e : Fin n → ℕ) : Integrable (fun ω : Fin n → ℝ => ∏ i, ω i ^ e i) (P n) :=
  Integrable.fintype_prod (f := fun i (x : ℝ) => x ^ e i) (fun i => intp (e i))

lemma sq_sq {n : ℕ} (ω : Fin n → ℝ) (i j : Fin n) :
    ω i ^ 2 * ω j ^ 2 = ∏ m, ω m ^ ((if m = i then 2 else 0) + (if m = j then 2 else 0)) := by
  simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, Finset.prod_ite_eq', Finset.mem_univ,
    if_true]

lemma Eij {n : ℕ} (i j : Fin n) :
    ∫ ω, ω i ^ 2 * ω j ^ 2 ∂(P n) = if i = j then 3 else 1 := by
  simp_rw [sq_sq]
  rw [prod_mom]
  have hf : ∀ m : Fin n, ∫ x, x ^ ((if m = i then 2 else 0) + (if m = j then 2 else 0)) ∂(gaussianReal 0 1)
      = if m = i ∧ m = j then 3 else 1 := by
    intro m
    by_cases h1 : m = i
    · subst h1
      by_cases h2 : m = j
      · subst h2; simpa using m4
      · simpa [h2] using m2
    · by_cases h2 : m = j
      · subst h2; simpa [h1] using m2
      · simpa [h1, h2] using m0
  simp_rw [hf]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    apply Finset.prod_eq_one
    intro m _
    rw [if_neg]
    rintro ⟨h1, h2⟩; exact hij (h1 ▸ h2)

lemma Eint {n : ℕ} (i j : Fin n) : Integrable (fun ω : Fin n → ℝ => ω i ^ 2 * ω j ^ 2) (P n) := by
  simp_rw [sq_sq]; exact prod_int _

lemma EG2 {n : ℕ} (l : Fin n → ℝ) :
    ∫ ω, (∑ i, l i * ω i ^ 2) ^ 2 ∂(P n) = (∑ i, l i) ^ 2 + 2 * ∑ i, l i ^ 2 := by
  have e1 : ∀ ω : Fin n → ℝ, (∑ i, l i * ω i ^ 2) ^ 2 =
      ∑ i, ∑ j, (l i * l j) * (ω i ^ 2 * ω j ^ 2) := by
    intro ω; rw [sq, Finset.sum_mul_sum]; congr 1; funext i; congr 1; funext j; ring
  simp_rw [e1]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (Eint i j).const_mul _))]
  have e3 : ∀ i, ∫ ω, ∑ j, (l i * l j) * (ω i ^ 2 * ω j ^ 2) ∂(P n) =
      ∑ j, l i * l j * (if i = j then (3:ℝ) else 1) := by
    intro i
    rw [integral_finsetSum _ (fun j _ => (Eint i j).const_mul _)]
    congr 1; funext j; rw [integral_const_mul, Eij]
  rw [Finset.sum_congr rfl (fun i _ => e3 i)]
  have e2 : ∀ i j : Fin n, l i * l j * (if i = j then (3:ℝ) else 1) =
      l i * l j + (if i = j then 2 * l i ^ 2 else 0) := by
    intro i j; by_cases h : i = j <;> simp [h] <;> ring
  simp_rw [e2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, sq,
    Finset.sum_mul_sum, Finset.mul_sum]

noncomputable def K : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

lemma K_pos : 0 < K := by unfold K; positivity

lemma gI (a b B : ℝ) (hab : a ≤ b) (hB : ∀ x ∈ Set.Icc a b, x ^ 2 ≤ B) :
    K * Real.exp (-B / 2) * (b - a) ≤ (gaussianReal 0 1 (Set.Icc a b)).toReal := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Icc (fun x _ => gaussianPDFReal_nonneg _ _ _))]
  have h1 : ∫ _ in Set.Icc a b, K * Real.exp (-B / 2) = K * Real.exp (-B / 2) * (b - a) := by
    rw [setIntegral_const, volume_real_Icc_of_le hab, smul_eq_mul, mul_comm]
  rw [← h1]
  refine setIntegral_mono_on (integrableOn_const (by simp)) (integrable_gaussianPDFReal 0 1).integrableOn
    measurableSet_Icc (fun x hx => ?_)
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, K]
  gcongr
  linarith [hB x hx]

def box (N : ℕ) (s : ℝ) : Set (Fin (N + 1) → ℝ) :=
  Set.univ.pi (fun i : Fin (N + 1) => if i = 0 then Set.Icc s (s + 1) else Set.Icc (-1) 1)

lemma box_meas (N : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    K * Real.exp (-(s + 1) ^ 2 / 2) * (K * Real.exp (-1 / 2) * 2) ^ N ≤ (P (N + 1)).real (box N s) := by
  rw [Measure.real_def, box, Measure.pi_pi, Fin.prod_univ_succ]
  simp only [if_true, Fin.succ_ne_zero, if_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow]
  have h1 := gI s (s + 1) ((s + 1) ^ 2) (by linarith) (fun x hx => by
    have := hx.1; have := hx.2; nlinarith)
  have h2 := gI (-1) 1 1 (by norm_num) (fun x hx => by
    have := hx.1; have := hx.2; nlinarith)
  have h2' : K * Real.exp (-1 / 2) * 2 ≤ (gaussianReal 0 1 (Set.Icc (-1) 1)).toReal := by
    rwa [show (1:ℝ) - -1 = 2 by norm_num] at h2
  have hK := K_pos
  simp only [add_sub_cancel_left, mul_one] at h1
  gcongr

noncomputable def lam (N : ℕ) (i : Fin (N + 1)) : ℝ := if i = 0 then 1 else -1 / N

noncomputable def amat (N : ℕ) (i j : Fin (N + 1)) : ℝ := if i = j then lam N i else 0

lemma G_eq (N : ℕ) (ω : Fin (N + 1) → ℝ) :
    ∑ i, ∑ j, amat N i j * ω i * ω j = ∑ i, lam N i * ω i ^ 2 := by
  congr 1; funext i
  simp only [amat, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring

lemma G_low (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : 0 ≤ s) (ω : Fin (N + 1) → ℝ) (hω : ω ∈ box N s) :
    s ^ 2 - 1 ≤ ∑ i, lam N i * ω i ^ 2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [Fin.sum_univ_succ]
  have h0 := hω 0 (Set.mem_univ _)
  simp only [if_true] at h0
  have hj : ∀ j : Fin N, -1 / (N:ℝ) ≤ lam N j.succ * ω j.succ ^ 2 := by
    intro j
    have := hω j.succ (Set.mem_univ _)
    simp only [Fin.succ_ne_zero, if_false] at this
    simp only [lam, Fin.succ_ne_zero, if_false]
    have h1 : ω j.succ ^ 2 ≤ 1 := by nlinarith [this.1, this.2]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN']
    nlinarith
  have hsum : (N:ℝ) * (-1 / N) ≤ ∑ j : Fin N, lam N j.succ * ω j.succ ^ 2 := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
    simpa using this
  have e : (N:ℝ) * (-1 / N) = -1 := by field_simp
  have hl0 : lam N 0 = 1 := by simp [lam]
  rw [hl0, one_mul]
  have : s ^ 2 ≤ ω 0 ^ 2 := by nlinarith [h0.1, h0.2]
  linarith

lemma intG (N k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun ω : Fin (N + 1) → ℝ => |∑ i, lam N i * ω i ^ 2| ^ (2 * k)) (P (N + 1)) := by
  have hint : Integrable (fun ω : Fin (N + 1) → ℝ =>
      ((N + 1 : ℕ) : ℝ) ^ (2 * k - 1) * ∑ i, ω i ^ (4 * k)) (P (N + 1)) :=
    (integrable_finsetSum _ (fun i _ => integrable_comp_eval (intp (4 * k)))).const_mul _
  refine hint.mono' (by apply Continuous.aestronglyMeasurable; fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  have hl : ∀ i, |lam N i| ≤ 1 := by
    intro i; unfold lam; split_ifs
    · simp
    · rw [abs_div, abs_neg, abs_one]
      rcases Nat.eq_zero_or_pos N with h | h
      · simp [h]
      · rw [div_le_one (by positivity)]; simp; exact_mod_cast h
  have h1 : |∑ i, lam N i * ω i ^ 2| ≤ ∑ i, ω i ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ω i))]
    nlinarith [hl i, sq_nonneg (ω i)]
  have h2 : (∑ i, ω i ^ 2) ^ (2 * k) ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * k - 1) * ∑ i, ω i ^ (4 * k) := by
    have := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun i : Fin (N + 1) => ω i ^ 2)
      (fun i _ => sq_nonneg _) (2 * k - 1)
    have e : 2 * k - 1 + 1 = 2 * k := by omega
    rw [e, Finset.card_univ, Fintype.card_fin] at this
    have e2 : ∀ i : Fin (N + 1), (ω i ^ 2) ^ (2 * k) = ω i ^ (4 * k) := by
      intro i; rw [← pow_mul]; ring_nf
    simp only [e2] at this
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  calc |∑ i, lam N i * ω i ^ 2| ^ (2 * k) ≤ (∑ i, ω i ^ 2) ^ (2 * k) :=
        pow_le_pow_left₀ (abs_nonneg _) h1 _
    _ ≤ _ := h2

lemma bern (m : ℕ) (hm : 1 ≤ m) :
    (m ^ 2 : ℝ) ^ (2 * m ^ 2) * 16 ^ (m ^ 2) / 2 ≤ (4 * (m:ℝ) ^ 2 - 1) ^ (2 * m ^ 2) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0:ℝ) < 4 * (m:ℝ) ^ 2 := by positivity
  set t : ℝ := -(1 / (4 * (m:ℝ) ^ 2)) with ht
  have h1 : 4 * (m:ℝ) ^ 2 - 1 = 4 * (m:ℝ) ^ 2 * (1 + t) := by
    rw [ht]; field_simp; ring
  have h2 : (-2 : ℝ) ≤ t := by
    rw [ht]
    have : 1 / (4 * (m:ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one hpos]; nlinarith
    linarith
  have h3 := one_add_mul_le_pow h2 (2 * m ^ 2)
  have h4 : 1 + ((2 * m ^ 2 : ℕ) : ℝ) * t = 1 / 2 := by
    rw [ht]; push_cast; field_simp; ring
  rw [h4] at h3
  rw [h1, mul_pow]
  have h5 : (4 * (m:ℝ) ^ 2) ^ (2 * m ^ 2) = (m ^ 2 : ℝ) ^ (2 * m ^ 2) * 16 ^ (m ^ 2) := by
    rw [mul_pow, pow_mul (4:ℝ), mul_comm]; norm_num
  rw [h5]
  have h6 : (0:ℝ) ≤ (m ^ 2 : ℝ) ^ (2 * m ^ 2) * 16 ^ (m ^ 2) := by positivity
  nlinarith

lemma final (A β C : ℝ) (hA : 0 < A) (hβ : 0 < β) (hβ2 : β * Real.exp 2 < 16) :
    ¬ ∀ m : ℕ, 1 ≤ m →
      (4 * (m:ℝ) ^ 2 - 1) ^ (2 * m ^ 2) * A * Real.exp (-(2 * (m:ℝ) + 1) ^ 2 / 2) ≤
        C * (m ^ 2 : ℝ) ^ (2 * m ^ 2) * β ^ (m ^ 2) := by
  intro h
  set ρ : ℝ := 16 / (β * Real.exp 2) with hρ
  have hρ1 : 1 < ρ := by rw [hρ, one_lt_div (by positivity)]; exact hβ2
  set C' : ℝ := 2 * C * Real.exp (1/2) / A with hC'
  have key : ∀ m : ℕ, 1 ≤ m → ρ ^ (m ^ 2) ≤ C' * Real.exp (2 * m) := by
    intro m hm
    have h1 := h m hm
    have h2 := bern m hm
    have hP : (0:ℝ) < (m ^ 2 : ℝ) ^ (2 * m ^ 2) := by
      have : (1:ℝ) ≤ m := by exact_mod_cast hm
      positivity
    have hE : Real.exp (-(2 * (m:ℝ) + 1) ^ 2 / 2) =
        (Real.exp 2)⁻¹ ^ (m ^ 2) * (Real.exp (2 * m))⁻¹ * (Real.exp (1/2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add,
        ← Real.exp_add]
      congr 1; push_cast; ring
    have h3 : (m ^ 2 : ℝ) ^ (2 * m ^ 2) * 16 ^ (m ^ 2) / 2 * A * Real.exp (-(2 * (m:ℝ) + 1) ^ 2 / 2)
        ≤ C * (m ^ 2 : ℝ) ^ (2 * m ^ 2) * β ^ (m ^ 2) := by
      refine le_trans ?_ h1
      gcongr
    rw [hE] at h3
    have hρp : ρ ^ (m ^ 2) = 16 ^ (m ^ 2) * (Real.exp 2)⁻¹ ^ (m ^ 2) / β ^ (m ^ 2) := by
      rw [hρ, div_eq_mul_inv, mul_inv, mul_pow, mul_pow, inv_pow, inv_pow]; field_simp
    rw [hρp, div_le_iff₀ (by positivity), hC']
    have he1 : 0 < Real.exp (2 * m) := Real.exp_pos _
    have he2 : 0 < Real.exp (1/2) := Real.exp_pos _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hA]
    have h4 : 16 ^ (m ^ 2) * (Real.exp 2)⁻¹ ^ (m ^ 2) * A ≤
        2 * C * β ^ (m ^ 2) * Real.exp (2 * m) * Real.exp (1/2) := by
      have := mul_le_mul_of_nonneg_right h3 (le_of_lt (mul_pos (mul_pos he1 he2) (by norm_num : (0:ℝ) < 2)))
      have e3 : Real.exp (2 * m) * (Real.exp (2 * m))⁻¹ = 1 := mul_inv_cancel₀ he1.ne'
      have e4 : Real.exp (1/2) * (Real.exp (1/2))⁻¹ = 1 := mul_inv_cancel₀ he2.ne'
      have e5 : (m ^ 2 : ℝ) ^ (2 * m ^ 2) * 16 ^ (m ^ 2) / 2 * A *
          ((Real.exp 2)⁻¹ ^ (m ^ 2) * (Real.exp (2 * m))⁻¹ * (Real.exp (1/2))⁻¹) *
          (Real.exp (2 * m) * Real.exp (1/2) * 2) =
          (m ^ 2 : ℝ) ^ (2 * m ^ 2) * (16 ^ (m ^ 2) * (Real.exp 2)⁻¹ ^ (m ^ 2) * A) := by
        field_simp
      have e6 : C * (m ^ 2 : ℝ) ^ (2 * m ^ 2) * β ^ (m ^ 2) * (Real.exp (2 * m) * Real.exp (1/2) * 2) =
          (m ^ 2 : ℝ) ^ (2 * m ^ 2) * (2 * C * β ^ (m ^ 2) * Real.exp (2 * m) * Real.exp (1/2)) := by
        ring
      rw [e5, e6] at this
      exact le_of_mul_le_mul_left this hP
    nlinarith [h4]
  obtain ⟨m0, hm0⟩ := pow_unbounded_of_one_lt (Real.exp 3) hρ1
  set m : ℕ := max (max m0 1) (⌈C'⌉₊ + 1) with hmdef
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmm0 : m0 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmC : C' < m := by
    have : (⌈C'⌉₊ + 1 : ℕ) ≤ m := le_max_right _ _
    have h2 : (⌈C'⌉₊ : ℝ) + 1 ≤ m := by exact_mod_cast this
    linarith [Nat.le_ceil C']
  have k1 := key m hm1
  have hρm : Real.exp 3 ≤ ρ ^ m := le_trans hm0.le (pow_le_pow_right₀ hρ1.le hmm0)
  have k2 : Real.exp 3 ^ m ≤ ρ ^ (m ^ 2) := by
    rw [sq, pow_mul]; exact pow_le_pow_left₀ (Real.exp_pos 3).le hρm m
  have k3 : Real.exp 3 ^ m = Real.exp (2 * m) * Real.exp m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have k4 : (m:ℝ) + 1 ≤ Real.exp m := Real.add_one_le_exp _
  have k5 : 0 < Real.exp (2 * (m:ℝ)) := Real.exp_pos _
  nlinarith

lemma box_ms (N : ℕ) (s : ℝ) : MeasurableSet (box N s) :=
  MeasurableSet.univ_pi (fun i => by split_ifs <;> exact measurableSet_Icc)

lemma low (N : ℕ) (hN : 1 ≤ N) (m : ℕ) (hm : 1 ≤ m) :
    (4 * (m:ℝ) ^ 2 - 1) ^ (2 * m ^ 2) * (K * (K * Real.exp (-1 / 2) * 2) ^ N) *
      Real.exp (-(2 * (m:ℝ) + 1) ^ 2 / 2) ≤
    ∫ ω, |∑ i, lam N i * ω i ^ 2| ^ (2 * m ^ 2) ∂(P (N + 1)) := by
  set s : ℝ := 2 * m with hs
  have hs0 : 0 ≤ s := by positivity
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs1 : 0 ≤ s ^ 2 - 1 := by rw [hs]; nlinarith
  have e1 : 4 * (m:ℝ) ^ 2 - 1 = s ^ 2 - 1 := by rw [hs]; ring
  have hb := box_meas N s hs0
  have hK := K_pos
  calc (4 * (m:ℝ) ^ 2 - 1) ^ (2 * m ^ 2) * (K * (K * Real.exp (-1 / 2) * 2) ^ N) *
        Real.exp (-(2 * (m:ℝ) + 1) ^ 2 / 2)
        = (s ^ 2 - 1) ^ (2 * m ^ 2) * (K * Real.exp (-(s + 1) ^ 2 / 2) * (K * Real.exp (-1 / 2) * 2) ^ N) := by
          rw [e1, hs]; ring
    _ ≤ (s ^ 2 - 1) ^ (2 * m ^ 2) * (P (N + 1)).real (box N s) := by gcongr
    _ = ∫ ω, (box N s).indicator (fun _ => (s ^ 2 - 1) ^ (2 * m ^ 2)) ω ∂(P (N + 1)) := by
          rw [integral_indicator_const _ (box_ms N s), smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, |∑ i, lam N i * ω i ^ 2| ^ (2 * m ^ 2) ∂(P (N + 1)) := by
          refine integral_mono ((integrable_const _).indicator (box_ms N s))
            (intG N (m ^ 2) (Nat.one_le_pow _ _ hm)) (fun ω => ?_)
          by_cases hω : ω ∈ box N s
          · rw [Set.indicator_of_mem hω]
            exact pow_le_pow_left₀ hs1 ((G_low N hN s hs0 ω hω).trans (le_abs_self _)) _
          · rw [Set.indicator_of_notMem hω]; positivity

lemma sum_lam : ∑ i : Fin 21, lam 20 i = 0 := by
  rw [Fin.sum_univ_succ]; simp [lam]; try norm_num

lemma sum_lam2 : ∑ i : Fin 21, lam 20 i ^ 2 = 1 + 1 / 20 := by
  rw [Fin.sum_univ_succ]; simp [lam]; try norm_num

lemma exp2 : (2 + 2 / 20 : ℝ) * Real.exp 2 < 16 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

end OMA.X_mo_381228

open OMA.X_mo_381228 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381228.main) := by
  rintro ⟨C, hC⟩
  refine final (K * (K * Real.exp (-1 / 2) * 2) ^ 20) (2 + 2 / 20) C
    (by have := K_pos; positivity) (by norm_num) exp2 ?_
  intro m hm
  have h := hC 21 (m ^ 2) (amat 20)
  simp only [G_eq] at h
  have hR : ∫ ω, |∑ i, lam 20 i * ω i ^ 2| ^ 2 ∂(Measure.pi fun _ : Fin 21 => gaussianReal 0 1) =
      2 + 2 / 20 := by
    simp_rw [sq_abs]
    rw [EG2, sum_lam, sum_lam2]; norm_num
  rw [hR] at h
  have hl := low 20 (by norm_num) m hm
  push_cast at h
  exact hl.trans h
