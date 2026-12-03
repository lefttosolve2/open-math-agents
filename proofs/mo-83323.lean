import OMAStatements.S_mo_83323
import Mathlib

open MeasureTheory ProbabilityTheory Matrix Real

namespace OMA.MO83323

noncomputable def m (n : ℕ) : ℝ := ∫ y, y ^ n ∂(gaussianReal 0 1)

lemma m_eq (n : ℕ) : m n = iteratedDeriv n (fun t : ℝ => rexp (t ^ 2 / 2)) 0 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) n
  rw [mgf_fun_id_gaussianReal] at h
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at h
  rw [h, m]
  rfl

lemma deriv_g (p : ℝ → ℝ) (p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t : ℝ => p t * rexp (t ^ 2 / 2)) = fun t => (p' t + p t * t) * rexp (t ^ 2 / 2) := by
  ext t
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t :=
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t => p t * rexp (t ^ 2 / 2)) ((p' t + p t * t) * rexp (t ^ 2 / 2)) t :=
    ((hp t).mul h1.exp).congr_deriv (by ring)
  exact h2.deriv

lemma m_vals : m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 1 ∧ m 3 = 0 ∧ m 4 = 3 := by
  have e0 : (fun t : ℝ => rexp (t ^ 2 / 2)) = fun t => (1 : ℝ) * rexp (t ^ 2 / 2) := by
    ext t; ring
  have d1 : deriv (fun t : ℝ => (1:ℝ) * rexp (t ^ 2 / 2)) = fun t => (t) * rexp (t ^ 2 / 2) := by
    rw [deriv_g (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1)]
    ext t; ring
  have d2 : deriv (fun t : ℝ => t * rexp (t ^ 2 / 2)) = fun t => (1 + t ^ 2) * rexp (t ^ 2 / 2) := by
    rw [deriv_g (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t)]
    ext t; ring
  have d3 : deriv (fun t : ℝ => (1 + t ^ 2) * rexp (t ^ 2 / 2)) =
      fun t => (3 * t + t ^ 3) * rexp (t ^ 2 / 2) := by
    rw [deriv_g (fun t => 1 + t ^ 2) (fun t => 2 * t) (fun t => by
      exact ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by norm_num))]
    ext t; ring
  have d4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * rexp (t ^ 2 / 2)) =
      fun t => (3 + 6 * t ^ 2 + t ^ 4) * rexp (t ^ 2 / 2) := by
    rw [deriv_g (fun t => 3 * t + t ^ 3) (fun t => 3 + 3 * t ^ 2) (fun t => by
      exact (((hasDerivAt_id' t).const_mul 3).add (hasDerivAt_pow 3 t)).congr_deriv
        (by norm_num))]
    ext t; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [m_eq]; simp
  · rw [m_eq, iteratedDeriv_one, e0, d1]; simp
  · rw [m_eq, iteratedDeriv_succ, iteratedDeriv_one, e0, d1, d2]; simp
  · rw [m_eq, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, e0, d1, d2, d3]; simp
  · rw [m_eq, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, e0,
      d1, d2, d3, d4]; simp

/-- scaled moment -/
lemma scaled (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ∫ y, y ^ n * rexp (-s * y ^ 2) ∂(gaussianReal 0 1)
      = ((1 + 2 * s) ^ (-(1/2 : ℝ))) ^ (n + 1) * m n := by
  set κ : ℝ := (1 + 2 * s) ^ (-(1/2 : ℝ)) with hκ
  have h12 : 0 < 1 + 2 * s := by linarith
  have hκpos : 0 < κ := Real.rpow_pos_of_pos h12 _
  have hκsq : κ ^ 2 * (1 + 2 * s) = 1 := by
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul h12.le]
    norm_num
    rw [Real.rpow_neg_one]; field_simp
  rw [m, integral_gaussianReal_eq_integral_smul (by norm_num),
    integral_gaussianReal_eq_integral_smul (by norm_num)]
  have key := Measure.integral_comp_mul_left
    (fun y : ℝ => gaussianPDFReal 0 1 (y / κ) * y ^ n) κ
  simp only [smul_eq_mul]
  have e1 : (fun y : ℝ => gaussianPDFReal 0 1 y * (y ^ n * rexp (-s * y ^ 2)))
      = fun y => gaussianPDFReal 0 1 (y / κ) * y ^ n := by
    ext y
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    have : -(y / κ) ^ 2 / 2 = -y ^ 2 / 2 + -s * y ^ 2 := by
      have hk : κ ≠ 0 := hκpos.ne'
      field_simp
      have : (1:ℝ) / κ ^ 2 = 1 + 2 * s := by
        field_simp; linarith [hκsq]
      nlinarith [hκsq]
    rw [this, Real.exp_add]; ring
  rw [e1]
  have e2 : (fun x : ℝ => gaussianPDFReal 0 1 (κ * x / κ) * (κ * x) ^ n)
      = fun x => κ ^ n * (gaussianPDFReal 0 1 x * x ^ n) := by
    ext x
    rw [mul_div_cancel_left₀ _ hκpos.ne', mul_pow]; ring
  rw [e2, integral_const_mul] at key
  rw [abs_of_pos (inv_pos.mpr hκpos), smul_eq_mul] at key
  have : ∫ y, gaussianPDFReal 0 1 (y / κ) * y ^ n = κ * (κ ^ n * ∫ x, gaussianPDFReal 0 1 x * x ^ n) := by
    rw [key]; field_simp
  rw [this]; ring

def N {d : ℕ} (i j k l t : Fin d) : ℕ :=
  (if t = i then 1 else 0) + (if t = j then 1 else 0) + (if t = k then 1 else 0) +
    (if t = l then 1 else 0)

lemma prod_pow_N {d : ℕ} (x : Fin d → ℝ) (i j k l : Fin d) :
    ∏ t, x t ^ N i j k l t = x i * x j * x k * x l := by
  simp only [N, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
    Finset.prod_ite_eq', Finset.mem_univ, if_true]

lemma sum_N {d : ℕ} (i j k l : Fin d) : ∑ t, N i j k l t = 4 := by
  simp only [N, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def P {d : ℕ} (i j k l : Fin d) : ℝ :=
  (if i = j then 1 else 0) * (if k = l then 1 else 0) +
  (if i = k then 1 else 0) * (if j = l then 1 else 0) +
  (if i = l then 1 else 0) * (if j = k then 1 else 0)

lemma prod_m_N {d : ℕ} (i j k l : Fin d) : ∏ t, m (N i j k l t) = P i j k l := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := m_vals
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne i k with rfl | hik
    · rcases eq_or_ne i l with rfl | hil
      · rw [Finset.prod_eq_single i (fun t _ ht => by simp [N, ht, h0]) (by simp)]
        norm_num [N, P, h4]
      · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [N, hil, h3])]
        simp [P, hil]
    · rcases eq_or_ne k l with rfl | hkl
      · rw [Finset.prod_eq_one (fun t _ => ?_)]
        · simp [P, hik]
        · by_cases hti : t = i
          · subst hti; simp [N, hik, h2]
          · by_cases htk : t = k
            · subst htk; simp [N, hti, h2]
            · simp [N, hti, htk, h0]
      · rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [N, hik.symm, hkl, h1])]
        simp [P, hik, hkl]
  · rcases eq_or_ne i k with rfl | hik
    · rcases eq_or_ne j l with rfl | hjl
      · rw [Finset.prod_eq_one (fun t _ => ?_)]
        · simp [P, hij, hij.symm]
        · by_cases hti : t = i
          · subst hti; simp [N, hij, h2]
          · by_cases htj : t = j
            · subst htj; simp [N, hti, h2]
            · simp [N, hti, htj, h0]
      · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [N, hij.symm, hjl, h1])]
        simp [P, hij, hjl, hij.symm]
    · rcases eq_or_ne i l with rfl | hil
      · rcases eq_or_ne j k with rfl | hjk
        · rw [Finset.prod_eq_one (fun t _ => ?_)]
          · simp [P, hij, hik, hij.symm]
          · by_cases hti : t = i
            · subst hti; simp [N, hij, h2]
            · by_cases htj : t = j
              · subst htj; simp [N, hti, h2]
              · simp [N, hti, htj, h0]
        · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [N, hij.symm, hjk, h1])]
          simp [P, hij, hik, hjk, hij.symm, hik.symm]
      · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [N, hij, hik, hil, h1])]
        simp [P, hij, hik, hil]

lemma integrable_pow_g (n : ℕ) : Integrable (fun y : ℝ => y ^ n) (gaussianReal 0 1) := by
  have := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := fun x : ℝ => x)
    (μ := gaussianReal 0 1) (v := 0) (by simp) n
  simpa using this

lemma integrable_factor (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun y : ℝ => y ^ n * rexp (-s * y ^ 2)) (gaussianReal 0 1) := by
  refine (integrable_pow_g n).mono (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs (rexp _), abs_of_pos (Real.exp_pos _)]
  have : rexp (-s * y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
  calc ‖y ^ n‖ * rexp (-s * y ^ 2) ≤ ‖y ^ n‖ * 1 := by gcongr
    _ = ‖y ^ n‖ := mul_one _

lemma quad_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, A i j * (x i * x j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma expand {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (x : Fin d → ℝ) :
    (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * rexp (-s * (x ⬝ᵥ x)) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * ∏ t, (x t ^ N i j k l t * rexp (-s * x t ^ 2)) := by
  have hE : rexp (-s * (x ⬝ᵥ x)) = ∏ t, rexp (-s * x t ^ 2) := by
    rw [← Real.exp_sum]; congr 1; simp [dotProduct, Finset.mul_sum, sq]
  rw [quad_eq A, quad_eq B, hE]
  simp_rw [Finset.prod_mul_distrib, prod_pow_N]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma core {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (hs : 0 ≤ s) :
    ∫ x, (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * rexp (-s * (x ⬝ᵥ x))
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1)
      = ((1 + 2 * s) ^ (-(1/2 : ℝ))) ^ (d + 4) *
          ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * P i j k l := by
  have hint : ∀ i j k l : Fin d, Integrable (fun x : Fin d → ℝ =>
      A i j * B k l * ∏ t, (x t ^ N i j k l t * rexp (-s * x t ^ 2)))
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) := fun i j k l =>
    (Integrable.fintype_prod (f := fun t (y : ℝ) => y ^ N i j k l t * rexp (-s * y ^ 2))
      (fun t => integrable_factor _ s hs)).const_mul _
  have hterm : ∀ i j k l : Fin d, ∫ x : Fin d → ℝ,
      A i j * B k l * ∏ t, (x t ^ N i j k l t * rexp (-s * x t ^ 2))
      ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1)
        = A i j * B k l * (((1 + 2 * s) ^ (-(1/2 : ℝ))) ^ (d + 4) * P i j k l) := by
    intro i j k l
    rw [integral_const_mul]
    have := integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (fun t (y : ℝ) => y ^ N i j k l t * rexp (-s * y ^ 2)) (μ := fun _ => gaussianReal 0 1)
    rw [this]
    simp_rw [scaled _ s hs]
    rw [Finset.prod_mul_distrib, prod_m_N, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
      sum_N]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    ring
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint i j k l)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => hint i j k l), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hint i j k l),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun l _ => hint i j k l), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hterm]; ring

lemma sumP {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsSymm) :
    ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * P i j k l = A.trace * B.trace + 2 * (A * B).trace := by
  have hB' : ∀ i j, B i j = B j i := fun i j => by
    have := congrFun (congrFun hB j) i
    simpa [Matrix.transpose_apply] using this
  simp [P, mul_add, Finset.sum_add_distrib, Matrix.trace, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, mul_ite]
  have e1 : ∑ x, ∑ y, A x x * B y y = ∑ y, ∑ x, A x x * B y y := Finset.sum_comm
  have e2 : ∑ x, ∑ y, A x y * B x y = ∑ x, ∑ y, A x y * B y x :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hB' x y]
  have e3 : ∑ x, ∑ i, 2 * (A x i * B i x) = 2 * ∑ x, ∑ i, A x i * B i x := by
    simp [Finset.mul_sum]
  rw [e1, e2, e3]; ring

lemma s_integral (d : ℕ) :
    ∫ s in Set.Ioi (0:ℝ), ((1 + 2 * s) ^ (-(1/2 : ℝ))) ^ (d + 4) = 1 / ((d : ℝ) + 2) := by
  have hd : (0:ℝ) < d + 2 := by positivity
  set p : ℝ := -(((d : ℝ) + 2) / 2) with hp
  have hder : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s : ℝ => -((1 + 2 * s) ^ p) / ((d : ℝ) + 2))
      (((1 + 2 * s) ^ (-(1/2 : ℝ))) ^ (d + 4)) s := by
    intro s hs
    have hb : 0 < 1 + 2 * s := by linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 s :=
      (((hasDerivAt_id s).const_mul 2).const_add 1).congr_deriv (by simp)
    have h2 := (h1.rpow_const (p := p) (Or.inl hb.ne')).neg.div_const ((d : ℝ) + 2)
    refine h2.congr_deriv ?_
    rw [← Real.rpow_mul_natCast hb.le]
    have : p - 1 = -(1/2:ℝ) * ((d + 4 : ℕ) : ℝ) := by rw [hp]; push_cast; ring
    rw [this, hp]
    field_simp
  have key := integral_Ioi_of_hasDerivAt_of_nonneg (a := 0) (l := 0)
    (g := fun s : ℝ => -((1 + 2 * s) ^ p) / ((d : ℝ) + 2))
    (g' := fun s : ℝ => ((1 + 2 * s) ^ (-(1/2 : ℝ))) ^ (d + 4))
    (hder 0 le_rfl).continuousAt.continuousWithinAt
    (fun s hs => hder s (le_of_lt hs))
    (fun s hs => pow_nonneg (Real.rpow_nonneg (by linarith [hs.out]) _) _)
    (by
      have h1 : Filter.Tendsto (fun s : ℝ => 1 + 2 * s) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ 1
          (Filter.tendsto_id.const_mul_atTop two_pos)
      have h2 := (tendsto_rpow_neg_atTop (y := ((d:ℝ)+2)/2) (by positivity)).comp h1
      have h3 := (h2.neg).div_const ((d:ℝ)+2)
      have : (-(0:ℝ)) / ((d:ℝ)+2) = 0 := by simp
      rw [this] at h3
      exact h3)
  rw [key]
  simp
  ring

lemma exp_int (c r : ℝ) (hr : 0 ≤ r) (h0 : r = 0 → c = 0) :
    ∫ s in Set.Ioi (0:ℝ), c * rexp (-s * r) = c / r := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, h0 h.symm]; simp
  · rw [integral_const_mul]
    have := integral_exp_mul_Ioi (a := -r) (by linarith) 0
    have e : (fun s : ℝ => rexp (-s * r)) = fun s => rexp (-r * s) := by
      funext s; ring_nf
    rw [e, this]
    simp only [mul_zero, Real.exp_zero]
    field_simp

lemma quad_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    |x ⬝ᵥ A *ᵥ x| ≤ (∑ i, ∑ j, |A i j|) * (x ⬝ᵥ x) := by
  have hrr : x ⬝ᵥ x = ∑ t, x t ^ 2 := by simp [dotProduct, sq]
  have hr : ∀ i, x i ^ 2 ≤ x ⬝ᵥ x := fun i => by
    rw [hrr]
    exact Finset.single_le_sum (f := fun t => x t ^ 2) (fun t _ => sq_nonneg _) (Finset.mem_univ i)
  have hxy : ∀ i j, |x i * x j| ≤ x ⬝ᵥ x := fun i j => by
    rw [abs_mul]
    nlinarith [hr i, hr j, abs_nonneg (x i), abs_nonneg (x j), sq_abs (x i), sq_abs (x j),
      sq_nonneg (|x i| - |x j|)]
  rw [quad_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hxy i j) (abs_nonneg _)

theorem main_thm : ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ), A.IsSymm → B.IsSymm →
    ∫ x, (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) / (x ⬝ᵥ x)
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1)
      = (A.trace * B.trace + 2 * (A * B).trace) / ((d : ℝ) + 2) := by
  intro d A B _hA hB
  set μ := Measure.pi fun _ : Fin d => gaussianReal 0 1 with hμ
  have hr0 : ∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ x := fun x => by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hfb : ∀ x : Fin d → ℝ, |(x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x)| ≤
      (∑ i, ∑ j, |A i j|) * (∑ i, ∑ j, |B i j|) * (x ⬝ᵥ x) ^ 2 := fun x => by
    rw [abs_mul]
    have ha := quad_bound A x
    have hb := quad_bound B x
    have ha0 : 0 ≤ ∑ i, ∑ j, |A i j| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    calc |x ⬝ᵥ A *ᵥ x| * |x ⬝ᵥ B *ᵥ x|
        ≤ ((∑ i, ∑ j, |A i j|) * (x ⬝ᵥ x)) * ((∑ i, ∑ j, |B i j|) * (x ⬝ᵥ x)) :=
          mul_le_mul ha hb (abs_nonneg _) (mul_nonneg ha0 (hr0 x))
      _ = _ := by ring
  have hf0 : ∀ x : Fin d → ℝ, x ⬝ᵥ x = 0 → (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) = 0 := fun x h => by
    apply abs_nonpos_iff.mp
    calc _ ≤ _ := hfb x
      _ = 0 := by rw [h]; ring
  have hfc : Continuous fun x : Fin d → ℝ => (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) := by
    simp only [quad_eq]; fun_prop
  have hrc : Continuous fun x : Fin d → ℝ => x ⬝ᵥ x := by
    simp only [dotProduct]; fun_prop
  have hrint : Integrable (fun x : Fin d → ℝ => x ⬝ᵥ x) μ := by
    have : (fun x : Fin d → ℝ => x ⬝ᵥ x) =
        fun x => ∑ t, ∏ t', x t' ^ (if t' = t then 2 else 0) := by
      funext x; simp only [dotProduct]; refine Finset.sum_congr rfl fun t _ => ?_
      simp [pow_ite, Finset.prod_ite_eq', sq]
    rw [this]
    exact integrable_finsetSum _ fun t _ => Integrable.fintype_prod
      (f := fun t' (y:ℝ) => y ^ (if t' = t then 2 else 0)) (fun t' => integrable_pow_g _)
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (x : Fin d → ℝ) (s : ℝ) =>
        (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * rexp (-s * (x ⬝ᵥ x)))
      (μ.prod (volume.restrict (Set.Ioi (0:ℝ)))) := by
    apply Continuous.aestronglyMeasurable
    show Continuous fun p : (Fin d → ℝ) × ℝ =>
      (p.1 ⬝ᵥ A *ᵥ p.1) * (p.1 ⬝ᵥ B *ᵥ p.1) * rexp (-p.2 * (p.1 ⬝ᵥ p.1))
    fun_prop
  have hInt : Integrable
      (Function.uncurry fun (x : Fin d → ℝ) (s : ℝ) =>
        (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * rexp (-s * (x ⬝ᵥ x)))
      (μ.prod (volume.restrict (Set.Ioi (0:ℝ)))) := by
    rw [integrable_prod_iff hmeas]
    constructor
    · refine Filter.Eventually.of_forall fun x => ?_
      simp only [Function.uncurry_apply_pair]
      rcases (hr0 x).eq_or_lt with h | h
      · rw [hf0 x h.symm]; simp
      · refine Integrable.const_mul ?_ _
        have := exp_neg_integrableOn_Ioi 0 h
        refine this.congr_fun (fun s _ => by ring_nf) measurableSet_Ioi
    · have heq : (fun x : Fin d → ℝ => ∫ s in Set.Ioi (0:ℝ), ‖Function.uncurry
          (fun (x : Fin d → ℝ) (s : ℝ) => (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * rexp (-s * (x ⬝ᵥ x)))
            (x, s)‖) = fun x => |(x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x)| / (x ⬝ᵥ x) := by
        funext x
        simp only [Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        rw [← abs_mul]
        exact exp_int _ _ (hr0 x) (fun h => by rw [hf0 x h, abs_zero])
      rw [heq]
      refine Integrable.mono' (hrint.const_mul ((∑ i, ∑ j, |A i j|) * (∑ i, ∑ j, |B i j|)))
        ((continuous_abs.comp hfc).measurable.div hrc.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_nonneg (hr0 x)]
      rcases (hr0 x).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [div_le_iff₀ h]
        have := hfb x
        nlinarith
  calc ∫ x, (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) / (x ⬝ᵥ x) ∂μ
      = ∫ x, (∫ s in Set.Ioi (0:ℝ), (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * rexp (-s * (x ⬝ᵥ x))) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact (exp_int _ _ (hr0 x) (hf0 x)).symm
    _ = ∫ s in Set.Ioi (0:ℝ), ∫ x, (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * rexp (-s * (x ⬝ᵥ x)) ∂μ :=
        integral_integral_swap hInt
    _ = ∫ s in Set.Ioi (0:ℝ), ((1 + 2 * s) ^ (-(1/2 : ℝ))) ^ (d + 4) *
          (A.trace * B.trace + 2 * (A * B).trace) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        rw [hμ, core A B s (le_of_lt hs), sumP A B hB]
    _ = (A.trace * B.trace + 2 * (A * B).trace) / ((d : ℝ) + 2) := by
        rw [integral_mul_const, s_integral]; ring

end OMA.MO83323

theorem OMA.solution : type_of% @OMA.S_mo_83323.main := by
  intro d A B hA hB
  exact OMA.MO83323.main_thm d A B hA hB
