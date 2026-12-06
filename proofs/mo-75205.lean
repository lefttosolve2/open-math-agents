import OMAStatements.S_mo_75205
import Mathlib

namespace OMA.P75205
open OMA.S_mo_75205 Complex

noncomputable def kap (r β : ℕ → ℝ) (κ1 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => κ1
  | (i+2) => β (i+1) - r (i+1) * (β (i+1) - kap r β κ1 (i+1)) / r (i+2)

noncomputable def sp (r β : ℕ → ℝ) (κ1 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(r 1 * κ1)
  | (i+2) => r (i+1) * (β (i+1) - kap r β κ1 (i+1))

noncomputable def cc (r β : ℕ → ℝ) (κ1 : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  ((-(r 1 * κ1) * t : ℝ) : ℂ) + (r 1 : ℂ) * I -
    ∑ j ∈ Finset.Ico 1 i, I * ((r j - r (j+1) : ℝ) : ℂ) * exp (((β j * t : ℝ) : ℂ) * I)

noncomputable def AA (r β : ℕ → ℝ) (κ1 : ℝ) (i : ℕ) (t : ℝ) : ℝ := kap r β κ1 i * t

lemma tele (r : ℕ → ℝ) : ∀ i, 1 ≤ i → ∑ j ∈ Finset.Ico 1 i, (r j - r (j+1)) = r 1 - r i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih => rw [Finset.sum_Ico_succ_top hi, ih]; ring

lemma cc_succ (r β : ℕ → ℝ) (κ1 : ℝ) (i : ℕ) (hi : 1 ≤ i) (t : ℝ) :
    cc r β κ1 (i+1) t = cc r β κ1 i t - I * ((r i - r (i+1) : ℝ) : ℂ) * exp (((β i * t : ℝ) : ℂ) * I) := by
  simp only [cc]; rw [Finset.sum_Ico_succ_top hi]; ring

lemma rolling (n : ℕ) (r β : ℕ → ℝ) (κ1 : ℝ) (hr : ∀ i, 0 < r i)
    (hdec : ∀ i, 1 ≤ i → i < n → r (i+1) < r i) :
    IsRolling n r (sp r β κ1) (cc r β κ1) (AA r β κ1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi _
    refine ⟨?_, by simp [AA]⟩
    have h := tele r i hi
    simp only [cc, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, zero_add]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, h]; push_cast; ring
  · intro t
    have h1 : (r 1) ≠ 0 := (hr 1).ne'
    refine ⟨by simp [cc, sp], ?_⟩
    have e : AA r β κ1 1 t + sp r β κ1 1 * t / r 1 = 0 := by
      simp only [AA, kap, sp]; field_simp; ring
    simp only [rimPoint, e, cc, Finset.Ico_self, Finset.sum_empty, sub_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, mul_one]
    simp [sp]; ring
  · intro i hi hin t
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h1 : r (j+1) ≠ 0 := (hr _).ne'
    have h2 : r (j+2) ≠ 0 := (hr _).ne'
    have eL : AA r β κ1 (j+1+1) t + sp r β κ1 (j+1+1) * t / r (j+1+1) = β (j+1) * t := by
      simp only [AA, kap, sp]; field_simp; ring
    have eR : AA r β κ1 (j+1) t + sp r β κ1 (j+1+1) * t / r (j+1) = β (j+1) * t := by
      simp only [AA, sp]; field_simp; ring
    have hc := cc_succ r β κ1 (j+1) hi t
    refine ⟨?_, ?_⟩
    · simp only [rimPoint, eL, eR, hc]; push_cast; ring
    · rw [hc]
      have : cc r β κ1 (j + 1) t - I * ((r (j + 1) - r (j + 1 + 1) : ℝ) : ℂ) * exp (((β (j + 1) * t : ℝ) : ℂ) * I) -
          cc r β κ1 (j + 1) t = -(I * ((r (j + 1) - r (j + 1 + 1) : ℝ) : ℂ) * exp (((β (j + 1) * t : ℝ) : ℂ) * I)) := by ring
      rw [this, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hdec (j+1) hi hin])]
      ring

lemma kap_rel (r β : ℕ → ℝ) (κ1 : ℝ) (hr : ∀ i, 0 < r i) : ∀ i, 1 ≤ i →
    r i * kap r β κ1 i = r 1 * κ1 - ∑ j ∈ Finset.Ico 1 i, (r j - r (j+1)) * β j := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => simp [kap]
  | succ i hi ih =>
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Finset.sum_Ico_succ_top hi, ← sub_sub, ← ih]
    have h2 : r (j+2) ≠ 0 := (hr _).ne'
    show r (j+2) * (β (j+1) - r (j+1) * (β (j+1) - kap r β κ1 (j+1)) / r (j+2)) = _
    field_simp; ring

lemma track_eq (n : ℕ) (r β : ℕ → ℝ) (κ1 : ℝ) (t : ℝ) :
    track n r (cc r β κ1) (AA r β κ1) t =
      cc r β κ1 n t - I * (r n : ℂ) * exp (((kap r β κ1 n * t : ℝ) : ℂ) * I) := by
  simp [track, rimPoint, AA]

lemma pairs (F : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ Finset.Ico 1 (2*K+1), F j = ∑ k ∈ Finset.range K, (F (2*k+1) + F (2*k+2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2*(K+1)+1 = (2*K+1)+1+1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_range_succ]
    ring_nf

lemma cosser (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => (1 - Real.cos (2 * Real.pi * n * y)) / (n:ℝ)^2) (Real.pi^2 * (y - y^2)) := by
  have h1 := hasSum_one_div_nat_pow_mul_cos one_ne_zero hy
  have e : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval y = y^2 - y + 6⁻¹ :=
    bernoulliFun_two y
  rw [e] at h1
  have h3 := hasSum_zeta_two.sub h1
  have hfun : (fun n : ℕ => (1 - Real.cos (2 * Real.pi * n * y)) / (n:ℝ)^2) =
      fun b : ℕ => 1 / (b:ℝ)^2 - 1 / (b:ℝ)^(2*1) * Real.cos (2 * Real.pi * b * y) := by
    funext n; ring
  have hv : Real.pi^2 * (y - y^2) = Real.pi ^ 2 / 6 - (-1) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 /
      ((2 * 1).factorial : ℝ) * (y ^ 2 - y + 6⁻¹) := by norm_num [Nat.factorial]; ring
  rw [hfun, hv]; exact h3

lemma oddser (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    HasSum (fun k : ℕ => (1 - Real.cos (2 * Real.pi * (2 * (k:ℝ) + 1) * x)) / (2 * (k:ℝ) + 1)^2)
      (Real.pi^2 * x / 2) := by
  set f : ℕ → ℝ := fun n => (1 - Real.cos (2 * Real.pi * n * x)) / (n:ℝ)^2 with hf
  have hA := cosser x ⟨h0, by linarith⟩
  have hB := (cosser (2*x) ⟨by linarith, by linarith⟩).div_const 4
  have hE : HasSum (fun k => f (2*k)) (Real.pi^2 * (2*x - (2*x)^2) / 4) := by
    have hfun : (fun k => f (2*k)) = fun k : ℕ => (1 - Real.cos (2 * Real.pi * k * (2 * x))) / (k:ℝ)^2 / 4 := by
      funext k; simp only [hf]; push_cast
      rw [show 2 * Real.pi * (2 * (k:ℝ)) * x = 2 * Real.pi * k * (2 * x) by ring]
      rcases eq_or_ne (k:ℝ) 0 with hk | hk
      · simp [hk]
      · field_simp; ring
    rw [hfun]; exact hB
  have hO : Summable (fun k => f (2*k+1)) :=
    hA.summable.comp_injective (i := fun k => 2*k+1) (fun a b h => by simp at h; omega)
  have := tsum_even_add_odd hE.summable hO
  rw [hE.tsum_eq, hA.tsum_eq] at this
  have hO' := hO.hasSum
  have hfun : (fun k : ℕ => (1 - Real.cos (2 * Real.pi * (2 * (k:ℝ) + 1) * x)) / (2 * (k:ℝ) + 1)^2) =
      fun k => f (2*k+1) := by
    funext k; simp only [hf]; push_cast; ring_nf
  have hv : Real.pi^2 * x / 2 = ∑' k, f (2*k+1) := by linear_combination (-1:ℝ) * this
  rw [hfun, hv]; exact hO'

lemma im_nonneg (n : ℕ) (r s : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ) (hn : 1 ≤ n)
    (hrn : 0 < r n) (h : IsRolling n r s c A) (t : ℝ) :
    0 ≤ (track n r c A t).im := by
  have chain : ∀ i, 1 ≤ i → i ≤ n → ‖c i t - c 1 t‖ ≤ r 1 - r i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; simp
    | succ i hi ih =>
      intro hin
      have h3 := (h.2.2 i hi (by omega) t).2
      calc ‖c (i+1) t - c 1 t‖ ≤ ‖c (i+1) t - c i t‖ + ‖c i t - c 1 t‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (r i - r (i+1)) + (r 1 - r i) := by rw [h3]; gcongr; exact ih (by omega)
        _ = r 1 - r (i+1) := by ring
  have hci : (c 1 t).im = r 1 := by rw [(h.2.1 t).1]; simp
  have htr : ‖track n r c A t - c n t‖ = r n := by
    simp only [track, rimPoint, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrn, one_mul,
      mul_one]
  have hb : ‖track n r c A t - c 1 t‖ ≤ r 1 := by
    calc _ ≤ ‖track n r c A t - c n t‖ + ‖c n t - c 1 t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ r n + (r 1 - r n) := by rw [htr]; gcongr; exact chain n hn le_rfl
      _ = r 1 := by ring
  have h4 := Complex.abs_im_le_norm (track n r c A t - c 1 t)
  rw [Complex.sub_im, hci] at h4
  have := (abs_le.mp (h4.trans hb)).1
  linarith

lemma tube (m a' ε t P tail u : ℝ) (hm : 0 ≤ m) (ha : 0 < a') (haε : a' * (2 + m) < ε / 2)
    (ht0 : 0 ≤ tail) (ht1 : tail < ε / 2) (hsplit : P + tail = m * t) :
    |P + a' * (1 - Real.cos u) - m * (t - a' * Real.sin u)| < ε := by
  have hc1 := Real.cos_le_one u; have hc2 := Real.neg_one_le_cos u
  have hs3 := Real.sin_le_one u; have hs4 := Real.neg_one_le_sin u
  have hma : 0 ≤ m * a' := mul_nonneg hm ha.le
  have e1 : m * a' * Real.sin u ≤ m * a' := mul_le_of_le_one_right hma hs3
  have e2 := mul_le_mul_of_nonneg_left hs4 hma
  have e3 : a' * Real.cos u ≤ a' := mul_le_of_le_one_right ha.le hc1
  have e4 := mul_le_mul_of_nonneg_left hc2 ha.le
  rw [abs_lt]; constructor <;> linarith

lemma key (m X : ℝ) (hX : 0 < X) (hm : 0 ≤ m) :
    ApproximableOn (fun x => m * x) X := by
  intro ε hε
  set b : ℕ → ℝ := fun k => 4 * X * m / (Real.pi^2 * (2 * (k:ℝ) + 1)^2) with hb
  set ω : ℕ → ℝ := fun k => Real.pi * (2 * (k:ℝ) + 1) / X with hω
  have hb0 : ∀ k, 0 ≤ b k := fun k => by simp only [hb]; positivity
  have hser : ∀ t ∈ Set.Icc 0 X, HasSum (fun k => b k * (1 - Real.cos (ω k * t))) (m * t) := by
    intro t ht
    have h := (oddser (t / (2 * X)) (by have := ht.1; positivity)
      (by rw [div_le_iff₀ (by positivity)]; linarith [ht.2])).mul_left (4 * X * m / Real.pi^2)
    have hfun : (fun k => b k * (1 - Real.cos (ω k * t))) = fun k : ℕ => 4 * X * m / Real.pi^2 *
        ((1 - Real.cos (2 * Real.pi * (2 * (k:ℝ) + 1) * (t / (2 * X)))) / (2 * (k:ℝ) + 1)^2) := by
      funext k; simp only [hb, hω]
      rw [show 2 * Real.pi * (2 * (k:ℝ) + 1) * (t / (2 * X)) = Real.pi * (2 * (k:ℝ) + 1) / X * t by
        field_simp]
      have : (2 * (k:ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have hv : m * t = 4 * X * m / Real.pi^2 * (Real.pi^2 * (t / (2 * X)) / 2) := by
      field_simp; ring
    rw [hfun, hv]; exact h
  have hodd : Summable (fun k : ℕ => (1:ℝ) / ((2 * k + 1 : ℕ) : ℝ)^2) :=
    hasSum_zeta_two.summable.comp_injective (i := fun k => 2*k+1) (fun a b h => by simp at h; omega)
  have hgs : Summable (fun k => 2 * b k) := by
    have := hodd.mul_left (2 * (4 * X * m / Real.pi^2))
    have hfun : (fun k => 2 * b k) = fun i : ℕ => 2 * (4 * X * m / Real.pi ^ 2) * (1 / ((2 * i + 1 : ℕ) : ℝ) ^ 2) := by
      funext k; simp only [hb]; push_cast; field_simp
    rw [hfun]; exact this
  obtain ⟨K, hK, hKpos⟩ : ∃ K : ℕ, (∑' k, 2 * b (k + K)) < ε/2 ∧ (∀ k < K, 0 < b k) := by
    rcases hm.lt_or_eq with hm' | hm'
    · obtain ⟨K, hK⟩ := ((tendsto_sum_nat_add (fun k => 2 * b k)).eventually
        (Iio_mem_nhds (half_pos hε))).exists
      refine ⟨K, hK, fun k _ => ?_⟩
      simp only [hb]
      have : 0 < 4 * X * m := by positivity
      positivity
    · refine ⟨0, ?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      simp only [hb, ← hm']; simp; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (X * (2 + m) / (Real.pi * ε))
  have hN0 : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set a' : ℝ := X / (2 * Real.pi * N) with ha'
  have ha0 : 0 < a' := by positivity
  have haε : a' * (2 + m) < ε / 2 := by
    have h1 := (div_lt_iff₀ (by positivity)).mp hN
    rw [ha', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hXa : X / a' = N * (2 * Real.pi) := by rw [ha']; field_simp
  set n : ℕ := 2 * K + 1 with hn
  set d : ℕ → ℝ := fun j => b ((j - 1) / 2) / 2 with hd
  set β : ℕ → ℝ := fun j => if j % 2 = 0 then ω ((j - 1) / 2) else -ω ((j - 1) / 2) with hβ
  set r : ℕ → ℝ := fun i => a' + ∑ j ∈ Finset.Ico i n, d j with hr
  set κ1 : ℝ := -1 / r 1 with hκ1
  have hd0 : ∀ j, 0 ≤ d j := fun j => by simp only [hd]; have := hb0 ((j - 1) / 2); positivity
  have hrpos : ∀ i, 0 < r i := fun i => by
    simp only [hr]; have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.Ico i n) => hd0 j); linarith
  have hrstep : ∀ i, i < n → r i = d i + r (i+1) := fun i hi => by
    simp only [hr]; rw [Finset.sum_eq_sum_Ico_succ_bot hi]; ring
  have hdec : ∀ i, 1 ≤ i → i < n → r (i+1) < r i := fun i hi hin => by
    rw [hrstep i hin]
    have : 0 < d i := by
      simp only [hd]; have := hKpos ((i - 1) / 2) (by omega); positivity
    linarith
  have hrn : r n = a' := by simp [hr]
  have hdiff : ∀ j ∈ Finset.Ico 1 n, r j - r (j+1) = d j := fun j hj => by
    rw [hrstep j (Finset.mem_Ico.mp hj).2]; ring
  have hd1 : ∀ k, d (2*k+1) = b k / 2 := fun k => by
    simp only [hd]; rw [show (2*k+1-1)/2 = k by omega]
  have hd2 : ∀ k, d (2*k+2) = b k / 2 := fun k => by
    simp only [hd]; rw [show (2*k+2-1)/2 = k by omega]
  have hβ1 : ∀ k, β (2*k+1) = -ω k := fun k => by
    simp only [hβ]; rw [show (2*k+1-1)/2 = k by omega, if_neg (by omega)]
  have hβ2 : ∀ k, β (2*k+2) = ω k := fun k => by
    simp only [hβ]; rw [show (2*k+2-1)/2 = k by omega, if_pos (by omega)]
  have hsumdβ : ∑ j ∈ Finset.Ico 1 n, (r j - r (j+1)) * β j = 0 := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [hdiff j hj]), hn, pairs]
    simp [hd1, hd2, hβ1, hβ2]
  have hr1 : r 1 * κ1 = -1 := by simp only [hκ1]; field_simp [(hrpos 1).ne']
  have hkn : kap r β κ1 n = -1 / a' := by
    have := kap_rel r β κ1 hrpos n (by omega)
    rw [hsumdβ, hr1, hrn] at this
    field_simp; linarith
  have hr1' : r 1 = a' + ∑ k ∈ Finset.range K, b k := by
    simp only [hr]; rw [hn, pairs]; simp [hd1, hd2]
  have hre : ∀ t, (track n r (cc r β κ1) (AA r β κ1) t).re = t - a' * Real.sin (t / a') := by
    intro t
    rw [track_eq, hkn, hrn]
    simp only [cc, Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.mul_im]
    rw [Finset.sum_congr rfl (fun j hj => by rw [hdiff j hj]), hn, pairs]
    simp only [hd1, hd2, hβ1, hβ2, hr1]
    have : ∀ k ∈ Finset.range K, (0 * (b k / 2) - 1 * 0) * Real.cos (-ω k * t) - (0 * 0 + 1 * (b k / 2)) * Real.sin (-ω k * t) +
        ((0 * (b k / 2) - 1 * 0) * Real.cos (ω k * t) - (0 * 0 + 1 * (b k / 2)) * Real.sin (ω k * t)) = 0 := by
      intro k _; rw [neg_mul, Real.sin_neg, Real.cos_neg]; ring
    rw [Finset.sum_congr rfl this]
    rw [show -1 / a' * t = -(t / a') by ring, Real.sin_neg]
    simp
  have him : ∀ t, (track n r (cc r β κ1) (AA r β κ1) t).im =
      (∑ k ∈ Finset.range K, b k * (1 - Real.cos (ω k * t))) + a' * (1 - Real.cos (t / a')) := by
    intro t
    rw [track_eq, hkn, hrn]
    simp only [cc, Complex.sub_im, Complex.add_im, Complex.im_sum, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.mul_im]
    rw [Finset.sum_congr rfl (fun j hj => by rw [hdiff j hj]), hn, pairs, hr1']
    simp only [hd1, hd2, hβ1, hβ2]
    rw [show -1 / a' * t = -(t / a') by ring, Real.cos_neg]
    simp only [neg_mul, Real.cos_neg, mul_sub, Finset.sum_sub_distrib]
    simp only [zero_mul, mul_zero, sub_zero, zero_add, one_mul, mul_one, add_zero, sub_self, zero_sub,
      neg_zero, ← add_mul, add_halves]
    ring
  have hsX : ∀ t, Real.sin (t / a') = -Real.sin ((X - t) / a') := by
    intro t
    rw [show t / a' = N * (2 * Real.pi) - (X - t) / a' by rw [← hXa]; ring, Real.sin_sub,
      Real.sin_periodic.nat_mul_eq N, Real.cos_periodic.nat_mul_eq N]
    simp
  refine ⟨n, r, sp r β κ1, cc r β κ1, AA r β κ1, X, by omega, hdec, by rw [hrn]; exact ha0,
    rolling n r β κ1 hrpos hdec, hX.le, ?_, ?_⟩
  · intro t ht
    rw [hre, him]
    beta_reduce
    have hu0 : 0 ≤ t / a' := div_nonneg ht.1 ha0.le
    have hs1 := Real.sin_le hu0
    have hs2 := Real.sin_le (div_nonneg (sub_nonneg.mpr ht.2) ha0.le)
    refine ⟨?_, ?_, ?_⟩
    · have : a' * Real.sin (t / a') ≤ a' * (t / a') := mul_le_mul_of_nonneg_left hs1 ha0.le
      rw [mul_div_cancel₀ _ ha0.ne'] at this; linarith
    · rw [hsX t]
      have : a' * Real.sin ((X - t) / a') ≤ a' * ((X - t) / a') := mul_le_mul_of_nonneg_left hs2 ha0.le
      rw [mul_div_cancel₀ _ ha0.ne'] at this; linarith
    · have hs := (hser t ht).summable
      have hsplit := hs.sum_add_tsum_nat_add K
      rw [(hser t ht).tsum_eq] at hsplit
      have htail0 : 0 ≤ ∑' k, b (k + K) * (1 - Real.cos (ω (k + K) * t)) :=
        tsum_nonneg (fun k => mul_nonneg (hb0 _) (by linarith [Real.cos_le_one (ω (k+K) * t)]))
      have htail1 : ∑' k, b (k + K) * (1 - Real.cos (ω (k + K) * t)) ≤ ∑' k, 2 * b (k + K) :=
        Summable.tsum_le_tsum (fun k => by nlinarith [hb0 (k+K), Real.neg_one_le_cos (ω (k+K) * t)])
          ((summable_nat_add_iff K).mpr hs) ((summable_nat_add_iff K).mpr hgs)
      exact tube m a' ε t _ _ (t / a') hm ha0 haε htail0 (lt_of_le_of_lt htail1 hK) hsplit
  · rw [hre, show X / a' = N * (2 * Real.pi) from hXa, Real.sin_periodic.nat_mul_eq N]; simp

end OMA.P75205

theorem OMA.solution : type_of% @OMA.S_mo_75205.main := by
  intro m X hX
  constructor
  · intro h
    by_contra hm
    push Not at hm
    obtain ⟨n, r, s, c, A, T, hn, _, hrn, hroll, hT, hin, hend⟩ := h (-m * X) (by nlinarith)
    have h1 := OMA.P75205.im_nonneg n r s c A hn hrn hroll T
    have h2 := (hin T ⟨hT, le_rfl⟩).2.2
    rw [hend] at h2
    have h3 := le_abs_self ((OMA.S_mo_75205.track n r c A T).im - m * X)
    linarith
  · intro hm
    exact OMA.P75205.key m X hX hm
