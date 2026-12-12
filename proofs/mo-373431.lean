import OMAStatements.S_mo_373431
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_373431

open ComplexConjugate

theorem nsq_crit (γ : ℝ) : Complex.normSq (critZero γ) = 1 / 4 + γ ^ 2 := by
  simp [critZero, Complex.normSq_apply]; ring

theorem nsq_crit_pos (γ : ℝ) : 0 < Complex.normSq (critZero γ) := by
  rw [nsq_crit]; positivity

theorem one_sub_crit (γ : ℝ) : 1 - critZero γ = conj (critZero γ) := by
  apply Complex.ext <;> (simp [critZero]; try norm_num)

theorem crit_ne (γ : ℝ) : critZero γ ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [critZero] at this

theorem lt_eq (r : ℕ) (γ : ℝ) :
    lehmerTerm r (critZero γ) = (critZero γ)⁻¹ ^ r + conj ((critZero γ)⁻¹ ^ r) := by
  unfold lehmerTerm
  rw [one_sub_crit, map_pow, map_inv₀]

theorem lt_im (r : ℕ) (γ : ℝ) : (lehmerTerm r (critZero γ)).im = 0 := by
  rw [lt_eq, Complex.add_im, Complex.conj_im]; ring

theorem lt_re (r : ℕ) (γ : ℝ) :
    (lehmerTerm r (critZero γ)).re = 2 * ((critZero γ)⁻¹ ^ r).re := by
  rw [lt_eq, Complex.add_re, Complex.conj_re]; ring

theorem inv_re_crit (γ : ℝ) :
    ((critZero γ)⁻¹).re = (1 / 2) / Complex.normSq (critZero γ) := by
  rw [Complex.inv_re]; simp [critZero]

theorem inv_im_crit (γ : ℝ) :
    ((critZero γ)⁻¹).im = -γ / Complex.normSq (critZero γ) := by
  rw [Complex.inv_im]; simp [critZero]

theorem nsq_pow_inv (r : ℕ) (γ : ℝ) :
    Complex.normSq ((critZero γ)⁻¹ ^ r) * Complex.normSq (critZero γ) ^ r = 1 := by
  rw [map_pow, map_inv₀, ← mul_pow, inv_mul_cancel₀ (nsq_crit_pos γ).ne', one_pow]

theorem part1_ub (γ : ℝ) (r : ℕ) :
    ((lehmerTerm r (critZero γ)).re) ^ 2 ≤ 4 / (Complex.normSq (critZero γ)) ^ r := by
  rw [lt_re]
  have h1 := Complex.re_sq_le_normSq ((critZero γ)⁻¹ ^ r)
  have h2 := nsq_pow_inv r γ
  have hp : 0 < Complex.normSq (critZero γ) ^ r := pow_pos (nsq_crit_pos γ) r
  rw [le_div_iff₀ hp]
  nlinarith

theorem part1_lb (γ : ℝ) (r : ℕ) :
    ((lehmerTerm r (critZero γ)).re) ^ 2 * (Complex.normSq (critZero γ)) ^ r +
      ((lehmerTerm (r + 1) (critZero γ)).re) ^ 2 * (Complex.normSq (critZero γ)) ^ (r + 1) ≥
        2 * γ ^ 2 / Complex.normSq (critZero γ) := by
  rw [lt_re, lt_re, pow_succ ((critZero γ)⁻¹), Complex.mul_re, inv_re_crit, inv_im_crit]
  have h2 := nsq_pow_inv r γ
  set R := Complex.normSq (critZero γ) with hR
  have hRpos : 0 < R := nsq_crit_pos γ
  have hRv : R = 1 / 4 + γ ^ 2 := nsq_crit γ
  set a := (critZero γ)⁻¹ ^ r
  set X := a.re
  set Y := a.im
  set T := R ^ r
  have hT : (X ^ 2 + Y ^ 2) * T = 1 := by
    rw [← h2, Complex.normSq_apply]; ring
  rw [show R ^ (r + 1) = T * R from pow_succ R r, ge_iff_le, div_le_iff₀ hRpos]
  have key : (2 * X) ^ 2 * T * R + (2 * (X * (1 / 2 / R) - Y * (-γ / R))) ^ 2 * (T * R) * R
      - 2 * γ ^ 2 = T * (2 * (X + γ * Y) ^ 2 + 2 * γ ^ 2 * X ^ 2) := by
    field_simp
    rw [hRv]
    linear_combination 2 * γ ^ 2 * hT
  have hTpos : 0 < T := pow_pos hRpos r
  nlinarith [sq_nonneg (X + γ * Y), sq_nonneg (γ * X)]

end OMA.S_mo_373431
namespace OMA.S_mo_373431

open ComplexConjugate

theorem p5a (ρ : ℂ) (hρ : ρ ≠ 0) : Complex.normSq (1 - ρ⁻¹) = 1 ↔ ρ.re = 1 / 2 := by
  have e : 1 - ρ⁻¹ = (ρ - 1) / ρ := by field_simp
  have hn : Complex.normSq ρ ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
  rw [e, map_div₀, div_eq_one_iff_eq hn, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; ring

theorem kl_eq (n : ℕ) (γ : ℝ) :
    keiperLiTerm n (critZero γ) =
      (1 - (1 - (critZero γ)⁻¹) ^ n) + (1 - conj ((1 - (critZero γ)⁻¹) ^ n)) := by
  unfold keiperLiTerm
  rw [one_sub_crit, map_pow, map_sub, map_one, map_inv₀]

theorem w_nsq (γ : ℝ) (n : ℕ) : Complex.normSq ((1 - (critZero γ)⁻¹) ^ n) = 1 := by
  rw [map_pow, (p5a _ (crit_ne γ)).mpr (by simp [critZero]), one_pow]

theorem kl_re (n : ℕ) (γ : ℝ) :
    (keiperLiTerm n (critZero γ)).re = 2 - 2 * ((1 - (critZero γ)⁻¹) ^ n).re := by
  rw [kl_eq]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.conj_re]
  ring

theorem kl_im (n : ℕ) (γ : ℝ) : (keiperLiTerm n (critZero γ)).im = 0 := by
  rw [kl_eq]
  simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.conj_im]
  ring

theorem w_re_bound (n : ℕ) (γ : ℝ) :
    -1 ≤ ((1 - (critZero γ)⁻¹) ^ n).re ∧ ((1 - (critZero γ)⁻¹) ^ n).re ≤ 1 := by
  have h1 := Complex.re_sq_le_normSq ((1 - (critZero γ)⁻¹) ^ n)
  rw [w_nsq] at h1
  constructor <;> nlinarith

theorem p5c (γ : ℝ) (hγ : 0 < γ) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ (keiperLiTerm n (critZero γ)).re := by
  set w := 1 - (critZero γ)⁻¹ with hw
  have hnorm : ‖w‖ = 1 := by
    have := w_nsq γ 1
    rw [pow_one, Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg w]
  have hw1 : w ≠ 1 := by
    intro h
    have : (critZero γ)⁻¹ = 0 := by
      have h' := congrArg (fun t => 1 - t) h
      simp only [hw, sub_sub_cancel, sub_self] at h'
      exact h'
    exact inv_ne_zero (crit_ne γ) this
  set θ := Complex.arg w
  have hrep : w = Complex.exp (θ * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hnorm] at this
    simp only [Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hθ0 : θ ≠ 0 := by
    intro h
    apply hw1
    rw [hrep, h]; simp
  have hθle : |θ| ≤ Real.pi := by
    rw [abs_le]; exact ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩
  have hφ : 0 < |θ| := abs_pos.mpr hθ0
  set n := ⌈(Real.pi / 2) / |θ|⌉₊
  have hn1 : 1 ≤ n := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h
    rw [Nat.ceil_eq_zero] at h
    have : 0 < Real.pi / 2 / |θ| := by positivity
    linarith
  have hge : Real.pi / 2 ≤ n * |θ| := by
    have := Nat.le_ceil ((Real.pi / 2) / |θ|)
    rwa [div_le_iff₀ hφ] at this
  have hlt : (n : ℝ) * |θ| < Real.pi / 2 + |θ| := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (Real.pi / 2) / |θ| by positivity)
    have h2 : (n : ℝ) < Real.pi / 2 / |θ| + 1 := this
    have h3 := mul_lt_mul_of_pos_right h2 hφ
    rw [add_mul, div_mul_cancel₀ _ hφ.ne', one_mul] at h3
    exact h3
  have hre : (w ^ n).re = Real.cos (n * |θ|) := by
    rw [hrep, ← Complex.exp_nat_mul]
    have : (n : ℂ) * (θ * Complex.I) = ((n * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
    rcases abs_choice θ with h | h
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  have hcos : Real.cos (n * |θ|) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith)
  refine ⟨n, hn1, ?_⟩
  rw [kl_re]
  rw [← hw] at *
  linarith

theorem part5 :
    ((∀ ρ : ℂ, ρ ≠ 0 → (Complex.normSq (1 - ρ⁻¹) = 1 ↔ ρ.re = 1 / 2)) ∧
     (∀ (γ : ℝ) (n : ℕ),
       (keiperLiTerm n (critZero γ)).im = 0 ∧
       0 ≤ (keiperLiTerm n (critZero γ)).re ∧
       (keiperLiTerm n (critZero γ)).re ≤ 4) ∧
     (∀ γ : ℝ, 0 < γ →
       ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ (keiperLiTerm n (critZero γ)).re)) := by
  refine ⟨p5a, ?_, p5c⟩
  intro γ n
  have := w_re_bound n γ
  refine ⟨kl_im n γ, ?_, ?_⟩ <;> rw [kl_re] <;> linarith

end OMA.S_mo_373431
namespace OMA.S_mo_373431

theorem sumC_eq (n : ℕ) (f : ℕ → ℂ) : sumC n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem sumR_eq (n : ℕ) (f : ℕ → ℝ) : sumR n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

def NewtonP (c p : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, (n : ℂ) * c n + ∑ j ∈ Finset.range n, p j * c (n - 1 - j) = 0

theorem tele (a : ℂ) (c : ℕ → ℂ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), a ^ (j + 1) * mulLinearFactor a c (k - j) = a * c k := by
  induction k with
  | zero => simp [mulLinearFactor]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have : ∑ j ∈ Finset.range (k + 1), a ^ (j + 1 + 1) * mulLinearFactor a c (k + 1 - (j + 1))
        = a * ∑ j ∈ Finset.range (k + 1), a ^ (j + 1) * mulLinearFactor a c (k - j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show k + 1 - (j + 1) = k - j by omega, pow_succ]
      ring
    rw [this, ih]
    simp only [zero_add, pow_one, Nat.sub_zero, mulLinearFactor]
    ring

theorem newton_step (a : ℂ) (c p : ℕ → ℂ) (h : NewtonP c p) :
    NewtonP (mulLinearFactor a c) (fun j => p j + a ^ (j + 1)) := by
  intro n
  cases n with
  | zero => simp
  | succ k =>
    have hk1 := h (k + 1)
    have hk := h k
    simp only [Nat.add_sub_cancel] at hk1 ⊢
    simp only [add_mul, Finset.sum_add_distrib]
    rw [tele]
    -- split Σ p_j c'_{k-j}
    have hs : ∑ j ∈ Finset.range (k + 1), p j * mulLinearFactor a c (k - j) =
        ∑ j ∈ Finset.range (k + 1), p j * c (k - j) -
          a * ∑ j ∈ Finset.range k, p j * c (k - 1 - j) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, Finset.mul_sum]
      have : ∑ j ∈ Finset.range k, p j * mulLinearFactor a c (k - j) =
          ∑ j ∈ Finset.range k, (p j * c (k - j) - a * (p j * c (k - 1 - j))) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [show k - j = (k - 1 - j) + 1 by omega]
        simp only [mulLinearFactor]
        ring
      rw [this, Finset.sum_sub_distrib]
      simp only [mulLinearFactor]
      ring
    rw [hs]
    have hc : mulLinearFactor a c (k + 1) = c (k + 1) - a * c k := rfl
    rw [hc]
    push_cast at hk1 ⊢
    linear_combination hk1 - a * hk

theorem newton_base (ρ : ℕ → ℂ) : NewtonP (pairProdCoeff 0 ρ) (fun j => lehmerPartial (j + 1) 0 ρ) := by
  intro n
  cases n with
  | zero => simp
  | succ k =>
    have : pairProdCoeff 0 ρ (k + 1) = 0 := rfl
    rw [this, mul_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j _
    have : lehmerPartial (j + 1) 0 ρ = 0 := rfl
    show lehmerPartial (j + 1) 0 ρ * _ = 0
    rw [this, zero_mul]

theorem newton_all (m : ℕ) (ρ : ℕ → ℂ) :
    NewtonP (pairProdCoeff m ρ) (fun j => lehmerPartial (j + 1) m ρ) := by
  induction m with
  | zero => exact newton_base ρ
  | succ m ih =>
    have h1 := newton_step (ρ m)⁻¹ _ _ ih
    have h2 := newton_step (1 - ρ m)⁻¹ _ _ h1
    have hc : pairProdCoeff (m + 1) ρ =
        mulLinearFactor (1 - ρ m)⁻¹ (mulLinearFactor (ρ m)⁻¹ (pairProdCoeff m ρ)) := by
      funext n; rfl
    have hp : (fun j => lehmerPartial (j + 1) (m + 1) ρ) =
        (fun j => lehmerPartial (j + 1) m ρ + (ρ m)⁻¹ ^ (j + 1) + (1 - ρ m)⁻¹ ^ (j + 1)) := by
      funext j
      show lehmerPartial (j + 1) m ρ + lehmerTerm (j + 1) (ρ m) = _
      unfold lehmerTerm
      ring
    rw [hc, hp]
    exact h2

theorem part4 (m : ℕ) (ρ : ℕ → ℂ) (n : ℕ) (_ : 1 ≤ n) :
      (n : ℂ) * pairProdCoeff m ρ n +
      sumC n (fun j => lehmerPartial (j + 1) m ρ * pairProdCoeff m ρ (n - 1 - j)) = 0 := by
  rw [sumC_eq]
  exact newton_all m ρ n

end OMA.S_mo_373431
namespace OMA.S_mo_373431

theorem part3 (r : ℕ) (γ : ℝ) (hr : 1 ≤ r) (hγ : 0 < γ) :
    ∃ γ' : ℝ, γ < γ' ∧
      (2 : ℝ) / 3 < (Complex.normSq (critZero γ) / Complex.normSq (critZero γ')) ^ r := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  set t : ℝ := 1 / (24 * r * (2 * γ + 1)) with ht
  have htpos : 0 < t := by positivity
  have hrt : (r : ℝ) * t * (2 * γ + 1) = 1 / 24 := by
    rw [ht]; field_simp
  have ht1 : t ≤ 1 := by
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (1 : ℝ) ≤ 2 * γ + 1 := by linarith
    have : t * 1 ≤ t * (r * (2 * γ + 1)) := by
      apply mul_le_mul_of_nonneg_left _ htpos.le; nlinarith
    nlinarith
  refine ⟨γ + t, by linarith, ?_⟩
  rw [nsq_crit, nsq_crit]
  set R := 1 / 4 + γ ^ 2
  set R' := 1 / 4 + (γ + t) ^ 2
  have hR : 0 < R := by positivity
  have hR' : 1 / 4 ≤ R' := by have := sq_nonneg (γ + t); simp only [R']; linarith
  have hR'pos : 0 < R' := by linarith
  have hdiff : R' - R ≤ t * (2 * γ + 1) := by
    simp only [R, R']; nlinarith
  set a := R / R' - 1
  have ha : -2 ≤ a := by
    have : 0 ≤ R / R' := by positivity
    linarith
  have hb := one_add_mul_le_pow ha r
  rw [show 1 + a = R / R' by ring] at hb
  have hra : (r : ℝ) * a > -1 / 3 := by
    have e : a = -(R' - R) / R' := by simp only [a]; field_simp; ring
    rw [e, gt_iff_lt, mul_div_assoc', lt_div_iff₀ hR'pos]
    have : (r : ℝ) * (R' - R) ≤ r * (t * (2 * γ + 1)) :=
      mul_le_mul_of_nonneg_left hdiff hrpos.le
    nlinarith
  linarith

theorem sumC_re (M : ℕ) (f : ℕ → ℂ) : (sumC M f).re = sumR M (fun j => (f j).re) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    show (sumC M f + f M).re = sumR M (fun j => (f j).re) + (f M).re
    rw [Complex.add_re, ih]

theorem term_bound (γ Rt : ℝ) (hRt : 0 < Rt) (hle : Rt ≤ Complex.normSq (critZero γ))
    (r : ℕ) (hr : 2 ≤ r) :
    |(lehmerTerm r (critZero γ)).re| ≤
      4 * (Complex.normSq (critZero γ))⁻¹ / Rt ^ (r / 2 - 1) := by
  have hub := part1_ub γ r
  set R := Complex.normSq (critZero γ) with hRdef
  have hR4 : 1 / 4 ≤ R := by rw [hRdef, nsq_crit]; nlinarith [sq_nonneg γ]
  have hRpos : 0 < R := by linarith
  set g := (lehmerTerm r (critZero γ)).re
  obtain ⟨m, hm⟩ : ∃ m, r / 2 - 1 = m := ⟨_, rfl⟩
  rw [hm]
  have hr2 : r = 2 * (m + 1) + r % 2 := by omega
  have he : r % 2 = 0 ∨ r % 2 = 1 := Nat.mod_two_eq_zero_or_one r
  have hRe : 1 / 4 ≤ R ^ (r % 2) := by
    rcases he with h | h
    · rw [h, pow_zero]; norm_num
    · rw [h, pow_one]; exact hR4
  have hRr : R ^ r = (R * R ^ m) ^ 2 * R ^ (r % 2) := by
    conv_lhs => rw [hr2]
    ring
  have hP : 0 < R * R ^ m := by positivity
  have hg2 : g ^ 2 ≤ (4 / (R * R ^ m)) ^ 2 := by
    rw [hRr] at hub
    rw [div_pow]
    calc g ^ 2 ≤ 4 / ((R * R ^ m) ^ 2 * R ^ (r % 2)) := hub
      _ ≤ 4 / ((R * R ^ m) ^ 2 * (1 / 4)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_left hRe (by positivity)
      _ = 4 ^ 2 / (R * R ^ m) ^ 2 := by field_simp
  have hg : |g| ≤ 4 / (R * R ^ m) := by
    have := sq_le_sq.mp hg2
    rwa [abs_of_pos (by positivity : (0 : ℝ) < 4 / (R * R ^ m))] at this
  have hPm : Rt ^ m ≤ R ^ m := pow_le_pow_left₀ hRt.le hle m
  calc |g| ≤ 4 / (R * R ^ m) := hg
    _ = 4 * R⁻¹ / R ^ m := by field_simp
    _ ≤ 4 * R⁻¹ / Rt ^ m := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hPm

theorem part2a (M : ℕ) (γtail : ℕ → ℝ) (Rtail C : ℝ)
      (hRt : 0 < Rtail)
      (hle : ∀ j, j < M → Rtail ≤ Complex.normSq (critZero (γtail j)))
      (hC : sumR M (fun j => (Complex.normSq (critZero (γtail j)))⁻¹) ≤ C)
      (r : ℕ) (hr : 2 ≤ r) :
        |(sumC M (fun j => lehmerTerm r (critZero (γtail j)))).re| ≤
          4 * C / Rtail ^ (r / 2 - 1) := by
  rw [sumC_re, sumR_eq]
  rw [sumR_eq] at hC
  have hP : 0 < Rtail ^ (r / 2 - 1) := pow_pos hRt _
  calc _ ≤ ∑ i ∈ Finset.range M, |(lehmerTerm r (critZero (γtail i))).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range M,
          4 * (Complex.normSq (critZero (γtail i)))⁻¹ / Rtail ^ (r / 2 - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        exact term_bound _ _ hRt (hle i (Finset.mem_range.mp hi)) r hr
    _ = 4 / Rtail ^ (r / 2 - 1) *
          ∑ i ∈ Finset.range M, (Complex.normSq (critZero (γtail i)))⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ 4 / Rtail ^ (r / 2 - 1) * C := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = 4 * C / Rtail ^ (r / 2 - 1) := by ring

end OMA.S_mo_373431
namespace OMA.S_mo_373431

theorem LE_bound (Rt C : ℝ) (hRt : 0 < Rt) (s : ℕ) (hs : 2 ≤ s) :
    (4 * C / Rt ^ (s / 2 - 1)) ^ 2 ≤ 16 * C ^ 2 * (Rt ^ 2 + Rt ^ 3) / Rt ^ s := by
  obtain ⟨m, hm⟩ : ∃ m, s / 2 - 1 = m := ⟨_, rfl⟩
  rw [hm]
  have hs2 : s = 2 * m + (2 + s % 2) := by omega
  have he : s % 2 = 0 ∨ s % 2 = 1 := Nat.mod_two_eq_zero_or_one s
  have hle : Rt ^ (2 + s % 2) ≤ Rt ^ 2 + Rt ^ 3 := by
    rcases he with h | h
    · rw [h]; have : 0 ≤ Rt ^ 3 := by positivity
      simp; linarith
    · rw [h]; have : 0 ≤ Rt ^ 2 := by positivity
      simp; linarith
  have hRs : Rt ^ s = (Rt ^ m) ^ 2 * Rt ^ (2 + s % 2) := by
    conv_lhs => rw [hs2]
    ring
  have hP : 0 < Rt ^ m := pow_pos hRt m
  rw [hRs, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h0 : 0 ≤ (4 * C) ^ 2 * (Rt ^ m) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hle h0
  nlinarith [this]

theorem L_sq (g g' E B K : ℝ) (h : |g - g'| ≤ E) (hg' : g' ^ 2 ≤ B) (hE : E ^ 2 ≤ K) :
    g ^ 2 ≤ 2 * B + 2 * K := by
  have h1 : (g - g') ^ 2 ≤ E ^ 2 := by
    have := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    exact this
  nlinarith [sq_nonneg (g - 2 * g'), sq_nonneg g', sq_nonneg (g + g')]

theorem L_glem (A0 B Rt q K c' v : ℝ) (s : ℕ) (hA : 0 < A0) (hB : 0 < B) (hRt : 0 < Rt)
    (h1 : A0 ≤ q * B) (h2 : A0 ≤ q * Rt) (hK : 0 ≤ K)
    (hc : c' ≤ v * A0 ^ s) (hv : v ≤ 8 / B ^ s + 2 * K / Rt ^ s) :
    c' ≤ (8 + 2 * K) * q ^ s := by
  have hq1 : A0 / B ≤ q := by rw [div_le_iff₀ hB]; exact h1
  have hq2 : A0 / Rt ≤ q := by rw [div_le_iff₀ hRt]; exact h2
  have p1 : (A0 / B) ^ s ≤ q ^ s := pow_le_pow_left₀ (by positivity) hq1 s
  have p2 : (A0 / Rt) ^ s ≤ q ^ s := pow_le_pow_left₀ (by positivity) hq2 s
  have hAs : 0 < A0 ^ s := pow_pos hA s
  have e : (8 / B ^ s + 2 * K / Rt ^ s) * A0 ^ s = 8 * (A0 / B) ^ s + 2 * K * (A0 / Rt) ^ s := by
    rw [div_pow, div_pow]
    field_simp
  calc c' ≤ v * A0 ^ s := hc
    _ ≤ (8 / B ^ s + 2 * K / Rt ^ s) * A0 ^ s := mul_le_mul_of_nonneg_right hv hAs.le
    _ = 8 * (A0 / B) ^ s + 2 * K * (A0 / Rt) ^ s := e
    _ ≤ 8 * q ^ s + 2 * K * q ^ s := by nlinarith
    _ = (8 + 2 * K) * q ^ s := by ring

theorem part2b (N : ℕ) (ρ : ℕ → ℂ) (γN Rtail C y0 ε : ℝ)
      (hγN : 0 < γN)
      (hρN : ρ N = critZero γN)
      (hRt : Complex.normSq (critZero γN) < Rtail)
      (hC : 0 ≤ C)
      (hy0 : 0 < y0)
      (hε : 0 < ε) :
      ∃ rStar : ℕ, ∀ (r : ℕ) (σ : ℕ → ℂ),
        rStar ≤ r →
        |(σ r - lehmerPartial r (N + 1) ρ).re| ≤ 4 * C / Rtail ^ (r / 2 - 1) →
        |(σ (r + 1) - lehmerPartial (r + 1) (N + 1) ρ).re| ≤ 4 * C / Rtail ^ ((r + 1) / 2 - 1) →
        ∀ y : ℝ, y0 ≤ y →
          recoveryResidual r N σ ρ (critZero y) = 0 →
          recoveryResidual (r + 1) N σ ρ (critZero y) = 0 →
          |y - γN| < ε := by
  set RN := Complex.normSq (critZero γN) with hRNdef
  have hRNv : RN = 1 / 4 + γN ^ 2 := nsq_crit γN
  have hRNpos : 0 < RN := nsq_crit_pos γN
  have hRtpos : 0 < Rtail := lt_trans hRNpos hRt
  set δ := ε * γN with hδ
  have hδpos : 0 < δ := by positivity
  set K := 16 * C ^ 2 * (Rtail ^ 2 + Rtail ^ 3) with hK
  have hKnn : 0 ≤ K := by positivity
  set c1 := y0 ^ 2 / (1 / 4 + y0 ^ 2) with hc1
  set c2 := γN ^ 2 / RN with hc2
  have hc1pos : 0 < c1 := by positivity
  have hc2pos : 0 < c2 := by positivity
  set c := min c1 c2
  have hcpos : 0 < c := lt_min hc1pos hc2pos
  set q := max ((RN - δ) / RN) (max (RN / (RN + δ)) (RN / Rtail)) with hq
  have hq0 : 0 ≤ q := le_trans (by positivity) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hq1 : q < 1 := by
    apply max_lt
    · rw [div_lt_one hRNpos]; linarith
    · apply max_lt
      · rw [div_lt_one (by linarith)]; linarith
      · rw [div_lt_one hRtpos]; exact hRt
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (show 0 < c / (8 + 2 * K) by positivity) hq1
  refine ⟨n0 + 2, ?_⟩
  intro r σ hr h1 h2 y hy hres1 hres2
  by_contra hcon
  have hcon' : ε ≤ |y - γN| := not_lt.mp hcon
  have hypos : 0 < y := lt_of_lt_of_le hy0 hy
  set Rx := Complex.normSq (critZero y) with hRxdef
  have hRxv : Rx = 1 / 4 + y ^ 2 := nsq_crit y
  have hRxpos : 0 < Rx := nsq_crit_pos y
  -- residual differences
  have hdiff : ∀ s, recoveryResidual s N σ ρ (critZero y) = 0 →
      (σ s - lehmerPartial s (N + 1) ρ).re =
        (lehmerTerm s (critZero y)).re - (lehmerTerm s (critZero γN)).re := by
    intro s hs
    unfold recoveryResidual at hs
    have e1 : σ s = lehmerPartial s N ρ + lehmerTerm s (critZero y) := sub_eq_zero.mp hs
    have e2 : lehmerPartial s (N + 1) ρ = lehmerPartial s N ρ + lehmerTerm s (ρ N) := rfl
    rw [e1, e2, hρN]
    simp only [Complex.sub_re, Complex.add_re]
    ring
  rw [hdiff r hres1] at h1
  rw [hdiff (r + 1) hres2] at h2
  -- the power bound
  have hpow : ∀ s, n0 ≤ s → (8 + 2 * K) * q ^ s < c := by
    intro s hs
    have : q ^ s ≤ q ^ n0 := pow_le_pow_of_le_one hq0 hq1.le hs
    have h8 : 0 < 8 + 2 * K := by positivity
    calc (8 + 2 * K) * q ^ s ≤ (8 + 2 * K) * q ^ n0 := mul_le_mul_of_nonneg_left this h8.le
      _ < (8 + 2 * K) * (c / (8 + 2 * K)) := mul_lt_mul_of_pos_left hn0 h8
      _ = c := by field_simp
  -- uniform estimate on the difference for s ∈ {r, r+1}
  have hE : ∀ s, (s = r ∨ s = r + 1) →
      |(lehmerTerm s (critZero y)).re - (lehmerTerm s (critZero γN)).re| ≤
        4 * C / Rtail ^ (s / 2 - 1) := by
    rintro s (rfl | rfl)
    · exact h1
    · exact h2
  -- separation of radii
  have hsep : Rx ≤ RN - δ ∨ RN + δ ≤ Rx := by
    rw [hRxv, hRNv, hδ]
    rcases le_abs'.mp hcon' with h | h
    · left; nlinarith
    · right; nlinarith
  rcases hsep with hA | hB
  · -- case A : the candidate is too low
    have hlb := part1_lb y r
    rw [← hRxdef] at hlb
    have hyc : 2 * c1 ≤ 2 * y ^ 2 / Rx := by
      rw [hc1, hRxv, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg y, sq_nonneg y0, mul_le_mul hy hy hy0.le hypos.le]
    obtain ⟨s, hs, hsv⟩ : ∃ s, (s = r ∨ s = r + 1) ∧
        c1 ≤ ((lehmerTerm s (critZero y)).re) ^ 2 * Rx ^ s := by
      by_contra hno
      push Not at hno
      have a1 := hno r (Or.inl rfl)
      have a2 := hno (r + 1) (Or.inr rfl)
      linarith
    have hs2 : 2 ≤ s ∧ n0 ≤ s := by rcases hs with rfl | rfl <;> omega
    have hv := L_sq _ _ _ _ _ (hE s hs) (part1_ub γN s) (LE_bound Rtail C hRtpos s hs2.1)
    rw [← hRNdef] at hv
    have hfin := L_glem Rx RN Rtail q K c1 _ s hRxpos hRNpos hRtpos
      (by
        have : (RN - δ) / RN * RN ≤ q * RN :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hRNpos.le
        rw [div_mul_cancel₀ _ hRNpos.ne'] at this
        linarith)
      (by
        have : (RN - δ) / RN * RN ≤ q * RN :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hRNpos.le
        rw [div_mul_cancel₀ _ hRNpos.ne'] at this
        have : q * RN ≤ q * Rtail := mul_le_mul_of_nonneg_left hRt.le hq0
        linarith)
      hKnn hsv (by
        have e1 : 2 * (4 / RN ^ s) = 8 / RN ^ s := by ring
        have e2 : 2 * (16 * C ^ 2 * (Rtail ^ 2 + Rtail ^ 3) / Rtail ^ s) = 2 * K / Rtail ^ s := by
          rw [hK]; ring
        linarith)
    have := hpow s hs2.2
    have : c ≤ c1 := min_le_left _ _
    linarith
  · -- case B : the candidate is too high
    have hlb := part1_lb γN r
    rw [← hRNdef] at hlb
    have hyc : 2 * c2 = 2 * γN ^ 2 / RN := by rw [hc2]; ring
    obtain ⟨s, hs, hsv⟩ : ∃ s, (s = r ∨ s = r + 1) ∧
        c2 ≤ ((lehmerTerm s (critZero γN)).re) ^ 2 * RN ^ s := by
      by_contra hno
      push Not at hno
      have a1 := hno r (Or.inl rfl)
      have a2 := hno (r + 1) (Or.inr rfl)
      linarith
    have hs2 : 2 ≤ s ∧ n0 ≤ s := by rcases hs with rfl | rfl <;> omega
    have hEs := hE s hs
    rw [abs_sub_comm] at hEs
    have hv := L_sq _ _ _ _ _ hEs (part1_ub y s) (LE_bound Rtail C hRtpos s hs2.1)
    rw [← hRxdef] at hv
    have hm1 : RN / (RN + δ) ≤ q := le_trans (le_max_left _ _) (le_max_right _ _)
    have hm2 : RN / Rtail ≤ q := le_trans (le_max_right _ _) (le_max_right _ _)
    have hfin := L_glem RN Rx Rtail q K c2 _ s hRNpos hRxpos hRtpos
      (by
        have : RN / (RN + δ) * (RN + δ) ≤ q * (RN + δ) :=
          mul_le_mul_of_nonneg_right hm1 (by linarith)
        rw [div_mul_cancel₀ _ (by linarith)] at this
        have : q * (RN + δ) ≤ q * Rx := mul_le_mul_of_nonneg_left hB hq0
        linarith)
      (by
        have : RN / Rtail * Rtail ≤ q * Rtail := mul_le_mul_of_nonneg_right hm2 hRtpos.le
        rw [div_mul_cancel₀ _ hRtpos.ne'] at this
        exact this)
      hKnn hsv (by
        have e1 : 2 * (4 / Rx ^ s) = 8 / Rx ^ s := by ring
        have e2 : 2 * (16 * C ^ 2 * (Rtail ^ 2 + Rtail ^ 3) / Rtail ^ s) = 2 * K / Rtail ^ s := by
          rw [hK]; ring
        linarith)
    have := hpow s hs2.2
    have : c ≤ c2 := min_le_right _ _
    linarith

end OMA.S_mo_373431
namespace OMA.S_mo_373431

theorem full_sol :
    (∀ (γ : ℝ) (r : ℕ),
      (lehmerTerm r (critZero γ)).im = 0 ∧
      ((lehmerTerm r (critZero γ)).re) ^ 2 ≤ 4 / (Complex.normSq (critZero γ)) ^ r ∧
      ((lehmerTerm r (critZero γ)).re) ^ 2 * (Complex.normSq (critZero γ)) ^ r +
      ((lehmerTerm (r + 1) (critZero γ)).re) ^ 2 * (Complex.normSq (critZero γ)) ^ (r + 1) ≥
        2 * γ ^ 2 / Complex.normSq (critZero γ)) ∧
    (∀ (M : ℕ) (γtail : ℕ → ℝ) (Rtail C : ℝ),
      0 < Rtail →
      (∀ j, j < M → Rtail ≤ Complex.normSq (critZero (γtail j))) →
      sumR M (fun j => (Complex.normSq (critZero (γtail j)))⁻¹) ≤ C →
      ∀ r : ℕ, 2 ≤ r →
        |(sumC M (fun j => lehmerTerm r (critZero (γtail j)))).re| ≤
          4 * C / Rtail ^ (r / 2 - 1)) ∧
    (∀ (N : ℕ) (ρ : ℕ → ℂ) (γN Rtail C y0 ε : ℝ),
      0 < γN →
      ρ N = critZero γN →
      Complex.normSq (critZero γN) < Rtail →
      0 ≤ C →
      0 < y0 →
      0 < ε →
      ∃ rStar : ℕ, ∀ (r : ℕ) (σ : ℕ → ℂ),
        rStar ≤ r →
        |(σ r - lehmerPartial r (N + 1) ρ).re| ≤ 4 * C / Rtail ^ (r / 2 - 1) →
        |(σ (r + 1) - lehmerPartial (r + 1) (N + 1) ρ).re| ≤ 4 * C / Rtail ^ ((r + 1) / 2 - 1) →
        ∀ y : ℝ, y0 ≤ y →
          recoveryResidual r N σ ρ (critZero y) = 0 →
          recoveryResidual (r + 1) N σ ρ (critZero y) = 0 →
          |y - γN| < ε) ∧
    (∀ (r : ℕ) (γ : ℝ), 1 ≤ r → 0 < γ →
      ∃ γ' : ℝ, γ < γ' ∧
        (2 : ℝ) / 3 < (Complex.normSq (critZero γ) / Complex.normSq (critZero γ')) ^ r) ∧
    (∀ (m : ℕ) (ρ : ℕ → ℂ) (n : ℕ), 1 ≤ n →
      (n : ℂ) * pairProdCoeff m ρ n +
      sumC n (fun j => lehmerPartial (j + 1) m ρ * pairProdCoeff m ρ (n - 1 - j)) = 0) ∧
    ((∀ ρ : ℂ, ρ ≠ 0 → (Complex.normSq (1 - ρ⁻¹) = 1 ↔ ρ.re = 1 / 2)) ∧
     (∀ (γ : ℝ) (n : ℕ),
       (keiperLiTerm n (critZero γ)).im = 0 ∧
       0 ≤ (keiperLiTerm n (critZero γ)).re ∧
       (keiperLiTerm n (critZero γ)).re ≤ 4) ∧
     (∀ γ : ℝ, 0 < γ →
       ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ (keiperLiTerm n (critZero γ)).re)) :=
  ⟨fun γ r => ⟨lt_im r γ, part1_ub γ r, part1_lb γ r⟩, part2a, part2b, part3, part4, part5⟩

end OMA.S_mo_373431

theorem OMA.solution : type_of% @OMA.S_mo_373431.main := OMA.S_mo_373431.full_sol
