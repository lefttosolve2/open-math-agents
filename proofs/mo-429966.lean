import OMAStatements.S_mo_429966
import Mathlib

namespace W243c

open Filter Topology

noncomputable def ex (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

lemma norm_ex (θ : ℝ) : ‖ex θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

lemma ex_add (a b : ℝ) : ex (a + b) = ex a * ex b := by
  unfold ex; push_cast; rw [← Complex.exp_add]; ring_nf

lemma norm_ex_sub_one_le (θ : ℝ) : ‖ex θ - 1‖ ≤ |θ| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  unfold ex; rw [mul_comm]; simpa [Real.norm_eq_abs] using this

lemma norm_ex_sub_one_le2 (θ : ℝ) : ‖ex θ - 1‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [norm_ex, norm_one]; norm_num)

lemma ex_nat (n : ℕ) : ex (2 * Real.pi * n) = 1 := by
  unfold ex
  rw [← Complex.exp_nat_mul_two_pi_mul_I n]
  congr 1; push_cast; ring

lemma sin_bound : 1 / 16 ≤ ‖ex (Real.pi / 32) - 1‖ := by
  have h1 : (ex (Real.pi / 32) - 1).im = Real.sin (Real.pi / 32) := by
    unfold ex
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]; simp
  have h2 := Complex.abs_im_le_norm (ex (Real.pi / 32) - 1)
  rw [h1] at h2
  have h3 := Real.mul_le_sin (x := Real.pi / 32) (by positivity) (by linarith [Real.pi_pos])
  have h4 : 2 / Real.pi * (Real.pi / 32) = 1 / 16 := by
    field_simp; ring
  rw [h4] at h3
  exact h3.trans ((le_abs_self _).trans h2)

noncomputable def tm (k : ℕ) (y : ℝ) : ℂ :=
  (((1 / 16 : ℝ) ^ k : ℝ) : ℂ) * ex (2 * Real.pi * ((16 : ℝ) ^ k) ^ 2 * y)

lemma norm_tm (k : ℕ) (y : ℝ) : ‖tm k y‖ = (1 / 16) ^ k := by
  unfold tm
  rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma summ_tm (y : ℝ) : Summable (fun k => tm k y) := by
  apply Summable.of_norm
  simp_rw [norm_tm]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

noncomputable def W (y : ℝ) : ℂ := ∑' k, tm k y

lemma tm_shift (k : ℕ) (x h : ℝ) :
    tm k (x + h) - tm k x = tm k x * (ex (2 * Real.pi * ((16 : ℝ) ^ k) ^ 2 * h) - 1) := by
  unfold tm
  rw [show 2 * Real.pi * ((16 : ℝ) ^ k) ^ 2 * (x + h) =
    2 * Real.pi * ((16 : ℝ) ^ k) ^ 2 * x + 2 * Real.pi * ((16 : ℝ) ^ k) ^ 2 * h by ring, ex_add]
  ring

lemma norm_tm_shift (k : ℕ) (x h : ℝ) : ‖tm k (x + h) - tm k x‖ =
    (1 / 16) ^ k * ‖ex (2 * Real.pi * ((16 : ℝ) ^ k) ^ 2 * h) - 1‖ := by
  rw [tm_shift, norm_mul, norm_tm]

lemma pow16 (k : ℕ) : ((1 : ℝ) / 16) ^ k * (16 : ℝ) ^ k = 1 := by
  rw [← mul_pow]; norm_num

lemma d_le1 (k : ℕ) (x h : ℝ) :
    ‖tm k (x + h) - tm k x‖ ≤ 2 * Real.pi * (16 : ℝ) ^ k * |h| := by
  rw [norm_tm_shift]
  have hp : (0 : ℝ) ≤ (1 / 16) ^ k := by positivity
  calc (1 / 16 : ℝ) ^ k * ‖ex (2 * Real.pi * ((16 : ℝ) ^ k) ^ 2 * h) - 1‖
      ≤ (1 / 16) ^ k * |2 * Real.pi * ((16 : ℝ) ^ k) ^ 2 * h| :=
        mul_le_mul_of_nonneg_left (norm_ex_sub_one_le _) hp
    _ = 2 * Real.pi * (16 : ℝ) ^ k * |h| * ((1 / 16) ^ k * (16 : ℝ) ^ k) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * ((16 : ℝ) ^ k) ^ 2)]
        ring
    _ = 2 * Real.pi * (16 : ℝ) ^ k * |h| := by rw [pow16, mul_one]

lemma d_le2 (k : ℕ) (x h : ℝ) : ‖tm k (x + h) - tm k x‖ ≤ 2 * (1 / 16) ^ k := by
  rw [norm_tm_shift, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_ex_sub_one_le2 _) (by positivity)

lemma summ_d (x h : ℝ) : Summable (fun k => ‖tm k (x + h) - tm k x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => d_le2 k x h)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)

lemma W_shift (x h : ℝ) : W (x + h) - W x = ∑' k, (tm k (x + h) - tm k x) :=
  ((summ_tm _).tsum_sub (summ_tm _)).symm

lemma geom16 (n : ℕ) : ∑ k ∈ Finset.range n, (16 : ℝ) ^ k ≤ (16 : ℝ) ^ n / 15 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : (0 : ℝ) ≤ 16 ^ n := by positivity
    linarith

lemma W_bound_N (x h : ℝ) (N : ℕ) :
    ‖W (x + h) - W x‖ ≤ 2 * Real.pi * |h| * ((16 : ℝ) ^ N / 15) + 2 * (1 / 16) ^ N * (16 / 15) := by
  rw [W_shift]
  refine (norm_tsum_le_tsum_norm (summ_d x h)).trans ?_
  rw [← (summ_d x h).sum_add_tsum_nat_add N]
  have hA : ∑ k ∈ Finset.range N, ‖tm k (x + h) - tm k x‖ ≤
      2 * Real.pi * |h| * ((16 : ℝ) ^ N / 15) := by
    calc ∑ k ∈ Finset.range N, ‖tm k (x + h) - tm k x‖
        ≤ ∑ k ∈ Finset.range N, 2 * Real.pi * |h| * (16 : ℝ) ^ k := by
          apply Finset.sum_le_sum; intro k _
          have := d_le1 k x h; linarith
      _ = 2 * Real.pi * |h| * ∑ k ∈ Finset.range N, (16 : ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ 2 * Real.pi * |h| * ((16 : ℝ) ^ N / 15) :=
          mul_le_mul_of_nonneg_left (geom16 N) (by positivity)
  have hB : ∑' k, ‖tm (k + N) (x + h) - tm (k + N) x‖ ≤ 2 * (1 / 16) ^ N * (16 / 15) := by
    have hg : Summable (fun k : ℕ => 2 * (1 / 16 : ℝ) ^ N * (1 / 16) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc ∑' k, ‖tm (k + N) (x + h) - tm (k + N) x‖
        ≤ ∑' k : ℕ, 2 * (1 / 16 : ℝ) ^ N * (1 / 16) ^ k := by
          apply Summable.tsum_le_tsum _ ((summ_d x h).comp_injective (add_left_injective N)) hg
          intro k
          show ‖tm (k + N) (x + h) - tm (k + N) x‖ ≤ _
          have := d_le2 (k + N) x h
          rw [pow_add] at this; linarith
      _ = 2 * (1 / 16) ^ N * (16 / 15) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
  linarith

lemma W_bound0 (x h : ℝ) : ‖W (x + h) - W x‖ ≤ 32 / 15 := by
  rw [W_shift]
  refine (norm_tsum_le_tsum_norm (summ_d x h)).trans ?_
  have hg : Summable (fun k : ℕ => 2 * (1 / 16 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' k, ‖tm k (x + h) - tm k x‖ ≤ ∑' k : ℕ, 2 * (1 / 16 : ℝ) ^ k :=
        Summable.tsum_le_tsum (fun k => d_le2 k x h) (summ_d x h) hg
    _ = 32 / 15 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

lemma holder (x h : ℝ) : ‖W (x + h) - W x‖ ≤ 40 * Real.sqrt |h| := by
  rcases le_or_gt 1 |h| with h1 | h1
  · have := W_bound0 x h
    have hs : 1 ≤ Real.sqrt |h| := Real.one_le_sqrt.mpr h1
    linarith
  · rcases eq_or_ne h 0 with h0 | h0
    · subst h0; simp
    set s := Real.sqrt |h| with hs
    have hpos : 0 < |h| := abs_pos.mpr h0
    have spos : 0 < s := Real.sqrt_pos.mpr hpos
    have hss : s * s = |h| := Real.mul_self_sqrt hpos.le
    have sle : s < 1 := by
      rw [hs, Real.sqrt_lt' one_pos]; linarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 1 / s) (y := (16 : ℝ))
      (by rw [le_div_iff₀ spos]; linarith) (by norm_num)
    have := W_bound_N x h n
    have e1 : (16 : ℝ) ^ n * |h| ≤ s := by
      rw [← hss]
      have : (16 : ℝ) ^ n * s ≤ 1 := by rwa [le_div_iff₀ spos] at hn1
      nlinarith
    have e2 : (1 / 16 : ℝ) ^ n ≤ 16 * s := by
      rw [div_lt_iff₀ spos, pow_succ] at hn2
      rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
      nlinarith
    have hpi := Real.pi_lt_d2
    have : 2 * Real.pi * |h| * ((16 : ℝ) ^ n / 15) ≤ 2 * Real.pi * s / 15 := by
      have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi / 15)
      linarith
    nlinarith [Real.pi_pos]

lemma tsum_finite (x : ℝ) (t M : ℕ) :
    W (x + (t * (1 / 16 : ℝ) ^ M / 16) ^ 2) - W x =
      ∑ k ∈ Finset.range (M + 1), (tm k (x + (t * (1 / 16 : ℝ) ^ M / 16) ^ 2) - tm k x) := by
  rw [W_shift]
  apply tsum_eq_sum
  intro k hk
  simp only [Finset.mem_range, not_lt] at hk
  obtain ⟨j, rfl⟩ : ∃ j, k = M + 1 + j := ⟨k - (M + 1), by omega⟩
  rw [tm_shift]
  have : 2 * Real.pi * ((16 : ℝ) ^ (M + 1 + j)) ^ 2 * (t * (1 / 16 : ℝ) ^ M / 16) ^ 2 =
      2 * Real.pi * ((t * 16 ^ j) ^ 2 : ℕ) := by
    push_cast
    have h16 := pow16 M
    rw [pow_add, pow_add]
    linear_combination (2 * Real.pi * (t : ℝ) ^ 2 * (16 : ℝ) ^ (2 * j) *
      ((1 / 16 : ℝ) ^ M * (16 : ℝ) ^ M + 1)) * h16
  rw [this, ex_nat, sub_self, mul_zero]

lemma main_term (x : ℝ) (t M : ℕ) :
    tm M (x + (t * (1 / 16 : ℝ) ^ M / 16) ^ 2) - tm M x =
      tm M x * (ex (2 * Real.pi * (t : ℝ) ^ 2 / 256) - 1) := by
  rw [tm_shift]
  congr 3
  have h16 := pow16 M
  linear_combination (2 * Real.pi * (t : ℝ) ^ 2 / 256 * ((1 / 16 : ℝ) ^ M * (16 : ℝ) ^ M + 1)) * h16

lemma rest_le (x : ℝ) (t M : ℕ) :
    ∑ k ∈ Finset.range M, ‖tm k (x + (t * (1 / 16 : ℝ) ^ M / 16) ^ 2) - tm k x‖ ≤
      2 * Real.pi * (t : ℝ) ^ 2 * (1 / 16) ^ M / 3840 := by
  calc ∑ k ∈ Finset.range M, ‖tm k (x + (t * (1 / 16 : ℝ) ^ M / 16) ^ 2) - tm k x‖
      ≤ ∑ k ∈ Finset.range M, 2 * Real.pi * |(t * (1 / 16 : ℝ) ^ M / 16) ^ 2| * (16 : ℝ) ^ k := by
        apply Finset.sum_le_sum; intro k _
        have := d_le1 k x ((t * (1 / 16 : ℝ) ^ M / 16) ^ 2); linarith
    _ = 2 * Real.pi * |(t * (1 / 16 : ℝ) ^ M / 16) ^ 2| * ∑ k ∈ Finset.range M, (16 : ℝ) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ 2 * Real.pi * |(t * (1 / 16 : ℝ) ^ M / 16) ^ 2| * ((16 : ℝ) ^ M / 15) :=
        mul_le_mul_of_nonneg_left (geom16 M) (by positivity)
    _ = 2 * Real.pi * (t : ℝ) ^ 2 * (1 / 16) ^ M / 3840 := by
        rw [abs_of_nonneg (by positivity)]
        have h16 := pow16 M
        linear_combination (2 * Real.pi * (t : ℝ) ^ 2 * (1 / 16 : ℝ) ^ M / 3840) * h16

lemma osc_upper (x : ℝ) (M : ℕ) :
    ‖W (x + ((1 : ℕ) * (1 / 16 : ℝ) ^ M / 16) ^ 2) - W x‖ ≤
      (2 * Real.pi / 15) * ((1 : ℕ) * (1 / 16 : ℝ) ^ M / 16) := by
  rw [tsum_finite, Finset.sum_range_succ, main_term]
  have hA := norm_sum_le (Finset.range M)
    (fun k => tm k (x + ((1 : ℕ) * (1 / 16 : ℝ) ^ M / 16) ^ 2) - tm k x)
  have hD := norm_add_le
    (∑ k ∈ Finset.range M, (tm k (x + ((1 : ℕ) * (1 / 16 : ℝ) ^ M / 16) ^ 2) - tm k x))
    (tm M x * (ex (2 * Real.pi * ((1 : ℕ) : ℝ) ^ 2 / 256) - 1))
  rw [norm_mul, norm_tm] at hD
  have h1 := rest_le x 1 M
  have h2 := norm_ex_sub_one_le (2 * Real.pi * ((1 : ℕ) : ℝ) ^ 2 / 256)
  rw [abs_of_nonneg (by positivity)] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 / 16) ^ M)
  push_cast at h1 h2 h3 hA hD ⊢
  nlinarith

lemma osc_lower (x : ℝ) (M : ℕ) :
    (1 / 2 - Real.pi / 60) * ((2 : ℕ) * (1 / 16 : ℝ) ^ M / 16) ≤
      ‖W (x + ((2 : ℕ) * (1 / 16 : ℝ) ^ M / 16) ^ 2) - W x‖ := by
  rw [tsum_finite, Finset.sum_range_succ, main_term]
  have h1 := rest_le x 2 M
  have hA := norm_sum_le (Finset.range M)
    (fun k => tm k (x + ((2 : ℕ) * (1 / 16 : ℝ) ^ M / 16) ^ 2) - tm k x)
  have hB := norm_sub_le
    ((∑ k ∈ Finset.range M, (tm k (x + ((2 : ℕ) * (1 / 16 : ℝ) ^ M / 16) ^ 2) - tm k x)) +
      tm M x * (ex (2 * Real.pi * ((2 : ℕ) : ℝ) ^ 2 / 256) - 1))
    (∑ k ∈ Finset.range M, (tm k (x + ((2 : ℕ) * (1 / 16 : ℝ) ^ M / 16) ^ 2) - tm k x))
  rw [add_sub_cancel_left, norm_mul, norm_tm] at hB
  have h2 : 1 / 16 ≤ ‖ex (2 * Real.pi * ((2 : ℕ) : ℝ) ^ 2 / 256) - 1‖ := by
    have : 2 * Real.pi * ((2 : ℕ) : ℝ) ^ 2 / 256 = Real.pi / 32 := by push_cast; ring
    rw [this]; exact sin_bound
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 / 16) ^ M)
  push_cast at h1 h2 h3 hA hB ⊢
  nlinarith

noncomputable def F (y : ℝ) : EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr (W y)

lemma normF (x y : ℝ) : ‖F x - F y‖ = ‖W x - W y‖ := by
  unfold F; rw [← map_sub, LinearIsometryEquiv.norm_map]

lemma rpow_half (s : ℝ) (hs : 0 ≤ s) : (s ^ 2) ^ (1 / 2 : ℝ) = s := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs]

end W243c

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_429966.main := by
  have hq : ∀ x y : ℝ, OMA.S_mo_429966.quotient (1 / 2 : ℝ) W243c.F x y =
      ‖W243c.W (x + (y - x)) - W243c.W x‖ / |y - x| ^ (1 / 2 : ℝ) := by
    intro x y
    unfold OMA.S_mo_429966.quotient
    rw [add_sub_cancel, W243c.normF, norm_sub_rev, abs_sub_comm]
  have hq0 : ∀ x y : ℝ, 0 ≤ OMA.S_mo_429966.quotient (1 / 2 : ℝ) W243c.F x y := by
    intro x y; unfold OMA.S_mo_429966.quotient; positivity
  have hC : ∀ x y : ℝ, x ≠ y → OMA.S_mo_429966.quotient (1 / 2 : ℝ) W243c.F x y ≤ 40 := by
    intro x y hxy
    rw [hq]
    have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    rw [← Real.sqrt_eq_rpow, div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
    exact W243c.holder x (y - x)
  have hseq : ∀ (x : ℝ) (t : ℕ), 0 < t → Tendsto (fun M : ℕ => x + ((t : ℝ) * (1 / 16 : ℝ) ^ M / 16) ^ 2)
      atTop (𝓝[≠] x) := by
    intro x t ht
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h0 : Tendsto (fun M : ℕ => ((t : ℝ) * (1 / 16 : ℝ) ^ M / 16)) atTop (𝓝 ((t : ℝ) * 0 / 16)) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).div_const _
      have h1 := (h0.pow 2).const_add x
      simpa using h1
    · apply Eventually.of_forall
      intro M
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]
      have : (0 : ℝ) < (t : ℝ) * (1 / 16 : ℝ) ^ M / 16 := by
        have : (0 : ℝ) < t := by exact_mod_cast ht
        positivity
      positivity
  have hosc : ∀ x : ℝ, liminf (OMA.S_mo_429966.quotient (1 / 2 : ℝ) W243c.F x) (𝓝[≠] x) <
      limsup (OMA.S_mo_429966.quotient (1 / 2 : ℝ) W243c.F x) (𝓝[≠] x) := by
    intro x
    have hb1 : IsBoundedUnder (· ≥ ·) (𝓝[≠] x) (OMA.S_mo_429966.quotient (1 / 2 : ℝ) W243c.F x) :=
      isBoundedUnder_of ⟨0, fun y => hq0 x y⟩
    have hb2 : IsBoundedUnder (· ≤ ·) (𝓝[≠] x) (OMA.S_mo_429966.quotient (1 / 2 : ℝ) W243c.F x) := by
      apply isBoundedUnder_of_eventually_le (a := 40)
      apply eventually_nhdsWithin_of_forall
      intro y hy
      exact hC x y (Ne.symm hy)
    have hlow : liminf (OMA.S_mo_429966.quotient (1 / 2 : ℝ) W243c.F x) (𝓝[≠] x) ≤
        2 * Real.pi / 15 := by
      apply liminf_le_of_frequently_le _ hb1
      apply (hseq x 1 one_pos).frequently
      apply Frequently.of_forall
      intro M
      rw [hq, add_sub_cancel_left]
      have hs : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ M / 16 := by positivity
      have hs' : (0 : ℝ) < ((1 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ M / 16 := by positivity
      rw [abs_of_nonneg (by positivity), W243c.rpow_half _ hs, div_le_iff₀ hs']
      exact W243c.osc_upper x M
    have hhigh : 1 / 2 - Real.pi / 60 ≤
        limsup (OMA.S_mo_429966.quotient (1 / 2 : ℝ) W243c.F x) (𝓝[≠] x) := by
      apply le_limsup_of_frequently_le _ hb2
      apply (hseq x 2 two_pos).frequently
      apply Frequently.of_forall
      intro M
      rw [hq, add_sub_cancel_left]
      have hs : (0 : ℝ) ≤ ((2 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ M / 16 := by positivity
      have hs' : (0 : ℝ) < ((2 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ M / 16 := by positivity
      rw [abs_of_nonneg (by positivity), W243c.rpow_half _ hs, le_div_iff₀ hs']
      exact W243c.osc_lower x M
    have hpi := Real.pi_lt_d2
    linarith
  refine ⟨2, 1 / 2, W243c.F, by norm_num, by norm_num, by norm_num, ⟨40, hC⟩, ?_⟩
  have : {x : ℝ | liminf (OMA.S_mo_429966.quotient (1 / 2 : ℝ) W243c.F x) (𝓝[≠] x) <
      limsup (OMA.S_mo_429966.quotient (1 / 2 : ℝ) W243c.F x) (𝓝[≠] x)} = Set.univ :=
    Set.eq_univ_of_forall hosc
  rw [this, Real.volume_univ]; simp
