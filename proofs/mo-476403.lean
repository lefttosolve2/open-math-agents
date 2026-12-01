import OMAStatements.S_mo_476403

/-!
# Bounded signed coefficients and the Ikehara conclusion

The construction uses paired blocks of positive and negative coefficients. A shifted Riemann
zeta function supplies the pole, while the paired block transforms converge holomorphically
on the half-plane `Re s > 1/2`.
-/

namespace SignedIkehara
open Set Filter
open scoped Topology

def blockStart (k : ℕ) := 16 ^ k
def blockLength (k : ℕ) := 8 ^ k

noncomputable def blockTransform (k : ℕ) (s : ℂ) :=
  ∑ i ∈ Finset.range (blockLength k),
    (1 / ((blockStart k + i + 1 : ℕ) : ℂ)^s -
      1 / ((blockStart k + blockLength k + i + 1 : ℕ) : ℂ)^s)

private theorem pair_bound {a b N α : ℝ} {z : ℂ} (hN : 1 ≤ N)
    (ha : N ≤ a) (hab : a ≤ b) (hα : 0 < α) (hz : α ≤ z.re) :
    ‖1 / (a : ℂ)^z - 1 / (b : ℂ)^z‖ ≤ (‖z‖ * N ^ (-α-1)) * (b-a) := by
  have hzero : z ≠ 0 := by rintro rfl; simp at hz; linarith
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x : ℝ => (x : ℂ)^(-z))
      ((-z) * (x : ℂ)^(-z-1)) (Icc a b) x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (by exact ne_of_gt (by linarith [hx.1] : 0 < x))
      (neg_ne_zero.mpr hzero)).hasDerivWithinAt
  have hb : ∀ x ∈ Ico a b, ‖(-z) * (x : ℂ)^(-z-1)‖ ≤ ‖z‖ * N ^ (-α-1) := by
    intro x hx
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1] : 0 < x)]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (by linarith) (ha.trans hx.1)
      (by linarith : -z.re-1 ≤ 0)).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))) (norm_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb b (right_mem_Icc.mpr hab)
  simpa only [Complex.cpow_neg, one_div, norm_sub_rev] using h

private noncomputable def ratio (α : ℝ) : ℝ := 64 * (16 : ℝ)^(-α-1)

private theorem ratio_summable {α : ℝ} (hα : 1/2 < α) : Summable (fun k : ℕ => ratio α ^ k) := by
  apply summable_geometric_of_lt_one
  · unfold ratio; positivity
  have he : (16 : ℝ) ^ (-(3/2 : ℝ)) = 1/64 := by
    rw [show -(3/2 : ℝ) = -(1/2)* (3:ℕ) by norm_num, Real.rpow_mul (by norm_num),
        Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    norm_num
  unfold ratio
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<16)
    (by linarith : -α-1 < -(3/2:ℝ))
  rw [he] at h
  linarith

private theorem transform_bound (k : ℕ) {z : ℂ} {α : ℝ} (hα : 1/2 < α) (hz : α ≤ z.re) :
    ‖blockTransform k z‖ ≤ ‖z‖ * ratio α ^ k := by
  let N : ℝ := blockStart k
  let L : ℝ := blockLength k
  have hN : 1 ≤ N := by dsimp [N,blockStart]; exact_mod_cast Nat.one_le_pow k 16 (by decide)
  have hs (i : ℕ) :
      ‖1 / ((blockStart k + i + 1 : ℕ) : ℂ)^z -
        1 / ((blockStart k + blockLength k + i + 1 : ℕ) : ℂ)^z‖ ≤
          ‖z‖ * N ^ (-α-1) * L := by
    have h := pair_bound (z := z) (α := α) hN (a := N + i + 1) (b := N + L + i + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) i])
      (by have hl : 0 ≤ L := Nat.cast_nonneg _; linarith) (by linarith) hz
    simpa [N,L,add_sub_add_right_eq_sub] using h
  unfold blockTransform
  calc
    _ ≤ ∑ i ∈ Finset.range (blockLength k), (‖z‖ * N ^ (-α-1) * L) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hs i)
    _ = ‖z‖ * ratio α ^ k := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [L,N,blockLength,blockStart,ratio]
      push_cast
      rw [show ((16:ℝ)^k) ^ (-α-1) = ((16:ℝ)^(-α-1)) ^ k by
        rw [← Real.rpow_natCast (16:ℝ), ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]]
      rw [mul_pow, show (64:ℝ)^k = (8:ℝ)^k*(8:ℝ)^k by rw [← mul_pow]; norm_num]
      ring

theorem block_summable {s : ℂ} (hs : 1/2 < s.re) : Summable (fun k => blockTransform k s) := by
  exact Summable.of_norm_bounded ((ratio_summable hs).mul_left ‖s‖)
    (fun k => transform_bound k hs le_rfl)

theorem correction_analytic {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (fun z => ∑' k, blockTransform k z) s := by
  obtain ⟨α,hα,has⟩ := exists_between hs
  let U := {z : ℂ | α < z.re ∧ ‖z‖ < ‖s‖ + 1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  apply DifferentiableOn.analyticAt (s := U) _ (hU.mem_nhds ⟨has,by linarith⟩)
  apply Complex.differentiableOn_tsum_of_summable_norm ((ratio_summable hα).mul_left (‖s‖+1)) _ hU
  · intro i w hw
    exact (transform_bound i hα hw.1.le).trans (mul_le_mul_of_nonneg_right hw.2.le
      (by dsimp [ratio]; positivity))
  · intro k
    unfold blockTransform
    apply DifferentiableOn.fun_sum
    intro i hi
    apply DifferentiableOn.sub
    all_goals
      apply DifferentiableOn.div (differentiableOn_const (1:ℂ))
      · apply differentiableOn_id.const_cpow
        left; exact Nat.cast_ne_zero.mpr (by omega)
      · intro z _; apply Complex.cpow_ne_zero_iff.mpr; left; exact Nat.cast_ne_zero.mpr (by omega)

end SignedIkehara

namespace SignedIkehara

open Filter
open scoped Topology

private lemma start_pos (k : ℕ) : 0 < blockStart k := by
  unfold blockStart
  positivity

private lemma length_pos (k : ℕ) : 0 < blockLength k := by
  unfold blockLength
  positivity

private lemma length_le_start (k : ℕ) : blockLength k ≤ blockStart k := by
  unfold blockStart blockLength
  exact Nat.pow_le_pow_left (by decide) k

private lemma start_succ (k : ℕ) : blockStart (k + 1) = 16 * blockStart k := by
  simp [blockStart, pow_succ, mul_comm]

private lemma end_lt_next (k : ℕ) :
    blockStart k + 2 * blockLength k < blockStart (k + 1) := by
  have := start_pos k
  have := length_le_start k
  rw [start_succ]
  omega

private def triangle (k n : ℕ) : ℕ :=
  min (n - blockStart k) (blockStart k + 2 * blockLength k - n)

/-- The integer height of the pulse at the end of the first `n` terms. -/
def height (n : ℕ) : ℕ := triangle (Nat.log 16 n) n

/-- The signed coefficient at positive integer `n`. -/
def pulse (n : ℕ) : ℝ := (height n : ℝ) - (height (n - 1) : ℝ)

private lemma height_zero : height 0 = 0 := by
  simp [height, triangle]

@[simp] lemma height_start (k : ℕ) : height (blockStart k) = 0 := by
  simp [height, triangle, blockStart, Nat.log_pow (by decide : 1 < 16)]

private lemma log_of_strip {k n : ℕ}
    (hl : blockStart k ≤ n) (hu : n < blockStart (k + 1)) :
    Nat.log 16 n = k := by
  have hpos : 0 < n := (start_pos k).trans_le hl
  have hle := Nat.pow_log_le_self 16 (ne_of_gt hpos)
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 16) n
  have hmono : StrictMono (fun j : ℕ ↦ 16 ^ j) := pow_right_strictMono₀ (by decide)
  have hlo : k < Nat.log 16 n + 1 := hmono.lt_iff_lt.mp (hl.trans_lt hlt)
  have hhi : Nat.log 16 n < k + 1 := hmono.lt_iff_lt.mp (hle.trans_lt hu)
  omega

@[simp] lemma height_peak (k : ℕ) :
    height (blockStart k + blockLength k) = blockLength k := by
  have h := end_lt_next k
  unfold height
  rw [log_of_strip (by omega) (by omega : blockStart k + blockLength k < blockStart (k + 1))]
  unfold triangle
  omega

private lemma height_eq_triangle_succ {k n : ℕ}
    (hl : blockStart k ≤ n) (hu : n < blockStart (k + 1)) :
    height (n + 1) = triangle k (n + 1) := by
  by_cases h : n + 1 < blockStart (k + 1)
  · unfold height
    rw [log_of_strip (by omega) h]
  · have heq : n + 1 = blockStart (k + 1) := by omega
    rw [heq, height_start, triangle]
    have := end_lt_next k
    omega

private lemma pulse_on_strip {k n : ℕ}
    (hl : blockStart k ≤ n) (hu : n < blockStart (k + 1)) :
    pulse (n + 1) =
      if n < blockStart k + blockLength k then 1
      else if n < blockStart k + 2 * blockLength k then -1 else 0 := by
  simp only [pulse, Nat.add_sub_cancel, height_eq_triangle_succ hl hu]
  conv_lhs => rw [show height n = triangle k n from congrArg (fun j => triangle j n)
    (log_of_strip hl hu)]
  unfold triangle
  split_ifs with h₁ h₂
  · have heq :
        min (n + 1 - blockStart k) (blockStart k + 2 * blockLength k - (n + 1)) =
          min (n - blockStart k) (blockStart k + 2 * blockLength k - n) + 1 := by omega
    simp [heq]
  · have heq :
        min (n - blockStart k) (blockStart k + 2 * blockLength k - n) =
        min (n + 1 - blockStart k) (blockStart k + 2 * blockLength k - (n + 1)) + 1 := by omega
    rw [heq]
    push_cast
    ring
  · have heq :
        min (n + 1 - blockStart k) (blockStart k + 2 * blockLength k - (n + 1)) =
          min (n - blockStart k) (blockStart k + 2 * blockLength k - n) := by omega
    simp [heq]

lemma abs_pulse_le_one (n : ℕ) : |pulse n| ≤ 1 := by
  rcases n with _ | n
  · simp [pulse]
  by_cases hn : n = 0
  · subst n
    simpa [pulse, height_zero, blockStart] using show |(height (blockStart 0) : ℝ)| ≤ 1 by simp
  · have hl := Nat.pow_log_le_self 16 hn
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 16) n
    rw [pulse_on_strip hl hu]
    split_ifs <;> norm_num

lemma sum_pulse (n : ℕ) : (∑ i ∈ Finset.range n, pulse (i + 1)) = height n := by
  simp only [pulse, Nat.add_sub_cancel]
  rw [Finset.sum_range_sub (fun i => (height i : ℝ)), height_zero]
  simp

noncomputable def exponent : ℝ := 3 / 4

lemma exponent_pos : 0 < exponent := by norm_num [exponent]

lemma exponent_lt_one : exponent < 1 := by norm_num [exponent]

lemma length_eq_rpow (k : ℕ) : (blockLength k : ℝ) = (blockStart k : ℝ) ^ exponent := by
  push_cast [blockLength, blockStart]
  unfold exponent
  have h16 : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
  have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
  rw [h8, h16, ← pow_mul (2 : ℝ) 4 k, Nat.mul_comm 4, pow_mul,
    ← Real.rpow_natCast_mul (by positivity)]
  rw [show (↑(4 : ℕ) : ℝ) * (3 / 4) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast, ← pow_mul]
  rw [Nat.mul_comm 3 k, pow_mul]

lemma height_le_rpow (n : ℕ) : (height n : ℝ) ≤ (n : ℝ) ^ exponent := by
  by_cases hn : n = 0
  · subst n
    simp [height_zero, Real.zero_rpow (ne_of_gt exponent_pos)]
  let k := Nat.log 16 n
  have h : height n ≤ blockLength k := by
    change triangle k n ≤ blockLength k
    unfold triangle
    omega
  have hl : blockStart k ≤ n := Nat.pow_log_le_self 16 hn
  exact (show (height n : ℝ) ≤ (blockLength k : ℝ) by exact_mod_cast h).trans
    ((length_eq_rpow k).trans_le (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hl)
      exponent_pos.le))

lemma tendsto_start : Tendsto blockStart atTop atTop := by
  change Tendsto (fun k : ℕ => (16 : ℕ) ^ k) atTop atTop
  exact tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (16 : ℕ))

lemma tendsto_peak : Tendsto (fun k => blockStart k + blockLength k) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_start

lemma normalized_height_peak (k : ℕ) :
    (1 / 2 : ℝ) ≤ (height (blockStart k + blockLength k) : ℝ) /
      ((blockStart k + blockLength k : ℕ) : ℝ) ^ exponent := by
  have hpos : 0 < ((blockStart k + blockLength k : ℕ) : ℝ) ^ exponent :=
    Real.rpow_pos_of_pos (by exact_mod_cast (start_pos k).trans_le (Nat.le_add_right _ _)) _
  rw [le_div_iff₀ hpos, height_peak, length_eq_rpow, one_div, inv_mul_eq_div, div_le_iff₀ (by norm_num)]
  have hle : ((blockStart k + blockLength k : ℕ) : ℝ) ≤ 2 * (blockStart k : ℝ) := by
    have h : (blockLength k : ℝ) ≤ (blockStart k : ℝ) := by exact_mod_cast length_le_start k
    push_cast
    linarith
  calc
    ((blockStart k + blockLength k : ℕ) : ℝ) ^ exponent ≤
        (2 * (blockStart k : ℝ)) ^ exponent :=
      Real.rpow_le_rpow (by positivity) hle exponent_pos.le
    _ = (2 : ℝ) ^ exponent * (blockStart k : ℝ) ^ exponent :=
      Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ (blockStart k : ℝ) ^ exponent * 2 := by
      rw [mul_comm ((blockStart k : ℝ) ^ exponent) 2]
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ))
        exponent_lt_one.le

private noncomputable def pulseTerm (s : ℂ) (n : ℕ) : ℂ :=
  (pulse (n + 1) : ℂ) / (↑(n + 1) : ℂ) ^ s

private lemma sum_pulse_strip (k : ℕ) (s : ℂ) :
    ∑ n ∈ Finset.Ico (blockStart k) (blockStart (k + 1)), pulseTerm s n =
      blockTransform k s := by
  let N := blockStart k
  let L := blockLength k
  let M := blockStart (k + 1)
  have hend : N + 2 * L < M := end_lt_next k
  have h₁ : N ≤ N + L := by omega
  have h₂ : N + L ≤ N + 2 * L := by omega
  have hup :
      ∑ n ∈ Finset.Ico N (N + L), pulseTerm s n =
        ∑ i ∈ Finset.range L, 1 / (↑(N + i + 1) : ℂ) ^ s := by
    rw [Finset.sum_Ico_eq_sum_range, show N + L - N = L by omega]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [pulseTerm, pulse_on_strip (k := k) (show N ≤ N + i by omega)
      (show N + i < M by omega)]
    change (↑(if N + i < N + L then (1 : ℝ) else if N+i < N+2*L then -1 else 0) : ℂ) /
      (↑(N + i + 1) : ℂ) ^ s = _
    simp [show N + i < N + L by omega]
  have hdown :
      ∑ n ∈ Finset.Ico (N + L) (N + 2 * L), pulseTerm s n =
        -(∑ i ∈ Finset.range L, 1 / (↑(N + L + i + 1) : ℂ) ^ s) := by
    rw [Finset.sum_Ico_eq_sum_range, show N + 2 * L - (N + L) = L by omega,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [pulseTerm, pulse_on_strip (k := k) (show N ≤ N + L + i by omega)
      (show N + L + i < M by omega)]
    change (↑(if N + L + i < N + L then (1 : ℝ)
      else if N + L + i < N + 2 * L then -1 else 0) : ℂ) / _ = _
    simp [show ¬ N + L + i < N + L by omega, show N + L + i < N + 2 * L by omega,
      neg_div]
  have hzero : ∑ n ∈ Finset.Ico (N + 2 * L) M, pulseTerm s n = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
    rw [pulseTerm, pulse_on_strip (k := k) (show N ≤ i by omega) hi₂]
    change (↑(if i < N + L then (1 : ℝ) else if i < N + 2 * L then -1 else 0) : ℂ) / _ = 0
    simp [show ¬ i < N + L by omega, show ¬ i < N + 2 * L by omega]
  change ∑ n ∈ Finset.Ico N M, pulseTerm s n = blockTransform k s
  rw [← Finset.sum_Ico_consecutive _ (h₁.trans h₂) hend.le,
    ← Finset.sum_Ico_consecutive _ h₁ h₂, hup, hdown, hzero]
  rw [add_zero, blockTransform, Finset.sum_sub_distrib, sub_eq_add_neg]

private lemma sum_pulse_to_start (k : ℕ) (s : ℂ) :
    ∑ n ∈ Finset.range (blockStart k), pulseTerm s n =
      ∑ i ∈ Finset.range k, blockTransform i s := by
  induction k with
  | zero =>
    have h : height 1 = 0 := height_start 0
    simp [blockStart, pulseTerm, pulse, height_zero, h]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, ← sum_pulse_strip]
    have hle : blockStart k ≤ blockStart (k + 1) :=
      (Nat.le_add_right _ _).trans (end_lt_next k).le
    rw [Finset.sum_Ico_eq_sub (pulseTerm s) hle]
    abel

theorem pulse_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (pulse (n + 1) : ℂ) / (↑(n + 1) : ℂ) ^ s)
      (∑' k, blockTransform k s) := by
  have hp : Summable (fun n : ℕ => 1 / (↑(n + 1) : ℂ) ^ s) :=
    (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
  have ha : Summable (pulseTerm s) := hp.norm.of_norm_bounded fun n => by
    simp only [pulseTerm, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_one]
    exact div_le_div_of_nonneg_right (abs_pulse_le_one _) (norm_nonneg _)
  have h₁ := ha.hasSum.tendsto_sum_nat.comp tendsto_start
  have h₂ := (block_summable (show 1 / 2 < s.re by linarith)).hasSum.tendsto_sum_nat
  have heq := tendsto_nhds_unique h₁ (h₂.congr fun k => (sum_pulse_to_start k s).symm)
  exact heq ▸ ha.hasSum

end SignedIkehara

namespace SignedIkehara

open Filter Asymptotics
open scoped Topology

private noncomputable def weight (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))

noncomputable def coefficient (n : ℕ) : ℝ := weight n + pulse n

private noncomputable def baseSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, weight (i + 1)

private lemma weight_pos {n : ℕ} (hn : 0 < n) : 0 < weight n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

private lemma weight_le_one {n : ℕ} (hn : 0 < n) : weight n ≤ 1 := by
  unfold weight
  have h := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (n : ℝ) by exact_mod_cast hn) (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
  simpa using h

private lemma abs_coefficient_le_two {n : ℕ} (hn : 0 < n) :
    |coefficient n| ≤ 2 := by
  exact (abs_add_le _ _).trans (by
    rw [abs_of_pos (weight_pos hn)]
    linarith [weight_le_one hn, abs_pulse_le_one n])

lemma coefficient_bigO_one : coefficient =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  apply IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simpa [Real.norm_eq_abs] using abs_coefficient_le_two hn

lemma coefficient_bigO_power (ε : ℝ) (hε : 0 < ε) :
    coefficient =O[atTop] (fun n : ℕ => (n : ℝ) ^ ε) := by
  refine coefficient_bigO_one.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hn' hε.le
  rw [Real.one_rpow] at h
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_one, one_mul,
    abs_of_nonneg (Real.rpow_nonneg hn0 ε)] using h

private lemma power_antitone (u : ℝ) :
    AntitoneOn (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) (Set.Icc 1 u) := by
  intro x hx y _ hxy
  exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by norm_num)

private lemma integral_weight (u : ℝ) :
    (∫ x in (1 : ℝ)..u, x ^ (-(1 / 4 : ℝ))) = (u ^ exponent - 1) / exponent := by
  rw [integral_rpow (Or.inl (by norm_num)), show -(1 / 4 : ℝ) + 1 = exponent by
    norm_num [exponent], Real.one_rpow]

private lemma base_lower (n : ℕ) :
    ((n : ℝ) ^ exponent - 1) / exponent ≤ baseSum n := by
  have hi : (((1 : ℝ) + n) ^ exponent - 1) / exponent ≤ baseSum n := by
    rw [← integral_weight]
    simpa [baseSum, weight, add_comm, Nat.cast_add] using
      (power_antitone (1 + (n : ℝ))).integral_le_sum
  have hn : (n : ℝ) ^ exponent ≤ ((1 : ℝ) + n) ^ exponent :=
    Real.rpow_le_rpow (by positivity) (by linarith) exponent_pos.le
  exact (div_le_div_of_nonneg_right (sub_le_sub_right hn 1) exponent_pos.le).trans hi

private lemma base_upper (n : ℕ) :
    baseSum n ≤ (n : ℝ) ^ exponent / exponent + 1 := by
  rcases n with _ | n
  · simp [baseSum, Real.zero_rpow (ne_of_gt exponent_pos)]
  have h : (∑ i ∈ Finset.range n, weight (i + 1 + 1)) ≤
      ((↑(n + 1) : ℝ) ^ exponent - 1) / exponent := by
    rw [← integral_weight]
    simpa [weight, add_comm, add_left_comm, add_assoc, Nat.cast_add,
      show (1 : ℝ) + 1 = 2 by norm_num] using
      (power_antitone (1 + (n : ℝ))).sum_le_integral
  unfold baseSum
  rw [Finset.sum_range_succ', show weight 1 = 1 by simp [weight]]
  have h' : ((↑(n + 1) : ℝ) ^ exponent - 1) / exponent ≤
      (↑(n + 1) : ℝ) ^ exponent / exponent :=
    div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) exponent_pos.le
  linarith [h.trans h']

private lemma base_nonneg (n : ℕ) : 0 ≤ baseSum n :=
  Finset.sum_nonneg fun _ _ => (weight_pos (Nat.succ_pos _)).le

private lemma partialSum_eq (x : ℝ) :
    OMA.S_mo_476403.partialSum coefficient x =
      baseSum ⌊x⌋₊ + (height ⌊x⌋₊ : ℝ) := by
  unfold OMA.S_mo_476403.partialSum
  let n := ⌊x⌋₊
  have h : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  change ∑ i ∈ Finset.Icc 1 n, coefficient i = baseSum n + (height n : ℝ)
  rw [h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← sum_pulse]
  simp [coefficient, baseSum, Finset.sum_add_distrib, Nat.add_comm]

lemma partialSum_bigO :
    OMA.S_mo_476403.partialSum coefficient =O[atTop] (fun x : ℝ => x ^ exponent) := by
  refine IsBigO.of_bound (1 / exponent + 2) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hn : (⌊x⌋₊ : ℝ) ^ exponent ≤ x ^ exponent :=
    Real.rpow_le_rpow (by positivity) (Nat.floor_le hx0) exponent_pos.le
  have hxpow : 1 ≤ x ^ exponent := by
    simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hx exponent_pos.le
  rw [partialSum_eq, Real.norm_of_nonneg (add_nonneg (base_nonneg _) (by positivity)),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  calc
    baseSum ⌊x⌋₊ + (height ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) ^ exponent / exponent + 1 +
        (⌊x⌋₊ : ℝ) ^ exponent :=
      add_le_add (base_upper _) (height_le_rpow _)
    _ ≤ x ^ exponent / exponent + x ^ exponent + x ^ exponent :=
      add_le_add (add_le_add (div_le_div_of_nonneg_right hn exponent_pos.le) hxpow) hn
    _ = (1 / exponent + 2) * x ^ exponent := by ring

lemma no_partialSum_limit :
    ¬ Tendsto (fun x : ℝ => OMA.S_mo_476403.partialSum coefficient x /
      ((1 / exponent) * x ^ exponent)) atTop (𝓝 1) := by
  intro h
  let peak := fun k => blockStart k + blockLength k
  have hp : Tendsto peak atTop atTop := tendsto_peak
  have hreal : Tendsto (fun k => (peak k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  let denom := fun k => (peak k : ℝ) ^ exponent
  have hdenom : Tendsto denom atTop atTop := (tendsto_rpow_atTop exponent_pos).comp hreal
  have herror : Tendsto (fun k => 1 / denom k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdenom
  have hmain := h.comp hreal
  have hgap :
      ∀ᶠ k in atTop, (1 : ℝ) + exponent / 2 ≤
        OMA.S_mo_476403.partialSum coefficient (peak k) /
          ((1 / exponent) * (peak k : ℝ) ^ exponent) + 1 / denom k := by
    apply Filter.Eventually.of_forall
    intro k
    have hpos : 0 < denom k := Real.rpow_pos_of_pos
      (show 0 < (peak k : ℝ) by
        have hstart : 0 < blockStart k := by unfold blockStart; positivity
        exact_mod_cast hstart.trans_le (Nat.le_add_right _ _)) _
    have hexp := exponent_pos
    have hb := base_lower (peak k)
    have hh := normalized_height_peak k
    have hh' : denom k / 2 ≤ (height (peak k) : ℝ) := by
      have hh' := (le_div_iff₀ hpos).mp hh
      linarith
    have hb' : denom k - 1 ≤ baseSum (peak k) * exponent :=
      (div_le_iff₀ hexp).mp hb
    rw [partialSum_eq, Nat.floor_natCast]
    change 1 + exponent / 2 ≤
      (baseSum (peak k) + (height (peak k) : ℝ)) / ((1 / exponent) * denom k) +
      1 / denom k
    rw [div_mul_eq_div_div, div_div_eq_mul_div, div_one, ← add_div, le_div_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_right hh' hexp.le]
  have hlim := hmain.add herror
  have hlim' : Tendsto
      (fun k => OMA.S_mo_476403.partialSum coefficient (peak k) /
        ((1 / exponent) * (peak k : ℝ) ^ exponent) + 1 / denom k) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, add_zero] using hlim
  have hcontra := ge_of_tendsto hlim' hgap
  linarith [exponent_pos]

lemma coefficient_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (coefficient (n + 1) : ℂ) / (↑(n + 1) : ℂ) ^ s)
      (riemannZeta (s + (1 / 4 : ℂ)) + ∑' k, blockTransform k s) := by
  have hquarter : 1 < (s + (1 / 4 : ℂ)).re := by
    rw [Complex.add_re]
    norm_num
    linarith
  have hz : HasSum (fun n : ℕ => 1 / (↑(n + 1) : ℂ) ^ (s + (1 / 4 : ℂ)))
      (riemannZeta (s + (1 / 4 : ℂ))) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hquarter]
    simpa only [Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).2
      (Complex.summable_one_div_nat_cpow.2 hquarter)).hasSum
  refine (hz.add (pulse_hasSum hs)).congr_fun fun n => ?_
  simp only [coefficient, Complex.ofReal_add, add_div, add_left_inj]
  have hn : (↑(n + 1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hquarterCast : (↑((4 : ℝ)⁻¹) : ℂ) = (4 : ℂ)⁻¹ := by norm_num
  simp only [weight, Complex.ofReal_cpow (Nat.cast_nonneg (n + 1)),
    Complex.ofReal_neg, Complex.ofReal_natCast, Complex.cpow_neg,
    Complex.cpow_add _ _ hn, one_div]
  rw [hquarterCast]
  ring

end SignedIkehara

namespace SignedIkehara
open Filter Set
open scoped Topology

noncomputable def continuation (s : ℂ) :=
  riemannZeta (s + (1/4 : ℂ)) + ∑' k, blockTransform k s

private theorem shift_ne_one {s : ℂ} (hn : s ≠ 3/4) : s + (1/4 : ℂ) ≠ 1 := by
  intro h
  apply hn
  linear_combination h

private theorem analytic_off_pole {s : ℂ} (hs : 1/2 < s.re) (hn : s ≠ 3/4) :
    AnalyticAt ℂ continuation s := by
  have hζ : AnalyticAt ℂ riemannZeta (s+(1/4:ℂ)) := analyticOn_riemannZeta _ (shift_ne_one hn)
  have ha : AnalyticAt ℂ (fun z : ℂ => z+(1/4:ℂ)) s := analyticAt_id.add analyticAt_const
  exact (hζ.comp (f := fun z : ℂ => z+(1/4:ℂ)) ha).add (correction_analytic hs)

theorem continuation_analytic {s : ℂ} (hs : 3/4 ≤ s.re) (hne : s ≠ 3/4) :
    AnalyticAt ℂ continuation s := analytic_off_pole (by linarith) hne

private theorem vanish_factor : Tendsto (fun s : ℂ => s-3/4) (𝓝[≠] (3/4:ℂ)) (𝓝 0) := by
  have h := (continuous_id.sub (continuous_const (y := (3/4:ℂ)))).continuousAt
    (x := (3/4:ℂ))
  simpa [Pi.sub_def] using h.tendsto.mono_left nhdsWithin_le_nhds

theorem continuation_residue : Tendsto (fun s : ℂ => (s-(3/4:ℂ))*continuation s)
    (𝓝[≠] (3/4:ℂ)) (𝓝 1) := by
  have ht : Tendsto (fun s : ℂ => s+1/4) (𝓝[≠] (3/4:ℂ)) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (continuous_id.add (continuous_const (y := (1/4:ℂ)))).continuousAt
        (x := (3/4:ℂ))
      convert h.tendsto.mono_left nhdsWithin_le_nhds using 1 <;> norm_num [Pi.add_def]
    · filter_upwards [self_mem_nhdsWithin] with s hs using shift_ne_one hs
  have hζ := riemannZeta_residue_one.comp ht
  have hc : Tendsto (fun s : ℂ => ∑' k, blockTransform k s) (𝓝[≠] (3/4:ℂ))
      (𝓝 (∑' k, blockTransform k (3/4:ℂ))) :=
    (correction_analytic (s := (3/4:ℂ)) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := hζ.add (vanish_factor.mul hc)
  convert hsum using 1
  · ext z
    simp only [continuation, Function.comp_apply]
    ring
  · simp

theorem continuation_meromorphic {s : ℂ} (hs : 3/4 ≤ s.re) : MeromorphicAt continuation s := by
  by_cases hn : s = 3/4
  · subst s
    refine ⟨2, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_⟩
    · have hopen : IsOpen {z : ℂ | 1/2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hmem : {z : ℂ | 1/2 < z.re} ∈ 𝓝 (3/4:ℂ) := hopen.mem_nhds (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with z hz hne
      have hdiff := (analytic_off_pole hz hne).differentiableAt
      simpa only [smul_eq_mul, Pi.mul_def, Pi.pow_def, id_eq] using
        (((differentiableAt_id.sub_const (3/4:ℂ)).pow 2).mul hdiff)
    · rw [continuousAt_iff_punctured_nhds]
      simpa only [smul_eq_mul, pow_two, mul_assoc, sub_self, zero_mul] using
        (vanish_factor.mul continuation_residue)
  · exact (continuation_analytic hs hn).meromorphicAt

end SignedIkehara

open SignedIkehara Filter Asymptotics
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_476403.main := by
  refine ⟨coefficient, exponent, 1, continuation, ?_, exponent_lt_one,
    coefficient_bigO_one, coefficient_bigO_power, partialSum_bigO,
    ?_, ?_, ?_, one_ne_zero, ?_, no_partialSum_limit⟩
  · norm_num [exponent]
  · intro s hs
    exact coefficient_hasSum hs
  · intro s hs
    exact continuation_meromorphic hs
  · intro s hs hne
    apply continuation_analytic hs
    simpa [exponent] using hne
  · simpa [exponent] using continuation_residue
