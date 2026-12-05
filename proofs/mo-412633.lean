import OMAStatements.S_mo_412633
import Mathlib

namespace OMA412633

open Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K]

lemma P_zero (P : K → ℚ → K)
    (hpos : ∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num)
    (hadd : ∀ x > 0, ∀ q r, P x (q+r) = P x q * P x r) (x : K) (hx : 0 < x) :
    P x 0 = 1 := by
  have h := hadd x hx 0 0
  rw [add_zero] at h
  have h0 := (hpos x hx 0).1
  have h2 : P x 0 * (P x 0 - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
  rcases mul_eq_zero.1 h2 with h1 | h1
  · exact absurd h1 h0.ne'
  · linarith

lemma P_large (P : K → ℚ → K)
    (hpos : ∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num)
    (q : ℚ) (hq : 0 < q) (C : K) : ∀ᶠ x in atTop, C < P x q := by
  have hc1 : (1:K) ≤ |C| + 1 := by linarith [abs_nonneg C]
  filter_upwards [eventually_ge_atTop ((|C| + 1) ^ q.den)] with x hx
  have h1 : (1:K) ≤ (|C| + 1) ^ q.den := one_le_pow₀ hc1
  have hx1 : (1:K) ≤ x := h1.trans hx
  have hx0 : (0:K) < x := lt_of_lt_of_le one_pos hx1
  obtain ⟨hp, he⟩ := hpos x hx0 q
  have hnum : (1:ℤ) ≤ q.num := by
    have : 0 < q.num := Rat.num_pos.2 hq
    omega
  have h2 : x ≤ x ^ q.num := by
    have := zpow_le_zpow_right₀ hx1 hnum
    rwa [zpow_one] at this
  have h3 : (|C| + 1) ^ q.den ≤ (P x q) ^ q.den := by rw [he]; exact hx.trans h2
  have h4 : |C| + 1 ≤ P x q :=
    (pow_le_pow_iff_left₀ (by linarith) hp.le q.den_ne_zero).1 h3
  linarith [le_abs_self C]

lemma P_neg_small (P : K → ℚ → K)
    (hpos : ∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num)
    (hadd : ∀ x > 0, ∀ q r, P x (q+r) = P x q * P x r)
    (q : ℚ) (hq : 0 < q) (ε : K) (hε : 0 < ε) : ∀ᶠ x in atTop, P x (-q) < ε := by
  filter_upwards [P_large P hpos q hq ε⁻¹, eventually_gt_atTop (0:K)] with x hx hx0
  have h1 : P x (-q) * P x q = 1 := by
    rw [← hadd x hx0, neg_add_cancel, P_zero P hpos hadd x hx0]
  have hp' := (hpos x hx0 (-q)).1
  have h2 : 1 < ε * P x q := by
    have := mul_lt_mul_of_pos_left hx hε
    rwa [mul_inv_cancel₀ hε.ne'] at this
  calc P x (-q) = P x (-q) * 1 := (mul_one _).symm
    _ < P x (-q) * (ε * P x q) := mul_lt_mul_of_pos_left h2 hp'
    _ = ε * (P x (-q) * P x q) := by ring
    _ = ε := by rw [h1, mul_one]

lemma tendsto_abs_lt {h : K → K} {b : K} (H : Tendsto h atTop (𝓝 b)) (ε : K)
    (hε : 0 < ε) : ∀ᶠ x in atTop, |h x - b| < ε := by
  have h1 := (tendsto_order.1 H).1 (b - ε) (by linarith)
  have h2 := (tendsto_order.1 H).2 (b + ε) (by linarith)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [abs_lt]
  constructor <;> linarith

lemma tendsto_of_bound (P : K → ℚ → K)
    (hpos : ∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num)
    (hadd : ∀ x > 0, ∀ q r, P x (q+r) = P x q * P x r)
    {g : K → K} {a : K} {θ : ℚ} (hθ : 0 < θ)
    (H : ∀ᶠ x in atTop, |g x - a| < P x (-θ)) : Tendsto g atTop (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro a' ha'
    filter_upwards [H, P_neg_small P hpos hadd θ hθ (a - a') (by linarith)] with x h1 h2
    have := abs_lt.1 h1
    linarith
  · intro a' ha'
    filter_upwards [H, P_neg_small P hpos hadd θ hθ (a' - a) (by linarith)] with x h1 h2
    have := abs_lt.1 h1
    linarith

lemma key_pos (P : K → ℚ → K)
    (hpos : ∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num)
    (hadd : ∀ x > 0, ∀ q r, P x (q+r) = P x q * P x r)
    {g : K → K} {s : ℚ} {b : K} (hs : 0 < s)
    (H : Tendsto (fun x => g x * P x s) atTop (𝓝 b)) :
    ∀ᶠ x in atTop, |g x| < P x (-(s/2)) := by
  have hs2 : 0 < s/2 := half_pos hs
  have hb : 0 < |b| + 1 := by linarith [abs_nonneg b]
  filter_upwards [tendsto_abs_lt H 1 one_pos,
    P_neg_small P hpos hadd (s/2) hs2 (|b|+1)⁻¹ (inv_pos.2 hb),
    eventually_gt_atTop (0:K)] with x h1 h2 hx0
  have hp := (hpos x hx0 s).1
  have hpm := (hpos x hx0 (-(s/2))).1
  have h3 : |g x| * P x s < |b| + 1 := by
    have h31 : |g x * P x s| < |b| + 1 := by
      have := abs_sub_abs_le_abs_sub (g x * P x s) b
      linarith
    rwa [abs_mul, abs_of_pos hp] at h31
  have h4 : P x s * (P x (-(s/2)) * P x (-(s/2))) = 1 := by
    rw [← hadd x hx0, ← hadd x hx0]
    have h41 : s + (-(s/2) + -(s/2)) = 0 := by ring
    rw [h41, P_zero P hpos hadd x hx0]
  have h5 : (|b|+1) * P x (-(s/2)) < 1 := by
    have := mul_lt_mul_of_pos_left h2 hb
    rwa [mul_inv_cancel₀ hb.ne'] at this
  calc |g x| = (|g x| * P x s) * (P x (-(s/2)) * P x (-(s/2))) := by
        rw [mul_assoc, h4, mul_one]
    _ < (|b| + 1) * (P x (-(s/2)) * P x (-(s/2))) :=
        mul_lt_mul_of_pos_right h3 (mul_pos hpm hpm)
    _ = ((|b| + 1) * P x (-(s/2))) * P x (-(s/2)) := by ring
    _ < 1 * P x (-(s/2)) := mul_lt_mul_of_pos_right h5 hpm
    _ = P x (-(s/2)) := one_mul _

lemma P_le_one (P : K → ℚ → K)
    (hpos : ∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num)
    {s : ℚ} (hs : s ≤ 0) {x : K} (hx : 1 ≤ x) : P x s ≤ 1 := by
  have hx0 : (0:K) < x := lt_of_lt_of_le one_pos hx
  obtain ⟨hp, he⟩ := hpos x hx0 s
  have hnum : s.num ≤ 0 := Rat.num_nonpos.2 hs
  have h1 : x ^ s.num ≤ 1 := zpow_le_one_of_nonpos₀ hx hnum
  have h2 : (P x s) ^ s.den ≤ 1 := by rw [he]; exact h1
  exact (pow_le_one_iff_of_nonneg hp.le s.den_ne_zero).1 h2

lemma key_lower (P : K → ℚ → K)
    (hpos : ∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num)
    {g : K → K} {s : ℚ} {b : K} (hb : b ≠ 0)
    (H : Tendsto (fun x => g x * P x s) atTop (𝓝 b)) :
    ∀ᶠ x in atTop, |b|/2 < |g x| * P x s := by
  have hb' : 0 < |b| := abs_pos.2 hb
  filter_upwards [tendsto_abs_lt H (|b|/2) (half_pos hb'),
    eventually_gt_atTop (0:K)] with x h1 hx0
  have hp := (hpos x hx0 s).1
  have h2 : |b| - |g x * P x s| ≤ |g x * P x s - b| := by
    have := abs_sub_abs_le_abs_sub b (g x * P x s)
    rwa [abs_sub_comm] at this
  rw [abs_mul, abs_of_pos hp] at h2
  linarith

end OMA412633

theorem OMA.solution : type_of% @OMA.S_mo_412633.main := by
  intro K _ _ _ _ _ _ P hpos hadd D hD hasym ψ hψ hbdd
  suffices h : ∃ a : K, ∃ θ : ℚ, 0 < θ ∧ ∀ᶠ x in Filter.atTop, |ψ x - a| < P x (-θ) by
    obtain ⟨a, θ, hθ, H⟩ := h
    exact ⟨a, OMA412633.tendsto_of_bound P hpos hadd hθ H, θ, hθ, H⟩
  obtain ⟨M, hM⟩ := hbdd
  by_cases hz : ∀ᶠ x in Filter.atTop, ψ x = 0
  · refine ⟨0, 1, one_pos, ?_⟩
    filter_upwards [hz, Filter.eventually_gt_atTop (0:K)] with x hx hx0
    rw [hx, sub_zero, abs_zero]
    exact (hpos x hx0 _).1
  obtain ⟨s, b, hb, H⟩ := hasym ψ hψ hz
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exfalso
    have hb' : 0 < |b| := abs_pos.2 hb
    have hM' : 0 < |M| + 1 := by linarith [abs_nonneg M]
    have h1 := OMA412633.key_lower P hpos hb H
    have h2 := OMA412633.P_neg_small P hpos hadd (-s) (by linarith)
      (|b|/2 / (|M|+1)) (div_pos (half_pos hb') hM')
    rw [neg_neg] at h2
    obtain ⟨x, hx1, hx2, hx3, hx0⟩ :=
      (h1.and (h2.and (hM.and (Filter.eventually_gt_atTop (0:K))))).exists
    have hp := (hpos x hx0 s).1
    have h3 : |ψ x| * P x s ≤ (|M| + 1) * P x s :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) hp.le
    have h4 : (|M| + 1) * P x s < |b| / 2 := by
      rw [lt_div_iff₀ hM'] at hx2
      linarith
    linarith
  · subst hs
    have H' : ∀ ε > 0, ∀ᶠ x in Filter.atTop, |ψ x - b| < ε := by
      intro ε hε
      filter_upwards [OMA412633.tendsto_abs_lt H ε hε, Filter.eventually_gt_atTop (0:K)]
        with x h1 hx0
      rwa [OMA412633.P_zero P hpos hadd x hx0, mul_one] at h1
    by_cases hz' : ∀ᶠ x in Filter.atTop, ψ x - b = 0
    · refine ⟨b, 1, one_pos, ?_⟩
      filter_upwards [hz', Filter.eventually_gt_atTop (0:K)] with x hx hx0
      rw [hx, abs_zero]
      exact (hpos x hx0 _).1
    obtain ⟨s', b', hb', H2⟩ := hasym (fun x => ψ x - b) (hD ψ hψ b) hz'
    have hs' : 0 < s' := by
      by_contra hneg
      have hneg' : s' ≤ 0 := not_lt.1 hneg
      have hbp : 0 < |b'| := abs_pos.2 hb'
      have h1 := OMA412633.key_lower P hpos hb' H2
      have h2 := H' (|b'|/2) (half_pos hbp)
      obtain ⟨x, hx1, hx2, hx3⟩ :=
        (h1.and (h2.and (Filter.eventually_ge_atTop (1:K)))).exists
      have hle := OMA412633.P_le_one P hpos hneg' hx3
      have h3 : |ψ x - b| * P x s' ≤ |ψ x - b| * 1 :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      linarith
    exact ⟨b, s'/2, half_pos hs', OMA412633.key_pos P hpos hadd hs' H2⟩
  · refine ⟨0, s/2, half_pos hs, ?_⟩
    filter_upwards [OMA412633.key_pos P hpos hadd hs H] with x hx
    rwa [sub_zero]
