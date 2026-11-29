import OMAStatements.S_mo_460574
import Mathlib

namespace MO460574

open OMA.S_mo_460574 Filter Topology

/-- The space of triples. -/
abbrev X (n : ℕ) := ℝ × (Fin n → ℝ) × (Fin n → ℝ)

lemma powerSum_nonneg {n : ℕ} (α : ℝ) {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    0 ≤ powerSum α p q :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hp i) _) (Real.rpow_nonneg (hq i) _)

lemma powerSum_pos {n : ℕ} (α : ℝ) {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∃ i, p i ≠ 0 ∧ q i ≠ 0) : 0 < powerSum α p q := by
  obtain ⟨i, hpi, hqi⟩ := h
  refine Finset.sum_pos' (fun i _ => mul_nonneg (Real.rpow_nonneg (hp i) _)
    (Real.rpow_nonneg (hq i) _)) ⟨i, Finset.mem_univ _, ?_⟩
  exact mul_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne (hp i) (Ne.symm hpi)) _)
    (Real.rpow_pos_of_pos (lt_of_le_of_ne (hq i) (Ne.symm hqi)) _)

lemma powerSum_eq_zero {n : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {p q : Fin n → ℝ}
    (h : ¬ ∃ i, p i ≠ 0 ∧ q i ≠ 0) : powerSum α p q = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hpi : p i = 0
  · rw [hpi, Real.zero_rpow h0.ne', zero_mul]
  · have hqi : q i = 0 := by
      by_contra hqi
      exact h ⟨i, hpi, hqi⟩
    rw [hqi, Real.zero_rpow (by linarith), mul_zero]

/-- Order below one: the divergence exceeds `M` as soon as the power sum is below
`exp (M (α - 1))`. -/
lemma lt_renyi_of_lt {n : ℕ} {α : ℝ} (h1 : α < 1) {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) {M : ℝ} (h : powerSum α p q < Real.exp (M * (α - 1))) :
    (M : EReal) < renyiDiv α p q := by
  unfold renyiDiv
  rw [if_pos h1]
  split_ifs with hc
  · rw [EReal.coe_lt_coe_iff]
    have hF := powerSum_pos α hp hq hc
    have hlog : Real.log (powerSum α p q) < M * (α - 1) := (Real.log_lt_iff_lt_exp hF).2 h
    rw [one_div, ← div_eq_inv_mul, lt_div_iff_of_neg (by linarith)]
    exact hlog
  · exact EReal.coe_lt_top M

lemma lt_of_lt_renyi {n : ℕ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {p q : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) {M : ℝ} (h : (M : EReal) < renyiDiv α p q) :
    powerSum α p q < Real.exp (M * (α - 1)) := by
  unfold renyiDiv at h
  rw [if_pos h1] at h
  split_ifs at h with hc
  · rw [EReal.coe_lt_coe_iff] at h
    have hF := powerSum_pos α hp hq hc
    rw [one_div, ← div_eq_inv_mul, lt_div_iff_of_neg (by linarith)] at h
    exact (Real.log_lt_iff_lt_exp hF).1 h
  · rw [powerSum_eq_zero h0 h1 hc]
    exact Real.exp_pos _

/-- Order above one: the divergence exceeds `M` as soon as the power sum is above
`exp (M (α - 1))`. -/
lemma lt_renyi_of_gt {n : ℕ} {α : ℝ} (h1 : 1 < α) {p q : Fin n → ℝ} {M : ℝ}
    (h : Real.exp (M * (α - 1)) < powerSum α p q) : (M : EReal) < renyiDiv α p q := by
  unfold renyiDiv
  rw [if_neg (not_lt.2 h1.le)]
  split_ifs with hc h2
  · exact absurd h2 h1.ne'
  · rw [EReal.coe_lt_coe_iff]
    have hF : 0 < powerSum α p q := lt_trans (Real.exp_pos _) h
    have hlog : M * (α - 1) < Real.log (powerSum α p q) := (Real.lt_log_iff_exp_lt hF).2 h
    rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ (by linarith)]
    exact hlog
  · exact EReal.coe_lt_top M

lemma exists_ne_zero {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n)) : ∃ i, p i ≠ 0 := by
  by_contra h
  push Not at h
  have := hp.2
  simp [h] at this

lemma gt_of_lt_renyi {n : ℕ} {α : ℝ} (h1 : 1 < α) {p q : Fin n → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : ∀ i, 0 ≤ q i) (hac : ∀ i, q i = 0 → p i = 0) {M : ℝ}
    (h : (M : EReal) < renyiDiv α p q) : Real.exp (M * (α - 1)) < powerSum α p q := by
  unfold renyiDiv at h
  rw [if_neg (not_lt.2 h1.le), if_pos hac, if_neg h1.ne', EReal.coe_lt_coe_iff] at h
  obtain ⟨i, hi⟩ := exists_ne_zero hp
  have hF := powerSum_pos α hp.1 hq ⟨i, hi, fun hqi => hi (hac i hqi)⟩
  rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ (by linarith)] at h
  exact (Real.lt_log_iff_exp_lt hF).1 h

lemma cont_p {n : ℕ} (i : Fin n) (x : X n) : ContinuousAt (fun x : X n => x.2.1 i) x := by
  fun_prop

lemma cont_q {n : ℕ} (i : Fin n) (x : X n) : ContinuousAt (fun x : X n => x.2.2 i) x := by
  fun_prop

lemma cont_a {n : ℕ} (x : X n) : ContinuousAt (fun x : X n => x.1) x := by
  fun_prop

/-- Lower semicontinuity at a point of order below one. -/
lemma case_lt {n : ℕ} {α0 : ℝ} {P Q : Fin n → ℝ} (h0 : 0 < α0) (h1 : α0 < 1)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) {M : ℝ} (hM : (M : EReal) < renyiDiv α0 P Q) :
    ∀ᶠ x : X n in 𝓝 (α0, P, Q), (∀ i, 0 ≤ x.2.1 i) → (∀ i, 0 ≤ x.2.2 i) →
      (M : EReal) < renyiDiv x.1 x.2.1 x.2.2 := by
  have hF : ContinuousAt (fun x : X n => powerSum x.1 x.2.1 x.2.2) (α0, P, Q) := by
    unfold powerSum
    refine tendsto_finsetSum _ fun i _ => ?_
    refine ContinuousAt.mul ?_ ?_
    · exact ContinuousAt.rpow (cont_p i _) (cont_a _) (Or.inr h0)
    · exact ContinuousAt.rpow (cont_q i _) (continuousAt_const.sub (cont_a _))
        (Or.inr (by simpa using h1))
  have hE : ContinuousAt (fun x : X n => Real.exp (M * (x.1 - 1))) (α0, P, Q) := by
    fun_prop
  have hlt := lt_of_lt_renyi h0 h1 hP hQ hM
  have e1 := hF.eventually_lt hE hlt
  have e2 : ∀ᶠ x : X n in 𝓝 (α0, P, Q), x.1 < 1 := (cont_a _).eventually_lt continuousAt_const h1
  filter_upwards [e1, e2] with x hx hx1 hp hq
  exact lt_renyi_of_lt hx1 hp hq hx

/-- Lower semicontinuity at a point of order above one with `P ≪ Q`. -/
lemma case_gt_ac {n : ℕ} {α0 : ℝ} {P Q : Fin n → ℝ} (h1 : 1 < α0)
    (hP : P ∈ stdSimplex ℝ (Fin n)) (hQ : ∀ i, 0 ≤ Q i) (hac : ∀ i, Q i = 0 → P i = 0) {M : ℝ}
    (hM : (M : EReal) < renyiDiv α0 P Q) :
    ∀ᶠ x : X n in 𝓝 (α0, P, Q), (∀ i, 0 ≤ x.2.1 i) → (∀ i, 0 ≤ x.2.2 i) →
      (M : EReal) < renyiDiv x.1 x.2.1 x.2.2 := by
  have h0 : 0 < α0 := by linarith
  have hF : ContinuousAt (fun x : X n =>
      ∑ i ∈ Finset.univ.filter (fun i => Q i ≠ 0), x.2.1 i ^ x.1 * x.2.2 i ^ (1 - x.1))
      (α0, P, Q) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    refine ContinuousAt.mul ?_ ?_
    · exact ContinuousAt.rpow (cont_p i _) (cont_a _) (Or.inr h0)
    · exact ContinuousAt.rpow (cont_q i _) (continuousAt_const.sub (cont_a _))
        (Or.inl (Finset.mem_filter.1 hi).2)
  have hE : ContinuousAt (fun x : X n => Real.exp (M * (x.1 - 1))) (α0, P, Q) := by
    fun_prop
  have hgt := gt_of_lt_renyi h1 hP hQ hac hM
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => Q i ≠ 0), P i ^ α0 * Q i ^ (1 - α0)
      = powerSum α0 P Q := by
    unfold powerSum
    refine Finset.sum_filter_of_ne fun i _ hne hQi => hne ?_
    rw [hac i hQi, Real.zero_rpow h0.ne', zero_mul]
  have e1 := hE.eventually_lt hF (by simpa only [hsum] using hgt)
  have e2 : ∀ᶠ x : X n in 𝓝 (α0, P, Q), 1 < x.1 := continuousAt_const.eventually_lt (cont_a _) h1
  filter_upwards [e1, e2] with x hx hx1 hp hq
  refine lt_renyi_of_gt hx1 (lt_of_lt_of_le hx ?_)
  unfold powerSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun i _ _ => mul_nonneg (Real.rpow_nonneg (hp i) _) (Real.rpow_nonneg (hq i) _)

lemma renyi_eq_top {n : ℕ} {α : ℝ} (h1 : 1 ≤ α) {p q : Fin n → ℝ}
    (hac : ¬ ∀ i, q i = 0 → p i = 0) : renyiDiv α p q = ⊤ := by
  unfold renyiDiv
  rw [if_neg (not_lt.2 h1), if_neg hac]

/-- Lower semicontinuity at a point of order above one where `P ≪ Q` fails. -/
lemma case_gt_nac {n : ℕ} {α0 : ℝ} {P Q : Fin n → ℝ} (h1 : 1 < α0)
    (hP : ∀ i, 0 ≤ P i) (hac : ¬ ∀ i, Q i = 0 → P i = 0) (M : ℝ) :
    ∀ᶠ x : X n in 𝓝 (α0, P, Q), (∀ i, 0 ≤ x.2.1 i) → (∀ i, 0 ≤ x.2.2 i) →
      (M : EReal) < renyiDiv x.1 x.2.1 x.2.2 := by
  have h0 : 0 < α0 := by linarith
  push Not at hac
  obtain ⟨i0, hQ0, hP0⟩ := hac
  have hL : ContinuousAt (fun x : X n => Real.exp (M * (x.1 - 1)) * x.2.2 i0 ^ (x.1 - 1))
      (α0, P, Q) := by
    refine ContinuousAt.mul (by fun_prop) ?_
    exact ContinuousAt.rpow (cont_q i0 _) ((cont_a _).sub continuousAt_const)
      (Or.inr (by simpa using h1))
  have hR : ContinuousAt (fun x : X n => x.2.1 i0 ^ x.1) (α0, P, Q) :=
    ContinuousAt.rpow (cont_p i0 _) (cont_a _) (Or.inr h0)
  have hlt : Real.exp (M * (α0 - 1)) * Q i0 ^ (α0 - 1) < P i0 ^ α0 := by
    rw [hQ0, Real.zero_rpow (by linarith), mul_zero]
    exact Real.rpow_pos_of_pos (lt_of_le_of_ne (hP i0) (Ne.symm hP0)) _
  have e1 := hL.eventually_lt hR hlt
  have e2 : ∀ᶠ x : X n in 𝓝 (α0, P, Q), 1 < x.1 := continuousAt_const.eventually_lt (cont_a _) h1
  filter_upwards [e1, e2] with x hx hx1 hp hq
  by_cases hacx : ∀ i, x.2.2 i = 0 → x.2.1 i = 0
  · refine lt_renyi_of_gt hx1 ?_
    have hE : 0 < Real.exp (M * (x.1 - 1)) := Real.exp_pos _
    have hpos : 0 < x.2.1 i0 ^ x.1 :=
      lt_of_le_of_lt (mul_nonneg hE.le (Real.rpow_nonneg (hq i0) _)) hx
    have hp0 : x.2.1 i0 ≠ 0 := by
      intro h
      rw [h, Real.zero_rpow (by linarith)] at hpos
      exact lt_irrefl _ hpos
    have hq0 : 0 < x.2.2 i0 := lt_of_le_of_ne (hq i0) (fun h => hp0 (hacx i0 h.symm))
    have hqpos : 0 < x.2.2 i0 ^ (x.1 - 1) := Real.rpow_pos_of_pos hq0 _
    have hterm : Real.exp (M * (x.1 - 1)) < x.2.1 i0 ^ x.1 * x.2.2 i0 ^ (1 - x.1) := by
      rw [show (1 : ℝ) - x.1 = -(x.1 - 1) by ring, Real.rpow_neg hq0.le, ← div_eq_mul_inv,
        lt_div_iff₀ hqpos]
      exact hx
    refine lt_of_lt_of_le hterm ?_
    unfold powerSum
    exact Finset.single_le_sum (f := fun i => x.2.1 i ^ x.1 * x.2.2 i ^ (1 - x.1))
      (fun i _ => mul_nonneg (Real.rpow_nonneg (hp i) _) (Real.rpow_nonneg (hq i) _))
      (Finset.mem_univ i0)
  · rw [renyi_eq_top hx1.le hacx]
    exact EReal.coe_lt_top M


/-- `p ^ a * q ^ (1 - a) = p * (q / p) ^ (1 - a)` for nonnegative `p`, `q` and `a > 0`. -/
lemma term_eq {p q a : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < a) :
    p ^ a * q ^ (1 - a) = p * (q / p) ^ (1 - a) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow ha.ne', zero_mul, zero_mul]
  · have h2 := Real.rpow_sub h 1 (1 - a)
    rw [sub_sub_cancel, Real.rpow_one] at h2
    rw [h2, Real.div_rpow hq h.le]
    ring

/-- Monotonicity in the order below one (power mean inequality). -/
lemma mono1 {n : ℕ} {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : ∀ i, 0 ≤ q i)
    {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hα : α < 1) : renyiDiv β p q ≤ renyiDiv α p q := by
  have hβ1 : β < 1 := lt_of_le_of_lt hβα hα
  have hα0 : 0 < α := lt_of_lt_of_le hβ hβα
  unfold renyiDiv
  rw [if_pos hβ1, if_pos hα]
  by_cases hc : ∃ i, p i ≠ 0 ∧ q i ≠ 0
  · rw [if_pos hc, if_pos hc, EReal.coe_le_coe_iff]
    have hFα := powerSum_pos α hp.1 hq hc
    have hFβ := powerSum_pos β hp.1 hq hc
    have e1 : powerSum α p q = ∑ i, p i * (q i / p i) ^ (1 - α) :=
      Finset.sum_congr rfl fun i _ => term_eq (hp.1 i) (hq i) hα0
    have e2 : powerSum β p q
        = ∑ i, p i * ((q i / p i) ^ (1 - α)) ^ ((1 - β) / (1 - α)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : (1 : ℝ) - α ≠ 0 := by linarith
      rw [← Real.rpow_mul (div_nonneg (hq i) (hp.1 i)),
        show (1 - α) * ((1 - β) / (1 - α)) = 1 - β by field_simp]
      exact term_eq (hp.1 i) (hq i) hβ
    have hr : 1 ≤ (1 - β) / (1 - α) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ p
      (fun i => (q i / p i) ^ (1 - α)) (fun i _ => hp.1 i) hp.2
      (fun i _ => Real.rpow_nonneg (div_nonneg (hq i) (hp.1 i)) _) hr
    rw [← e1, ← e2] at hJ
    have hlog : (1 - β) / (1 - α) * Real.log (powerSum α p q) ≤ Real.log (powerSum β p q) := by
      rw [← Real.log_rpow hFα]
      exact Real.log_le_log (Real.rpow_pos_of_pos hFα _) hJ
    have h3 : Real.log (powerSum α p q) / (α - 1) * (β - 1)
        = (1 - β) / (1 - α) * Real.log (powerSum α p q) := by
      have h1 : α - 1 ≠ 0 := by linarith
      have h2 : (1 : ℝ) - α ≠ 0 := by linarith
      field_simp
      ring
    simp only [one_div]
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_le_iff_of_neg (by linarith), h3]
    exact hlog
  · rw [if_neg hc, if_neg hc]

/-- For `P ≪ Q` the power sum of order `1 + c` is the `P`-mean of `exp (c log (p/q))`. -/
lemma powerSum_eq_exp {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hac : ∀ i, q i = 0 → p i = 0) {c : ℝ} (hc : -1 < c) :
    powerSum (1 + c) p q = ∑ i, p i * Real.exp (c * Real.log (p i / q i)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith), zero_mul, zero_mul]
  · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (fun h' => h.ne' (hac i h'.symm))
    rw [show (1 : ℝ) - (1 + c) = -c by ring, Real.rpow_neg hqi.le, Real.rpow_add h,
      Real.rpow_one, mul_comm c, ← Real.rpow_def_of_pos (div_pos h hqi),
      Real.div_rpow h.le hqi.le]
    ring

/-- Jensen for the exponential: `exp (c KL) ≤ powerSum (1 + c)` when `P ≪ Q`. -/
lemma exp_kl_le {n : ℕ} {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : ∀ i, 0 ≤ q i)
    (hac : ∀ i, q i = 0 → p i = 0) {c : ℝ} (hc : -1 < c) :
    Real.exp (c * ∑ i, p i * Real.log (p i / q i)) ≤ powerSum (1 + c) p q := by
  rw [powerSum_eq_exp hp.1 hq hac hc]
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := p)
    (p := fun i => c * Real.log (p i / q i)) (fun i _ => hp.1 i) hp.2 (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have h : c * ∑ i, p i * Real.log (p i / q i) = ∑ i, p i * (c * Real.log (p i / q i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  exact hJ

/-- Monotonicity in the order across one (through the Kullback-Leibler divergence). -/
lemma mono2 {n : ℕ} {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : ∀ i, 0 ≤ q i)
    {α β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ α) : renyiDiv β p q ≤ renyiDiv α p q := by
  by_cases hac : ∀ i, q i = 0 → p i = 0
  · obtain ⟨i, hi⟩ := exists_ne_zero hp
    have hc : ∃ i, p i ≠ 0 ∧ q i ≠ 0 := ⟨i, hi, fun hqi => hi (hac i hqi)⟩
    have hFβ := powerSum_pos β hp.1 hq hc
    have h1 : 1 / (β - 1) * Real.log (powerSum β p q) ≤ ∑ i, p i * Real.log (p i / q i) := by
      have h := exp_kl_le hp hq hac (c := β - 1) (by linarith)
      rw [show 1 + (β - 1) = β by ring] at h
      have h' := (Real.le_log_iff_exp_le hFβ).2 h
      rw [one_div, ← div_eq_inv_mul, div_le_iff_of_neg (by linarith)]
      linarith
    unfold renyiDiv
    rw [if_pos hβ1, if_pos hc, if_neg (not_lt.2 hα), if_pos hac]
    split_ifs with h2
    · exact EReal.coe_le_coe_iff.2 h1
    · have hα1 : 1 < α := lt_of_le_of_ne hα (Ne.symm h2)
      have hFα := powerSum_pos α hp.1 hq hc
      have h := exp_kl_le hp hq hac (c := α - 1) (by linarith)
      rw [show 1 + (α - 1) = α by ring] at h
      have h' := (Real.le_log_iff_exp_le hFα).2 h
      refine EReal.coe_le_coe_iff.2 (le_trans h1 ?_)
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
      linarith
  · rw [renyi_eq_top hα hac]
    exact le_top

/-- Order below one: the divergence exceeds `M` as soon as `M (1 - β) < 1 - powerSum`. -/
lemma lt_renyi_of_sub {n : ℕ} {β : ℝ} (hβ1 : β < 1) {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) {M : ℝ} (h : M * (1 - β) < 1 - powerSum β p q) :
    (M : EReal) < renyiDiv β p q := by
  refine lt_renyi_of_lt hβ1 hp hq ?_
  have := Real.add_one_le_exp (M * (β - 1))
  linarith

lemma exists_of_eventually {φ : ℝ → Prop} (h : ∀ᶠ β in 𝓝 (1 : ℝ), φ β) :
    ∃ β, 0 < β ∧ β < 1 ∧ φ β := by
  have h2 : ∀ᶠ β in 𝓝 (1 : ℝ), (0 : ℝ) < β := lt_mem_nhds one_pos
  have h3 : ∀ᶠ β in 𝓝[<] (1 : ℝ), β < 1 := self_mem_nhdsWithin
  obtain ⟨β, ⟨hφ, h0⟩, h1⟩ := (((h.and h2).filter_mono nhdsWithin_le_nhds).and h3).exists
  exact ⟨β, h0, h1, hφ⟩

/-- Left limit at order one when `P ≪ Q` fails: the divergences of order below one are
unbounded. -/
lemma left_nac {n : ℕ} {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) (hac : ¬ ∀ i, q i = 0 → p i = 0) (M : ℝ) :
    ∃ β, 0 < β ∧ β < 1 ∧ (M : EReal) < renyiDiv β p q := by
  push Not at hac
  obtain ⟨i0, hq0, hp0⟩ := hac
  have hp0' : 0 < p i0 := lt_of_le_of_ne (hp.1 i0) (Ne.symm hp0)
  have hc : ContinuousAt (fun β : ℝ => M * (1 - β) - β * p i0) 1 := by fun_prop
  have hev : ∀ᶠ β in 𝓝 (1 : ℝ), M * (1 - β) - β * p i0 < 0 :=
    hc.eventually_lt continuousAt_const (by simpa using hp0')
  obtain ⟨β, h0, h1, hβ⟩ := exists_of_eventually hev
  refine ⟨β, h0, h1, lt_renyi_of_sub h1 hp.1 hq.1 ?_⟩
  have hA : ∀ i, p i ^ β * q i ^ (1 - β) ≤ β * p i + (1 - β) * q i := fun i =>
    Real.geom_mean_le_arith_mean2_weighted h0.le (by linarith) (hp.1 i) (hq.1 i) (by ring)
  have hsum : ∑ i, (β * p i + (1 - β) * q i) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]
    ring
  have h1' : powerSum β p q = ∑ i ∈ Finset.univ.erase i0, p i ^ β * q i ^ (1 - β) := by
    unfold powerSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hq0, Real.zero_rpow (by linarith),
      mul_zero, zero_add]
  have h2' : ∑ i ∈ Finset.univ.erase i0, (β * p i + (1 - β) * q i) = 1 - β * p i0 := by
    have h := Finset.add_sum_erase Finset.univ (fun i => β * p i + (1 - β) * q i)
      (Finset.mem_univ i0)
    simp only [hsum, hq0, mul_zero, add_zero] at h
    linarith
  have h3' : powerSum β p q ≤ 1 - β * p i0 := by
    rw [h1', ← h2']
    exact Finset.sum_le_sum fun i _ => hA i
  linarith

/-- Left limit at order one, the analytic core: if `M < ∑ p_i L_i` then for some `β < 1`
one has `M (1 - β) < 1 - ∑ p_i exp ((β - 1) L_i)`. -/
lemma left_aux {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n)) (L : Fin n → ℝ) {M : ℝ}
    (hM : M < ∑ i, p i * L i) :
    ∃ β, 0 < β ∧ β < 1 ∧ M * (1 - β) < 1 - ∑ i, p i * Real.exp ((β - 1) * L i) := by
  have hc1 : ∀ i, ContinuousAt (fun β : ℝ => |(β - 1) * L i|) 1 := fun i => by fun_prop
  have hev1 : ∀ᶠ β in 𝓝 (1 : ℝ), ∀ i, |(β - 1) * L i| < 1 := by
    rw [Filter.eventually_all]
    intro i
    exact (hc1 i).eventually_lt continuousAt_const (by simp)
  have hc2 : ContinuousAt (fun β : ℝ => (1 - β) * ∑ i, p i * L i ^ 2) 1 := by fun_prop
  have hev2 : ∀ᶠ β in 𝓝 (1 : ℝ), (1 - β) * ∑ i, p i * L i ^ 2 < ∑ i, p i * L i - M :=
    hc2.eventually_lt continuousAt_const (by simpa using hM)
  obtain ⟨β, h0, h1, hβ1, hβ2⟩ := exists_of_eventually (hev1.and hev2)
  refine ⟨β, h0, h1, ?_⟩
  have hle : ∑ i, p i * Real.exp ((β - 1) * L i)
      ≤ 1 + (β - 1) * ∑ i, p i * L i + (β - 1) ^ 2 * ∑ i, p i * L i ^ 2 := by
    calc ∑ i, p i * Real.exp ((β - 1) * L i)
        ≤ ∑ i, (p i + (β - 1) * (p i * L i) + (β - 1) ^ 2 * (p i * L i ^ 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := Real.abs_exp_sub_one_sub_id_le (hβ1 i).le
          have h' := (abs_le.1 h).2
          have h'' : Real.exp ((β - 1) * L i) ≤ 1 + (β - 1) * L i + ((β - 1) * L i) ^ 2 := by
            linarith
          calc p i * Real.exp ((β - 1) * L i)
              ≤ p i * (1 + (β - 1) * L i + ((β - 1) * L i) ^ 2) :=
                mul_le_mul_of_nonneg_left h'' (hp.1 i)
            _ = p i + (β - 1) * (p i * L i) + (β - 1) ^ 2 * (p i * L i ^ 2) := by ring
      _ = 1 + (β - 1) * ∑ i, p i * L i + (β - 1) ^ 2 * ∑ i, p i * L i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hp.2]
  have hpos : 0 < 1 - β := by linarith
  have hmul := mul_lt_mul_of_pos_left hβ2 hpos
  nlinarith

/-- Left limit at order one: if `M < D_1(P,Q)` then `M < D_β(P,Q)` for some `β < 1`. -/
lemma left_limit {n : ℕ} {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) {M : ℝ} (hM : (M : EReal) < renyiDiv 1 p q) :
    ∃ β, 0 < β ∧ β < 1 ∧ (M : EReal) < renyiDiv β p q := by
  by_cases hac : ∀ i, q i = 0 → p i = 0
  · unfold renyiDiv at hM
    rw [if_neg (lt_irrefl 1), if_pos hac, if_pos rfl, EReal.coe_lt_coe_iff] at hM
    obtain ⟨β, h0, h1, h⟩ := left_aux hp (fun i => Real.log (p i / q i)) hM
    refine ⟨β, h0, h1, lt_renyi_of_sub h1 hp.1 hq.1 ?_⟩
    have hF := powerSum_eq_exp hp.1 hq.1 hac (c := β - 1) (by linarith)
    rw [show 1 + (β - 1) = β by ring] at hF
    rw [hF]
    exact h
  · exact left_nac hp hq hac M

/-- Lower semicontinuity at a point of order one. -/
lemma case_one {n : ℕ} {P Q : Fin n → ℝ} (hP : P ∈ stdSimplex ℝ (Fin n))
    (hQ : Q ∈ stdSimplex ℝ (Fin n)) {M : ℝ} (hM : (M : EReal) < renyiDiv 1 P Q) :
    ∀ᶠ x : X n in 𝓝 ((1 : ℝ), P, Q), x.2.1 ∈ stdSimplex ℝ (Fin n) → (∀ i, 0 ≤ x.2.2 i) →
      (M : EReal) < renyiDiv x.1 x.2.1 x.2.2 := by
  obtain ⟨β, h0, h1, hβ⟩ := left_limit hP hQ hM
  have e0 := case_lt h0 h1 hP.1 hQ.1 hβ
  have hφ : ContinuousAt (fun x : X n => ((β, x.2) : X n)) ((1 : ℝ), P, Q) := by fun_prop
  have e1 : ∀ᶠ x : X n in 𝓝 ((1 : ℝ), P, Q), (∀ i, 0 ≤ x.2.1 i) → (∀ i, 0 ≤ x.2.2 i) →
      (M : EReal) < renyiDiv β x.2.1 x.2.2 := hφ.eventually e0
  have e2 : ∀ᶠ x : X n in 𝓝 ((1 : ℝ), P, Q), β < x.1 :=
    continuousAt_const.eventually_lt (cont_a _) h1
  filter_upwards [e1, e2] with x hx hx1 hp hq
  refine lt_of_lt_of_le (hx hp.1 hq) ?_
  rcases lt_or_ge x.1 1 with h | h
  · exact mono1 hp hq h0 hx1.le h
  · exact mono2 hp hq h0 h1 h

end MO460574

open MO460574 OMA.S_mo_460574 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_460574.main := by
  intro n x0 hx0 y hy
  obtain ⟨α0, P, Q⟩ := x0
  obtain ⟨h0, hP, hQ⟩ := hx0
  have h0' : 0 < α0 := h0
  obtain ⟨M, hyM, hM⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  have key : ∀ᶠ x : X n in 𝓝 (α0, P, Q), x.2.1 ∈ stdSimplex ℝ (Fin n) → (∀ i, 0 ≤ x.2.2 i) →
      (M : EReal) < renyiDiv x.1 x.2.1 x.2.2 := by
    rcases lt_trichotomy α0 1 with h | h | h
    · filter_upwards [case_lt h0' h hP.1 hQ.1 hM] with x hx hp hq using hx hp.1 hq
    · subst h
      exact case_one hP hQ hM
    · by_cases hac : ∀ i, Q i = 0 → P i = 0
      · filter_upwards [case_gt_ac h hP hQ.1 hac hM] with x hx hp hq using hx hp.1 hq
      · filter_upwards [case_gt_nac h hP.1 hac M] with x hx hp hq using hx hp.1 hq
  rw [eventually_nhdsWithin_iff]
  filter_upwards [key] with x hx hxs
  exact lt_trans hyM (hx hxs.2.1 hxs.2.2.1)
