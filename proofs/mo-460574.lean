import OMAStatements.S_mo_460574
import Mathlib

/-!
Write `D_α` for the Rényi divergence and `A(α) = ∑ pᵢ (qᵢ/pᵢ)^(1-α)`.
* Monotonicity: `D_β ≤ D_α` for `0 < β < 1`, `β < α` (Lyapunov/power-mean inequality for
  `α < 1`, Jensen `D_β ≤ KL ≤ D_α` for `α ≥ 1`).
* For fixed `β ∈ (0,1)`, `D_β` is lower semicontinuous in `(p, q)` (continuity of `A`, and
  `A → 0` near pairs without a common atom).
* At `(α₀, p₀, q₀)` with `α₀ ≤ 1` (or `P₀` not `≪ Q₀`), some `β < min α₀ 1` has `D_β(p₀,q₀)` above any
  given level below `D_{α₀}(p₀,q₀)` (continuity in `β`; at `α₀ = 1` the slope of `log A` gives `KL`;
  without `P₀ ≪ Q₀`, `D_β → ∞`), so monotonicity gives the bound nearby.
* For `α₀ > 1` and `P₀ ≪ Q₀`, the terms with `q₀ᵢ ≠ 0` give a continuous lower bound for `A`.
-/

open OMA.S_mo_460574 Filter Topology

namespace MO460574Proof

variable {n : ℕ}

/-- The Kullback–Leibler sum. -/
noncomputable def KL (p q : Fin n → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)

theorem renyi_lt1 {α : ℝ} {p q : Fin n → ℝ} (hα : α < 1) (h : ∃ i, p i ≠ 0 ∧ q i ≠ 0) :
    renyiDiv α p q = ((1 / (α - 1) * Real.log (powerSum α p q) : ℝ) : EReal) := by
  simp [renyiDiv, hα, h]

theorem renyi_lt1_top {α : ℝ} {p q : Fin n → ℝ} (hα : α < 1) (h : ¬ ∃ i, p i ≠ 0 ∧ q i ≠ 0) :
    renyiDiv α p q = ⊤ := by
  simp only [renyiDiv, if_pos hα, if_neg h]

theorem renyi_ge1_top {α : ℝ} {p q : Fin n → ℝ} (hα : 1 ≤ α) (h : ¬ ∀ i, q i = 0 → p i = 0) :
    renyiDiv α p q = ⊤ := by
  simp only [renyiDiv, if_neg (not_lt.2 hα), if_neg h]

theorem renyi_one {p q : Fin n → ℝ} (h : ∀ i, q i = 0 → p i = 0) :
    renyiDiv 1 p q = ((KL p q : ℝ) : EReal) := by
  simp only [renyiDiv, lt_irrefl, if_false, if_pos h, if_true, KL]

theorem renyi_gt1 {α : ℝ} {p q : Fin n → ℝ} (hα : 1 < α) (h : ∀ i, q i = 0 → p i = 0) :
    renyiDiv α p q = ((1 / (α - 1) * Real.log (powerSum α p q) : ℝ) : EReal) := by
  simp only [renyiDiv, if_neg (not_lt.2 hα.le), if_pos h, if_neg hα.ne']

theorem powerSum_eq {γ : ℝ} (hγ : 0 < γ) {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) : powerSum γ p q = ∑ i, p i * (q i / p i) ^ (1 - γ) := by
  unfold powerSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hγ.ne', zero_mul, zero_mul]
  · have hpp : 0 < p i ^ (1 - γ) := Real.rpow_pos_of_pos h _
    have e : p i ^ γ = p i / p i ^ (1 - γ) := by
      rw [eq_div_iff hpp.ne', ← Real.rpow_add h, show γ + (1 - γ) = (1 : ℝ) by ring,
        Real.rpow_one]
    rw [Real.div_rpow (hq i) h.le, e]
    field_simp

theorem jensen_log (w z : Fin n → ℝ) (hw : w ∈ stdSimplex ℝ (Fin n)) (hz : ∀ i, 0 ≤ z i)
    (hpos : ∀ i, 0 < w i → 0 < z i) :
    ∑ i, w i * Real.log (z i) ≤ Real.log (∑ i, w i * z i) := by
  have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ w z (fun i _ => hw.1 i) hw.2
    (fun i _ => hz i)
  have hfac : ∀ i, 0 < z i ^ w i := by
    intro i
    rcases (hw.1 i).eq_or_lt with h | h
    · rw [← h, Real.rpow_zero]; exact one_pos
    · exact Real.rpow_pos_of_pos (hpos i h) _
  have hprod : 0 < ∏ i, z i ^ w i := Finset.prod_pos fun i _ => hfac i
  have h2 := Real.log_le_log hprod h1
  rw [Real.log_prod (fun i _ => (hfac i).ne')] at h2
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h2
  rcases (hw.1 i).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [Real.log_rpow (hpos i h)]

theorem lyapunov (w z : Fin n → ℝ) (hw : w ∈ stdSimplex ℝ (Fin n)) (hz : ∀ i, 0 ≤ z i)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∑ i, w i * z i ^ s ≤ (∑ i, w i * z i ^ t) ^ (s / t) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w (fun i => z i ^ s)
    (fun i _ => hw.1 i) hw.2 (fun i _ => Real.rpow_nonneg (hz i) _) (p := t / s)
    (by rw [le_div_iff₀ hs]; linarith)
  have e : ∀ i, (z i ^ s) ^ (t / s) = z i ^ t := fun i => by
    rw [← Real.rpow_mul (hz i), mul_div_cancel₀ _ hs.ne']
  simp only [e] at h
  have hA : 0 ≤ ∑ i, w i * z i ^ s :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) (Real.rpow_nonneg (hz i) _)
  calc ∑ i, w i * z i ^ s = ((∑ i, w i * z i ^ s) ^ (t / s)) ^ (s / t) := by
        rw [← Real.rpow_mul hA, show t / s * (s / t) = 1 by field_simp, Real.rpow_one]
    _ ≤ (∑ i, w i * z i ^ t) ^ (s / t) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hA _) h (div_nonneg hs.le ht.le)

theorem powerSum_pos {γ : ℝ} {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∃ i, p i ≠ 0 ∧ q i ≠ 0) : 0 < powerSum γ p q := by
  obtain ⟨i, hpi, hqi⟩ := h
  unfold powerSum
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ p j ^ γ * q j ^ (1 - γ) := fun j _ =>
    mul_nonneg (Real.rpow_nonneg (hp j) _) (Real.rpow_nonneg (hq j) _)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn (Finset.mem_univ i))
  exact mul_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne (hp i) (Ne.symm hpi)) _)
    (Real.rpow_pos_of_pos (lt_of_le_of_ne (hq i) (Ne.symm hqi)) _)

theorem exists_pos {p : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n)) : ∃ i, p i ≠ 0 := by
  by_contra h
  push Not at h
  have := hp.2
  simp [h] at this

/-- `∑ pᵢ log ((qᵢ/pᵢ)^e) = -e · KL`. -/
theorem sum_log_rpow {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hac : ∀ i, q i = 0 → p i = 0) (e : ℝ) :
    ∑ i, p i * Real.log ((q i / p i) ^ e) = -e * KL p q := by
  unfold KL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with h | h
  · rw [← h]; simp
  · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (fun h0 => h.ne' (hac i h0.symm))
    rw [Real.log_rpow (div_pos hqi h), ← inv_div, Real.log_inv]
    ring

theorem le_KL {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {p q : Fin n → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hac : ∀ i, q i = 0 → p i = 0) :
    1 / (β - 1) * Real.log (powerSum β p q) ≤ KL p q := by
  have hJ := jensen_log p (fun i => (q i / p i) ^ (1 - β)) hp
    (fun i => Real.rpow_nonneg (div_nonneg (hq.1 i) (hp.1 i)) _)
    (fun i hi => Real.rpow_pos_of_pos (div_pos (lt_of_le_of_ne (hq.1 i)
      (fun h0 => hi.ne' (hac i h0.symm))) hi) _)
  rw [sum_log_rpow hp.1 hq.1 hac, ← powerSum_eq hβ hp.1 hq.1] at hJ
  have ht : 0 < 1 - β := by linarith
  rw [show 1 / (β - 1) = -(1 / (1 - β)) by rw [show β - 1 = -(1 - β) by ring, div_neg]]
  have : -(1 - β) * KL p q / (1 - β) ≤ Real.log (powerSum β p q) / (1 - β) :=
    div_le_div_of_nonneg_right hJ ht.le
  rw [neg_mul, neg_div, mul_div_cancel_left₀ _ ht.ne'] at this
  rw [neg_mul, one_div, inv_mul_eq_div]
  linarith

theorem KL_le {α : ℝ} (hα : 1 < α) {p q : Fin n → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hac : ∀ i, q i = 0 → p i = 0) :
    KL p q ≤ 1 / (α - 1) * Real.log (powerSum α p q) := by
  have hJ := jensen_log p (fun i => (q i / p i) ^ (1 - α)) hp
    (fun i => Real.rpow_nonneg (div_nonneg (hq.1 i) (hp.1 i)) _)
    (fun i hi => Real.rpow_pos_of_pos (div_pos (lt_of_le_of_ne (hq.1 i)
      (fun h0 => hi.ne' (hac i h0.symm))) hi) _)
  rw [sum_log_rpow hp.1 hq.1 hac, ← powerSum_eq (by linarith) hp.1 hq.1] at hJ
  have ht : 0 < α - 1 := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ht]
  linarith

theorem mono {α β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β < α) {p q : Fin n → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : q ∈ stdSimplex ℝ (Fin n)) :
    renyiDiv β p q ≤ renyiDiv α p q := by
  by_cases hcom : ∃ i, p i ≠ 0 ∧ q i ≠ 0
  swap
  · have : renyiDiv α p q = ⊤ := by
      rcases lt_or_ge α 1 with h | h
      · exact renyi_lt1_top h hcom
      · apply renyi_ge1_top h
        intro hac
        obtain ⟨i, hi⟩ := exists_pos hp
        exact hcom ⟨i, hi, fun hq0 => hi (hac i hq0)⟩
    rw [this]; exact le_top
  rw [renyi_lt1 hβ1 hcom]
  rcases lt_or_ge α 1 with hα1 | hα1
  · rw [renyi_lt1 hα1 hcom, EReal.coe_le_coe_iff]
    have hs : 0 < 1 - α := by linarith
    have hst : 1 - α ≤ 1 - β := by linarith
    have hL := lyapunov p (fun i => q i / p i) hp (fun i => div_nonneg (hq.1 i) (hp.1 i)) hs hst
    rw [← powerSum_eq (by linarith) hp.1 hq.1, ← powerSum_eq hβ hp.1 hq.1] at hL
    have hAα := powerSum_pos (γ := α) hp.1 hq.1 hcom
    have hAβ := powerSum_pos (γ := β) hp.1 hq.1 hcom
    have h2 := Real.log_le_log hAα hL
    rw [Real.log_rpow hAβ] at h2
    have ht : 0 < 1 - β := by linarith
    rw [show 1 / (β - 1) = -(1 / (1 - β)) by rw [show β - 1 = -(1 - β) by ring, div_neg],
      show 1 / (α - 1) = -(1 / (1 - α)) by rw [show α - 1 = -(1 - α) by ring, div_neg]]
    have h3 : Real.log (powerSum α p q) / (1 - α) ≤ Real.log (powerSum β p q) / (1 - β) := by
      rw [div_le_div_iff₀ hs ht]
      have := mul_le_mul_of_nonneg_right h2 ht.le
      rw [show (1 - α) / (1 - β) * Real.log (powerSum β p q) * (1 - β) =
        (1 - α) * Real.log (powerSum β p q) by field_simp] at this
      linarith
    simp only [neg_mul, one_div, inv_mul_eq_div]
    linarith
  · by_cases hac : ∀ i, q i = 0 → p i = 0
    swap
    · rw [renyi_ge1_top hα1 hac]; exact le_top
    have key := le_KL hβ hβ1 hp hq hac
    rcases hα1.eq_or_lt with h | h
    · subst h
      rw [renyi_one hac]
      exact EReal.coe_le_coe_iff.2 key
    · rw [renyi_gt1 h hac]
      exact EReal.coe_le_coe_iff.2 (key.trans (KL_le h hp hq hac))

theorem continuous_powerSum_pq {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    Continuous fun pq : (Fin n → ℝ) × (Fin n → ℝ) => powerSum β pq.1 pq.2 := by
  unfold powerSum
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((Real.continuous_rpow_const hβ.le).comp ((continuous_apply i).comp continuous_fst)).mul
    ((Real.continuous_rpow_const (by linarith)).comp ((continuous_apply i).comp continuous_snd))

theorem powerSum_eq_zero {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {p q : Fin n → ℝ}
    (h : ¬ ∃ i, p i ≠ 0 ∧ q i ≠ 0) : powerSum β p q = 0 := by
  unfold powerSum
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hp : p i = 0
  · rw [hp, Real.zero_rpow hβ.ne', zero_mul]
  · have hq : q i = 0 := by by_contra hq; exact h ⟨i, hp, hq⟩
    rw [hq, Real.zero_rpow (by linarith), mul_zero]

/-- For fixed `β ∈ (0,1)`, `D_β` is lower semicontinuous in `(p, q)`. -/
theorem lsc_fixed {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {p0 q0 : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p0 i) (hq0 : ∀ i, 0 ≤ q0 i) {y : EReal} (hy : y < renyiDiv β p0 q0) :
    ∀ᶠ pq : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (p0, q0),
      (∀ i, 0 ≤ pq.1 i) → (∀ i, 0 ≤ pq.2 i) → y < renyiDiv β pq.1 pq.2 := by
  have hF := (continuous_powerSum_pq (n := n) hβ hβ1).continuousAt (x := (p0, q0))
  by_cases hcom : ∃ i, p0 i ≠ 0 ∧ q0 i ≠ 0
  · obtain ⟨i, hpi, hqi⟩ := hcom
    have hpos := powerSum_pos (γ := β) hp0 hq0 ⟨i, hpi, hqi⟩
    have hev1 : ∀ᶠ pq : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (p0, q0), pq.1 i ≠ 0 ∧ pq.2 i ≠ 0 := by
      have c1 : ContinuousAt (fun pq : (Fin n → ℝ) × (Fin n → ℝ) => pq.1 i) (p0, q0) :=
        ((continuous_apply i).comp continuous_fst).continuousAt
      have c2 : ContinuousAt (fun pq : (Fin n → ℝ) × (Fin n → ℝ) => pq.2 i) (p0, q0) :=
        ((continuous_apply i).comp continuous_snd).continuousAt
      exact (c1.eventually_ne hpi).and (c2.eventually_ne hqi)
    rw [renyi_lt1 hβ1 ⟨i, hpi, hqi⟩] at hy
    have hg : ContinuousAt (fun pq : (Fin n → ℝ) × (Fin n → ℝ) =>
        (((1 / (β - 1)) * Real.log (powerSum β pq.1 pq.2) : ℝ) : EReal)) (p0, q0) :=
      continuous_coe_real_ereal.continuousAt.comp
        (continuousAt_const.mul (hF.log hpos.ne'))
    have hev2 := hg.eventually (lt_mem_nhds hy)
    filter_upwards [hev1, hev2] with pq h1 h2 _ _
    rw [renyi_lt1 hβ1 ⟨i, h1.1, h1.2⟩]
    exact h2
  · rw [renyi_lt1_top hβ1 hcom] at hy
    obtain ⟨M, hyM, -⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    have h0 : powerSum β p0 q0 = 0 := powerSum_eq_zero hβ hβ1 hcom
    have hev : ∀ᶠ pq : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (p0, q0),
        powerSum β pq.1 pq.2 < Real.exp (M * (β - 1)) :=
      hF.eventually (gt_mem_nhds (by show powerSum β p0 q0 < _; rw [h0]; exact Real.exp_pos _))
    filter_upwards [hev] with pq h hp hq
    by_cases hc : ∃ i, pq.1 i ≠ 0 ∧ pq.2 i ≠ 0
    · rw [renyi_lt1 hβ1 hc]
      refine lt_trans hyM (EReal.coe_lt_coe_iff.2 ?_)
      have hpos := powerSum_pos (γ := β) hp hq hc
      have hlog : Real.log (powerSum β pq.1 pq.2) < M * (β - 1) := by
        rw [Real.log_lt_iff_lt_exp hpos]; exact h
      rw [one_div, inv_mul_eq_div, lt_div_iff_of_neg (by linarith)]
      exact hlog
    · rw [renyi_lt1_top hβ1 hc]
      exact lt_of_lt_of_le hyM le_top

theorem continuousAt_powerSum_exp {α0 : ℝ} (hα0 : 0 < α0) (hα1 : α0 < 1) (p0 q0 : Fin n → ℝ) :
    ContinuousAt (fun β => powerSum β p0 q0) α0 := by
  unfold powerSum
  refine tendsto_finset_sum _ fun i _ => ?_
  exact (continuousAt_const.rpow continuousAt_id (Or.inr hα0)).mul
    (continuousAt_const.rpow (continuousAt_const.sub continuousAt_id)
      (Or.inr (by show 0 < 1 - α0; linarith)))

theorem left_lt1 {α0 : ℝ} (hα0 : 0 < α0) (hα1 : α0 < 1) {p0 q0 : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p0 i) (hq0 : ∀ i, 0 ≤ q0 i) {y : EReal} (hy : y < renyiDiv α0 p0 q0) :
    ∃ β, 0 < β ∧ β < α0 ∧ y < renyiDiv β p0 q0 := by
  by_cases hcom : ∃ i, p0 i ≠ 0 ∧ q0 i ≠ 0
  · rw [renyi_lt1 hα1 hcom] at hy
    have hpos := powerSum_pos (γ := α0) hp0 hq0 hcom
    have hg : ContinuousAt (fun β => ((1 / (β - 1) * Real.log (powerSum β p0 q0) : ℝ) : EReal))
        α0 :=
      continuous_coe_real_ereal.continuousAt.comp
        ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
          (by show α0 - 1 ≠ 0; exact sub_ne_zero.2 hα1.ne)).mul
          ((continuousAt_powerSum_exp hα0 hα1 p0 q0).log hpos.ne'))
    have hev : ∀ᶠ β in 𝓝[<] α0,
        y < ((1 / (β - 1) * Real.log (powerSum β p0 q0) : ℝ) : EReal) :=
      nhdsWithin_le_nhds (hg.eventually (lt_mem_nhds hy))
    obtain ⟨β, h1, h2⟩ := (hev.and (Ioo_mem_nhdsLT hα0)).exists
    refine ⟨β, h2.1, h2.2, ?_⟩
    rw [renyi_lt1 (by linarith [h2.2]) hcom]
    exact h1
  · refine ⟨α0 / 2, by linarith, by linarith, ?_⟩
    rw [renyi_lt1_top (by linarith) hcom]
    rw [renyi_lt1_top hα1 hcom] at hy
    exact hy

theorem powerSum_one {p q : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n)) : powerSum 1 p q = 1 := by
  unfold powerSum
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
  exact hp.2

theorem hasDerivAt_powerSum {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hac : ∀ i, q i = 0 → p i = 0) :
    HasDerivAt (fun β => powerSum β p q) (KL p q) 1 := by
  unfold powerSum KL
  refine HasDerivAt.fun_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with h | h
  · rw [← h, zero_mul]
    apply (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with β hβ
    rw [Real.zero_rpow hβ, zero_mul]
  · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (fun h0 => h.ne' (hac i h0.symm))
    have h1 := (Real.hasStrictDerivAt_const_rpow h 1).hasDerivAt
    have h2 : HasDerivAt (fun β : ℝ => q i ^ (1 - β)) (q i ^ (1 - (1 : ℝ)) * Real.log (q i) * (-1))
        1 := by
      have := (Real.hasStrictDerivAt_const_rpow hqi (1 - 1)).hasDerivAt
      exact this.comp (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).const_sub 1)
    refine (h1.mul h2).congr_deriv ?_
    simp only [Real.rpow_one, sub_self, Real.rpow_zero]
    rw [Real.log_div h.ne' hqi.ne']
    ring

theorem left_one {p0 q0 : Fin n → ℝ} (hp0 : p0 ∈ stdSimplex ℝ (Fin n))
    (hq0 : q0 ∈ stdSimplex ℝ (Fin n)) (hac : ∀ i, q0 i = 0 → p0 i = 0) {y : EReal}
    (hy : y < ((KL p0 q0 : ℝ) : EReal)) : ∃ β, 0 < β ∧ β < 1 ∧ y < renyiDiv β p0 q0 := by
  have hD := hasDerivAt_powerSum hp0.1 hq0.1 hac
  have h1 : powerSum 1 p0 q0 = 1 := powerSum_one hp0
  have hlog : HasDerivAt (fun β => Real.log (powerSum β p0 q0)) (KL p0 q0) 1 := by
    have := hD.log (by rw [h1]; exact one_ne_zero)
    simpa [h1] using this
  have hsl := hasDerivAt_iff_tendsto_slope.1 hlog
  have heq : slope (fun β => Real.log (powerSum β p0 q0)) 1 =ᶠ[𝓝[<] (1 : ℝ)]
      fun β => 1 / (β - 1) * Real.log (powerSum β p0 q0) := by
    filter_upwards [self_mem_nhdsWithin] with β hβ
    rw [slope_def_field, h1, Real.log_one, sub_zero, one_div, inv_mul_eq_div]
  have hsl' : Tendsto (fun β => ((1 / (β - 1) * Real.log (powerSum β p0 q0) : ℝ) : EReal))
      (𝓝[<] 1) (𝓝 ((KL p0 q0 : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    exact Filter.Tendsto.congr' heq (hsl.mono_left (nhdsWithin_mono _
      (fun x hx => Set.mem_compl_singleton_iff.2 (ne_of_lt hx))))
  have hev := hsl'.eventually (lt_mem_nhds hy)
  obtain ⟨β, h1', h2⟩ := (hev.and (Ioo_mem_nhdsLT one_pos)).exists
  refine ⟨β, h2.1, h2.2, ?_⟩
  have hcom : ∃ i, p0 i ≠ 0 ∧ q0 i ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_pos hp0
    exact ⟨i, hi, fun h0 => hi (hac i h0)⟩
  rw [renyi_lt1 h2.2 hcom]
  exact h1'

theorem left_notac {p0 q0 : Fin n → ℝ} (hp0 : p0 ∈ stdSimplex ℝ (Fin n))
    (hq0 : q0 ∈ stdSimplex ℝ (Fin n)) (hac : ¬ ∀ i, q0 i = 0 → p0 i = 0) (M : ℝ) :
    ∃ β, 0 < β ∧ β < 1 ∧ (M : EReal) < renyiDiv β p0 q0 := by
  by_cases hcom : ∃ i, p0 i ≠ 0 ∧ q0 i ≠ 0
  swap
  · exact ⟨1 / 2, by norm_num, by norm_num, by
      rw [renyi_lt1_top (by norm_num) hcom]; exact EReal.coe_lt_top M⟩
  push Not at hac
  obtain ⟨i0, hq0i, hp0i⟩ := hac
  let s := Finset.univ.filter (fun i => q0 i ≠ 0)
  let G : ℝ → ℝ := fun β => ∑ i ∈ s, p0 i ^ β * q0 i ^ (1 - β)
  have hG : ∀ β, 0 < β → β < 1 → powerSum β p0 q0 = G β := by
    intro β hβ hβ1
    unfold powerSum
    simp only [G, s]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [not_not.1 h, Real.zero_rpow (by linarith), mul_zero]
  have hGc : ContinuousAt G 1 :=
    tendsto_finset_sum _ fun i hi =>
      (continuousAt_const.rpow continuousAt_id (Or.inr one_pos)).mul
        (continuousAt_const.rpow (continuousAt_const.sub continuousAt_id)
          (Or.inl (Finset.mem_filter.1 hi).2))
  have hGnn : 0 ≤ G 1 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (hp0.1 i) _) (Real.rpow_nonneg (hq0.1 i) _)
  have hG1 : G 1 < 1 := by
    simp only [G, s, Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q0 i ≠ 0) p0
    rw [hp0.2] at hsplit
    have h3 : p0 i0 ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ q0 i ≠ 0), p0 i :=
      Finset.single_le_sum (fun i _ => hp0.1 i)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.2 hq0i⟩)
    have hp0pos : 0 < p0 i0 := lt_of_le_of_ne (hp0.1 i0) (Ne.symm hp0i)
    linarith
  set c := (G 1 + 1) / 2 with hcdef
  have hc1 : c < 1 := by linarith
  have hcG : G 1 < c := by linarith
  have hcpos : 0 < c := by linarith
  set L := -Real.log c with hLdef
  have hL : 0 < L := neg_pos.2 (Real.log_neg hcpos hc1)
  have hev1 : ∀ᶠ β in 𝓝[<] (1 : ℝ), G β < c :=
    nhdsWithin_le_nhds (hGc.eventually (gt_mem_nhds hcG))
  have hδ : 0 < L / (|M| + 1) := by positivity
  have hmax : max (1 / 2) (1 - L / (|M| + 1)) < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨β, h1, h2⟩ := (hev1.and (Ioo_mem_nhdsLT hmax)).exists
  have hβ0 : 0 < β := lt_of_le_of_lt (by positivity) (lt_of_le_of_lt (le_max_left _ _) h2.1)
  have hβ1 : β < 1 := h2.2
  refine ⟨β, hβ0, hβ1, ?_⟩
  rw [renyi_lt1 hβ1 hcom, hG β hβ0 hβ1]
  apply EReal.coe_lt_coe_iff.2
  have hGpos : 0 < G β := by rw [← hG β hβ0 hβ1]; exact powerSum_pos hp0.1 hq0.1 hcom
  have hlog : Real.log (G β) < -L := by rw [hLdef, neg_neg]; exact Real.log_lt_log hGpos h1
  have h1b : 1 - β < L / (|M| + 1) := by
    have := lt_of_le_of_lt (le_max_right _ _) h2.1; linarith
  have hpos1 : 0 < 1 - β := by linarith
  rw [show 1 / (β - 1) * Real.log (G β) = (-Real.log (G β)) / (1 - β) by
    rw [show β - 1 = -(1 - β) by ring]; field_simp]
  rw [lt_div_iff₀ hpos1]
  have e1 : M * (1 - β) ≤ |M| * (1 - β) := mul_le_mul_of_nonneg_right (le_abs_self M) hpos1.le
  have e2 : |M| * (1 - β) ≤ |M| * (L / (|M| + 1)) :=
    mul_le_mul_of_nonneg_left h1b.le (abs_nonneg M)
  have e3 : |M| * (L / (|M| + 1)) < L := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg M]
  linarith

theorem gt1_ac {α0 : ℝ} (hα0 : 1 < α0) {p0 q0 : Fin n → ℝ} (hp0 : p0 ∈ stdSimplex ℝ (Fin n))
    (hq0 : q0 ∈ stdSimplex ℝ (Fin n)) (hac : ∀ i, q0 i = 0 → p0 i = 0) {y : EReal}
    (hy : y < renyiDiv α0 p0 q0) :
    ∀ᶠ x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (α0, p0, q0), 1 < x.1 →
      (∀ i, 0 ≤ x.2.1 i) → (∀ i, 0 ≤ x.2.2 i) → y < renyiDiv x.1 x.2.1 x.2.2 := by
  rw [renyi_gt1 hα0 hac] at hy
  let s := Finset.univ.filter (fun i => q0 i ≠ 0)
  let L : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun x => ∑ i ∈ s, x.2.1 i ^ x.1 * x.2.2 i ^ (1 - x.1)
  have hLc : ContinuousAt L (α0, p0, q0) :=
    tendsto_finset_sum _ fun i hi =>
      (ContinuousAt.rpow ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt
        continuous_fst.continuousAt (Or.inr (show (0 : ℝ) < α0 by linarith))).mul
      (ContinuousAt.rpow ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt
        (continuousAt_const.sub continuous_fst.continuousAt) (Or.inl (Finset.mem_filter.1 hi).2))
  have hL0 : L (α0, p0, q0) = powerSum α0 p0 q0 := by
    unfold powerSum
    simp only [L, s]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [hac i (not_not.1 h), Real.zero_rpow (by linarith), zero_mul]
  have hcom : ∃ i, p0 i ≠ 0 ∧ q0 i ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_pos hp0
    exact ⟨i, hi, fun h0 => hi (hac i h0)⟩
  have hpos := powerSum_pos (γ := α0) hp0.1 hq0.1 hcom
  have hh : ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      ((1 / (x.1 - 1) * Real.log (L x) : ℝ) : EReal)) (α0, p0, q0) :=
    continuous_coe_real_ereal.continuousAt.comp
      ((continuousAt_const.div (continuous_fst.continuousAt.sub continuousAt_const)
        (show α0 - 1 ≠ 0 by exact sub_ne_zero.2 hα0.ne')).mul
        (hLc.log (by rw [hL0]; exact hpos.ne')))
  have hy' : y < ((1 / (α0 - 1) * Real.log (L (α0, p0, q0)) : ℝ) : EReal) := by
    rw [hL0]; exact hy
  have hev := hh.eventually (lt_mem_nhds hy')
  have hevL := hLc.eventually (lt_mem_nhds (show 0 < L (α0, p0, q0) by rw [hL0]; exact hpos))
  filter_upwards [hev, hevL] with x h1 h2 hx1 hxp hxq
  by_cases hacx : ∀ i, x.2.2 i = 0 → x.2.1 i = 0
  · rw [renyi_gt1 hx1 hacx]
    refine lt_of_lt_of_le h1 (EReal.coe_le_coe_iff.2 ?_)
    have hLF : L x ≤ powerSum x.1 x.2.1 x.2.2 := by
      unfold powerSum
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => mul_nonneg (Real.rpow_nonneg (hxp i) _) (Real.rpow_nonneg (hxq i) _))
    have h3 := Real.log_le_log h2 hLF
    have h4 : 0 < 1 / (x.1 - 1) := by
      have : 0 < x.1 - 1 := by linarith
      positivity
    exact mul_le_mul_of_nonneg_left h3 h4.le
  · rw [renyi_ge1_top hx1.le hacx]
    exact lt_of_lt_of_le h1 le_top

end MO460574Proof

open MO460574Proof in
theorem OMA.solution : type_of% @OMA.S_mo_460574.main := by
  rintro n ⟨α0, p0, q0⟩ hx y hy
  obtain ⟨hα0, hp0, hq0⟩ : 0 < α0 ∧ p0 ∈ stdSimplex ℝ (Fin n) ∧ q0 ∈ stdSimplex ℝ (Fin n) := by
    simpa [Set.mem_prod] using hx
  change y < renyiDiv α0 p0 q0 at hy
  have generic : ∀ β, 0 < β → β < 1 → β < α0 → y < renyiDiv β p0 q0 →
      ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ stdSimplex ℝ (Fin n) ×ˢ stdSimplex ℝ (Fin n)] (α0, p0, q0),
        y < renyiDiv x.1 x.2.1 x.2.2 := by
    intro β hβ hβ1 hβα hyβ
    have hC := lsc_fixed hβ hβ1 hp0.1 hq0.1 hyβ
    have hC' : ∀ᶠ x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (α0, p0, q0),
        (∀ i, 0 ≤ x.2.1 i) → (∀ i, 0 ≤ x.2.2 i) → y < renyiDiv β x.2.1 x.2.2 :=
      (continuous_snd.tendsto (α0, p0, q0)).eventually hC
    have hα : ∀ᶠ x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (α0, p0, q0), β < x.1 :=
      (continuous_fst.tendsto (α0, p0, q0)).eventually (lt_mem_nhds hβα)
    filter_upwards [nhdsWithin_le_nhds hC', nhdsWithin_le_nhds hα, self_mem_nhdsWithin]
      with x h1 h2 h3
    exact lt_of_lt_of_le (h1 h3.2.1.1 h3.2.2.1) (mono hβ hβ1 h2 h3.2.1 h3.2.2)
  have notac : ¬ (∀ i, q0 i = 0 → p0 i = 0) → 1 ≤ α0 →
      ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ stdSimplex ℝ (Fin n) ×ˢ stdSimplex ℝ (Fin n)] (α0, p0, q0),
        y < renyiDiv x.1 x.2.1 x.2.2 := by
    intro hac h1
    rw [renyi_ge1_top h1 hac] at hy
    obtain ⟨M, hyM, -⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    obtain ⟨β, h0, hb1, h2⟩ := left_notac hp0 hq0 hac M
    exact generic β h0 hb1 (by linarith) (lt_trans hyM h2)
  rcases lt_trichotomy α0 1 with h | h | h
  · obtain ⟨β, hβ, hβα, hyβ⟩ := left_lt1 hα0 h hp0.1 hq0.1 hy
    exact generic β hβ (by linarith) hβα hyβ
  · subst h
    by_cases hac : ∀ i, q0 i = 0 → p0 i = 0
    · rw [renyi_one hac] at hy
      obtain ⟨β, h0, hb1, hyβ⟩ := left_one hp0 hq0 hac hy
      exact generic β h0 hb1 hb1 hyβ
    · exact notac hac le_rfl
  · by_cases hac : ∀ i, q0 i = 0 → p0 i = 0
    · have hB := gt1_ac h hp0 hq0 hac hy
      have hα : ∀ᶠ x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (α0, p0, q0), 1 < x.1 :=
        (continuous_fst.tendsto (α0, p0, q0)).eventually (lt_mem_nhds h)
      filter_upwards [nhdsWithin_le_nhds hB, nhdsWithin_le_nhds hα, self_mem_nhdsWithin]
        with x h1 h2 h3
      exact h1 h2 h3.2.1.1 h3.2.2.1
    · exact notac hac h.le
