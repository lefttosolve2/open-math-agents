import OMAStatements.S_mo_244525

/-!
Proof. Let `k = ∑ d_i`, `hi = min 1 (ck/n)`, `lo = max 0 (1 − c(n−k)/n)`. For admissible `a`,
`x = ∑ d_i a_i` lies in `[lo, hi]` (`x ≤ ∑ a_i = 1`, `x ≤ (c/n) k`, `1 − x = ∑ (1 − d_i) a_i ≤
(c/n)(n − k)`), so `|x/p − 1| ≤ max |hi − p| |lo − p| / p`; conversely every `v ∈ [lo, hi]` is
attained by `a_i = d_i v/k + (1 − d_i)(1 − v)/(n − k)`. This gives part 1. Part 2 is the pointwise
identity `{t ≤ supDev} = {(1−t)p + c − 1 < ck/n < (1+t)p}ᶜ` (a case analysis on `min`/`max`), and
in part 3 the middle event is empty because `c − 1 ≥ 2tp`. Independence and the law of `δ` are
not needed.
-/

namespace OMA.P_mo_244525

open OMA.S_mo_244525 MeasureTheory

lemma k_bounds {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1) :
    0 ≤ ∑ i, d i ∧ ∑ i, d i ≤ n := by
  constructor
  · exact Finset.sum_nonneg fun i _ => by rcases hd i with h | h <;> simp [h]
  · calc ∑ i, d i ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by rcases hd i with h | h <;> simp [h]
      _ = n := by simp

lemma compl_sum {n : ℕ} (d : Fin n → ℝ) : ∑ i, (1 - d i) = n - ∑ i, d i := by
  rw [Finset.sum_sub_distrib]; simp

lemma in_range {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (d : Fin n → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1)
    (a : Fin n → ℝ) (ha : a ∈ admissibleWeights n c) :
    max 0 (1 - c * (n - ∑ i, d i) / n) ≤ ∑ i, d i * a i ∧
      ∑ i, d i * a i ≤ min 1 (c * (∑ i, d i) / n) := by
  obtain ⟨hab, hsum⟩ := ha
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h01 : ∀ i, 0 ≤ d i ∧ d i ≤ 1 := fun i => by rcases hd i with h | h <;> simp [h]
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (h01 i).1 (hab i).1
  · have h1 : ∑ i, (1 - d i) * a i ≤ ∑ i, (1 - d i) * (c / n) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i).2 (by linarith [(h01 i).2])
    have h2 : ∑ i, (1 - d i) * a i = 1 - ∑ i, d i * a i := by
      have : ∑ i, (1 - d i) * a i = ∑ i, a i - ∑ i, d i * a i := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hsum]
    have h3 : ∑ i, (1 - d i) * (c / n) = c * (n - ∑ i, d i) / n := by
      rw [← Finset.sum_mul, compl_sum]; ring
    rw [h2, h3] at h1
    linarith
  · rw [← hsum]
    exact Finset.sum_le_sum fun i _ => by
      have := (hab i).1; have := h01 i; nlinarith
  · have h1 : ∑ i, d i * a i ≤ ∑ i, d i * (c / n) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i).2 (h01 i).1
    rw [← Finset.sum_mul] at h1
    calc ∑ i, d i * a i ≤ (∑ i, d i) * (c / n) := h1
      _ = c * (∑ i, d i) / n := by ring

lemma attain {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (hc : 1 ≤ c) (d : Fin n → ℝ)
    (hd : ∀ i, d i = 0 ∨ d i = 1) (v : ℝ)
    (hlo : max 0 (1 - c * (n - ∑ i, d i) / n) ≤ v) (hhi : v ≤ min 1 (c * (∑ i, d i) / n)) :
    ∃ a ∈ admissibleWeights n c, ∑ i, d i * a i = v := by
  set k := ∑ i, d i with hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hk0, hkn⟩ := k_bounds d hd
  have hv0 : 0 ≤ v := le_trans (le_max_left _ _) hlo
  have hv1 : v ≤ 1 := le_trans hhi (min_le_left _ _)
  have hvk : v ≤ c * k / n := le_trans hhi (min_le_right _ _)
  have hvk' : 1 - c * (n - k) / n ≤ v := le_trans (le_max_right _ _) hlo
  have hdd : ∀ i, d i * d i = d i := fun i => by rcases hd i with h | h <;> simp [h]
  have hd1 : ∀ i, d i * (1 - d i) = 0 := fun i => by rcases hd i with h | h <;> simp [h]
  have e1 : v / k * k = v := by
    by_cases h : k = 0
    · have : v = 0 := by
        rw [h] at hvk; simp at hvk; linarith
      rw [h, this]; simp
    · field_simp
  have e2 : (1 - v) / (n - k) * (n - k) = 1 - v := by
    by_cases h : (n : ℝ) - k = 0
    · have : v = 1 := by
        rw [h] at hvk'; simp at hvk'; linarith
      rw [h, this]; simp
    · field_simp
  refine ⟨fun i => d i * (v / k) + (1 - d i) * ((1 - v) / (n - k)), ⟨fun i => ?_, ?_⟩, ?_⟩
  · have hvkpos : 0 ≤ v / k := div_nonneg hv0 hk0
    have hwpos : 0 ≤ (1 - v) / (n - k) := div_nonneg (by linarith) (by linarith)
    beta_reduce
    rcases hd i with h | h <;> rw [h]
    · simp only [zero_mul, sub_zero, one_mul, zero_add]
      refine ⟨hwpos, ?_⟩
      by_cases hz : (n : ℝ) - k = 0
      · rw [hz, div_zero]; positivity
      · rw [div_le_div_iff₀ (lt_of_le_of_ne (by linarith) (Ne.symm hz)) hn']
        have : (1 - v) * n ≤ c * (n - k) := by
          have := hvk'; rw [sub_le_iff_le_add] at this
          have h2 : 1 ≤ c * (n - k) / n + v := by linarith
          rw [div_add' _ _ _ hn'.ne', le_div_iff₀ hn'] at h2
          nlinarith
        linarith
    · simp only [one_mul, sub_self, zero_mul, add_zero]
      refine ⟨hvkpos, ?_⟩
      by_cases hz : k = 0
      · rw [hz, div_zero]; positivity
      · rw [div_le_div_iff₀ (lt_of_le_of_ne hk0 (Ne.symm hz)) hn']
        rw [le_div_iff₀ hn'] at hvk
        linarith
  · simp only [Finset.sum_add_distrib, ← Finset.sum_mul, compl_sum]
    rw [← hk, mul_comm k, mul_comm ((n : ℝ) - k), e1, e2]; ring
  · simp only [mul_add, ← mul_assoc, hdd, hd1, zero_mul, add_zero]
    rw [← Finset.sum_mul, ← hk, mul_comm, e1]

lemma abs_bound (lo hi x p : ℝ) (hp : 0 < p) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    |x / p - 1| ≤ max |hi - p| |lo - p| / p := by
  rw [show x / p - 1 = (x - p) / p by field_simp, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rcases le_total p x with h | h
  · rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith [le_abs_self (hi - p)]) (le_max_left _ _)
  · rw [abs_of_nonpos (by linarith)]
    exact le_trans (by linarith [neg_abs_le (lo - p)]) (le_max_right _ _)

lemma part1 (n : ℕ) (hn : 1 ≤ n) (c p : ℝ) (hc : 1 ≤ c) (hp : 0 < p) (d : Fin n → ℝ)
    (hd : ∀ i, d i = 0 ∨ d i = 1) :
    supDev n c p d = exactSupDev n c p (∑ i, d i) ∧
      ∃ a ∈ admissibleWeights n c, |(∑ i, d i * a i) / p - 1| = exactSupDev n c p (∑ i, d i) := by
  set k := ∑ i, d i with hk
  set hi := min 1 (c * k / n)
  set lo := max 0 (1 - c * (n - k) / n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hk0, hkn⟩ := k_bounds d hd
  have hlohi : lo ≤ hi := by
    refine max_le (le_min zero_le_one (by positivity)) (le_min ?_ ?_)
    · have : 0 ≤ c * (n - k) / n := by apply div_nonneg _ hn'.le; nlinarith
      linarith
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']; nlinarith
  have hex : ∃ a ∈ admissibleWeights n c,
      |(∑ i, d i * a i) / p - 1| = exactSupDev n c p k := by
    unfold exactSupDev
    rcases le_total |lo - p| |hi - p| with h | h
    · obtain ⟨a, ha, hsum⟩ := attain hn c hc d hd hi hlohi le_rfl
      refine ⟨a, ha, ?_⟩
      rw [hsum, max_eq_left h, show hi / p - 1 = (hi - p) / p by field_simp, abs_div,
        abs_of_pos hp]
    · obtain ⟨a, ha, hsum⟩ := attain hn c hc d hd lo le_rfl hlohi
      refine ⟨a, ha, ?_⟩
      rw [hsum, max_eq_right h, show lo / p - 1 = (lo - p) / p by field_simp, abs_div,
        abs_of_pos hp]
  refine ⟨?_, hex⟩
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := hex
    exact ⟨a, ha, h.symm⟩
  · rintro y ⟨a, ha, rfl⟩
    have := in_range hn c d hd a ha
    exact abs_bound lo hi _ p hp this.1 this.2

lemma event_iff (n : ℕ) (hn : 1 ≤ n) (c p t k : ℝ) (hc : 1 ≤ c) (hp : 0 < p)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htp : t ≤ (1 - p) / p) (hk0 : 0 ≤ k) (hkn : k ≤ n) :
    t ≤ exactSupDev n c p k ↔
      ¬ ((1 - t) * p + c - 1 < c * k / n ∧ c * k / n < (1 + t) * p) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have htp' : t * p ≤ 1 - p := by rw [le_div_iff₀ hp] at htp; linarith
  set u := c * k / n with hu
  have hlo : c * (n - k) / n = c - u := by rw [hu]; field_simp
  unfold exactSupDev
  rw [← hu, hlo, le_div_iff₀ hp]
  constructor
  · rintro h ⟨h1, h2⟩
    have hu1 : u < 1 := by nlinarith
    have hmin : min 1 u = u := min_eq_right hu1.le
    have hpos : 0 < 1 - (c - u) := by nlinarith
    have hmax : max 0 (1 - (c - u)) = 1 - (c - u) := max_eq_right hpos.le
    rw [hmin, hmax] at h
    have a1 : |u - p| < t * p := by rw [abs_lt]; constructor <;> nlinarith
    have a2 : |1 - (c - u) - p| < t * p := by rw [abs_lt]; constructor <;> nlinarith
    have := max_lt a1 a2
    linarith
  · intro h
    by_contra hlt
    push_neg at hlt
    have a1 := lt_of_le_of_lt (le_max_left _ _) hlt
    have a2 := lt_of_le_of_lt (le_max_right _ _) hlt
    rw [abs_lt] at a1 a2
    apply h
    -- `min 1 u < 1` forces `u < 1`, and `max 0 (1 - (c - u)) > 0` forces the max branch
    have hm1 : min 1 u < 1 := by nlinarith
    have hu1 : min 1 u = u := by
      rcases min_choice 1 u with h' | h' <;> rw [h'] at hm1 ⊢ <;> linarith
    have hm0 : 0 < max 0 (1 - (c - u)) := by nlinarith
    have hu0 : max 0 (1 - (c - u)) = 1 - (c - u) := by
      rcases max_choice 0 (1 - (c - u)) with h' | h' <;> rw [h'] at hm0 ⊢ <;> linarith
    rw [hu1] at a1
    rw [hu0] at a2
    constructor <;> nlinarith

end OMA.P_mo_244525

open OMA.S_mo_244525 OMA.P_mo_244525 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_244525.main := by
  refine ⟨fun n hn c p hc hp hp1 d hd => part1 n hn c p hc hp d hd, ?_⟩
  intro Ω _ P _ n hn c p t hc hp hp1 δ hmeas h01 _ _
  have hk : ∀ ω, 0 ≤ ∑ i, δ i ω ∧ ∑ i, δ i ω ≤ n := fun ω => k_bounds _ (fun i => h01 i ω)
  have hsup : ∀ ω, supDev n c p (fun i => δ i ω) = exactSupDev n c p (∑ i, δ i ω) :=
    fun ω => (part1 n hn c p hc hp _ (fun i => h01 i ω)).1
  -- part 3 core
  have core3 : 0 ≤ t ∧ t ≤ 1 ∧ t ≤ (1 - p) / p ∧ t ≤ (c - 1) / (2 * p) →
      P {ω | ∃ a ∈ admissibleWeights n c, t ≤ |(∑ i, δ i ω * a i) / p - 1|} = 1 := by
    rintro ⟨ht0, ht1, htp, htc⟩
    have hall : {ω | ∃ a ∈ admissibleWeights n c, t ≤ |(∑ i, δ i ω * a i) / p - 1|} =
        Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      obtain ⟨a, ha, heq⟩ := (part1 n hn c p hc hp _ (fun i => h01 i ω)).2
      refine ⟨a, ha, ?_⟩
      rw [heq, event_iff n hn c p t _ hc hp ht0 ht1 htp (hk ω).1 (hk ω).2]
      rintro ⟨h1, h2⟩
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * p)] at htc
      linarith
    rw [hall, measure_univ]
  refine ⟨?_, core3, ?_⟩
  · rintro ⟨ht0, ht1, htp⟩
    set B := {ω | (1 - t) * p + c - 1 < c * (∑ i, δ i ω) / n ∧
      c * (∑ i, δ i ω) / n < (1 + t) * p} with hB
    have hBm : MeasurableSet B := by
      have hf : Measurable fun ω => c * (∑ i, δ i ω) / n := by
        have : Measurable fun ω => ∑ i, δ i ω := Finset.measurable_sum _ fun i _ => hmeas i
        exact (this.const_mul c).div_const _
      exact (measurableSet_lt measurable_const hf).inter (measurableSet_lt hf measurable_const)
    have hset : {ω | t ≤ supDev n c p (fun i => δ i ω)} = Bᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, hB, hsup]
      exact event_iff n hn c p t _ hc hp ht0 ht1 htp (hk ω).1 (hk ω).2
    rw [hset, prob_compl_eq_one_sub hBm]
  · rintro ⟨ht0, ht1, htR⟩
    have hc1 : 0 ≤ c - 1 := by linarith
    have hq : 0 ≤ 1 / p - 1 := by
      rw [sub_nonneg, le_div_iff₀ hp]; linarith
    have hr : t * ((c + 1) * p) ≤ (c - 1) * (1 - p) := by
      have h := htR
      rw [show (c - 1) / (c + 1) * (1 / p - 1) = (c - 1) * (1 - p) / ((c + 1) * p) by
        field_simp] at h
      rwa [le_div_iff₀ (by positivity)] at h
    apply core3
    refine ⟨ht0, ht1, ?_, ?_⟩
    · rw [le_div_iff₀ hp]; nlinarith
    · rw [le_div_iff₀ (by linarith)]; nlinarith
