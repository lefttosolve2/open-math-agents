import OMAStatements.S_mo_250807
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OMA.S_mo_250807

private lemma bernoulliMass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (r : Bool) :
    0 ≤ bernoulliMass p r := by
  cases r
  · exact sub_nonneg.mpr hp'
  · exact hp

private lemma bernoulliMass_ne_zero {p : ℝ} (hp : 0 < p) (hp' : p < 1) (r : Bool) :
    bernoulliMass p r ≠ 0 := by
  cases r
  · exact (sub_pos.mpr hp').ne'
  · exact hp.ne'

private lemma historyMass_nonneg (π : Policy) {u p : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∀ n (h : History n), 0 ≤ historyMass π u p n h := by
  intro n
  induction n with
  | zero => intro h; exact zero_le_one
  | succ n ih =>
    intro h
    rcases h with ⟨h, a, r⟩
    rw [historyMass]
    refine mul_nonneg (ih h) (mul_nonneg
      (bernoulliMass_nonneg (π.pullTwo_nonneg n h) (π.pullTwo_le_one n h) a) ?_)
    cases a
    · exact bernoulliMass_nonneg hu hu' r
    · exact bernoulliMass_nonneg hp hp' r

private lemma historyMass_factor (π : Policy) {u p q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∀ n (h : History n), historyMass π u p n h =
      historyMass π u q n h * armTwoLikelihood p q n h := by
  intro n
  induction n with
  | zero => intro h; simp [historyMass, armTwoLikelihood]
  | succ n ih =>
    intro h
    rcases h with ⟨h, a, r⟩
    rw [historyMass, historyMass, armTwoLikelihood, ih h]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      ring
    · simp only [↓reduceIte]
      have hcancel := mul_div_cancel₀ (bernoulliMass p r) (bernoulliMass_ne_zero hq hq' r)
      calc
        _ = historyMass π u q n h * armTwoLikelihood p q n h *
              bernoulliMass (π.pullTwo n h) true * bernoulliMass p r := by ring
        _ = historyMass π u q n h * armTwoLikelihood p q n h *
              bernoulliMass (π.pullTwo n h) true *
                (bernoulliMass q r * (bernoulliMass p r / bernoulliMass q r)) := by rw [hcancel]
        _ = _ := by ring

private lemma likelihood_of_no_pulls (p q : ℝ) :
    ∀ n (h : History n), pullsTwo n h = 0 → armTwoLikelihood p q n h = 1 := by
  intro n
  induction n with
  | zero => intro h hh; rfl
  | succ n ih =>
    intro h hh
    rcases h with ⟨h, a, r⟩
    cases a
    · simp only [pullsTwo, Bool.false_eq_true, ↓reduceIte, add_zero] at hh
      simp [armTwoLikelihood, ih h hh]
    · simp [pullsTwo] at hh

private lemma sum_history_succ (n : ℕ) (f : History (n + 1) → ℝ) :
    (∑ h : History (n + 1), f h) =
      ∑ h : History n, ∑ a : Bool, ∑ r : Bool, f (h, (a, r)) := by
  calc
    (∑ h : History (n + 1), f h) =
        ∑ h : History n, ∑ ar : Bool × Bool, f (h, ar) :=
      Fintype.sum_prod_type (fun h : History n × (Bool × Bool) => f h)
    _ = _ := Finset.sum_congr rfl fun h _ =>
      Fintype.sum_prod_type (fun ar : Bool × Bool => f (h, ar))

private lemma expectedPullsTwo_succ (π : Policy) (u p : ℝ) (n : ℕ) :
    expectedPullsTwo π u p (n + 1) =
      expectedPullsTwo π u p n +
        ∑ h : History n, historyMass π u p n h * π.pullTwo n h := by
  simp only [expectedPullsTwo, sum_history_succ, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Fintype.sum_bool, historyMass, pullsTwo, bernoulliMass, Bool.false_eq_true,
    ↓reduceIte, Nat.cast_add, Nat.cast_one]
  ring

private lemma weighted_log_mul {a b x y : ℝ}
    (hx : x = 0 → a = 0) (hy : y = 0 → b = 0) :
    (a * b) * Real.log (x * y) = (a * b) * (Real.log x + Real.log y) := by
  by_cases hx' : x = 0
  · simp [hx hx']
  by_cases hy' : y = 0
  · simp [hy hy']
  rw [Real.log_mul hx' hy']

private lemma log_likelihood_step (π : Policy) {u p q : ℝ}
    (hq : 0 < q) (hq' : q < 1) (n : ℕ) (h : History n) (a r : Bool) :
    historyMass π u p (n + 1) (h, (a, r)) *
        Real.log (armTwoLikelihood p q (n + 1) (h, (a, r))) =
      historyMass π u p (n + 1) (h, (a, r)) *
        (Real.log (armTwoLikelihood p q n h) +
          Real.log (if a then bernoulliMass p r / bernoulliMass q r else 1)) := by
  rw [historyMass, armTwoLikelihood]
  apply weighted_log_mul
  · intro hz
    rw [historyMass_factor π hq hq' n h, hz, mul_zero]
  · intro hz
    cases a
    · simp at hz
    · have hr : bernoulliMass p r = 0 := by
        simpa [div_eq_zero_iff, bernoulliMass_ne_zero hq hq' r] using hz
      simp [hr]

/-- The divergence increases each round by the probability of choosing arm 2
in that round times its Bernoulli divergence. -/
private lemma transcriptKL_eq (π : Policy) {u p q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (n : ℕ) :
    transcriptKL π u p q n = expectedPullsTwo π u p n * bernoulliKL p q := by
  have h_as_expectation (m : ℕ) :
      transcriptKL π u p q m =
        ∑ h : History m, historyMass π u p m h * Real.log (armTwoLikelihood p q m h) := by
    unfold transcriptKL
    apply Finset.sum_congr rfl
    intro h _
    by_cases hz : historyMass π u q m h = 0
    · have hz' : historyMass π u p m h = 0 := by
        rw [historyMass_factor π hq hq' m h, hz, zero_mul]
      simp [hz']
    · have hr : historyMass π u p m h / historyMass π u q m h =
          armTwoLikelihood p q m h := by
        apply (div_eq_iff hz).2
        rw [mul_comm]
        exact historyMass_factor π hq hq' m h
      rw [hr]
  simp only [h_as_expectation]
  induction n with
  | zero => simp [historyMass, armTwoLikelihood, expectedPullsTwo, pullsTwo]
  | succ n ih =>
    rw [sum_history_succ, expectedPullsTwo_succ, add_mul, ← ih, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    simp only [log_likelihood_step π hq hq']
    simp only [Fintype.sum_bool, historyMass, bernoulliMass, Bool.false_eq_true,
      ↓reduceIte, Real.log_one, add_zero, bernoulliKL]
    ring

private lemma klTerm_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≠ y) :
    0 < x * Real.log (x / y) + y - x := by
  by_cases hx₀ : x = 0
  · simpa [hx₀] using hy
  have hx' := lt_of_le_of_ne hx (Ne.symm hx₀)
  have hratio : y / x ≠ 1 := by
    intro h
    have heq := (div_eq_iff hx₀).1 h
    rw [one_mul] at heq
    exact hxy heq.symm
  have hlt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hy hx') hratio) hx'
  rw [mul_sub, mul_div_cancel₀ y hx₀, mul_one, Real.log_div hy.ne' hx₀, mul_sub] at hlt
  rw [Real.log_div hx₀ hy.ne', mul_sub]
  linarith

private lemma bernoulliKL_pos {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q < 1) :
    0 < bernoulliKL p q := by
  have hsuccess := klTerm_pos hp (hp.trans_lt hpq) hpq.ne
  have hfailure := klTerm_pos (sub_nonneg.mpr (hpq.trans hq).le) (sub_pos.mpr hq)
    (ne_of_gt (sub_lt_sub_left hpq 1))
  unfold bernoulliKL
  linarith

private lemma continuousAt_bernoulliKL {p q : ℝ} (hp : p < 1) (hq : 0 < q)
    (hq' : q < 1) : ContinuousAt (bernoulliKL p) q := by
  have hfirst : ContinuousAt (fun v : ℝ => p * Real.log (p / v)) q := by
    by_cases hz : p = 0
    · simpa only [hz, zero_mul] using
        (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) q)
    exact continuousAt_const.mul ((Real.continuousAt_log (div_ne_zero hz hq.ne')).comp
      (continuousAt_const.div continuousAt_id hq.ne'))
  have hsecond : ContinuousAt (fun v : ℝ => (1 - p) * Real.log ((1 - p) / (1 - v))) q := by
    have hp' : 1 - p ≠ 0 := (sub_pos.mpr hp).ne'
    have hq'' : 1 - q ≠ 0 := (sub_pos.mpr hq').ne'
    have hden : ContinuousAt (fun v : ℝ => 1 - v) q :=
      continuousAt_const.sub continuousAt_id
    have hfrac : ContinuousAt (fun v : ℝ => (1 - p) / (1 - v)) q :=
      continuousAt_const.div hden hq''
    have hlog := (Real.continuousAt_log (div_ne_zero hp' hq'')).comp
      (f := fun v : ℝ => (1 - p) / (1 - v)) (x := q) hfrac
    exact continuousAt_const.mul hlog
  exact hfirst.add hsecond

private lemma exists_nearby_alternative {p q ε : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hq : q < 1) (hε : 0 < ε) :
    ∃ q' : ℝ, q < q' ∧ q' < 1 ∧ bernoulliKL p q' ≤ (1 + ε) * bernoulliKL p q := by
  have hkl := bernoulliKL_pos hp hpq hq
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (continuousAt_bernoulliKL (hpq.trans hq) (hp.trans_lt hpq) hq) _ (mul_pos hε hkl)
  let step := min δ (1 - q) / 2
  have hstep : 0 < step :=
    half_pos (lt_min hδ (sub_pos.mpr hq))
  have hδstep : step < δ := by
    have := min_le_left δ (1 - q)
    dsimp [step]
    linarith
  have hqstep : q + step < 1 := by
    have := min_le_right δ (1 - q)
    dsimp [step]
    linarith
  refine ⟨q + step, lt_add_of_pos_right q hstep, hqstep, ?_⟩
  have hdist : dist (q + step) q < δ := by
    rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hstep]
  have hk := hclose hdist
  rw [Real.dist_eq] at hk
  have hupper := (abs_lt.mp hk).2
  rw [add_mul, one_mul]
  linarith

end OMA.S_mo_250807

open OMA.S_mo_250807

theorem OMA.solution : type_of% @OMA.S_mo_250807.main := by
  intro μ₁ μ₂ h₂ h₂₁ h₁
  refine ⟨fun ε hε => exists_nearby_alternative h₂ h₂₁ h₁ hε, ?_⟩
  intro μ₂' hlt h₁'
  have h₁₀ : 0 < μ₁ := h₂.trans_lt h₂₁
  have h₂'₀ : 0 < μ₂' := h₁₀.trans hlt
  refine ⟨?_, ?_⟩
  · intro π n
    have hfactor := historyMass_factor π (u := μ₁) (p := μ₂) h₂'₀ h₁' n
    refine ⟨hfactor, ?_, transcriptKL_eq π h₂'₀ h₁' n, ?_⟩
    · intro h hh
      rw [hfactor h, likelihood_of_no_pulls μ₂ μ₂' n h hh, mul_one]
    · intro event c hc
      unfold eventMass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro h hh
      rw [hfactor h, mul_comm c]
      exact mul_le_mul_of_nonneg_left (hc h hh)
        (historyMass_nonneg π h₁₀.le h₁.le h₂'₀.le h₁'.le n h)
  · simpa [successOn, historyMass, alwaysPull, bernoulliMass] using
      (show μ₁ = μ₁ ∧ μ₂ < μ₁ ∧ μ₂ < μ₂' from ⟨rfl, h₂₁, h₂₁.trans hlt⟩)
