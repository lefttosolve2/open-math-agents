import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Renewal potential for the rational reset/erasure channel

The posterior `x` is the probability that the preceding physical state was
one, conditional on the input controls. Its values include both deterministic
initial states. All logarithms in this file are natural unless stated otherwise.
-/

noncomputable section
open scoped BigOperators
open Set

namespace InfoTheory.Solutions.FSC.Renewal

/-- The posterior after the next control. -/
def next (x : ℝ) (u : Bool) : ℝ := if u then 1 else x / 2

/-- The expected number of disclosed payload bits on the next use. -/
def reward (x : ℝ) (u : Bool) : ℝ := if u then 1 else 1 / 2 + x / 4

theorem next_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (u : Bool) :
    next x u ∈ Icc (0 : ℝ) 1 := by
  cases u
  · change 0 ≤ x / 2 ∧ x / 2 ≤ 1
    constructor <;> linarith [hx.1, hx.2]
  · exact ⟨zero_le_one, le_rfl⟩

def c : ℝ := Real.log 2 / 2

theorem c_pos : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)

private def term (t x : ℝ) (j : ℕ) : ℝ :=
  t ^ j * Real.exp (c * x * (1 - (1 / 2 : ℝ) ^ j))

private theorem term_zero (t x : ℝ) : term t x 0 = 1 := by simp [term]

private theorem term_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (j : ℕ) : 0 ≤ term t x j :=
  mul_nonneg (pow_nonneg ht j) (Real.exp_pos _).le

theorem half_pow_mem (j : ℕ) : (1 / 2 : ℝ) ^ j ∈ Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩

private theorem mul_mem_unit {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    x * y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  calc x * y ≤ 1 * y := mul_le_mul_of_nonneg_right hx.2 hy.1
    _ ≤ 1 := by simpa using hy.2

private def bound (j : ℕ) : ℝ := (3 / 4 : ℝ) ^ j * Real.exp c

private theorem bound_summable : Summable bound :=
  (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    (by norm_num)).mul_right (Real.exp c)

private theorem term_bound {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 4)) (hx : x ∈ Icc (0 : ℝ) 1)
    (j : ℕ) : ‖term t x j‖ ≤ bound j := by
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg ht.1 x j)]
  apply mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 j) _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  have hprod : x * (1 - (1 / 2 : ℝ) ^ j) ≤ 1 := by
    exact (mul_mem_unit hx ⟨sub_nonneg.mpr (half_pow_mem j).2, by linarith [(half_pow_mem j).1]⟩).2
  calc
    c * x * (1 - (1 / 2 : ℝ) ^ j) = c * (x * (1 - (1 / 2 : ℝ) ^ j)) := mul_assoc _ _ _
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hprod c_pos.le
    _ = c := mul_one _

private theorem term_summable {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 4)) (hx : x ∈ Icc (0 : ℝ) 1) :
    Summable (term t x) :=
  bound_summable.of_norm_bounded (term_bound ht hx)

private def normalization (t : ℝ) : ℝ := Real.exp c * t * ∑' j, term t 1 j

private theorem normalization_continuous : ContinuousOn normalization (Icc (0 : ℝ) (3 / 4)) := by
  have ht : ContinuousOn (fun t : ℝ => ∑' j, term t 1 j) (Icc (0 : ℝ) (3 / 4)) :=
    continuousOn_tsum (fun j => by unfold term; fun_prop) bound_summable
      (fun j t ht => term_bound ht ⟨zero_le_one, le_rfl⟩ j)
  exact (continuousOn_const.mul continuousOn_id).mul ht

private theorem one_le_normalization_three_quarters : 1 ≤ normalization (3 / 4) := by
  have ht : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) (3 / 4) := ⟨by norm_num, le_rfl⟩
  have hge : ∀ j : ℕ, (3 / 4 : ℝ) ^ j ≤ term (3 / 4) 1 j := by
    intro j
    have h : 0 ≤ c * 1 * (1 - (1 / 2 : ℝ) ^ j) :=
      mul_nonneg (by simpa using c_pos.le) (sub_nonneg.mpr (half_pow_mem j).2)
    exact le_mul_of_one_le_right (by positivity) (by simpa using (Real.exp_le_exp.mpr h))
  have hs := (summable_geometric_of_lt_one ht.1 (by norm_num : (3 / 4 : ℝ) < 1)).tsum_le_tsum
    hge (term_summable ht ⟨zero_le_one, le_rfl⟩)
  rw [tsum_geometric_of_lt_one ht.1 (by norm_num)] at hs
  norm_num at hs
  have he : 1 ≤ Real.exp c := by simpa using (Real.exp_le_exp.mpr c_pos.le)
  unfold normalization
  calc 1 ≤ (1 : ℝ) * (3 / 4) * 4 := by norm_num
    _ ≤ Real.exp c * (3 / 4) * ∑' j, term (3 / 4) 1 j :=
      mul_le_mul (mul_le_mul_of_nonneg_right he (by norm_num)) hs (by norm_num) (by positivity)

private theorem exists_root : ∃ t : ℝ, 0 < t ∧ t ≤ 3 / 4 ∧ normalization t = 1 := by
  have hz : normalization 0 = 0 := by simp [normalization]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    normalization_continuous (show 1 ∈ Icc (normalization 0) (normalization (3 / 4)) from
      ⟨by rw [hz]; norm_num, one_le_normalization_three_quarters⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, ht.2, he⟩
  rintro rfl
  linarith

/-- A normalized geometric weight for continuations. -/
def a : ℝ := Classical.choose exists_root

theorem a_pos : 0 < a := (Classical.choose_spec exists_root).1

theorem a_le_three_quarters : a ≤ 3 / 4 := (Classical.choose_spec exists_root).2.1

theorem a_lt_one : a < 1 := lt_of_le_of_lt a_le_three_quarters (by norm_num)

private theorem a_mem : a ∈ Icc (0 : ℝ) (3 / 4) := ⟨a_pos.le, a_le_three_quarters⟩

/-- Weight of a reset, which discloses the payload with certainty. -/
def b : ℝ := Real.exp c * a

theorem b_pos : 0 < b := mul_pos (Real.exp_pos _) a_pos

/-- The rate constant in nats per use. -/
def capacityNat : ℝ := c - Real.log a

theorem capacityNat_pos : 0 < capacityNat := sub_pos.mpr
  (lt_trans (Real.log_neg a_pos a_lt_one) c_pos)

/-- The eigenfunction, normalized to one at a reset. -/
def potential (x : ℝ) : ℝ := b * ∑' j, term a x j

@[simp] theorem potential_one : potential 1 = 1 := (Classical.choose_spec exists_root).2.2

theorem continuousOn_potential : ContinuousOn potential (Icc (0 : ℝ) 1) := by
  apply continuousOn_const.mul
  exact continuousOn_tsum (fun j => by unfold term; fun_prop) bound_summable
    (fun j x hx => term_bound a_mem hx j)

theorem b_le_potential {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : b ≤ potential x := by
  have h := (term_summable a_mem hx).le_tsum 0 (fun j _ => term_nonneg a_pos.le x j)
  rw [term_zero] at h
  exact le_mul_of_one_le_right b_pos.le h

theorem potential_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < potential x :=
  lt_of_lt_of_le b_pos (b_le_potential hx)

theorem potential_le_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : potential x ≤ 1 := by
  rw [← potential_one]
  apply mul_le_mul_of_nonneg_left _ b_pos.le
  apply (term_summable a_mem hx).tsum_le_tsum _ (term_summable a_mem ⟨zero_le_one, le_rfl⟩)
  intro j
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg a_pos.le j)
  exact Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx.2 c_pos.le) (sub_nonneg.mpr (half_pow_mem j).2)

theorem abs_log_potential_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |Real.log (potential x)| ≤ -Real.log b := by
  rw [abs_of_nonpos (Real.log_nonpos (potential_pos hx).le (potential_le_one hx))]
  exact neg_le_neg (Real.log_le_log b_pos (b_le_potential hx))

private theorem term_succ (t x : ℝ) (j : ℕ) :
    term t x (j + 1) = (t * Real.exp (c * x / 2)) * term t (x / 2) j := by
  unfold term
  rw [pow_succ, pow_succ]
  have he : c * x * (1 - (1 / 2 : ℝ) ^ j * (1 / 2)) =
      c * x / 2 + c * (x / 2) * (1 - (1 / 2 : ℝ) ^ j) := by ring
  rw [he, Real.exp_add]
  ring

/-- The first term of the series is a reset. All subsequent terms start with a zero. -/
theorem potential_rec {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    potential x = b + a * Real.exp (c * x / 2) * potential (x / 2) := by
  have h : HasSum (fun j => term a x (j + 1))
      ((a * Real.exp (c * x / 2)) * ∑' j, term a (x / 2) j) := by
    simpa only [term_succ] using
      (term_summable a_mem (show x / 2 ∈ Icc (0 : ℝ) 1 from next_mem hx false)).hasSum.mul_left
        (a * Real.exp (c * x / 2))
  have hh := (HasSum.zero_add (f := term a x) h).tsum_eq
  unfold potential
  rw [hh, term_zero]
  ring

/-- The Gibbs conditional probabilities for the two controls. -/
def prob (x : ℝ) (u : Bool) : ℝ :=
  if u then b / potential x
  else a * Real.exp (c * x / 2) * potential (x / 2) / potential x

theorem prob_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (u : Bool) : 0 < prob x u := by
  cases u
  · exact div_pos (mul_pos (mul_pos a_pos (Real.exp_pos _)) (potential_pos (next_mem hx false)))
      (potential_pos hx)
  · exact div_pos b_pos (potential_pos hx)

theorem prob_add {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : prob x false + prob x true = 1 := by
  simp only [prob, Bool.false_eq_true, ↓reduceIte]
  rw [← add_div, add_comm, ← potential_rec hx, div_self (potential_pos hx).ne']

theorem sum_prob {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ∑ u : Bool, prob x u = 1 := by
  simpa only [Fintype.sum_bool, add_comm] using prob_add hx

theorem b_le_prob_true {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : b ≤ prob x true := by
  apply (le_div_iff₀ (potential_pos hx)).mpr
  simpa using mul_le_mul_of_nonneg_left (potential_le_one hx) b_pos.le

theorem continuousOn_prob (u : Bool) :
    ContinuousOn (fun x => prob x u) (Icc (0 : ℝ) 1) := by
  cases u
  · have hv : ContinuousOn (fun x => potential (x / 2)) (Icc (0 : ℝ) 1) :=
      continuousOn_potential.comp (by fun_prop) (fun _ hx => next_mem hx false)
    apply ContinuousOn.div _ continuousOn_potential (fun _ hx => (potential_pos hx).ne')
    exact (show ContinuousOn (fun x : ℝ => a * Real.exp (c * x / 2)) _ by fun_prop).mul hv
  · exact continuousOn_const.div continuousOn_potential (fun _ hx => (potential_pos hx).ne')

/-- The logarithmic Bellman equation on each positive branch. -/
theorem log_prob {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (u : Bool) :
    Real.log (prob x u) = Real.log 2 * reward x u - capacityNat +
      Real.log (potential (next x u)) - Real.log (potential x) := by
  cases u
  · have ha := a_pos.ne'
    have he := (Real.exp_pos (c * x / 2)).ne'
    have hv : potential (x / 2) ≠ 0 := (potential_pos (next_mem hx false)).ne'
    change Real.log (a * Real.exp (c * x / 2) * potential (x / 2) / potential x) = _
    rw [Real.log_div (mul_ne_zero (mul_ne_zero ha he) hv) (potential_pos hx).ne',
      Real.log_mul (mul_ne_zero ha he) hv, Real.log_mul ha he, Real.log_exp]
    simp only [reward, next, Bool.false_eq_true, ↓reduceIte, capacityNat, c]
    ring
  · change Real.log (b / potential x) = _
    rw [Real.log_div b_pos.ne' (potential_pos hx).ne']
    rw [show Real.log b = c + Real.log a by unfold b; rw [Real.log_mul (Real.exp_pos c).ne' a_pos.ne', Real.log_exp]]
    simp only [reward, next,
      ↓reduceIte, potential_one, Real.log_one, capacityNat, c]
    ring

/-- Starting immediately after a reset, `q n` is the probability of exactly
`n` zeros before the next reset. Thus the inter-renewal distance is `n+1`. -/
def q (n : ℕ) : ℝ :=
  (b * Real.exp c) * a ^ n * Real.exp (-c * (1 / 2 : ℝ) ^ n)

private theorem q_eq_term (n : ℕ) : q n = b * term a 1 n := by
  unfold q term
  simp only [mul_one]
  rw [show c * (1 - (1 / 2 : ℝ) ^ n) = c + (-c * (1 / 2 : ℝ) ^ n) by ring,
    Real.exp_add]
  ring

theorem hasSum_q : HasSum q 1 := by
  have h := (term_summable a_mem (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from
    ⟨zero_le_one, le_rfl⟩)).hasSum.mul_left b
  change HasSum (fun n => b * term a 1 n) (potential 1) at h
  rw [potential_one] at h
  simpa only [funext q_eq_term] using h

theorem q_pos (n : ℕ) : 0 < q n :=
  mul_pos (mul_pos (mul_pos b_pos (Real.exp_pos _)) (pow_pos a_pos _)) (Real.exp_pos _)

/-- The return weights have the paper's exponent, with distance `n+1`. -/
theorem log_q (n : ℕ) : Real.log (q n) =
    Real.log 2 * (((n : ℝ) + 1) / 2 + 1 - (1 / 2 : ℝ) ^ (n + 1)) -
      ((n : ℝ) + 1) * capacityNat := by
  unfold q
  have he := (Real.exp_pos c).ne'
  have hbe := mul_ne_zero b_pos.ne' he
  have hp := pow_ne_zero n a_pos.ne'
  rw [Real.log_mul (mul_ne_zero hbe hp) (Real.exp_pos _).ne', Real.log_mul hbe hp,
    Real.log_mul b_pos.ne' he, Real.log_pow, Real.log_exp, Real.log_exp]
  unfold b
  rw [Real.log_mul he a_pos.ne', Real.log_exp, pow_succ]
  unfold capacityNat c
  ring

theorem hasSum_cycle_weights : HasSum
    (fun n : ℕ => Real.exp (Real.log 2 * (((n : ℝ) + 1) / 2 + 1 - (1 / 2 : ℝ) ^ (n + 1)) -
      ((n : ℝ) + 1) * capacityNat)) 1 := by
  simpa only [← log_q, Real.exp_log (q_pos _)] using hasSum_q

theorem scaled_half_pow_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    x * (1 / 2 : ℝ) ^ n ∈ Icc (0 : ℝ) 1 :=
  mul_mem_unit hx (half_pow_mem n)

private theorem cancel_middle (A V D B : ℝ) (hV : V ≠ 0) :
    A * V / D * (B / V) = A * B / D := by
  simp only [div_eq_mul_inv]
  calc A * V * D⁻¹ * (B * V⁻¹) = A * B * D⁻¹ * (V * V⁻¹) := by ring
    _ = A * B * D⁻¹ := by rw [mul_inv_cancel₀ hV, mul_one]

private theorem term_succ_last (t x : ℝ) (n : ℕ) :
    term t x (n + 1) =
      term t x n * (t * Real.exp (c * (x * (1 / 2 : ℝ) ^ n) / 2)) := by
  unfold term
  rw [pow_succ, pow_succ]
  have he : c * x * (1 - (1 / 2 : ℝ) ^ n * (1 / 2)) =
      c * x * (1 - (1 / 2 : ℝ) ^ n) + c * (x * (1 / 2 : ℝ) ^ n) / 2 := by ring
  rw [he, Real.exp_add]
  ring

/-- The intermediate values of the potential cancel along any all-zero word. -/
theorem zero_product {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ∏ i ∈ Finset.range n, prob (x * (1 / 2 : ℝ) ^ i) false =
      a ^ n * Real.exp (c * x * (1 - (1 / 2 : ℝ) ^ n)) *
        potential (x * (1 / 2 : ℝ) ^ n) / potential x := by
  change _ = term a x n * potential (x * (1 / 2 : ℝ) ^ n) / potential x
  induction n with
  | zero => simp [term_zero, (potential_pos hx).ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, term_succ_last]
    have hpost : x * (1 / 2 : ℝ) ^ (n + 1) = (x * (1 / 2 : ℝ) ^ n) / 2 := by
      rw [pow_succ]
      ring
    rw [hpost]
    simp only [prob, Bool.false_eq_true, ↓reduceIte]
    rw [cancel_middle _ _ _ _ (potential_pos (scaled_half_pow_mem hx n)).ne']
    ring

/-- Finite-product form of the return probability, including immediate returns. -/
theorem firstReturn_product (n : ℕ) :
    (∏ i ∈ Finset.range n, prob ((1 / 2 : ℝ) ^ i) false) *
      prob ((1 / 2 : ℝ) ^ n) true = q n := by
  have h := zero_product (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) n
  simp only [one_mul, potential_one, div_one] at h
  rw [h, q_eq_term]
  change term a 1 n * potential ((1 / 2 : ℝ) ^ n) * (b / potential ((1 / 2 : ℝ) ^ n)) =
    b * term a 1 n
  rw [mul_comm b (term a 1 n)]
  simpa only [div_one] using
    cancel_middle (term a 1 n) (potential ((1 / 2 : ℝ) ^ n)) 1 b (potential_pos (half_pow_mem n)).ne'

end InfoTheory.Solutions.FSC.Renewal
