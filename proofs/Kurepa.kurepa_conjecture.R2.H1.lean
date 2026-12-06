import OMAReductions.R_Kurepa_kurepa_conjecture_R2
import Mathlib.Combinatorics.Derangements.Exponential

/-!
# Two-term bounds for the even derangement remainder

The derangement recurrence gives the exact difference between successive even
partial sums of the exponential series. The intervening odd sums increase to
the same limit, giving strict bounds on both sides.
-/

-- Step Kurepa.kurepa_conjecture.R2.H1
-- Credit: @deepqntm

open Filter
open scoped Topology

private noncomputable def derangementRatio (n : ℕ) : ℝ :=
  (numDerangements n : ℝ) / n.factorial

private theorem next_ratio (n : ℕ) :
    derangementRatio (n + 1) = derangementRatio n - (-1 : ℝ)^n / (n+1).factorial := by
  have h : (numDerangements (n+1) : ℝ) =
      (n+1 : ℝ) * (numDerangements n : ℝ) - (-1 : ℝ)^n := by
    exact_mod_cast numDerangements_succ n
  unfold derangementRatio
  rw [h, Nat.factorial_succ]
  push_cast
  field_simp

-- Two successive terms have total magnitude 1 / ((n + 2) * n!).
private theorem two_step (n : ℕ) :
    derangementRatio (n + 2) = derangementRatio n - (-1 : ℝ)^n / (((n : ℝ)+2) * n.factorial) := by
  rw [next_ratio (n+1), next_ratio n, pow_succ]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

-- The even and odd subsequences approach the same limit from opposite sides.
private theorem brackets (k : ℕ) :
    derangementRatio (2*k+1) < Real.exp (-1) ∧ Real.exp (-1) < derangementRatio (2*k+2) := by
  have down : StrictAnti (fun j : ℕ => derangementRatio (2*j)) := by
    apply strictAnti_nat_of_succ_lt
    intro j
    change derangementRatio (2*(j+1)) < derangementRatio (2*j)
    rw [show 2*(j+1) = 2*j+2 by omega, two_step]
    simp only [pow_mul, neg_one_sq, one_pow]
    exact sub_lt_self _ (by positivity)
  have up : StrictMono (fun j : ℕ => derangementRatio (2*j+1)) := by
    apply strictMono_nat_of_lt_succ
    intro j
    change derangementRatio (2*j+1) < derangementRatio (2*(j+1)+1)
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, two_step]
    have hs : (-1 : ℝ)^(2*j+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hs, neg_div, sub_neg_eq_add]
    exact lt_add_of_pos_right _ (by positivity)
  have ev : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    StrictMono.tendsto_atTop (fun a b hab => by omega)
  have od : Tendsto (fun j : ℕ => 2*j+1) atTop atTop :=
    StrictMono.tendsto_atTop (fun a b hab => by omega)
  have lim : Tendsto derangementRatio atTop (𝓝 (Real.exp (-1))) := numDerangements_tendsto_inv_e
  constructor
  · refine (up (Nat.lt_succ_self k)).trans_le ?_
    exact ge_of_tendsto (lim.comp od) ((eventually_ge_atTop (k+1)).mono fun j hj => up.monotone hj)
  · have leNext : Real.exp (-1) ≤ derangementRatio (2*(k+2)) :=
      le_of_tendsto (lim.comp ev) ((eventually_ge_atTop (k+2)).mono fun j hj => down.antitone hj)
    simpa only [Nat.mul_add, Nat.mul_one] using leNext.trans_lt (down (Nat.lt_succ_self (k+1)))

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R2.H1 := by
  intro m _ hm
  obtain ⟨k, hk⟩ := hm
  have he : m = 2*k := by omega
  have hs : (-1 : ℝ)^m = 1 := by rw [he, pow_mul]; norm_num
  have ⟨ho, heven⟩ := brackets k
  rw [← he, next_ratio, hs] at ho
  rw [← he, two_step, hs] at heven
  unfold derangementRatio at ho heven
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at ho
  have hf : (0 : ℝ) < m.factorial := by positivity
  have h1 : (0 : ℝ) < m + 1 := by positivity
  have h2 : (0 : ℝ) < m + 2 := by positivity
  constructor
  · field_simp at heven ⊢
    nlinarith only [heven]
  · field_simp at ho ⊢
    nlinarith only [ho]
