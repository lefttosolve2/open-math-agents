import OMAReductions.R_mo_229275_R1
import Mathlib

/-!
The prime-centered binomial moment splits into left, right, and mixed moments.
Vandermonde's identity performs this split at each prime. One-sided moment
limits and vanishing empirical covariances recover the mixed terms. A
monotone squeeze extends the resulting whole-window limit from rational
widths to all real nonnegative widths, including the zero-width boundary.

The original question is by Włodzimierz Holsztyński (MO 229275). The Lean
statement is by @jarrettbranch and the prime-window reduction by @UlteriorAI
(PR #157111). That reduction cites Banks (Integers 23 (2023), A50) for the
target gap-ratio conjecture and Gallagher (1976) for short-interval moments.
-/

namespace OMA.R_mo_229275_R1_H2_R1

open Filter Finset Real Set
open scoped Topology

private noncomputable def p (k : ℕ) : ℕ := Nat.nth Nat.Prime k

private noncomputable def width (k : ℕ) (s : ℝ) : ℕ := ⌊s * log (p k)⌋₊

private noncomputable def leftSet (k : ℕ) (s : ℝ) : Finset ℕ :=
  (Finset.Icc (p k - width k s) (p k)).filter fun q => q.Prime ∧ q < p k

private noncomputable def rightSet (k : ℕ) (t : ℝ) : Finset ℕ :=
  (Finset.Icc (p k) (p k + width k t)).filter fun q => q.Prime ∧ p k < q

private noncomputable def count (k : ℕ) (s t : ℝ) : ℕ :=
  ((Finset.Icc (p k - width k s) (p k + width k t)).filter
    fun q => q.Prime ∧ q ≠ p k).card

private noncomputable def left (s : ℝ) (i k : ℕ) : ℝ := ((leftSet k s).card.choose i : ℝ)
private noncomputable def right (t : ℝ) (j k : ℕ) : ℝ := ((rightSet k t).card.choose j : ℝ)

private noncomputable def average (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, f k) / n

private noncomputable def moment (s : ℝ) (j : ℕ) : ℝ := s ^ j / j.factorial

private noncomputable def windowAverage (s t : ℝ) (j n : ℕ) : ℝ :=
  average (fun k => ((count k s t).choose j : ℝ)) n

/-- The empirical one-sided factorial moment limits at nonnegative rational widths. -/
def H1 : Prop :=
  ∀ w : ℚ, 0 ≤ w → ∀ j : ℕ, 0 < j →
    Tendsto (average (left (w : ℝ) j)) atTop (𝓝 (moment w j)) ∧
    Tendsto (average (right (w : ℝ) j)) atTop (𝓝 (moment w j))

/-- The centered cross moments of positive-order left and right factorial counts vanish. -/
def H2 : Prop :=
  ∀ s t : ℚ, 0 ≤ s → 0 ≤ t → ∀ i j : ℕ, 0 < i → 0 < j →
    Tendsto (fun n => average (fun k => left s i k * right t j k) n -
      average (left s i) n * average (right t j) n) atTop (𝓝 0)

section

private theorem count_split (k : ℕ) (s t : ℝ) :
    count k s t = (leftSet k s).card + (rightSet k t).card := by
  have hd : Disjoint (leftSet k s) (rightSet k t) := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    simp only [leftSet, rightSet, mem_filter, Finset.mem_Icc] at hq hq'
    omega
  rw [← card_union_of_disjoint hd, count]
  apply congrArg Finset.card
  apply Finset.ext
  intro q
  simp only [Finset.mem_union, leftSet, rightSet, mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp, hne⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨⟨hlo, h.le⟩, hp, h⟩
    · exact Or.inr ⟨⟨h.le, hhi⟩, hp, h⟩
  · rintro (⟨⟨hlo, _⟩, hp, h⟩ | ⟨⟨_, hhi⟩, hp, h⟩)
    · exact ⟨⟨hlo, h.le.trans (Nat.le_add_right _ _)⟩, hp, h.ne⟩
    · exact ⟨⟨(Nat.sub_le _ _).trans h.le, hhi⟩, hp, h.ne'⟩

private theorem window_convolution (s t : ℝ) (m n : ℕ) :
    windowAverage s t m n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
      average (fun k => left s ij.1 k * right t ij.2 k) n := by
  have h (k : ℕ) : ((count k s t).choose m : ℝ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, left s ij.1 k * right t ij.2 k := by
    rw [count_split, Nat.add_choose_eq, Nat.cast_sum]
    simp only [left, right, Nat.cast_mul]
  unfold windowAverage average
  simp_rw [h]
  rw [← sum_div, sum_comm]

private theorem moments_add (s t : ℝ) (m : ℕ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, moment s ij.1 * moment t ij.2) = moment (s + t) m := by
  unfold moment
  rw [(Commute.all s t).add_pow', sum_div]
  apply sum_congr rfl
  rintro ⟨i, j⟩ hij
  have hsum : i + j = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have hi : i ≤ m := by omega
  have hsub : m - i = j := by omega
  have hfact : (m.choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast (show m.choose i * i.factorial * j.factorial = m.factorial from
      hsub ▸ Nat.choose_mul_factorial_mul_factorial hi)
  simp only [nsmul_eq_mul]
  have hi' : (i.factorial : ℝ) ≠ 0 := by positivity
  have hj' : (j.factorial : ℝ) ≠ 0 := by positivity
  have hm' : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination -(s ^ i * t ^ j) * hfact

private theorem mixed_limit (h1 : H1) (h2 : H2) (s t : ℚ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (i j : ℕ) : Tendsto (average (fun k => left s i k * right t j k)) atTop
      (𝓝 (moment s i * moment t j)) := by
  have hone : Tendsto (average (fun _ => (1 : ℝ))) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [average, Nat.card_Icc, hn']
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa [left, right, moment] using hone
    · simpa [left, moment] using (h1 t ht j hj).2
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa [right, moment] using (h1 s hs i hi).1
  have hp := (h1 s hs i hi).1.mul (h1 t ht j hj).2
  have hc := (h2 s t hs ht i j hi hj).add hp
  simpa only [zero_add, sub_add_cancel] using hc

private theorem rational_limit (h1 : H1) (h2 : H2) (s t : ℚ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (j : ℕ) : Tendsto (windowAverage s t j) atTop (𝓝 (moment ((s : ℝ) + t) j)) := by
  rw [← moments_add (s : ℝ) (t : ℝ) j]
  exact (tendsto_finsetSum _ fun ij _ => mixed_limit h1 h2 s t hs ht ij.1 ij.2).congr
    (fun n => (window_convolution s t j n).symm)

private theorem window_mono (j n : ℕ) {s s' t t' : ℝ} (hs : s ≤ s') (ht : t ≤ t') :
    windowAverage s t j n ≤ windowAverage s' t' j n := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply sum_le_sum
  intro k _
  have hp : 0 ≤ log (p k) := log_nonneg (by
    have hpk : (p k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
    exact_mod_cast hpk.one_lt.le)
  have hwidth {w w' : ℝ} (hw : w ≤ w') : width k w ≤ width k w' :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hw hp)
  apply Nat.cast_le.mpr
  apply Nat.choose_le_choose j
  apply card_mono
  intro q hq
  simp only [mem_filter, Finset.mem_Icc] at hq ⊢
  exact ⟨⟨(Nat.sub_le_sub_left (hwidth hs) _).trans hq.1.1,
    hq.1.2.trans (Nat.add_le_add_left (hwidth ht) _)⟩, hq.2⟩

private theorem interpolate {f : ℝ → ℕ → ℝ} {g : ℝ → ℝ}
    (mono : ∀ n, Monotone (fun x => f x n)) (cont : Continuous g)
    (rat : ∀ q : ℚ, 0 ≤ q → Tendsto (f q) atTop (𝓝 (g q)))
    {x : ℝ} (hx : 0 ≤ x) : Tendsto (f x) atTop (𝓝 (g x)) := by
  rcases hx.eq_or_lt with heq | hpos
  · simpa [← heq] using rat 0 (by norm_num)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const cont) x ha
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (max_lt hpos (sub_lt_self x hε))
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast ((le_max_left 0 (x - ε)).trans hqlo.le)
    have hqdist : (q : ℝ) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hlo := (le_max_right 0 (x - ε)).trans_lt hqlo
      constructor <;> linarith
    have hqv : a < g q := hball hqdist
    exact ((tendsto_order.1 (rat q hq0)).1 a hqv).mono fun n hn =>
      hn.trans_le (mono n hqhi.le)
  · intro a ha
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt cont continuous_const) x ha
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hpos.le.trans hqlo.le
    have hqdist : (q : ℝ) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hqv : g q < a := hball hqdist
    exact ((tendsto_order.1 (rat q hq0)).2 a hqv).mono fun n hn =>
      (mono n hqlo.le).trans_lt hn

private theorem real_limit (h1 : H1) (h2 : H2) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (j : ℕ) : Tendsto (windowAverage s t j) atTop (𝓝 (moment (s + t) j)) := by
  refine interpolate (f := fun x => windowAverage s x j) (g := fun x => moment (s + x) j)
    (fun n x y h => window_mono j n le_rfl h) (by unfold moment; fun_prop) (fun q hq => ?_) ht
  exact interpolate (f := fun x => windowAverage x q j) (g := fun x => moment (x + q) j)
    (fun n x y h => window_mono j n h le_rfl) (by unfold moment; fun_prop)
    (fun r hr => rational_limit h1 h2 r q hr hq j) hs

theorem main : H1 → H2 → OMA.R_mo_229275_R1.H2 := by
  intro h1 h2 s t hs ht j
  have hcenter := real_limit h1 h2 hs ht j
  have hright := real_limit h1 h2 (s := 0) (t := s + t) (by norm_num) (add_nonneg hs ht) j
  have h := hcenter.sub hright
  simp only [windowAverage, average, ← sum_sub_distrib, ← sub_div, zero_add, sub_self] at h
  refine h.congr fun n => ?_
  congr 1

end

end OMA.R_mo_229275_R1_H2_R1
