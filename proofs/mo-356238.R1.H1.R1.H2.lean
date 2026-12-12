import OMAReductions.R_mo_356238_R1_H1_R1
import Mathlib.NumberTheory.ZetaValues

/-!
The quadratic Bernoulli polynomial has an absolutely convergent cosine
series. Its tail is bounded by telescoping 1/(n−1) − 1/n. The sign of
the error when crossing a jump follows from minimizing over translates.
-/

open Real Finset Filter

namespace QuadraticFourier

private noncomputable def F (x : ℝ) (n : ℕ) := 1 / (n:ℝ)^2 * cos (2*π*n*x)

private theorem series (x : ℝ) :
    HasSum (F x) (π^2 * bernoulliFun 2 (Int.fract x)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero
    (show Int.fract x ∈ Set.Icc (0:ℝ) 1 from ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
  change HasSum (F (Int.fract x)) ((-1:ℝ)^2*(2*π)^2/2/((2:ℕ).factorial:ℝ) *
    bernoulliFun 2 (Int.fract x)) at h
  have eq : F (Int.fract x) = F x := by
    funext n
    unfold F
    rw [show 2*π*n*Int.fract x = 2*π*n*x - ((n:ℤ)*⌊x⌋:ℤ)*(2*π) by
      rw [Int.fract];push_cast;ring,cos_sub_int_mul_two_pi]
  rw [eq,show (-1:ℝ)^2*(2*π)^2/2/((2:ℕ).factorial:ℝ) = π^2 by
    norm_num [Nat.factorial];ring] at h
  exact h

private theorem step (x : ℝ) (n : ℕ) (hn : 0 < n) :
    |F x (n+1)| ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
  rw [F,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/((n+1:ℕ):ℝ)^2)]
  refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans ?_
  push_cast
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  linarith

private theorem tail (x : ℝ) (N : ℕ) (hN : 0 < N) :
    |π^2 * bernoulliFun 2 (Int.fract x) - ∑ i ∈ range (N+1), F x i| ≤ 1/N := by
  have hbound (m : ℕ) (hm : N ≤ m) :
      |(∑ i ∈ range (m+1), F x i) - ∑ i ∈ range (N+1), F x i| ≤ 1/N - 1/m := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_range_succ,add_sub_right_comm]
      refine (abs_add_le _ _).trans ((add_le_add ih (step x m (hN.trans_le hm))).trans ?_)
      push_cast
      linarith
  have ht := (((series x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const
    (∑ i ∈ range (N+1), F x i)).abs
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (hbound m hm).trans (sub_le_self _ (by positivity))

private theorem minimize (x : ℝ) : bernoulliFun 2 (Int.fract x) ≤ bernoulliFun 2 x := by
  rw [bernoulliFun_two,bernoulliFun_two]
  have h := mul_nonneg (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)
  rcases lt_or_ge x 0 with h₁|h₁
  · nlinarith [sq_nonneg x]
  rcases lt_or_ge x 1 with h₂|h₂
  · rw [Int.fract_eq_self.mpr ⟨h₁,h₂⟩]
  · nlinarith

private theorem tangent (x h : ℝ) :
    bernoulliFun 2 (Int.fract (x+h)) - bernoulliFun 2 (Int.fract x) ≤
      2*h*(Int.fract x - 1/2) + h^2 := by
  have hm := minimize (Int.fract x + h)
  rw [show Int.fract (Int.fract x+h) = Int.fract (x+h) by
    rw [show Int.fract x + h = (x+h) - ⌊x⌋ by rw [Int.fract];ring,Int.fract_sub_intCast]] at hm
  refine (sub_le_sub hm (le_refl _)).trans_eq ?_
  rw [bernoulliFun_two,bernoulliFun_two]
  ring

end QuadraticFourier

open QuadraticFourier

theorem OMA.solution : OMA.R_mo_356238_R1_H1_R1.H2 := by
  intro t h N hN
  have hp := (abs_le.mp (tail (t+h) N hN)).1
  have hm := (abs_le.mp (tail t N hN)).2
  have hu := mul_le_mul_of_nonneg_left (tangent t h) (sq_nonneg π)
  have eq : (∑ n ∈ range (N+1), (cos (2*π*n*(t+h)) - cos (2*π*n*t)) / (n:ℝ)^2) =
      (∑ n ∈ range (N+1), F (t+h) n) - ∑ n ∈ range (N+1), F t n := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [F,F]
    ring
  rw [eq]
  rw [show (2:ℝ)/N = 1/N + 1/N by ring]
  linarith only [hp,hm,hu]
