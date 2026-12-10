import OMAStatements.S_oeis_a222072
open scoped BigOperators
open Filter Topology
open OMA.S_oeis_a222072

namespace OMA.P_oeis_a222072

lemma oddHasSum {p : ℕ} {s : ℝ} (h : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ)^p) s) :
    HasSum (oddPower p) ((1 - (1 : ℝ)/2^p)*s) := by
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ)^p
  have hEven : Summable (fun n : ℕ => f (2*n)) :=
    h.summable.comp_injective (by intro a b hab; omega)
  have hOdd : Summable (oddPower p) :=
    h.summable.comp_injective (by intro a b hab; change 2*a+1 = 2*b+1 at hab; omega)
  have hsplit := tsum_even_add_odd hEven hOdd
  have hfactor : (fun n : ℕ => f (2*n)) = fun n => (1 : ℝ)/2^p * f n := by
    funext n
    simp [f, Nat.cast_mul, mul_pow, mul_comm]
  rw [hfactor, h.summable.tsum_mul_left, h.tsum_eq] at hsplit
  change (1 : ℝ)/2^p*s + (∑' n, oddPower p n) = s at hsplit
  have heq : (∑' n, oddPower p n) = (1 - (1 : ℝ)/2^p)*s := by linarith
  rw [← heq]
  exact hOdd.hasSum

lemma triangular {f : ℕ → ℝ} (hf : Summable f) (hn : ∀ n, 0 ≤ f n)
    (hsq : Summable (fun n => f n ^ 2)) :
    HasSum (fun i : ℕ => ∑' j : ℕ, f i * f (i+j+1))
      (((∑' n, f n)^2 - ∑' n, f n^2)/2) := by
  let T : ℕ → ℝ := fun n => ∑' j : ℕ, f (j+n)
  have htail (n : ℕ) : Summable (fun j : ℕ => f (j+n)) :=
    hf.comp_injective (by intro a b hab; change a+n = b+n at hab; omega)
  have hrec (n : ℕ) : T n = f n + T (n+1) := by
    dsimp [T]
    rw [(htail n).tsum_eq_zero_add]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hterm (n : ℕ) : (∑' j : ℕ, f n * f (n+j+1)) = f n * T (n+1) := by
    dsimp [T]
    have heq : (fun j : ℕ => f n * f (n+j+1)) =
        (fun j : ℕ => f n * f (j+(n+1))) := by
      funext j
      congr 2 <;> omega
    rw [heq, (htail (n+1)).tsum_mul_left]
  have hlim : Tendsto T atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' n, f n)).sub hf.hasSum.tendsto_sum_nat
    simp only [sub_self] at h
    apply h.congr
    intro n
    dsimp [T]
    linarith [hf.sum_add_tsum_nat_add n]
  have htel (n : ℕ) :
      (∑ i ∈ Finset.range n, ∑' j : ℕ, f i * f (i+j+1)) =
        (T 0 ^ 2 - T n ^ 2 - ∑ i ∈ Finset.range n, f i ^ 2)/2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hterm]
      rw [hrec n]
      ring
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => tsum_nonneg (fun j => mul_nonneg (hn i) (hn _))) _).2
  have hlim2 := hlim.pow 2
  have hlim3 := hsq.hasSum.tendsto_sum_nat
  have hlim4 := (((tendsto_const_nhds (x := T 0 ^ 2)).sub hlim2).sub hlim3).div_const 2
  simp [T] at hlim4
  exact hlim4.congr (fun n => (htel n).symm)

end OMA.P_oeis_a222072

open OMA.P_oeis_a222072

theorem OMA.solution : type_of% @OMA.S_oeis_a222072.main := by
  have h2 := oddHasSum hasSum_zeta_two
  have h4 := oddHasSum hasSum_zeta_four
  have hsq (n : ℕ) : oddPower 2 n ^ 2 = oddPower 4 n := by
    unfold oddPower
    rw [div_pow, ← pow_mul]
    norm_num
  have hn (n : ℕ) : 0 ≤ oddPower 2 n := by unfold oddPower; positivity
  refine ⟨?_, ?_⟩
  · intro i
    apply Summable.mul_left
    exact h2.summable.comp_injective (by intro a b hab; change i+a+1 = i+b+1 at hab; omega)
  · have h := triangular h2.summable hn (by simpa only [hsq] using h4.summable)
    simp only [hsq, h2.tsum_eq, h4.tsum_eq] at h
    convert h using 1 <;> ring

