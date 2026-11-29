import OMAStatements.S_mo_260770
import Mathlib

/-!
As a comment on the question says, the coefficients converge. By strong induction on `k`:
for small `z ∈ (0, 1/2]`, the tail `T_n(z) = ∑_{j ≥ k} P(X_n = j) z^j` converges to the
corresponding tail for `X` (the generating functions converge and, by induction, so do the
finitely many earlier terms), and `|T_n(z) - P(X_n = k) z^k| ≤ 2 z^(k+1)` uniformly in `n`
because all probabilities are at most `1`. Hence `|P(X_n = k) - P(X = k)| ≤ 5 z` for large `n`.
Summing over `j ≤ k` gives convergence of the distribution functions.
-/

namespace OMA.P260770

open Filter Topology

lemma summ (a : ℕ → ℝ) (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ 1) (z : ℝ) (hz0 : 0 ≤ z)
    (hz1 : z < 1) : Summable (fun j => a j * z ^ j) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (h0 j) (pow_nonneg hz0 j))
    (fun j => mul_le_of_le_one_left (pow_nonneg hz0 j) (h1 j))
    (summable_geometric_of_lt_one hz0 hz1)

lemma tail (a : ℕ → ℝ) (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ 1) (z : ℝ) (hz0 : 0 ≤ z)
    (hz : z ≤ 1 / 2) (k : ℕ) :
    |∑' j, a (j + k) * z ^ (j + k) - a k * z ^ k| ≤ 2 * z ^ (k + 1) := by
  have hz1 : z < 1 := by linarith
  have hs : Summable (fun j => a (j + k) * z ^ (j + k)) :=
    (summable_nat_add_iff k).mpr (summ a h0 h1 z hz0 hz1)
  rw [hs.tsum_eq_zero_add]
  simp only [zero_add, add_sub_cancel_left]
  have hs1 : Summable (fun j => a (j + 1 + k) * z ^ (j + 1 + k)) :=
    (summable_nat_add_iff 1).mpr hs
  have hnn : 0 ≤ ∑' j, a (j + 1 + k) * z ^ (j + 1 + k) :=
    tsum_nonneg fun j => mul_nonneg (h0 _) (pow_nonneg hz0 _)
  rw [abs_of_nonneg hnn]
  have hg : Summable (fun j : ℕ => z ^ (k + 1) * z ^ j) :=
    (summable_geometric_of_lt_one hz0 hz1).mul_left _
  calc ∑' j, a (j + 1 + k) * z ^ (j + 1 + k) ≤ ∑' j : ℕ, z ^ (k + 1) * z ^ j := by
        refine hs1.tsum_le_tsum (fun j => ?_) hg
        have : z ^ (j + 1 + k) = z ^ (k + 1) * z ^ j := by ring
        rw [this]
        exact mul_le_of_le_one_left (by positivity) (h1 _)
    _ = z ^ (k + 1) * (1 - z)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hz0 hz1]
    _ ≤ z ^ (k + 1) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
    _ = 2 * z ^ (k + 1) := by ring

lemma pmf_conv (p : ℕ → ℕ → ℝ) (q : ℕ → ℝ) (hp0 : ∀ n k, 0 ≤ p n k)
    (hp1 : ∀ n, HasSum (p n) 1) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hconv : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n => ∑' k, p n k * z ^ k) atTop (𝓝 (∑' k, q k * z ^ k))) :
    ∀ k, Tendsto (fun n => p n k) atTop (𝓝 (q k)) := by
  have hple : ∀ n j, p n j ≤ 1 := fun n j => le_hasSum (hp1 n) j (fun i _ => hp0 n i)
  have hqle : ∀ j, q j ≤ 1 := fun j => le_hasSum hq1 j (fun i _ => hq0 i)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rw [Metric.tendsto_atTop]
  intro ε hε
  set z : ℝ := min (1 / 2) (ε / 10) with hzdef
  have hz0 : 0 < z := lt_min (by norm_num) (by linarith)
  have hz2 : z ≤ 1 / 2 := min_le_left _ _
  have hzε : z ≤ ε / 10 := min_le_right _ _
  have hz1 : z < 1 := by linarith
  set T : ℕ → ℝ := fun n => ∑' j, p n (j + k) * z ^ (j + k) with hT
  set Tq : ℝ := ∑' j, q (j + k) * z ^ (j + k) with hTq
  have hTeq : T = fun n => (∑' j, p n j * z ^ j) - ∑ j ∈ Finset.range k, p n j * z ^ j := by
    funext n
    have := (summ (p n) (hp0 n) (hple n) z hz0.le hz1).sum_add_tsum_nat_add k
    simp only [hT]
    linarith
  have hTqeq : Tq = (∑' j, q j * z ^ j) - ∑ j ∈ Finset.range k, q j * z ^ j := by
    have := (summ q hq0 hqle z hz0.le hz1).sum_add_tsum_nat_add k
    simp only [hTq]
    linarith
  have hlim : Tendsto T atTop (𝓝 Tq) := by
    rw [hTeq, hTqeq]
    refine (hconv z ⟨hz0.le, hz1.le⟩).sub ?_
    exact tendsto_finset_sum _ fun j hj => (ih j (Finset.mem_range.mp hj)).mul_const _
  have hzk : 0 < z ^ (k + 1) := pow_pos hz0 _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim _ hzk
  refine ⟨N, fun n hn => ?_⟩
  have h1 := tail (p n) (hp0 n) (hple n) z hz0.le hz2 k
  have h2 := tail q hq0 hqle z hz0.le hz2 k
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  have hkey : |p n k - q k| * z ^ k ≤ 5 * z * z ^ k := by
    have e : |p n k - q k| * z ^ k = |p n k * z ^ k - q k * z ^ k| := by
      rw [← sub_mul, abs_mul, abs_of_pos (pow_pos hz0 k)]
    rw [e]
    have hb : |p n k * z ^ k - q k * z ^ k| ≤
        |T n - p n k * z ^ k| + |T n - Tq| + |Tq - q k * z ^ k| := by
      have := abs_sub_le (p n k * z ^ k) (T n) (q k * z ^ k)
      have := abs_sub_le (T n) Tq (q k * z ^ k)
      rw [abs_sub_comm (p n k * z ^ k) (T n)] at *
      linarith
    have : z ^ (k + 1) = z * z ^ k := by ring
    rw [this] at h1 h2 h3
    linarith
  have hd : |p n k - q k| ≤ 5 * z := le_of_mul_le_mul_right hkey (pow_pos hz0 k)
  linarith

end OMA.P260770

open OMA.P260770 in
theorem OMA.solution : type_of% @OMA.S_mo_260770.main := by
  intro p q hp0 hp1 hq0 hq1 hconv k
  exact tendsto_finset_sum _ fun j _ => pmf_conv p q hp0 hp1 hq0 hq1 hconv j
