import OMAStatements.S_oeis_a065056

/-!
# Recamán partial sums by height above the diagonal

Source: https://oeis.org/A065056
Credit: @tyagishubham177

At time k, slice the column of height R(k) into strips of width k.
Each fixed strip contributes at most k, regardless of any high excursions.
The two questions are whether each strip stabilizes after normalization
and whether the area beyond a sufficiently high strip becomes negligible.
Neither requires prescribing the value of the conjectured limit.
-/

namespace OMA.R_oeis_a065056_R1

open OMA.S_oeis_a065056 Filter Finset

/-- Convergence in each fixed strip between j*k and (j+1)*k. -/
def H1 : Prop :=
  ∀ j : ℕ, ∃ c : ℝ, Tendsto
    (fun n : ℕ => ((∑ k ∈ range (n + 1), min (R k - j * k) k : ℕ) : ℝ) / (n : ℝ) ^ 2)
    atTop (nhds c)

/-- For any tolerance one cutoff works for every sufficiently long prefix. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    ((∑ k ∈ range (n + 1), (R k - K * k) : ℕ) : ℝ) / (n : ℝ) ^ 2 < ε

lemma next_cap (j n : ℕ) :
    (∑ k ∈ range (n + 1), min (R k) ((j + 1) * k)) =
      (∑ k ∈ range (n + 1), min (R k) (j * k)) +
      (∑ k ∈ range (n + 1), min (R k - j * k) k) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.add_mul, Nat.one_mul]
  omega +splitMinMax

lemma cap_limit (h : H1) (K : ℕ) :
    ∃ c : ℝ, Tendsto
      (fun n : ℕ => ((∑ k ∈ range (n + 1), min (R k) (K * k) : ℕ) : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds c) := by
  induction K with
  | zero =>
    refine ⟨0, ?_⟩
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  | succ j ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := h j
    refine ⟨x + y, ?_⟩
    simp only [Nat.succ_eq_add_one, next_cap, Nat.cast_add, add_div]
    exact hx.add hy

lemma split_area (K n : ℕ) :
    (a n : ℝ) / (n : ℝ) ^ 2 =
      ((∑ k ∈ range (n + 1), min (R k) (K * k) : ℕ) : ℝ) / (n : ℝ) ^ 2 +
      ((∑ k ∈ range (n + 1), (R k - K * k) : ℕ) : ℝ) / (n : ℝ) ^ 2 := by
  have eqn : a n = (∑ k ∈ range (n + 1), min (R k) (K * k)) +
      (∑ k ∈ range (n + 1), (R k - K * k)) := by
    unfold a
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    omega +splitMinMax
  rw [eqn, Nat.cast_add, add_div]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065056.main := by
  intro strips tail
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hδ : 0 < ε / 3 := by linarith
  obtain ⟨K, N, hN⟩ := tail (ε / 3) hδ
  obtain ⟨c, hc⟩ := cap_limit strips K
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hc (ε / 3) hδ
  have close : ∀ n : ℕ, max N M ≤ n →
      c - ε / 3 < (a n : ℝ) / (n : ℝ) ^ 2 ∧
      (a n : ℝ) / (n : ℝ) ^ 2 < c + 2 * (ε / 3) := by
    intro n hn
    have ht := hN n (le_trans (le_max_left _ _) hn)
    have hb := hM n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, abs_lt] at hb
    have hnonneg : 0 ≤ ((∑ k ∈ range (n + 1), (R k - K * k) : ℕ) : ℝ) /
        (n : ℝ) ^ 2 := by positivity
    rw [split_area K n]
    constructor <;> linarith [hb.1, hb.2]
  refine ⟨max N M, ?_⟩
  intro m hm n hn
  obtain ⟨ml, mu⟩ := close m hm
  obtain ⟨nl, nu⟩ := close n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_oeis_a065056_R1
