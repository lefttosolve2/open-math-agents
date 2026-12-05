import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2

open Filter Topology

theorem blocks_sol (f : ℕ → ℝ) (b : ℝ) (m : ℕ) (q : ℕ)
    (h : ∀ j < q, (∑ i ∈ Finset.range m, f (j * m + i)) ≤ b) :
    (∑ i ∈ Finset.range (q * m), f i) ≤ q * b := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h q (by omega)
    push_cast
    linarith

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2.H3 := by
  intro f H hH hHN hf hs
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := hs (ε / 3) (by positivity)
  set m := max M 1 with hm
  have hm0 : 0 < m := by omega
  obtain ⟨L, hL⟩ := exists_nat_gt (3 * (m : ℝ) / ε)
  have ev : ∀ᶠ N in atTop, dist ((∑ i ∈ Finset.range (H N), f N i) / (H N : ℝ)) 0 < ε := by
    filter_upwards [hM, hHN, eventually_ge_atTop (m * m), hH.eventually_ge_atTop (max L 1)]
      with N h1 h2 h3 h4
    have hH0 : 0 < H N := by omega
    have hHr : (0:ℝ) < H N := by exact_mod_cast hH0
    set q := H N / m with hq
    set r := H N % m with hr
    have hqr : q * m + r = H N := Nat.div_add_mod' (H N) m
    have hrm : r < m := Nat.mod_lt _ hm0
    have hb : (∑ i ∈ Finset.range (q * m), f N i) ≤ q * (m * (ε / 3)) := by
      refine blocks_sol (f N) _ m q (fun j hj => ?_)
      refine h1 m (le_max_left _ _) h3 (j * m) ?_
      have : (j + 1) * m ≤ q * m := Nat.mul_le_mul_right _ hj
      rw [Nat.succ_mul] at this
      omega
    have ht : (∑ i ∈ Finset.range r, f N (q * m + i)) ≤ r := by
      have := Finset.sum_le_sum (s := Finset.range r) (f := fun i => f N (q * m + i))
        (g := fun _ => (1:ℝ)) (fun i _ => (hf N _).2)
      simpa using this
    have hsum : (∑ i ∈ Finset.range (H N), f N i) ≤ q * (m * (ε / 3)) + r := by
      rw [← hqr, Finset.sum_range_add]
      exact add_le_add hb ht
    have h0 : 0 ≤ ∑ i ∈ Finset.range (H N), f N i := Finset.sum_nonneg (fun i _ => (hf N i).1)
    have hqm : (q:ℝ) * m ≤ H N := by exact_mod_cast (show q * m ≤ H N by omega)
    have hrr : (r:ℝ) ≤ m := by exact_mod_cast (le_of_lt hrm)
    have hmL : 3 * (m:ℝ) < ε * H N := by
      have h5 : (L:ℝ) ≤ H N := by exact_mod_cast (show L ≤ H N by omega)
      have h6 := (div_lt_iff₀ hε).1 (lt_of_lt_of_le hL h5)
      linarith
    have hfin : (∑ i ∈ Finset.range (H N), f N i) < ε * H N := by
      have h7 : (q:ℝ) * (m * (ε / 3)) ≤ H N * (ε / 3) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hqm (by positivity)
      have : 0 < ε * (H N : ℝ) := mul_pos hε hHr
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h0 hHr.le), div_lt_iff₀ hHr]
    exact hfin
  exact eventually_atTop.1 ev
