import OMAStatements.S_mo_351148

namespace OMA.P_mo_351148

open Filter Topology Finset

def S (k j : ℕ) : ℕ := ∑ α ∈ Finset.Nat.antidiagonalTuple k j, ∏ i, (α i).factorial

theorem S_list (k j : ℕ) : S k j =
    ((List.Nat.antidiagonalTuple k j).map fun α : Fin k → ℕ => ∏ i, (α i).factorial).sum := by
  unfold S
  rw [Finset.sum_eq_multiset_sum]
  rfl

theorem flat_sum (L : List (List ℕ)) : L.flatten.sum = (L.map List.sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatten_cons, List.sum_append, ih]

theorem S_rec (k j : ℕ) : S (k + 1) j = ∑ a ∈ range (j + 1), a.factorial * S k (j - a) := by
  rw [S_list, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => a.factorial * S k b) j]
  rw [Finset.sum_eq_multiset_sum]
  show _ = ((List.Nat.antidiagonal j : Multiset (ℕ × ℕ)).map _).sum
  rw [Multiset.map_coe, Multiset.sum_coe]
  show ((List.flatMap (fun ni : ℕ × ℕ => (List.Nat.antidiagonalTuple k ni.2).map
    (fun x : Fin k → ℕ => (Fin.cons ni.1 x : Fin (k + 1) → ℕ))) (List.Nat.antidiagonal j)).map _).sum = _
  rw [List.flatMap_def, List.map_flatten, flat_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ni _
  simp only [Function.comp_def, List.map_map]
  rw [S_list, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [Fin.prod_univ_succ]

theorem S_zero (k : ℕ) : S k 0 = 1 := by
  simp [S, Finset.Nat.antidiagonalTuple_zero_right]

theorem S_one (j : ℕ) : S 1 j = j.factorial := by
  simp [S, Finset.Nat.antidiagonalTuple_one]

theorem lower (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : 1 ≤ j) : k * j.factorial ≤ S k j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  induction k, hk using Nat.le_induction with
  | base => simp [S_one]
  | succ k hk ih =>
    rw [S_rec, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, S_zero, Nat.factorial_zero, one_mul, mul_one, Nat.sub_zero]
    have h0 := Nat.zero_le (∑ k_1 ∈ range m, (k_1 + 1).factorial * S k (m + 1 - (k_1 + 1)))
    rw [add_mul, one_mul]
    omega

theorem fact_mul_le (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    p.factorial * q.factorial ≤ 2 * (p + q - 2).factorial := by
  induction q, hq using Nat.le_induction with
  | base => rw [show p + 2 - 2 = p by omega]; simp [Nat.factorial]; ring_nf; rfl
  | succ q hq ih =>
    rw [Nat.factorial_succ, show p + (q + 1) - 2 = (p + q - 2) + 1 by omega, Nat.factorial_succ]
    have : q + 1 ≤ p + q - 2 + 1 := by omega
    calc p.factorial * ((q + 1) * q.factorial) = (q + 1) * (p.factorial * q.factorial) := by ring
      _ ≤ (q + 1) * (2 * (p + q - 2).factorial) := Nat.mul_le_mul_left _ ih
      _ ≤ (p + q - 2 + 1) * (2 * (p + q - 2).factorial) := Nat.mul_le_mul_right _ this
      _ = 2 * ((p + q - 2 + 1) * (p + q - 2).factorial) := by ring

theorem mid_sum (n : ℕ) :
    ∑ a ∈ range n, (a + 1).factorial * (n - a).factorial ≤ 4 * n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpt : ∀ a ∈ range n, (a + 1).factorial * (n - a).factorial ≤
      ((if a = 0 then n.factorial else 0) + (if a = n - 1 then n.factorial else 0)) +
        2 * (n - 1).factorial := by
    intro a ha
    rw [Finset.mem_range] at ha
    by_cases h0 : a = 0
    · subst h0; simp; split_ifs <;> omega
    by_cases h1 : a = n - 1
    · rw [if_neg h0, if_pos h1, h1, show n - (n - 1) = 1 by omega, show n - 1 + 1 = n by omega]
      simp
    rw [if_neg h0, if_neg h1]
    have := fact_mul_le (a + 1) (n - a) (by omega) (by omega)
    rw [show a + 1 + (n - a) - 2 = n - 1 by omega] at this
    omega
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : n * (2 * (n - 1).factorial) = 2 * n.factorial := by
    rw [← Nat.mul_factorial_pred (by omega : n ≠ 0)]; ring
  rw [h2]
  split_ifs <;> omega

theorem upper (k : ℕ) (hk : 1 ≤ k) :
    ∃ B : ℕ, ∀ n, S k (n + 1) ≤ k * (n + 1).factorial + B * n.factorial := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨0, fun n => by simp [S_one]⟩
  | succ k hk ih =>
    obtain ⟨B, hB⟩ := ih
    have hM : ∀ m, S k m ≤ (k + B + 1) * m.factorial := by
      intro m
      rcases m with _ | n
      · simp [S_zero]
      · have h1 := hB n
        have h2 : n.factorial ≤ (n + 1).factorial := Nat.factorial_le (by omega)
        nlinarith
    refine ⟨B + 4 * (k + B + 1), fun n => ?_⟩
    rw [S_rec, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, S_zero, Nat.factorial_zero, one_mul, mul_one, Nat.sub_zero,
      Nat.add_sub_add_right]
    have h1 : ∑ a ∈ range n, (a + 1).factorial * S k (n - a) ≤
        (k + B + 1) * (4 * n.factorial) := by
      calc _ ≤ ∑ a ∈ range n, (k + B + 1) * ((a + 1).factorial * (n - a).factorial) := by
            apply Finset.sum_le_sum
            intro a _
            calc (a + 1).factorial * S k (n - a)
                ≤ (a + 1).factorial * ((k + B + 1) * (n - a).factorial) :=
                  Nat.mul_le_mul_left _ (hM _)
              _ = _ := by ring
        _ = (k + B + 1) * ∑ a ∈ range n, (a + 1).factorial * (n - a).factorial := by
            rw [Finset.mul_sum]
        _ ≤ (k + B + 1) * (4 * n.factorial) := Nat.mul_le_mul_left _ (mid_sum n)
    have h2 := hB n
    nlinarith

end OMA.P_mo_351148

open Filter Topology OMA.P_mo_351148 in
theorem OMA.solution : type_of% @OMA.S_mo_351148.main := by
  intro d hd
  obtain ⟨B, hB⟩ := upper d hd
  have hS : ∀ j, (∑ α ∈ Finset.Nat.antidiagonalTuple d j, ∏ i, (α i).factorial) = S d j :=
    fun j => rfl
  simp only [hS]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hup : Tendsto (fun j : ℕ => 1 + (B : ℝ) / (d * j)) atTop (𝓝 1) := by
    have := tendsto_const_div_atTop_nhds_zero_nat ((B : ℝ) / d)
    simp only [div_div] at this
    simpa using tendsto_const_nhds.add this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_ge_atTop 1] with j hj
    rw [le_div_iff₀ (by positivity)]
    have := lower d hd j hj
    rw [one_mul]
    exact_mod_cast this
  · filter_upwards [eventually_ge_atTop 1] with j hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have h := hB n
    rw [div_le_iff₀ (by positivity)]
    have hf : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
      push_cast [Nat.factorial_succ]; ring
    have : (1 + (B : ℝ) / (d * ((n + 1 : ℕ) : ℝ))) * (d * ((n + 1).factorial : ℝ)) =
        d * (n + 1).factorial + B * n.factorial := by
      rw [hf]; push_cast; field_simp
    rw [this]
    exact_mod_cast h
