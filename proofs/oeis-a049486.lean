import OMAStatements.S_oeis_a049486

open OMA.S_oeis_a049486 SimpleGraph
open scoped Classical

namespace A049486Proof

/-! ### Part 1: Basic grid graph degrees, edge count, and odd-degree vertex counts -/

private lemma sum_fin_adj_one (n : ℕ) (a : Fin n) :
    (∑ b : Fin n, if a.val + 1 = b.val ∨ b.val + 1 = a.val then (1 : ℕ) else 0) =
      (if 0 < a.val then 1 else 0) + (if a.val + 1 < n then 1 else 0) := by
  have hsplit : ∀ b : Fin n,
      (if a.val + 1 = b.val ∨ b.val + 1 = a.val then (1 : ℕ) else 0) =
        (if b.val + 1 = a.val then 1 else 0) + (if a.val + 1 = b.val then 1 else 0) := by
    intro b
    split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · by_cases h0 : 0 < a.val
    · rw [if_pos h0]
      let b0 : Fin n := ⟨a.val - 1, by omega⟩
      rw [Finset.sum_eq_single b0]
      · simp [b0]; omega
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (Fin.ext (by dsimp [b0]; omega))
      · intro h; exact absurd (Finset.mem_univ b0) h
    · rw [if_neg h0]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]; omega
  · by_cases h1 : a.val + 1 < n
    · rw [if_pos h1]
      let b1 : Fin n := ⟨a.val + 1, h1⟩
      rw [Finset.sum_eq_single b1]
      · simp [b1]
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (Fin.ext (by dsimp [b1]; omega))
      · intro h; exact absurd (Finset.mem_univ b1) h
    · rw [if_neg h1]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]; omega

private lemma gridGraph_degree (n : ℕ) (v : Fin n × Fin n) :
    (gridGraph n).degree v =
      (if 0 < v.1.val then 1 else 0) +
      (if v.1.val + 1 < n then 1 else 0) +
      (if 0 < v.2.val then 1 else 0) +
      (if v.2.val + 1 < n then 1 else 0) := by
  have hdeg : (gridGraph n).degree v =
      ∑ w : Fin n × Fin n, if (gridGraph n).Adj v w then 1 else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg]
  have hdisj : ∀ w : Fin n × Fin n,
      (if (gridGraph n).Adj v w then (1 : ℕ) else 0) =
        (if v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val) then 1 else 0) +
        (if v.2 = w.2 ∧ (v.1.val + 1 = w.1.val ∨ w.1.val + 1 = v.1.val) then 1 else 0) := by
    intro w
    by_cases hA : v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)
    · have hB : ¬ (v.2 = w.2 ∧ (v.1.val + 1 = w.1.val ∨ w.1.val + 1 = v.1.val)) := by
        rintro ⟨he, _⟩; rw [he] at hA; omega
      have hG : (gridGraph n).Adj v w := Or.inl hA
      simp [hG, hA, hB]
    · by_cases hB : v.2 = w.2 ∧ (v.1.val + 1 = w.1.val ∨ w.1.val + 1 = v.1.val)
      · have hG : (gridGraph n).Adj v w := Or.inr hB
        simp [hG, hA, hB]
      · have hG : ¬ (gridGraph n).Adj v w := by
          rintro (h | h)
          · exact hA h
          · exact hB h
        simp [hG, hA, hB]
  simp_rw [hdisj, Finset.sum_add_distrib]
  have hS1 : (∑ w : Fin n × Fin n,
      if v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val) then (1 : ℕ) else 0) =
      (if 0 < v.2.val then 1 else 0) + (if v.2.val + 1 < n then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single v.1]
    · simp only [true_and]
      exact sum_fin_adj_one n v.2
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]; rintro ⟨h, _⟩; exact hx h.symm
    · intro h; exact absurd (Finset.mem_univ v.1) h
  have hS2 : (∑ w : Fin n × Fin n,
      if v.2 = w.2 ∧ (v.1.val + 1 = w.1.val ∨ w.1.val + 1 = v.1.val) then (1 : ℕ) else 0) =
      (if 0 < v.1.val then 1 else 0) + (if v.1.val + 1 < n then 1 else 0) := by
    rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single v.2]
    · simp only [true_and]
      exact sum_fin_adj_one n v.1
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]; rintro ⟨h, _⟩; exact hy h.symm
    · intro h; exact absurd (Finset.mem_univ v.2) h
  rw [hS1, hS2]; omega

private lemma sum_fin_pos (n : ℕ) :
    (∑ x : Fin n, if 0 < x.val then (1 : ℕ) else 0) = n - 1 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_succ, Nat.succ_pos,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, zero_add]
    omega

private lemma sum_fin_lt_pred (n : ℕ) :
    (∑ x : Fin n, if x.val + 1 < n then (1 : ℕ) else 0) = n - 1 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
    have : ∀ i : Fin m, (i.castSucc : Fin (m + 1)).val + 1 < m + 1 := fun i => by
      simp [i.isLt]
    simp only [this, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega

private lemma gridGraph_sum_degrees (n : ℕ) :
    (∑ v : Fin n × Fin n, (gridGraph n).degree v) = 4 * n * (n - 1) := by
  simp_rw [gridGraph_degree, Finset.sum_add_distrib]
  have h1 : (∑ v : Fin n × Fin n, if 0 < v.1.val then (1 : ℕ) else 0) = n * (n - 1) := by
    calc (∑ v : Fin n × Fin n, if 0 < v.1.val then (1 : ℕ) else 0)
        = ∑ x : Fin n, n * (if 0 < x.val then (1 : ℕ) else 0) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      _ = n * (n - 1) := by rw [← Finset.mul_sum, sum_fin_pos]
  have h2 : (∑ v : Fin n × Fin n, if v.1.val + 1 < n then (1 : ℕ) else 0) = n * (n - 1) := by
    calc (∑ v : Fin n × Fin n, if v.1.val + 1 < n then (1 : ℕ) else 0)
        = ∑ x : Fin n, n * (if x.val + 1 < n then (1 : ℕ) else 0) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      _ = n * (n - 1) := by rw [← Finset.mul_sum, sum_fin_lt_pred]
  have h3 : (∑ v : Fin n × Fin n, if 0 < v.2.val then (1 : ℕ) else 0) = n * (n - 1) := by
    calc (∑ v : Fin n × Fin n, if 0 < v.2.val then (1 : ℕ) else 0)
        = ∑ y : Fin n, n * (if 0 < y.val then (1 : ℕ) else 0) := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
      _ = n * (n - 1) := by rw [← Finset.mul_sum, sum_fin_pos]
  have h4 : (∑ v : Fin n × Fin n, if v.2.val + 1 < n then (1 : ℕ) else 0) = n * (n - 1) := by
    calc (∑ v : Fin n × Fin n, if v.2.val + 1 < n then (1 : ℕ) else 0)
        = ∑ y : Fin n, n * (if y.val + 1 < n then (1 : ℕ) else 0) := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
      _ = n * (n - 1) := by rw [← Finset.mul_sum, sum_fin_lt_pred]
  rw [h1, h2, h3, h4]; ring

private lemma gridGraph_card_edgeFinset (n : ℕ) :
    (gridGraph n).edgeFinset.card = 2 * n * (n - 1) := by
  have h := (gridGraph n).sum_degrees_eq_twice_card_edges
  rw [gridGraph_sum_degrees] at h
  have h4 : 4 * n * (n - 1) = 2 * (2 * n * (n - 1)) := by ring
  omega

private lemma gridGraph_odd_iff {n : ℕ} (hn : 3 ≤ n) (v : Fin n × Fin n) :
    Odd ((gridGraph n).degree v) ↔
      ((v.1.val = 0 ∨ v.1.val = n - 1) ∧ 0 < v.2.val ∧ v.2.val + 1 < n) ∨
      ((v.2.val = 0 ∨ v.2.val = n - 1) ∧ 0 < v.1.val ∧ v.1.val + 1 < n) := by
  rw [gridGraph_degree]
  have hv1 := v.1.isLt
  have hv2 := v.2.isLt
  split_ifs with h1 h2 h3 h4
  all_goals
    simp only [Nat.odd_iff]
    constructor
    · intro h
      first
      | exact Or.inl ⟨Or.inl (by omega), by omega, by omega⟩
      | exact Or.inl ⟨Or.inr (by omega), by omega, by omega⟩
      | exact Or.inr ⟨Or.inl (by omega), by omega, by omega⟩
      | exact Or.inr ⟨Or.inr (by omega), by omega, by omega⟩
      | omega
    · intro h
      first
      | (norm_num; done)
      | (rcases h with ⟨h | h, ha, hb⟩ | ⟨h | h, ha, hb⟩ <;> omega)

private lemma sum_fin_interior (n : ℕ) (hn : 2 ≤ n) :
    (∑ t : Fin n, if 0 < t.val ∧ t.val + 1 < n then (1 : ℕ) else 0) = n - 2 := by
  have hsplit : ∀ t : Fin n,
      (if 0 < t.val ∧ t.val + 1 < n then (1 : ℕ) else 0) +
      (if t.val = 0 then 1 else 0) +
      (if t.val = n - 1 then 1 else 0) = 1 := by
    intro t
    have ht := t.isLt
    split_ifs <;> omega
  have hsum : (∑ t : Fin n, ((if 0 < t.val ∧ t.val + 1 < n then (1 : ℕ) else 0) +
      (if t.val = 0 then 1 else 0) + (if t.val = n - 1 then 1 else 0))) = n := by
    simp [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have h0 : (∑ t : Fin n, if t.val = 0 then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlast : (∑ t : Fin n, if t.val = n - 1 then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  omega

private lemma sum_fin_interior_odd (m : ℕ) :
    (∑ t : Fin (2 * m + 1),
      if 0 < t.val ∧ t.val + 1 < 2 * m + 1 ∧ t.val % 2 = 1 then (1 : ℕ) else 0) = m := by
  rw [← Finset.card_filter]
  have hcard : ((Finset.univ : Finset (Fin (2 * m + 1))).filter
      (fun t => 0 < t.val ∧ t.val + 1 < 2 * m + 1 ∧ t.val % 2 = 1)).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij
      (fun (t : Fin (2 * m + 1)) ht =>
        (⟨t.val / 2, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          omega⟩ : Fin m))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t1 ht1 t2 ht2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      have hv : t1.val / 2 = t2.val / 2 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro k _
      refine ⟨⟨2 * k.val + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · exact Fin.ext (by dsimp; omega)
  simpa using hcard

private lemma card_odd_gridGraph {n : ℕ} (hn : 3 ≤ n) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun v => Odd ((gridGraph n).degree v))).card =
      4 * (n - 2) := by
  rw [Finset.card_filter]
  have hpt : ∀ v : Fin n × Fin n,
      (if Odd ((gridGraph n).degree v) then (1 : ℕ) else 0) =
        (if v.1.val = 0 ∧ 0 < v.2.val ∧ v.2.val + 1 < n then 1 else 0) +
        (if v.1.val = n - 1 ∧ 0 < v.2.val ∧ v.2.val + 1 < n then 1 else 0) +
        (if v.2.val = 0 ∧ 0 < v.1.val ∧ v.1.val + 1 < n then 1 else 0) +
        (if v.2.val = n - 1 ∧ 0 < v.1.val ∧ v.1.val + 1 < n then 1 else 0) := by
    intro v
    simp only [gridGraph_odd_iff hn v]
    have hv1 := v.1.isLt
    have hv2 := v.2.isLt
    split_ifs <;> omega
  simp_rw [hpt, Finset.sum_add_distrib]
  have hL : (∑ v : Fin n × Fin n, if v.1.val = 0 ∧ 0 < v.2.val ∧ v.2.val + 1 < n then 1 else 0) = n - 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · simp only [true_and]; exact sum_fin_interior n (by omega)
    · intro x _ hx; apply Finset.sum_eq_zero; intro y _; rw [if_neg]; rintro ⟨h, _⟩; exact hx (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (∑ v : Fin n × Fin n, if v.1.val = n - 1 ∧ 0 < v.2.val ∧ v.2.val + 1 < n then 1 else 0) = n - 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · simp only [true_and]; exact sum_fin_interior n (by omega)
    · intro x _ hx; apply Finset.sum_eq_zero; intro y _; rw [if_neg]; rintro ⟨h, _⟩; exact hx (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB : (∑ v : Fin n × Fin n, if v.2.val = 0 ∧ 0 < v.1.val ∧ v.1.val + 1 < n then 1 else 0) = n - 2 := by
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · simp only [true_and]; exact sum_fin_interior n (by omega)
    · intro y _ hy; apply Finset.sum_eq_zero; intro x _; rw [if_neg]; rintro ⟨h, _⟩; exact hy (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT : (∑ v : Fin n × Fin n, if v.2.val = n - 1 ∧ 0 < v.1.val ∧ v.1.val + 1 < n then 1 else 0) = n - 2 := by
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · simp only [true_and]; exact sum_fin_interior n (by omega)
    · intro y _ hy; apply Finset.sum_eq_zero; intro x _; rw [if_neg]; rintro ⟨h, _⟩; exact hy (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  omega

private lemma card_odd_black_gridGraph {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.univ : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))).filter
      (fun v => Odd ((gridGraph (2 * m + 1)).degree v) ∧ (v.1.val + v.2.val) % 2 = 1)).card =
      4 * m := by
  have hn : 3 ≤ 2 * m + 1 := by omega
  rw [Finset.card_filter]
  have hpt : ∀ v : Fin (2 * m + 1) × Fin (2 * m + 1),
      (if Odd ((gridGraph (2 * m + 1)).degree v) ∧ (v.1.val + v.2.val) % 2 = 1 then (1 : ℕ) else 0) =
        (if v.1.val = 0 ∧ 0 < v.2.val ∧ v.2.val + 1 < 2 * m + 1 ∧ v.2.val % 2 = 1 then 1 else 0) +
        (if v.1.val = 2 * m ∧ 0 < v.2.val ∧ v.2.val + 1 < 2 * m + 1 ∧ v.2.val % 2 = 1 then 1 else 0) +
        (if v.2.val = 0 ∧ 0 < v.1.val ∧ v.1.val + 1 < 2 * m + 1 ∧ v.1.val % 2 = 1 then 1 else 0) +
        (if v.2.val = 2 * m ∧ 0 < v.1.val ∧ v.1.val + 1 < 2 * m + 1 ∧ v.1.val % 2 = 1 then 1 else 0) := by
    intro v
    simp only [gridGraph_odd_iff hn v]
    have hv1 := v.1.isLt
    have hv2 := v.2.isLt
    split_ifs <;> omega
  simp_rw [hpt, Finset.sum_add_distrib]
  have hL : (∑ v : Fin (2 * m + 1) × Fin (2 * m + 1),
      if v.1.val = 0 ∧ 0 < v.2.val ∧ v.2.val + 1 < 2 * m + 1 ∧ v.2.val % 2 = 1 then 1 else 0) = m := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * m + 1))]
    · simp only [true_and]; exact sum_fin_interior_odd m
    · intro x _ hx; apply Finset.sum_eq_zero; intro y _; rw [if_neg]; rintro ⟨h, _⟩; exact hx (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (∑ v : Fin (2 * m + 1) × Fin (2 * m + 1),
      if v.1.val = 2 * m ∧ 0 < v.2.val ∧ v.2.val + 1 < 2 * m + 1 ∧ v.2.val % 2 = 1 then 1 else 0) = m := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨2 * m, by omega⟩ : Fin (2 * m + 1))]
    · simp only [true_and]; exact sum_fin_interior_odd m
    · intro x _ hx; apply Finset.sum_eq_zero; intro y _; rw [if_neg]; rintro ⟨h, _⟩; exact hx (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB : (∑ v : Fin (2 * m + 1) × Fin (2 * m + 1),
      if v.2.val = 0 ∧ 0 < v.1.val ∧ v.1.val + 1 < 2 * m + 1 ∧ v.1.val % 2 = 1 then 1 else 0) = m := by
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * m + 1))]
    · simp only [true_and]; exact sum_fin_interior_odd m
    · intro y _ hy; apply Finset.sum_eq_zero; intro x _; rw [if_neg]; rintro ⟨h, _⟩; exact hy (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT : (∑ v : Fin (2 * m + 1) × Fin (2 * m + 1),
      if v.2.val = 2 * m ∧ 0 < v.1.val ∧ v.1.val + 1 < 2 * m + 1 ∧ v.1.val % 2 = 1 then 1 else 0) = m := by
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (⟨2 * m, by omega⟩ : Fin (2 * m + 1))]
    · simp only [true_and]; exact sum_fin_interior_odd m
    · intro y _ hy; apply Finset.sum_eq_zero; intro x _; rw [if_neg]; rintro ⟨h, _⟩; exact hy (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  omega

/-! ### Part 2: Upper bound on the length of any trail in gridGraph n -/

private lemma trail_edgesFinset_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    hp.edgesFinset ⊆ G.edgeFinset := by
  intro e he
  rw [SimpleGraph.mem_edgeFinset]
  exact p.edges_subset_edgeSet he

private lemma trail_edgesFinset_card {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    hp.edgesFinset.card = p.length := by
  change p.edges.length = p.length
  exact p.length_edges

private lemma trail_deg_plus_rem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsTrail) (x : V) :
    (p.edges.countP (fun e => x ∈ e)) +
      ((G.edgeFinset \ hp.edgesFinset).filter (fun e => x ∈ e)).card = G.degree x := by
  have hcount : p.edges.countP (fun e => x ∈ e) = (hp.edgesFinset.filter (fun e => x ∈ e)).card := by
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
    rfl
  rw [hcount]
  rw [← Finset.card_union_of_disjoint]
  · rw [← Finset.filter_union, Finset.union_sdiff_of_subset (trail_edgesFinset_subset hp)]
    rw [← G.incidenceFinset_eq_filter x, G.card_incidenceFinset_eq_degree]
  · exact Finset.disjoint_left.mpr fun e he1 he2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp he2).1).2 (Finset.mem_filter.mp he1).1

private lemma sum_filter_mem_edges_eq_twice {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (R : Finset (Sym2 V)) (hR : R ⊆ G.edgeFinset) :
    (∑ x : V, (R.filter (fun e => x ∈ e)).card) = 2 * R.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ R, (∑ x : V, if x ∈ e then (1 : ℕ) else 0) = 2 := by
    intro e he
    have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (hR he)
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj heG
      rw [← Finset.card_filter]
      have hset : (Finset.univ.filter (fun x : V => x ∈ s(a, b))) = ({a, b} : Finset V) := by
        ext x; simp [Sym2.mem_iff]
      rw [hset, Finset.card_pair hab]
  rw [Finset.sum_congr rfl h2]
  simp [mul_comm]

private lemma sum_filter_mem_edges_black {n : ℕ}
    (R : Finset (Sym2 (Fin n × Fin n))) (hR : R ⊆ (gridGraph n).edgeFinset) :
    let B : Finset (Fin n × Fin n) := Finset.univ.filter (fun v => (v.1.val + v.2.val) % 2 = 1)
    (∑ x ∈ B, (R.filter (fun e => x ∈ e)).card) = R.card := by
  intro B
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ e ∈ R, (∑ x ∈ B, if x ∈ e then (1 : ℕ) else 0) = 1 := by
    intro e he
    have heG : e ∈ (gridGraph n).edgeSet := SimpleGraph.mem_edgeFinset.mp (hR he)
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : (gridGraph n).Adj a b := heG
      have hpar : (a.1.val + a.2.val) % 2 ≠ (b.1.val + b.2.val) % 2 := by
        rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
        · rw [h1]; omega
        · rw [h1]; omega
        · rw [h1]; omega
        · rw [h1]; omega
      rw [← Finset.card_filter]
      by_cases ha : (a.1.val + a.2.val) % 2 = 1
      · have hb : (b.1.val + b.2.val) % 2 ≠ 1 := by omega
        have hset : B.filter (fun x => x ∈ s(a, b)) = {a} := by
          ext x
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · rfl
            · exact absurd hx hb
          · rintro rfl
            exact ⟨ha, Or.inl rfl⟩
        rw [hset, Finset.card_singleton]
      · have hb : (b.1.val + b.2.val) % 2 = 1 := by omega
        have hset : B.filter (fun x => x ∈ s(a, b)) = {b} := by
          ext x
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · exact absurd hx ha
            · rfl
          · rintro rfl
            exact ⟨hb, Or.inr rfl⟩
        rw [hset, Finset.card_singleton]
  rw [Finset.sum_congr rfl h1]
  simp

private lemma trail_rem_pos_of_odd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    {x : V} (hxodd : Odd (G.degree x)) (hxu : x ≠ u) (hxv : x ≠ v) :
    1 ≤ ((G.edgeFinset \ hp.edgesFinset).filter (fun e => x ∈ e)).card := by
  have hev : Even (p.edges.countP (fun e => x ∈ e)) :=
    (hp.even_countP_edges_iff x).mpr (fun _ => ⟨hxu, hxv⟩)
  have hsum := trail_deg_plus_rem hp x
  rcases hev with ⟨a, ha⟩
  rcases hxodd with ⟨b, hb⟩
  omega

private lemma trail_length_le_two {u v : Fin 2 × Fin 2} {p : (gridGraph 2).Walk u v}
    (hp : p.IsTrail) : p.length ≤ 4 := by
  rw [← trail_edgesFinset_card hp]
  calc hp.edgesFinset.card ≤ (gridGraph 2).edgeFinset.card :=
        Finset.card_le_card (trail_edgesFinset_subset hp)
    _ = 4 := by simp [gridGraph_card_edgeFinset]

private lemma trail_length_le_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    {u v : Fin n × Fin n} {p : (gridGraph n).Walk u v} (hp : p.IsTrail) :
    p.length ≤ 2 * n * n - 4 * n + 5 := by
  let R := (gridGraph n).edgeFinset \ hp.edgesFinset
  have hsub := trail_edgesFinset_subset hp
  have hcard_sum : hp.edgesFinset.card + R.card = 2 * n * (n - 1) := by
    have h1 : R.card + hp.edgesFinset.card = (gridGraph n).edgeFinset.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [gridGraph_card_edgeFinset] at h1
    omega
  let O := (Finset.univ : Finset (Fin n × Fin n)).filter (fun x => Odd ((gridGraph n).degree x))
  have hO : O.card = 4 * (n - 2) := card_odd_gridGraph (by omega)
  let O' := O \ ({u, v} : Finset (Fin n × Fin n))
  have hO'_card : O.card - 2 ≤ O'.card := by
    have h1 : O.card ≤ O'.card + ({u, v} : Finset (Fin n × Fin n)).card := by
      calc O.card ≤ (O' ∪ {u, v}).card := Finset.card_le_card (fun x hx => by
              by_cases h : x ∈ ({u, v} : Finset _)
              · exact Finset.mem_union_right _ h
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
        _ ≤ O'.card + ({u, v} : Finset _).card := Finset.card_union_le _ _
    have h2 : ({u, v} : Finset (Fin n × Fin n)).card ≤ 2 := Finset.card_le_two
    omega
  have h2R : O'.card ≤ 2 * R.card := by
    calc O'.card = ∑ _x ∈ O', (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ O', (R.filter (fun e => x ∈ e)).card := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [Finset.mem_sdiff] at hx
          have hxodd : Odd ((gridGraph n).degree x) := (Finset.mem_filter.mp hx.1).2
          have hxu : x ≠ u := fun h => hx.2 (by simp [h])
          have hxv : x ≠ v := fun h => hx.2 (by simp [h])
          exact trail_rem_pos_of_odd hp hxodd hxu hxv
      _ ≤ ∑ x : Fin n × Fin n, (R.filter (fun e => x ∈ e)).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = 2 * R.card := sum_filter_mem_edges_eq_twice R Finset.sdiff_subset
  rw [← trail_edgesFinset_card hp]
  have hmul : 2 * n * (n - 1) = 2 * n * n - 2 * n := by
    have hge1 : 1 ≤ n := by omega
    have hge2 : 2 * n ≤ 2 * n * n := by nlinarith
    zify [hge1, hge2]; ring
  have hge4 : 4 * n ≤ 2 * n * n := by nlinarith
  omega

private lemma trail_length_le_odd {m : ℕ} (hm : 1 ≤ m)
    {u v : Fin (2 * m + 1) × Fin (2 * m + 1)} {p : (gridGraph (2 * m + 1)).Walk u v}
    (hp : p.IsTrail) :
    p.length ≤ 2 * (2 * m + 1) * (2 * m + 1) - 4 * (2 * m + 1) + 4 := by
  let R := (gridGraph (2 * m + 1)).edgeFinset \ hp.edgesFinset
  have hsub := trail_edgesFinset_subset hp
  have hcard_sum : hp.edgesFinset.card + R.card = 2 * (2 * m + 1) * (2 * m) := by
    have h1 : R.card + hp.edgesFinset.card = (gridGraph (2 * m + 1)).edgeFinset.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [gridGraph_card_edgeFinset] at h1
    simpa [Nat.add_sub_cancel] using (Nat.add_comm _ _).trans h1
  let B : Finset (Fin (2 * m + 1) × Fin (2 * m + 1)) :=
    Finset.univ.filter (fun x => (x.1.val + x.2.val) % 2 = 1)
  let OB : Finset (Fin (2 * m + 1) × Fin (2 * m + 1)) :=
    Finset.univ.filter (fun x => Odd ((gridGraph (2 * m + 1)).degree x) ∧ (x.1.val + x.2.val) % 2 = 1)
  have hOB : OB.card = 4 * m := card_odd_black_gridGraph hm
  let OB' := OB \ ({u, v} : Finset (Fin (2 * m + 1) × Fin (2 * m + 1)))
  have hOB'_card : OB.card - 2 ≤ OB'.card := by
    have h1 : OB.card ≤ OB'.card + ({u, v} : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))).card := by
      calc OB.card ≤ (OB' ∪ {u, v}).card := Finset.card_le_card (fun x hx => by
              by_cases h : x ∈ ({u, v} : Finset _)
              · exact Finset.mem_union_right _ h
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
        _ ≤ OB'.card + ({u, v} : Finset _).card := Finset.card_union_le _ _
    have h2 : ({u, v} : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))).card ≤ 2 := Finset.card_le_two
    omega
  have hOB'_sub : OB' ⊆ B := by
    intro x hx
    have hx' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx'⟩
  have hR_ge : OB'.card ≤ R.card := by
    calc OB'.card = ∑ _x ∈ OB', (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ OB', (R.filter (fun e => x ∈ e)).card := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [Finset.mem_sdiff] at hx
          have hxodd : Odd ((gridGraph (2 * m + 1)).degree x) := (Finset.mem_filter.mp hx.1).2.1
          have hxu : x ≠ u := fun h => hx.2 (by simp [h])
          have hxv : x ≠ v := fun h => hx.2 (by simp [h])
          exact trail_rem_pos_of_odd hp hxodd hxu hxv
      _ ≤ ∑ x ∈ B, (R.filter (fun e => x ∈ e)).card :=
          Finset.sum_le_sum_of_subset_of_nonneg hOB'_sub (fun _ _ _ => Nat.zero_le _)
      _ = R.card := sum_filter_mem_edges_black R Finset.sdiff_subset
  rw [← trail_edgesFinset_card hp]
  have hge4 : 4 * (2 * m + 1) ≤ 2 * (2 * m + 1) * (2 * m + 1) := by nlinarith
  have hmul : 2 * (2 * m + 1) * (2 * m) =
      2 * (2 * m + 1) * (2 * m + 1) - 4 * (2 * m + 1) + 4 + (4 * m - 2) := by
    have hge2 : 2 ≤ 4 * m := by omega
    zify [hge4, hge2]; ring
  omega

/-! ### Part 3: Zero-induction Eulerian trail theorem -/

private def walkMapLe {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) :
    ∀ {u v : V}, H.Walk u v → G.Walk u v
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (hle h) (walkMapLe hle p)

private lemma walkMapLe_edges {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {u v : V} (p : H.Walk u v) : (walkMapLe hle p).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [walkMapLe, ih]

private lemma walkMapLe_length {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {u v : V} (p : H.Walk u v) : (walkMapLe hle p).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [walkMapLe, ih]

private lemma walkMapLe_isTrail {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {u v : V} {p : H.Walk u v} (hp : p.IsTrail) : (walkMapLe hle p).IsTrail := by
  rw [SimpleGraph.Walk.isTrail_def, walkMapLe_edges]
  exact hp.edges_nodup

private lemma exists_max_trail_from {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (u : V) :
    ∃ (w : V) (p : H.Walk u w), p.IsTrail ∧
      ∀ (w' : V) (q : H.Walk u w'), q.IsTrail → q.length ≤ p.length := by
  let S : Set ℕ := {k | ∃ (w : V) (p : H.Walk u w), p.IsTrail ∧ p.length = k}
  have hne : S.Nonempty := ⟨0, u, .nil, SimpleGraph.Walk.IsTrail.nil, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨H.edgeFinset.card, ?_⟩
    rintro k ⟨w, p, hp, rfl⟩
    rw [← trail_edgesFinset_card hp]
    exact Finset.card_le_card (trail_edgesFinset_subset hp)
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  rcases hmem with ⟨w, p, hp, hlen⟩
  refine ⟨w, p, hp, fun w' q hq => ?_⟩
  rw [hlen]
  exact le_csSup hbdd ⟨w', q, hq, rfl⟩

private lemma max_trail_no_residual_adj {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {u w : V} {p : H.Walk u w} (hp : p.IsTrail)
    (hmax : ∀ (w' : V) (q : H.Walk u w'), q.IsTrail → q.length ≤ p.length)
    {z : V} (hadj : H.Adj w z) : s(w, z) ∈ p.edges := by
  by_contra hnot
  let q : H.Walk u z := p.concat hadj
  have hq_edges : q.edges = p.edges ++ [s(w, z)] := by
    simp [q, SimpleGraph.Walk.concat, SimpleGraph.Walk.edges_append]
  have hq_trail : q.IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def, hq_edges, List.nodup_append]
    exact ⟨hp.edges_nodup, List.nodup_singleton _, fun e he1 e' he2 => by
      simp only [List.mem_singleton] at he2; subst he2; intro heq; subst heq; exact hnot he1⟩
  have hle := hmax z q hq_trail
  have hlen : q.length = p.length + 1 := by
    simp [q, SimpleGraph.Walk.length_concat]
  omega

private lemma residual_degree_add {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {u w : V} {p : H.Walk u w} (hp : p.IsTrail) (x : V) :
    (H.deleteEdges p.edgeSet).degree x + p.edges.countP (fun e => x ∈ e) = H.degree x := by
  have hdel_edges : (H.deleteEdges p.edgeSet).edgeFinset = H.edgeFinset \ hp.edgesFinset := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
      SimpleGraph.edgeSet_deleteEdges, Set.mem_diff]
    rfl
  have hdeg : (H.deleteEdges p.edgeSet).degree x =
      ((H.edgeFinset \ hp.edgesFinset).filter (fun e => x ∈ e)).card := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree,
      SimpleGraph.incidenceFinset_eq_filter, hdel_edges]
  rw [hdeg, Nat.add_comm]
  exact trail_deg_plus_rem hp x

private lemma exists_support_residual_pos {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {u w : V} (p : H.Walk u w)
    {x y : V} (q : H.Walk x y) (hx : x ∈ p.support)
    (hy : 0 < (H.deleteEdges p.edgeSet).degree y) :
    ∃ z ∈ p.support, 0 < (H.deleteEdges p.edgeSet).degree z := by
  induction q with
  | nil => exact ⟨_, hx, hy⟩
  | @cons a b c hab q' ih =>
    by_cases hb : b ∈ p.support
    · exact ih hb hy
    · refine ⟨a, hx, ?_⟩
      have hnot : s(a, b) ∉ p.edges := fun hmem =>
        hb (p.fst_mem_support_of_mem_edges (by rwa [Sym2.eq_swap]))
      have hadj' : (H.deleteEdges p.edgeSet).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hab, hnot⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj'⟩

private lemma exists_eulerian_trail {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (u v : V)
    (hdeg : ∀ x, Even (H.degree x) ↔ (u ≠ v → x ≠ u ∧ x ≠ v))
    (hconn : ∀ x, 0 < H.degree x → H.Reachable u x) :
    ∃ p : H.Walk u v, p.IsEulerian := by
  obtain ⟨w, p, hp, hmax⟩ := exists_max_trail_from H u
  let H' := H.deleteEdges p.edgeSet
  have hH'w : H'.degree w = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hz
    exact hz.2 (max_trail_no_residual_adj hp hmax hz.1)
  have hw_eq : w = v := by
    have hsum := residual_degree_add hp w
    change H'.degree w + p.edges.countP (fun e => w ∈ e) = H.degree w at hsum
    rw [hH'w, zero_add] at hsum
    have hev_iff : Even (H.degree w) ↔ (u ≠ w → w ≠ u ∧ w ≠ w) := by
      rw [← hsum]
      exact hp.even_countP_edges_iff w
    by_cases huw : u = w
    · subst huw
      have hev : Even (H.degree u) := hev_iff.mpr (fun h => absurd rfl h)
      have h2 := (hdeg u).mp hev
      by_contra huv
      exact (h2 huv).1 rfl
    · have hnot : ¬ Even (H.degree w) := fun hev => (hev_iff.mp hev huw).2 rfl
      have h2 := mt (hdeg w).mpr hnot
      push Not at h2
      exact h2.2 (Ne.symm huw)
  subst hw_eq
  have hH'_even : ∀ x, Even (H'.degree x) := by
    intro x
    have hsum := residual_degree_add hp x
    change H'.degree x + p.edges.countP (fun e => x ∈ e) = H.degree x at hsum
    have h1 : Even (H.degree x) ↔ Even (p.edges.countP (fun e => x ∈ e)) :=
      (hdeg x).trans (hp.even_countP_edges_iff x).symm
    rcases Nat.even_or_odd (H'.degree x) with hev | hodd
    · exact hev
    · exfalso
      rcases Nat.even_or_odd (p.edges.countP (fun e => x ∈ e)) with he2 | ho2
      · have heH : Even (H.degree x) := h1.mpr he2
        rcases hodd with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩; rcases heH with ⟨c, hc⟩; omega
      · have hoH : ¬ Even (H.degree x) := fun he => (Nat.not_even_iff_odd.mpr ho2) (h1.mp he)
        have hsum_ev : Even (H.degree x) := by
          rcases hodd with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩
          exact ⟨a + b + 1, by omega⟩
        exact hoH hsum_ev
  have hH'_empty : ∀ e, e ∉ H'.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab' : H'.Adj a b := he
      have hab : H.Adj a b := (SimpleGraph.deleteEdges_adj.mp hab').1
      have hda : 0 < H.degree a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, by simp [SimpleGraph.mem_neighborFinset, hab]⟩
      have hda' : 0 < H'.degree a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, by simp [SimpleGraph.mem_neighborFinset, hab']⟩
      obtain ⟨q⟩ := hconn a hda
      obtain ⟨z, hz_supp, hz_pos⟩ := exists_support_residual_pos p q (p.start_mem_support) hda'
      obtain ⟨z', c, hc, hcmax⟩ := exists_max_trail_from H' z
      have hc_pos : 0 < c.length := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hz_pos
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hz_pos
        have hzy : H'.Adj z y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
        have h1 : (SimpleGraph.Walk.cons hzy .nil).IsTrail := by
          simp [SimpleGraph.Walk.isTrail_def]
        have hle := hcmax y (.cons hzy .nil) h1
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
        omega
      have hz'_eq : z' = z := by
        have hsum := trail_deg_plus_rem hc z'
        rw [Finset.card_eq_zero.mpr (by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [Finset.mem_filter, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he
          rcases he with ⟨⟨heH', henot⟩, hz'e⟩
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : H'.Adj x y := heH'
            rcases Sym2.mem_iff.mp hz'e with rfl | rfl
            · exact henot (max_trail_no_residual_adj hc hcmax hxy)
            · exact henot (by rw [Sym2.eq_swap]; exact max_trail_no_residual_adj hc hcmax hxy.symm)),
          add_zero] at hsum
        have hev : Even (c.edges.countP (fun e => z' ∈ e)) := by
          rw [hsum]; exact hH'_even z'
        have h2 := (hc.even_countP_edges_iff z').mp hev
        by_contra hne
        exact (h2 (Ne.symm hne)).2 rfl
      subst z'
      have hleH : H' ≤ H := SimpleGraph.deleteEdges_le _
      let p1 := p.takeUntil z hz_supp
      let p2 := p.dropUntil z hz_supp
      have hsplit : p1.append p2 = p := p.take_spec hz_supp
      let cH : H.Walk z z := walkMapLe hleH c
      let pbig : H.Walk u w := p1.append (cH.append p2)
      have hpbig_trail : pbig.IsTrail := by
        rw [SimpleGraph.Walk.isTrail_def]
        have hed : pbig.edges = p1.edges ++ (c.edges ++ p2.edges) := by
          simp [pbig, cH, SimpleGraph.Walk.edges_append, walkMapLe_edges]
        have hp_ed : p.edges = p1.edges ++ p2.edges := by
          rw [← hsplit, SimpleGraph.Walk.edges_append]
        have hp_nd : (p1.edges ++ p2.edges).Nodup := hp_ed ▸ hp.edges_nodup
        rw [List.nodup_append] at hp_nd
        have hdisj_c : ∀ e ∈ c.edges, e ∉ p.edges := by
          intro e he
          have heH' : e ∈ H'.edgeSet := c.edges_subset_edgeSet he
          rw [SimpleGraph.edgeSet_deleteEdges] at heH'
          exact heH'.2
        rw [hed, List.nodup_append, List.nodup_append]
        refine ⟨hp_nd.1, ⟨hc.edges_nodup, hp_nd.2.1, fun e1 he1 e2 he2 heq => ?_⟩,
          fun e1 he1 e2 he2 heq => ?_⟩
        · subst heq
          exact hdisj_c e1 he1 (hp_ed ▸ List.mem_append_right _ he2)
        · subst heq
          rcases List.mem_append.mp he2 with h2 | h2
          · exact hdisj_c e1 h2 (hp_ed ▸ List.mem_append_left _ he1)
          · exact hp_nd.2.2 e1 he1 e1 h2 rfl
      have hlen_big : pbig.length = p.length + c.length := by
        have hp_len : p.length = p1.length + p2.length := by
          rw [← hsplit, SimpleGraph.Walk.length_append]
        simp only [pbig, cH, SimpleGraph.Walk.length_append, walkMapLe_length]
        omega
      have hcontra := hmax w pbig hpbig_trail
      omega
  refine ⟨p, hp.isEulerian_of_forall_mem fun e he => ?_⟩
  by_contra hnot
  apply hH'_empty e
  rw [SimpleGraph.edgeSet_deleteEdges]
  exact ⟨he, hnot⟩

/-! ### Part 4: Explicit Eulerian subgraphs achieving the upper bound for all n >= 2 -/

private lemma grid_reachable_interior {n : ℕ} {H : SimpleGraph (Fin n × Fin n)}
    (hH_int : ∀ (x y : Fin n), 1 ≤ x.val → x.val + 1 < n → 1 ≤ y.val → y.val + 1 < n →
      (∀ (x' : Fin n), (x.val + 1 = x'.val ∨ x'.val + 1 = x.val) → 1 ≤ x'.val → x'.val + 1 < n →
        H.Adj (x, y) (x', y)) ∧
      (∀ (y' : Fin n), (y.val + 1 = y'.val ∨ y'.val + 1 = y.val) → 1 ≤ y'.val → y'.val + 1 < n →
        H.Adj (x, y) (x, y')))
    (hn : 3 ≤ n) (x y : Fin n)
    (hx1 : 1 ≤ x.val) (hx2 : x.val + 1 < n) (hy1 : 1 ≤ y.val) (hy2 : y.val + 1 < n) :
    H.Reachable (⟨1, by omega⟩, ⟨1, by omega⟩) (x, y) := by
  have hhoriz : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n),
      H.Reachable (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨k, by omega⟩, ⟨1, by omega⟩) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk1 hk2
      by_cases hk0 : k = 0
      · subst hk0; exact SimpleGraph.Reachable.refl _
      · have hr := ih (by omega) (by omega)
        have hadj := (hH_int ⟨k, by omega⟩ ⟨1, by omega⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).1
          ⟨k + 1, by omega⟩ (Or.inl rfl) (by dsimp; omega) (by dsimp; omega)
        exact hr.trans hadj.reachable
  have hvert : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n),
      H.Reachable (x, ⟨1, by omega⟩) (x, ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk1 hk2
      by_cases hk0 : k = 0
      · subst hk0; exact SimpleGraph.Reachable.refl _
      · have hr := ih (by omega) (by omega)
        have hadj := (hH_int x ⟨k, by omega⟩
          hx1 hx2 (by dsimp; omega) (by dsimp; omega)).2
          ⟨k + 1, by omega⟩ (Or.inl rfl) (by dsimp; omega) (by dsimp; omega)
        exact hr.trans hadj.reachable
  exact (hhoriz x.val hx1 hx2).trans (hvert y.val hy1 hy2)

private lemma exists_trail_two :
    ∃ (u v : Fin 2 × Fin 2) (p : (gridGraph 2).Walk u v), p.IsTrail ∧ p.length = 4 := by
  let z0 : Fin 2 × Fin 2 := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hdeg : ∀ x : Fin 2 × Fin 2, Even ((gridGraph 2).degree x) ↔
      (z0 ≠ z0 → x ≠ z0 ∧ x ≠ z0) := by
    intro x
    simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, iff_true]
    rw [gridGraph_degree]
    rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    interval_cases a <;> interval_cases b <;> (dsimp; decide)
  have hconn : ∀ x : Fin 2 × Fin 2, 0 < (gridGraph 2).degree x →
      (gridGraph 2).Reachable z0 x := by
    intro x _
    rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    interval_cases a <;> interval_cases b
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, Or.inl rfl⟩)
    · have hstep1 : (gridGraph 2).Adj z0 (⟨0, by omega⟩, ⟨1, by omega⟩) :=
        Or.inl ⟨rfl, Or.inl rfl⟩
      have hstep2 : (gridGraph 2).Adj (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨1, ha⟩, ⟨1, hb⟩) :=
        Or.inr ⟨rfl, Or.inl rfl⟩
      exact hstep1.reachable.trans hstep2.reachable
  obtain ⟨p, hp⟩ := exists_eulerian_trail (gridGraph 2) z0 z0 hdeg hconn
  refine ⟨z0, z0, p, hp.isTrail, ?_⟩
  rw [← trail_edgesFinset_card hp.isTrail, hp.edgesFinset_eq, gridGraph_card_edgeFinset]

/-! #### Explicit subgraph for even n >= 4 -/

private def removedEven (n : ℕ) (u v : Fin n × Fin n) : Prop :=
  ((u.2.val = 0 ∨ u.2.val = n - 1) ∧ u.2 = v.2 ∧
    ((u.1.val + 1 = v.1.val ∧ u.1.val % 2 = 1 ∧ v.1.val + 1 < n) ∨
     (v.1.val + 1 = u.1.val ∧ v.1.val % 2 = 1 ∧ u.1.val + 1 < n))) ∨
  (u.1.val = n - 1 ∧ u.1 = v.1 ∧
    ((u.2.val + 1 = v.2.val ∧ u.2.val % 2 = 1 ∧ v.2.val + 1 < n) ∨
     (v.2.val + 1 = u.2.val ∧ v.2.val % 2 = 1 ∧ u.2.val + 1 < n))) ∨
  (u.1.val = 0 ∧ u.1 = v.1 ∧
    ((u.2.val + 1 = v.2.val ∧ 3 ≤ u.2.val ∧ u.2.val % 2 = 1 ∧ v.2.val + 1 < n) ∨
     (v.2.val + 1 = u.2.val ∧ 3 ≤ v.2.val ∧ v.2.val % 2 = 1 ∧ u.2.val + 1 < n)))

private def H_even (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj u v := (gridGraph n).Adj u v ∧ ¬ removedEven n u v
  symm := ⟨fun u v ⟨h1, h2⟩ => ⟨(gridGraph n).symm.symm u v h1, fun h => h2 (by
    rcases h with ⟨ha, hb, hc | hc⟩ | ⟨ha, hb, hc | hc⟩ | ⟨ha, hb, hc | hc⟩
    · exact Or.inl ⟨hb ▸ ha, hb.symm, Or.inr hc⟩
    · exact Or.inl ⟨hb ▸ ha, hb.symm, Or.inl hc⟩
    · exact Or.inr (Or.inl ⟨hb ▸ ha, hb.symm, Or.inr hc⟩)
    · exact Or.inr (Or.inl ⟨hb ▸ ha, hb.symm, Or.inl hc⟩)
    · exact Or.inr (Or.inr ⟨hb ▸ ha, hb.symm, Or.inr hc⟩)
    · exact Or.inr (Or.inr ⟨hb ▸ ha, hb.symm, Or.inl hc⟩))⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => (gridGraph n).loopless.irrefl u h⟩

private lemma H_even_degree {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (v : Fin n × Fin n) :
    (H_even n).degree v +
      (if Odd ((gridGraph n).degree v) ∧
          v ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) ∧
          v ≠ (⟨0, by omega⟩, ⟨2, by omega⟩)
        then 1 else 0) =
      (gridGraph n).degree v := by
  have hrem_deg : (H_even n).degree v +
      (∑ w : Fin n × Fin n, if (gridGraph n).Adj v w ∧ removedEven n v w then 1 else 0) =
      (gridGraph n).degree v := by
    have hH : (H_even n).degree v = ∑ w : Fin n × Fin n, if (H_even n).Adj v w then 1 else 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w; simp [SimpleGraph.mem_neighborFinset]
    have hG : (gridGraph n).degree v = ∑ w : Fin n × Fin n, if (gridGraph n).Adj v w then 1 else 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hH, hG, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : (gridGraph n).Adj v w <;> by_cases h2 : removedEven n v w <;> simp [H_even, h1, h2]
  have hval : (if Odd ((gridGraph n).degree v) ∧
          v ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) ∧
          v ≠ (⟨0, by omega⟩, ⟨2, by omega⟩)
        then (1 : ℕ) else 0) =
      ∑ w : Fin n × Fin n, if (gridGraph n).Adj v w ∧ removedEven n v w then 1 else 0 := by
    rcases heven with ⟨k, rfl⟩
    have hk : 2 ≤ k := by omega
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    simp only [gridGraph_odd_iff (by omega) v]
    by_cases hcond :
        (((v.1.val = 0 ∨ v.1.val = k + k - 1) ∧ 0 < v.2.val ∧ v.2.val + 1 < k + k) ∨
         ((v.2.val = 0 ∨ v.2.val = k + k - 1) ∧ 0 < v.1.val ∧ v.1.val + 1 < k + k)) ∧
        v ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) ∧
        v ≠ (⟨0, by omega⟩, ⟨2, by omega⟩)
    · rw [if_pos hcond]
      have huniq : ∃ w0 : Fin (k + k) × Fin (k + k),
          ((gridGraph (k + k)).Adj v w0 ∧ removedEven (k + k) v w0) ∧
          ∀ w, (gridGraph (k + k)).Adj v w ∧ removedEven (k + k) v w → w = w0 := by
        rcases hcond with ⟨hbd, hne1, hne2⟩
        rcases hbd with ⟨hx0 | hxn, hy1, hy2⟩ | ⟨hy0 | hyn, hx1, hx2⟩
        · have hy3 : 3 ≤ v.2.val := by
            by_contra hlt
            have : v.2.val = 1 ∨ v.2.val = 2 := by omega
            rcases this with h1 | h2
            · exact hne1 (Prod.ext (Fin.ext hx0) (Fin.ext h1))
            · exact hne2 (Prod.ext (Fin.ext hx0) (Fin.ext h2))
          by_cases hpar : v.2.val % 2 = 1
          · refine ⟨(v.1, ⟨v.2.val + 1, by omega⟩), ⟨Or.inl ⟨rfl, Or.inl rfl⟩,
                Or.inr (Or.inr ⟨hx0, rfl, Or.inl ⟨rfl, hy3, hpar, by dsimp; omega⟩⟩)⟩, fun w ⟨_, hrem⟩ => ?_⟩
            rcases hrem with ⟨ha, hb, hc | hc⟩ | ⟨ha, _, _⟩ | ⟨_, hb, hc | hc⟩
            · omega
            · omega
            · omega
            · exact Prod.ext hb.symm (Fin.ext (by dsimp; omega))
            · omega
          · refine ⟨(v.1, ⟨v.2.val - 1, by omega⟩), ⟨Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩,
                Or.inr (Or.inr ⟨hx0, rfl, Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, hy2⟩⟩)⟩,
              fun w ⟨_, hrem⟩ => ?_⟩
            rcases hrem with ⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨_, hb, hc | hc⟩
            · omega
            · omega
            · omega
            · exact Prod.ext hb.symm (Fin.ext (by dsimp; omega))
        · by_cases hpar : v.2.val % 2 = 1
          · refine ⟨(v.1, ⟨v.2.val + 1, by omega⟩), ⟨Or.inl ⟨rfl, Or.inl rfl⟩,
                Or.inr (Or.inl ⟨hxn, rfl, Or.inl ⟨rfl, hpar, by dsimp; omega⟩⟩)⟩, fun w ⟨_, hrem⟩ => ?_⟩
            rcases hrem with ⟨ha, _, _⟩ | ⟨_, hb, hc | hc⟩ | ⟨ha, _, _⟩
            · omega
            · exact Prod.ext hb.symm (Fin.ext (by dsimp; omega))
            · omega
            · omega
          · refine ⟨(v.1, ⟨v.2.val - 1, by omega⟩), ⟨Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩,
                Or.inr (Or.inl ⟨hxn, rfl, Or.inr ⟨by dsimp; omega, by dsimp; omega, hy2⟩⟩)⟩,
              fun w ⟨_, hrem⟩ => ?_⟩
            rcases hrem with ⟨ha, _, _⟩ | ⟨_, hb, hc | hc⟩ | ⟨ha, _, _⟩
            · omega
            · omega
            · exact Prod.ext hb.symm (Fin.ext (by dsimp; omega))
            · omega
        · by_cases hpar : v.1.val % 2 = 1
          · refine ⟨(⟨v.1.val + 1, by omega⟩, v.2), ⟨Or.inr ⟨rfl, Or.inl rfl⟩,
                Or.inl ⟨Or.inl hy0, rfl, Or.inl ⟨rfl, hpar, by dsimp; omega⟩⟩⟩, fun w ⟨_, hrem⟩ => ?_⟩
            rcases hrem with ⟨_, hb, hc | hc⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
            · exact Prod.ext (Fin.ext (by dsimp; omega)) hb.symm
            · omega
            · omega
            · omega
          · refine ⟨(⟨v.1.val - 1, by omega⟩, v.2), ⟨Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩,
                Or.inl ⟨Or.inl hy0, rfl, Or.inr ⟨by dsimp; omega, by dsimp; omega, hx2⟩⟩⟩,
              fun w ⟨_, hrem⟩ => ?_⟩
            rcases hrem with ⟨_, hb, hc | hc⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
            · omega
            · exact Prod.ext (Fin.ext (by dsimp; omega)) hb.symm
            · omega
            · omega
        · by_cases hpar : v.1.val % 2 = 1
          · refine ⟨(⟨v.1.val + 1, by omega⟩, v.2), ⟨Or.inr ⟨rfl, Or.inl rfl⟩,
                Or.inl ⟨Or.inr hyn, rfl, Or.inl ⟨rfl, hpar, by dsimp; omega⟩⟩⟩, fun w ⟨_, hrem⟩ => ?_⟩
            rcases hrem with ⟨_, hb, hc | hc⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
            · exact Prod.ext (Fin.ext (by dsimp; omega)) hb.symm
            · omega
            · omega
            · omega
          · refine ⟨(⟨v.1.val - 1, by omega⟩, v.2), ⟨Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩,
                Or.inl ⟨Or.inr hyn, rfl, Or.inr ⟨by dsimp; omega, by dsimp; omega, hx2⟩⟩⟩,
              fun w ⟨_, hrem⟩ => ?_⟩
            rcases hrem with ⟨_, hb, hc | hc⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
            · omega
            · exact Prod.ext (Fin.ext (by dsimp; omega)) hb.symm
            · omega
            · omega
      rcases huniq with ⟨w0, hw0, huniq⟩
      symm
      rw [Finset.sum_eq_single w0]
      · rw [if_pos hw0]
      · intro w _ hne; rw [if_neg]; intro h; exact hne (huniq w h)
      · intro h; exact absurd (Finset.mem_univ w0) h
    · rw [if_neg hcond]
      symm
      apply Finset.sum_eq_zero
      intro w _
      rw [if_neg]
      rintro ⟨_, hrem⟩
      apply hcond
      rcases hrem with ⟨ha, hb, hc | hc⟩ | ⟨ha, hb, hc | hc⟩ | ⟨ha, hb, hc | hc⟩
      · refine ⟨Or.inr ⟨ha, by omega, by omega⟩, ?_, ?_⟩
        · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
        · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
      · refine ⟨Or.inr ⟨ha, by omega, by omega⟩, ?_, ?_⟩
        · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
        · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
      · refine ⟨Or.inl ⟨Or.inr ha, by omega, by omega⟩, ?_, ?_⟩
        · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
        · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
      · refine ⟨Or.inl ⟨Or.inr ha, by omega, by omega⟩, ?_, ?_⟩
        · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
        · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
      · refine ⟨Or.inl ⟨Or.inl ha, by omega, by omega⟩, ?_, ?_⟩
        · intro heq; have := congrArg (fun p => p.2.val) heq; dsimp at this; omega
        · intro heq; have := congrArg (fun p => p.2.val) heq; dsimp at this; omega
      · refine ⟨Or.inl ⟨Or.inl ha, by omega, by omega⟩, ?_, ?_⟩
        · intro heq; have := congrArg (fun p => p.2.val) heq; dsimp at this; omega
        · intro heq; have := congrArg (fun p => p.2.val) heq; dsimp at this; omega
  rw [hval]
  exact hrem_deg

private lemma H_even_connected {n : ℕ} (hn : 4 ≤ n) (v : Fin n × Fin n) :
    (H_even n).Reachable (⟨1, by omega⟩, ⟨1, by omega⟩) v := by
  have h_int : ∀ (x y : Fin n), 1 ≤ x.val → x.val + 1 < n → 1 ≤ y.val → y.val + 1 < n →
      (∀ (x' : Fin n), (x.val + 1 = x'.val ∨ x'.val + 1 = x.val) → 1 ≤ x'.val → x'.val + 1 < n →
        (H_even n).Adj (x, y) (x', y)) ∧
      (∀ (y' : Fin n), (y.val + 1 = y'.val ∨ y'.val + 1 = y.val) → 1 ≤ y'.val → y'.val + 1 < n →
        (H_even n).Adj (x, y) (x, y')) := by
    intro x y hx1 hx2 hy1 hy2
    refine ⟨fun x' hstep _ _ => ⟨Or.inr ⟨rfl, hstep⟩, ?_⟩,
            fun y' hstep _ _ => ⟨Or.inl ⟨rfl, hstep⟩, ?_⟩⟩
    · rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;> dsimp at ha <;> omega
    · rintro (⟨_, hb, hc | hc⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;>
        first | (dsimp at ha; omega) | (have := congrArg Fin.val hb; dsimp at this; omega)
  have hreach_int := grid_reachable_interior h_int (by omega)
  have hr : ∀ (a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a + 1 < n) (hb1 : 1 ≤ b) (hb2 : b + 1 < n),
      (H_even n).Reachable (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨a, by omega⟩, ⟨b, by omega⟩) :=
    fun a b ha1 ha2 hb1 hb2 => hreach_int ⟨a, by omega⟩ ⟨b, by omega⟩ ha1 ha2 hb1 hb2
  have hv1 := v.1.isLt; have hv2 := v.2.isLt
  by_cases hx0 : v.1.val = 0
  · by_cases hy0 : v.2.val = 0
    · have h1 := hr 1 1 (by omega) (by omega) (by omega) (by omega)
      have h2 : (H_even n).Adj (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩) :=
        ⟨Or.inl ⟨rfl, Or.inr rfl⟩, by rintro (⟨_, hb, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;>
          first | (dsimp at ha; omega) | (have := congrArg Fin.val hb; dsimp at this; omega)⟩
      have h3 : (H_even n).Adj (⟨1, by omega⟩, ⟨0, by omega⟩) v :=
        ⟨Or.inr ⟨Fin.ext (by dsimp; omega), Or.inr (by dsimp; omega)⟩, by
          rintro (⟨_, _, hc | hc⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;> dsimp at * <;> omega⟩
      exact (h1.trans h2.reachable).trans h3.reachable
    · by_cases hyn : v.2.val = n - 1
      · have h1 := hr 1 (n - 2) (by omega) (by omega) (by omega) (by omega)
        have h2 : (H_even n).Adj (⟨1, by omega⟩, ⟨n - 2, by omega⟩) (⟨1, by omega⟩, ⟨n - 1, by omega⟩) :=
          ⟨Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, by rintro (⟨_, hb, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;>
            first | (dsimp at ha; omega) | (have := congrArg Fin.val hb; dsimp at this; omega)⟩
        have h3 : (H_even n).Adj (⟨1, by omega⟩, ⟨n - 1, by omega⟩) v :=
          ⟨Or.inr ⟨Fin.ext (by dsimp; omega), Or.inr (by dsimp; omega)⟩, by
            rintro (⟨_, _, hc | hc⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;> dsimp at * <;> omega⟩
        exact (h1.trans h2.reachable).trans h3.reachable
      · have h1 := hr 1 v.2.val (by omega) (by omega) (by omega) (by omega)
        have h2 : (H_even n).Adj (⟨1, by omega⟩, v.2) v :=
          ⟨Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩, by
            rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;> dsimp at ha <;> omega⟩
        exact h1.trans h2.reachable
  · by_cases hxn : v.1.val = n - 1
    · by_cases hy0 : v.2.val = 0
      · have h1 := hr (n - 2) 1 (by omega) (by omega) (by omega) (by omega)
        have h2 : (H_even n).Adj (⟨n - 2, by omega⟩, ⟨1, by omega⟩) (⟨n - 2, by omega⟩, ⟨0, by omega⟩) :=
          ⟨Or.inl ⟨rfl, Or.inr rfl⟩, by rintro (⟨_, hb, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;>
            first | (dsimp at ha; omega) | (have := congrArg Fin.val hb; dsimp at this; omega)⟩
        have h3 : (H_even n).Adj (⟨n - 2, by omega⟩, ⟨0, by omega⟩) v :=
          ⟨Or.inr ⟨Fin.ext (by dsimp; omega), Or.inl (by dsimp; omega)⟩, by
            rintro (⟨_, _, hc | hc⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;> dsimp at * <;> omega⟩
        exact (h1.trans h2.reachable).trans h3.reachable
      · by_cases hyn : v.2.val = n - 1
        · have h1 := hr (n - 2) (n - 2) (by omega) (by omega) (by omega) (by omega)
          have h2 : (H_even n).Adj (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩) (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) :=
            ⟨Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, by rintro (⟨_, hb, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;>
              first | (dsimp at ha; omega) | (have := congrArg Fin.val hb; dsimp at this; omega)⟩
          have h3 : (H_even n).Adj (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) v :=
            ⟨Or.inr ⟨Fin.ext (by dsimp; omega), Or.inl (by dsimp; omega)⟩, by
              rintro (⟨_, _, hc | hc⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;> dsimp at * <;> omega⟩
          exact (h1.trans h2.reachable).trans h3.reachable
        · have h1 := hr (n - 2) v.2.val (by omega) (by omega) (by omega) (by omega)
          have h2 : (H_even n).Adj (⟨n - 2, by omega⟩, v.2) v :=
            ⟨Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩, by
              rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;> dsimp at ha <;> omega⟩
          exact h1.trans h2.reachable
    · by_cases hy0 : v.2.val = 0
      · have h1 := hr v.1.val 1 (by omega) (by omega) (by omega) (by omega)
        have h2 : (H_even n).Adj (v.1, ⟨1, by omega⟩) v :=
          ⟨Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩, by
            rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;> dsimp at ha <;> omega⟩
        exact h1.trans h2.reachable
      · by_cases hyn : v.2.val = n - 1
        · have h1 := hr v.1.val (n - 2) (by omega) (by omega) (by omega) (by omega)
          have h2 : (H_even n).Adj (v.1, ⟨n - 2, by omega⟩) v :=
            ⟨Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, by
              rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩) <;> dsimp at ha <;> omega⟩
          exact h1.trans h2.reachable
        · exact hreach_int v.1 v.2 (by omega) (by omega) (by omega) (by omega)

private lemma exists_trail_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ∃ (u v : Fin n × Fin n) (p : (gridGraph n).Walk u v),
      p.IsTrail ∧ p.length = 2 * n * n - 4 * n + 5 := by
  let u0 : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let v0 : Fin n × Fin n := (⟨0, by omega⟩, ⟨2, by omega⟩)
  have huv : u0 ≠ v0 := by intro h; have := congrArg (fun p => p.2.val) h; dsimp [u0, v0] at this; omega
  have hodd_u0 : Odd ((gridGraph n).degree u0) := by
    rw [gridGraph_odd_iff (by omega)]; exact Or.inl ⟨Or.inl rfl, by dsimp [u0]; omega, by dsimp [u0]; omega⟩
  have hodd_v0 : Odd ((gridGraph n).degree v0) := by
    rw [gridGraph_odd_iff (by omega)]; exact Or.inl ⟨Or.inl rfl, by dsimp [v0]; omega, by dsimp [v0]; omega⟩
  have hdeg : ∀ x, Even ((H_even n).degree x) ↔ (u0 ≠ v0 → x ≠ u0 ∧ x ≠ v0) := by
    intro x
    have h : (H_even n).degree x +
        (if Odd ((gridGraph n).degree x) ∧ x ≠ u0 ∧ x ≠ v0 then 1 else 0) =
        (gridGraph n).degree x := H_even_degree hn heven x
    by_cases hodd : Odd ((gridGraph n).degree x)
    · by_cases hxu : x = u0
      · subst hxu
        rw [if_neg (by simp)] at h
        rw [add_zero] at h
        rw [h]; simp [Nat.not_even_iff_odd.mpr hodd, huv]
      · by_cases hxv : x = v0
        · subst hxv
          rw [if_neg (by simp)] at h
          rw [add_zero] at h
          rw [h]; simp [Nat.not_even_iff_odd.mpr hodd, huv]
        · rw [if_pos ⟨hodd, hxu, hxv⟩] at h
          rcases hodd with ⟨a, ha⟩
          have hev : Even ((H_even n).degree x) := ⟨a, by omega⟩
          simp [hev, hxu, hxv]
    · have hevG : Even ((gridGraph n).degree x) := Nat.not_odd_iff_even.mp hodd
      rw [if_neg (by simp [hodd]), add_zero] at h
      rw [h]
      have hxu : x ≠ u0 := fun hx => hodd (hx ▸ hodd_u0)
      have hxv : x ≠ v0 := fun hx => hodd (hx ▸ hodd_v0)
      simp [hevG, hxu, hxv]
  have hconn : ∀ x, 0 < (H_even n).degree x → (H_even n).Reachable u0 x := fun x _ =>
    (H_even_connected hn u0).symm.trans (H_even_connected hn x)
  obtain ⟨p, hp⟩ := exists_eulerian_trail (H_even n) u0 v0 hdeg hconn
  have hle : H_even n ≤ gridGraph n := fun _ _ h => h.1
  let pG := walkMapLe hle p
  refine ⟨u0, v0, pG, walkMapLe_isTrail hle hp.isTrail, ?_⟩
  rw [walkMapLe_length, ← trail_edgesFinset_card hp.isTrail, hp.edgesFinset_eq]
  have hsum : (∑ x : Fin n × Fin n, (H_even n).degree x) +
      (∑ x : Fin n × Fin n, if Odd ((gridGraph n).degree x) ∧ x ≠ u0 ∧ x ≠ v0 then 1 else 0) =
      4 * n * (n - 1) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x, (H_even n).degree x +
        (if Odd ((gridGraph n).degree x) ∧ x ≠ u0 ∧ x ≠ v0 then 1 else 0) =
        (gridGraph n).degree x := H_even_degree hn heven
    simp_rw [h1]
    exact gridGraph_sum_degrees n
  have hrem : (∑ x : Fin n × Fin n, if Odd ((gridGraph n).degree x) ∧ x ≠ u0 ∧ x ≠ v0 then 1 else 0) =
      4 * (n - 2) - 2 := by
    rw [← Finset.card_filter]
    have hset : (Finset.univ.filter (fun x : Fin n × Fin n => Odd ((gridGraph n).degree x) ∧ x ≠ u0 ∧ x ≠ v0)) =
        (Finset.univ.filter (fun x : Fin n × Fin n => Odd ((gridGraph n).degree x))) \ ({u0, v0} : Finset _) := by
      ext x; simp
    have hsub_uv : ({u0, v0} : Finset (Fin n × Fin n)) ⊆
        Finset.univ.filter (fun x => Odd ((gridGraph n).degree x)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd_u0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd_v0⟩
    rw [hset, Finset.card_sdiff_of_subset hsub_uv, card_odd_gridGraph (by omega), Finset.card_pair huv]
  have h2e := (H_even n).sum_degrees_eq_twice_card_edges
  have hge4 : 4 * n ≤ 2 * n * n := by nlinarith
  have hmul : 4 * n * (n - 1) = 2 * (2 * n * n - 4 * n + 5) + (4 * (n - 2) - 2) := by
    have hge1 : 1 ≤ n := by omega
    have hge2 : 2 ≤ n := by omega
    have hge2' : 2 ≤ 4 * (n - 2) := by omega
    zify [hge1, hge2, hge4, hge2']; ring
  omega

/-! #### Explicit subgraph for odd n = 2*m + 1 >= 3 -/

private def removedOdd (n : ℕ) (u v : Fin n × Fin n) : Prop :=
  ((u.2.val = 0 ∨ u.2.val = n - 1) ∧ u.2 = v.2 ∧
    ((u.1.val + 1 = v.1.val ∧ u.1.val % 2 = 1 ∧ v.1.val + 2 < n) ∨
     (v.1.val + 1 = u.1.val ∧ v.1.val % 2 = 1 ∧ u.1.val + 2 < n))) ∨
  ((u.1.val = 0 ∨ u.1.val = n - 1) ∧ u.1 = v.1 ∧
    ((u.2.val + 1 = v.2.val ∧ 2 ≤ u.2.val ∧ u.2.val % 2 = 0 ∧ v.2.val + 1 < n) ∨
     (v.2.val + 1 = u.2.val ∧ 2 ≤ v.2.val ∧ v.2.val % 2 = 0 ∧ u.2.val + 1 < n))) ∨
  ((u.1.val = n - 2 ∧ u.2.val = 0 ∧ v.1.val = n - 1 ∧ v.2.val = 0) ∨
   (v.1.val = n - 2 ∧ v.2.val = 0 ∧ u.1.val = n - 1 ∧ u.2.val = 0)) ∨
  ((u.1.val = n - 1 ∧ u.2.val = 0 ∧ v.1.val = n - 1 ∧ v.2.val = 1) ∨
   (v.1.val = n - 1 ∧ v.2.val = 0 ∧ u.1.val = n - 1 ∧ u.2.val = 1))

private def H_odd (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj u v := (gridGraph n).Adj u v ∧ ¬ removedOdd n u v
  symm := ⟨fun u v ⟨h1, h2⟩ => ⟨(gridGraph n).symm.symm u v h1, fun h => h2 (by
    rcases h with ⟨ha, hb, hc | hc⟩ | ⟨ha, hb, hc | hc⟩ | (h | h) | (h | h)
    · exact Or.inl ⟨hb ▸ ha, hb.symm, Or.inr hc⟩
    · exact Or.inl ⟨hb ▸ ha, hb.symm, Or.inl hc⟩
    · exact Or.inr (Or.inl ⟨hb ▸ ha, hb.symm, Or.inr hc⟩)
    · exact Or.inr (Or.inl ⟨hb ▸ ha, hb.symm, Or.inl hc⟩)
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h))))⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => (gridGraph n).loopless.irrefl u h⟩

private lemma H_odd_degree {m : ℕ} (hm : 1 ≤ m) (v : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    let n := 2 * m + 1
    (H_odd n).degree v +
      (if v = (⟨n - 1, by omega⟩, ⟨0, by omega⟩) then 2
       else if Odd ((gridGraph n).degree v) ∧
           v ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) ∧
           v ≠ (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
         then 1 else 0) =
      (gridGraph n).degree v := by
  intro n
  have hrem_deg : (H_odd n).degree v +
      (∑ w : Fin n × Fin n, if (gridGraph n).Adj v w ∧ removedOdd n v w then 1 else 0) =
      (gridGraph n).degree v := by
    have hH : (H_odd n).degree v = ∑ w : Fin n × Fin n, if (H_odd n).Adj v w then 1 else 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w; simp [SimpleGraph.mem_neighborFinset]
    have hG : (gridGraph n).degree v = ∑ w : Fin n × Fin n, if (gridGraph n).Adj v w then 1 else 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hH, hG, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : (gridGraph n).Adj v w <;> by_cases h2 : removedOdd n v w <;> simp [H_odd, h1, h2]
  have hval : (if v = (⟨n - 1, by omega⟩, ⟨0, by omega⟩) then (2 : ℕ)
       else if Odd ((gridGraph n).degree v) ∧
           v ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) ∧
           v ≠ (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
         then 1 else 0) =
      ∑ w : Fin n × Fin n, if (gridGraph n).Adj v w ∧ removedOdd n v w then 1 else 0 := by
    have hn : n = 2 * m + 1 := rfl
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    by_cases hcor : v = (⟨n - 1, by omega⟩, ⟨0, by omega⟩)
    · rw [if_pos hcor, hcor]
      let w1 : Fin n × Fin n := (⟨n - 2, by omega⟩, ⟨0, by omega⟩)
      let w2 : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨1, by omega⟩)
      have hw12 : w1 ≠ w2 := by
        intro h; have := congrArg (fun p => p.2.val) h; dsimp [w1, w2] at this; omega
      have hset : (Finset.univ.filter (fun w : Fin n × Fin n =>
          (gridGraph n).Adj (⟨n - 1, by omega⟩, ⟨0, by omega⟩) w ∧
          removedOdd n (⟨n - 1, by omega⟩, ⟨0, by omega⟩) w)) = {w1, w2} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hrem⟩
          rcases hrem with ⟨_, _, hc | hc⟩ | ⟨_, _, hc | hc⟩ | (h | h) | (h | h)
          · dsimp at hc; omega
          · dsimp at hc; omega
          · dsimp at hc; omega
          · dsimp at hc; omega
          · dsimp at h; omega
          · exact Or.inl (Prod.ext (Fin.ext (by dsimp [w1]; omega)) (Fin.ext (by dsimp [w1]; omega)))
          · exact Or.inr (Prod.ext (Fin.ext (by dsimp [w2]; omega)) (Fin.ext (by dsimp [w2]; omega)))
          · dsimp at h; omega
        · rintro (rfl | rfl)
          · exact ⟨Or.inr ⟨rfl, Or.inr (by dsimp [w1]; omega)⟩,
              Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))⟩
          · exact ⟨Or.inl ⟨rfl, Or.inl rfl⟩,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩
      symm
      rw [← Finset.card_filter, hset, Finset.card_pair hw12]
    · rw [if_neg hcor]
      have hodd_v := gridGraph_odd_iff (n := n) (by omega) v
      simp only [hodd_v]
      by_cases hcond :
          (((v.1.val = 0 ∨ v.1.val = n - 1) ∧ 0 < v.2.val ∧ v.2.val + 1 < n) ∨
           ((v.2.val = 0 ∨ v.2.val = n - 1) ∧ 0 < v.1.val ∧ v.1.val + 1 < n)) ∧
          v ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) ∧
          v ≠ (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
      · rw [if_pos hcond]
        have huniq : ∃ w0 : Fin n × Fin n,
            ((gridGraph n).Adj v w0 ∧ removedOdd n v w0) ∧
            ∀ w, (gridGraph n).Adj v w ∧ removedOdd n v w → w = w0 := by
          rcases hcond with ⟨hbd, hne1, hne2⟩
          rcases hbd with ⟨hx0 | hxn, hy1, hy2⟩ | ⟨hy0 | hyn, hx1, hx2⟩
          · have hy2' : 2 ≤ v.2.val := by
              by_contra hlt
              exact hne1 (Prod.ext (Fin.ext hx0) (Fin.ext (by dsimp; omega)))
            by_cases hpar : v.2.val % 2 = 0
            · refine ⟨(v.1, ⟨v.2.val + 1, by omega⟩), ⟨Or.inl ⟨rfl, Or.inl rfl⟩,
                  Or.inr (Or.inl ⟨Or.inl hx0, rfl, Or.inl ⟨rfl, hy2', hpar, by dsimp; omega⟩⟩)⟩,
                fun w ⟨_, hrem⟩ => ?_⟩
              rcases hrem with ⟨ha, _, _⟩ | ⟨_, hb, hc | hc⟩ | (h | h) | (h | h)
              · omega
              · exact Prod.ext hb.symm (Fin.ext (by dsimp; omega))
              · omega
              · omega
              · omega
              · omega
              · omega
            · refine ⟨(v.1, ⟨v.2.val - 1, by omega⟩), ⟨Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩,
                  Or.inr (Or.inl ⟨Or.inl hx0, rfl, Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, hy2⟩⟩)⟩,
                fun w ⟨_, hrem⟩ => ?_⟩
              rcases hrem with ⟨ha, _, _⟩ | ⟨_, hb, hc | hc⟩ | (h | h) | (h | h)
              · omega
              · omega
              · exact Prod.ext hb.symm (Fin.ext (by dsimp; omega))
              · omega
              · omega
              · omega
              · omega
          · by_cases hy_eq1 : v.2.val = 1
            · refine ⟨(⟨n - 1, by omega⟩, ⟨0, by omega⟩),
                ⟨Or.inl ⟨Fin.ext (by dsimp; omega), Or.inr (by dsimp; omega)⟩,
                 Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hxn, hy_eq1⟩)))⟩,
                fun w ⟨_, hrem⟩ => ?_⟩
              rcases hrem with ⟨ha, _, _⟩ | ⟨_, _, hc | hc⟩ | (h | h) | (h | h)
              · omega
              · omega
              · omega
              · omega
              · omega
              · omega
              · exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
            · have hy2' : 2 ≤ v.2.val := by omega
              by_cases hpar : v.2.val % 2 = 0
              · refine ⟨(v.1, ⟨v.2.val + 1, by omega⟩), ⟨Or.inl ⟨rfl, Or.inl rfl⟩,
                    Or.inr (Or.inl ⟨Or.inr hxn, rfl, Or.inl ⟨rfl, hy2', hpar, by dsimp; omega⟩⟩)⟩,
                  fun w ⟨_, hrem⟩ => ?_⟩
                rcases hrem with ⟨ha, _, _⟩ | ⟨_, hb, hc | hc⟩ | (h | h) | (h | h)
                · omega
                · exact Prod.ext hb.symm (Fin.ext (by dsimp; omega))
                · omega
                · omega
                · omega
                · omega
                · omega
              · refine ⟨(v.1, ⟨v.2.val - 1, by omega⟩), ⟨Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩,
                    Or.inr (Or.inl ⟨Or.inr hxn, rfl, Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, hy2⟩⟩)⟩,
                  fun w ⟨_, hrem⟩ => ?_⟩
                rcases hrem with ⟨ha, _, _⟩ | ⟨_, hb, hc | hc⟩ | (h | h) | (h | h)
                · omega
                · omega
                · exact Prod.ext hb.symm (Fin.ext (by dsimp; omega))
                · omega
                · omega
                · omega
                · omega
          · by_cases hx_last : v.1.val = n - 2
            · refine ⟨(⟨n - 1, by omega⟩, ⟨0, by omega⟩),
                ⟨Or.inr ⟨Fin.ext (by dsimp; omega), Or.inl (by dsimp; omega)⟩,
                 Or.inr (Or.inr (Or.inl (Or.inl ⟨hx_last, hy0, rfl, rfl⟩)))⟩,
                fun w ⟨_, hrem⟩ => ?_⟩
              rcases hrem with ⟨_, _, hc | hc⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)
              · omega
              · omega
              · omega
              · exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
              · omega
              · omega
              · omega
            · by_cases hpar : v.1.val % 2 = 1
              · refine ⟨(⟨v.1.val + 1, by omega⟩, v.2), ⟨Or.inr ⟨rfl, Or.inl rfl⟩,
                    Or.inl ⟨Or.inl hy0, rfl, Or.inl ⟨rfl, hpar, by dsimp; omega⟩⟩⟩,
                  fun w ⟨_, hrem⟩ => ?_⟩
                rcases hrem with ⟨_, hb, hc | hc⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)
                · exact Prod.ext (Fin.ext (by dsimp; omega)) hb.symm
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
              · refine ⟨(⟨v.1.val - 1, by omega⟩, v.2), ⟨Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩,
                    Or.inl ⟨Or.inl hy0, rfl, Or.inr ⟨by dsimp; omega, by dsimp; omega, by omega⟩⟩⟩,
                  fun w ⟨_, hrem⟩ => ?_⟩
                rcases hrem with ⟨_, hb, hc | hc⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)
                · omega
                · exact Prod.ext (Fin.ext (by dsimp; omega)) hb.symm
                · omega
                · omega
                · omega
                · omega
                · omega
          · have hx_lt : v.1.val + 2 < n := by
              by_contra hge
              exact hne2 (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
            by_cases hpar : v.1.val % 2 = 1
            · refine ⟨(⟨v.1.val + 1, by omega⟩, v.2), ⟨Or.inr ⟨rfl, Or.inl rfl⟩,
                  Or.inl ⟨Or.inr hyn, rfl, Or.inl ⟨rfl, hpar, by dsimp; omega⟩⟩⟩,
                fun w ⟨_, hrem⟩ => ?_⟩
              rcases hrem with ⟨_, hb, hc | hc⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)
              · exact Prod.ext (Fin.ext (by dsimp; omega)) hb.symm
              · omega
              · omega
              · omega
              · omega
              · omega
              · omega
            · refine ⟨(⟨v.1.val - 1, by omega⟩, v.2), ⟨Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩,
                  Or.inl ⟨Or.inr hyn, rfl, Or.inr ⟨by dsimp; omega, by dsimp; omega, hx_lt⟩⟩⟩,
                fun w ⟨_, hrem⟩ => ?_⟩
              rcases hrem with ⟨_, hb, hc | hc⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)
              · omega
              · exact Prod.ext (Fin.ext (by dsimp; omega)) hb.symm
              · omega
              · omega
              · omega
              · omega
              · omega
        rcases huniq with ⟨w0, hw0, huniq⟩
        symm
        rw [Finset.sum_eq_single w0]
        · rw [if_pos hw0]
        · intro w _ hne; rw [if_neg]; intro h; exact hne (huniq w h)
        · intro h; exact absurd (Finset.mem_univ w0) h
      · rw [if_neg hcond]
        symm
        apply Finset.sum_eq_zero
        intro w _
        rw [if_neg]
        rintro ⟨_, hrem⟩
        rcases hrem with ⟨ha, hb, hc | hc⟩ | ⟨ha, hb, hc | hc⟩ | (h | h) | (h | h)
        · apply hcond; refine ⟨Or.inr ⟨ha, by omega, by omega⟩, ?_, ?_⟩
          · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
          · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
        · apply hcond; refine ⟨Or.inr ⟨ha, by omega, by omega⟩, ?_, ?_⟩
          · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
          · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
        · apply hcond; refine ⟨Or.inl ⟨ha, by omega, by omega⟩, ?_, ?_⟩
          · intro heq; have := congrArg (fun p => p.2.val) heq; dsimp at this; omega
          · intro heq; have := congrArg (fun p => p.2.val) heq; dsimp at this; omega
        · apply hcond; refine ⟨Or.inl ⟨ha, by omega, by omega⟩, ?_, ?_⟩
          · intro heq; have := congrArg (fun p => p.2.val) heq; dsimp at this; omega
          · intro heq; have := congrArg (fun p => p.2.val) heq; dsimp at this; omega
        · apply hcond; refine ⟨Or.inr ⟨Or.inl h.2.1, by omega, by omega⟩, ?_, ?_⟩
          · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
          · intro heq; have := congrArg (fun p => p.2.val) heq; dsimp at this; omega
        · exact hcor (Prod.ext (Fin.ext h.2.2.1) (Fin.ext h.2.2.2))
        · exact hcor (Prod.ext (Fin.ext h.1) (Fin.ext h.2.1))
        · apply hcond; refine ⟨Or.inl ⟨Or.inr h.2.2.1, by omega, by omega⟩, ?_, ?_⟩
          · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
          · intro heq; have := congrArg (fun p => p.1.val) heq; dsimp at this; omega
  rw [hval]
  exact hrem_deg

private lemma H_odd_connected {m : ℕ} (hm : 1 ≤ m) (v : Fin (2 * m + 1) × Fin (2 * m + 1))
    (hv : v ≠ (⟨2 * m, by omega⟩, ⟨0, by omega⟩)) :
    (H_odd (2 * m + 1)).Reachable (⟨1, by omega⟩, ⟨1, by omega⟩) v := by
  let n := 2 * m + 1
  have hn : n = 2 * m + 1 := rfl
  have h_int : ∀ (x y : Fin n), 1 ≤ x.val → x.val + 1 < n → 1 ≤ y.val → y.val + 1 < n →
      (∀ (x' : Fin n), (x.val + 1 = x'.val ∨ x'.val + 1 = x.val) → 1 ≤ x'.val → x'.val + 1 < n →
        (H_odd n).Adj (x, y) (x', y)) ∧
      (∀ (y' : Fin n), (y.val + 1 = y'.val ∨ y'.val + 1 = y.val) → 1 ≤ y'.val → y'.val + 1 < n →
        (H_odd n).Adj (x, y) (x, y')) := by
    intro x y hx1 hx2 hy1 hy2
    refine ⟨fun x' hstep _ _ => ⟨Or.inr ⟨rfl, hstep⟩, ?_⟩,
            fun y' hstep _ _ => ⟨Or.inl ⟨rfl, hstep⟩, ?_⟩⟩
    · rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)) <;> dsimp at * <;> omega
    · rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)) <;> dsimp at * <;> omega
  have hreach_int := grid_reachable_interior h_int (by omega)
  have hr : ∀ (a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a + 1 < n) (hb1 : 1 ≤ b) (hb2 : b + 1 < n),
      (H_odd n).Reachable (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨a, by omega⟩, ⟨b, by omega⟩) :=
    fun a b ha1 ha2 hb1 hb2 => hreach_int ⟨a, by omega⟩ ⟨b, by omega⟩ ha1 ha2 hb1 hb2
  have hv1 := v.1.isLt; have hv2 := v.2.isLt
  by_cases hx0 : v.1.val = 0
  · by_cases hy0 : v.2.val = 0
    · have h1 := hr 1 1 (by omega) (by omega) (by omega) (by omega)
      have h2 : (H_odd n).Adj (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩) :=
        ⟨Or.inl ⟨rfl, Or.inr rfl⟩, by
          rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)) <;> dsimp at * <;> omega⟩
      have h3 : (H_odd n).Adj (⟨1, by omega⟩, ⟨0, by omega⟩) v :=
        ⟨Or.inr ⟨Fin.ext (by dsimp; omega), Or.inr (by dsimp; omega)⟩, by
          rintro (⟨_, _, hc | hc⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)) <;> dsimp at * <;> omega⟩
      exact (h1.trans h2.reachable).trans h3.reachable
    · by_cases hyn : v.2.val = n - 1
      · have h1 := hr 1 (n - 2) (by omega) (by omega) (by omega) (by omega)
        have h2 : (H_odd n).Adj (⟨1, by omega⟩, ⟨n - 2, by omega⟩) (⟨1, by omega⟩, ⟨n - 1, by omega⟩) :=
          ⟨Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, by
            rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)) <;> dsimp at * <;> omega⟩
        have h3 : (H_odd n).Adj (⟨1, by omega⟩, ⟨n - 1, by omega⟩) v :=
          ⟨Or.inr ⟨Fin.ext (by dsimp; omega), Or.inr (by dsimp; omega)⟩, by
            rintro (⟨_, _, hc | hc⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)) <;> dsimp at * <;> omega⟩
        exact (h1.trans h2.reachable).trans h3.reachable
      · have h1 := hr 1 v.2.val (by omega) (by omega) (by omega) (by omega)
        have h2 : (H_odd n).Adj (⟨1, by omega⟩, v.2) v :=
          ⟨Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩, by
            rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)) <;> dsimp at * <;> omega⟩
        exact h1.trans h2.reachable
  · by_cases hxn : v.1.val = n - 1
    · by_cases hy0 : v.2.val = 0
      · exfalso; exact hv (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
      · by_cases hyn : v.2.val = n - 1
        · have h1 := hr (n - 2) (n - 2) (by omega) (by omega) (by omega) (by omega)
          have h2 : (H_odd n).Adj (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩) (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) :=
            ⟨Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, by
              rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)) <;> dsimp at * <;> omega⟩
          have h3 : (H_odd n).Adj (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) v :=
            ⟨Or.inr ⟨Fin.ext (by dsimp; omega), Or.inl (by dsimp; omega)⟩, by
              rintro (⟨_, _, hc | hc⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)) <;> dsimp at * <;> omega⟩
          exact (h1.trans h2.reachable).trans h3.reachable
        · have h1 := hr (n - 2) v.2.val (by omega) (by omega) (by omega) (by omega)
          have h2 : (H_odd n).Adj (⟨n - 2, by omega⟩, v.2) v :=
            ⟨Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩, by
              rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)) <;> dsimp at * <;> omega⟩
          exact h1.trans h2.reachable
    · by_cases hy0 : v.2.val = 0
      · have h1 := hr v.1.val 1 (by omega) (by omega) (by omega) (by omega)
        have h2 : (H_odd n).Adj (v.1, ⟨1, by omega⟩) v :=
          ⟨Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩, by
            rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)) <;> dsimp at * <;> omega⟩
        exact h1.trans h2.reachable
      · by_cases hyn : v.2.val = n - 1
        · have h1 := hr v.1.val (n - 2) (by omega) (by omega) (by omega) (by omega)
          have h2 : (H_odd n).Adj (v.1, ⟨n - 2, by omega⟩) v :=
            ⟨Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, by
              rintro (⟨ha, _, _⟩ | ⟨ha, _, _⟩ | (h | h) | (h | h)) <;> dsimp at * <;> omega⟩
          exact h1.trans h2.reachable
        · exact hreach_int v.1 v.2 (by omega) (by omega) (by omega) (by omega)

private lemma exists_trail_odd {m : ℕ} (hm : 1 ≤ m) :
    let n := 2 * m + 1
    ∃ (u v : Fin n × Fin n) (p : (gridGraph n).Walk u v),
      p.IsTrail ∧ p.length = 2 * n * n - 4 * n + 4 := by
  intro n
  have hn : n = 2 * m + 1 := rfl
  let u0 : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let v0 : Fin n × Fin n := (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
  let cor : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨0, by omega⟩)
  have huv : u0 ≠ v0 := by intro h; have := congrArg (fun p => p.1.val) h; dsimp [u0, v0] at this; omega
  have hcor_u0 : u0 ≠ cor := by intro h; have := congrArg (fun p => p.1.val) h; dsimp [u0, cor] at this; omega
  have hcor_v0 : v0 ≠ cor := by intro h; have := congrArg (fun p => p.1.val) h; dsimp [v0, cor] at this; omega
  have hdeg_cor : (H_odd n).degree cor = 0 := by
    have h : (H_odd n).degree cor +
        (if cor = cor then 2
         else if Odd ((gridGraph n).degree cor) ∧ cor ≠ u0 ∧ cor ≠ v0 then 1 else 0) =
        (gridGraph n).degree cor := H_odd_degree hm cor
    rw [if_pos rfl] at h
    have hG : (gridGraph n).degree cor = 2 := by
      rw [gridGraph_degree]; dsimp [cor]; split_ifs <;> omega
    omega
  have hodd_u0 : Odd ((gridGraph n).degree u0) := by
    rw [gridGraph_odd_iff (by omega)]; exact Or.inl ⟨Or.inl rfl, by dsimp [u0]; omega, by dsimp [u0]; omega⟩
  have hodd_v0 : Odd ((gridGraph n).degree v0) := by
    rw [gridGraph_odd_iff (by omega)]; exact Or.inr ⟨Or.inr rfl, by dsimp [v0]; omega, by dsimp [v0]; omega⟩
  have hdeg : ∀ x, Even ((H_odd n).degree x) ↔ (u0 ≠ v0 → x ≠ u0 ∧ x ≠ v0) := by
    intro x
    have h : (H_odd n).degree x +
        (if x = cor then 2
         else if Odd ((gridGraph n).degree x) ∧ x ≠ u0 ∧ x ≠ v0 then 1 else 0) =
        (gridGraph n).degree x := H_odd_degree hm x
    by_cases hxc : x = cor
    · subst hxc
      rw [hdeg_cor]
      simp [hcor_u0.symm, hcor_v0.symm]
    · rw [if_neg hxc] at h
      by_cases hodd : Odd ((gridGraph n).degree x)
      · by_cases hxu : x = u0
        · subst hxu
          rw [if_neg (by simp), add_zero] at h
          rw [h]; simp [Nat.not_even_iff_odd.mpr hodd, huv]
        · by_cases hxv : x = v0
          · subst hxv
            rw [if_neg (by simp), add_zero] at h
            rw [h]; simp [Nat.not_even_iff_odd.mpr hodd, huv]
          · rw [if_pos ⟨hodd, hxu, hxv⟩] at h
            rcases hodd with ⟨a, ha⟩
            have hev : Even ((H_odd n).degree x) := ⟨a, by omega⟩
            simp [hev, hxu, hxv]
      · have hevG : Even ((gridGraph n).degree x) := Nat.not_odd_iff_even.mp hodd
        rw [if_neg (by simp [hodd]), add_zero] at h
        rw [h]
        have hxu : x ≠ u0 := fun hx => hodd (hx ▸ hodd_u0)
        have hxv : x ≠ v0 := fun hx => hodd (hx ▸ hodd_v0)
        simp [hevG, hxu, hxv]
  have hconn : ∀ x, 0 < (H_odd n).degree x → (H_odd n).Reachable u0 x := by
    intro x hx
    have hxc : x ≠ cor := fun h => by rw [h, hdeg_cor] at hx; omega
    exact (H_odd_connected hm u0 hcor_u0).symm.trans (H_odd_connected hm x hxc)
  obtain ⟨p, hp⟩ := exists_eulerian_trail (H_odd n) u0 v0 hdeg hconn
  have hle : H_odd n ≤ gridGraph n := fun _ _ h => h.1
  let pG := walkMapLe hle p
  refine ⟨u0, v0, pG, walkMapLe_isTrail hle hp.isTrail, ?_⟩
  rw [walkMapLe_length, ← trail_edgesFinset_card hp.isTrail, hp.edgesFinset_eq]
  have hsum : (∑ x : Fin n × Fin n, (H_odd n).degree x) +
      (∑ x : Fin n × Fin n,
        if x = cor then 2
        else if Odd ((gridGraph n).degree x) ∧ x ≠ u0 ∧ x ≠ v0 then 1 else 0) =
      4 * n * (n - 1) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x, (H_odd n).degree x +
        (if x = cor then 2
         else if Odd ((gridGraph n).degree x) ∧ x ≠ u0 ∧ x ≠ v0 then 1 else 0) =
        (gridGraph n).degree x := H_odd_degree hm
    simp_rw [h1]
    exact gridGraph_sum_degrees n
  have hnot_odd_cor : ¬ Odd ((gridGraph n).degree cor) := by
    rw [gridGraph_degree]; dsimp [cor]; split_ifs <;> simp <;> omega
  have hrem_split : ∀ x : Fin n × Fin n,
      (if x = cor then (2 : ℕ)
       else if Odd ((gridGraph n).degree x) ∧ x ≠ u0 ∧ x ≠ v0 then 1 else 0) =
      (if x = cor then 2 else 0) +
      (if Odd ((gridGraph n).degree x) ∧ x ≠ u0 ∧ x ≠ v0 then 1 else 0) := by
    intro x
    by_cases hxc : x = cor
    · subst hxc; simp [hnot_odd_cor]
    · simp [hxc]
  simp_rw [hrem_split, Finset.sum_add_distrib] at hsum
  have hcor_sum : (∑ x : Fin n × Fin n, if x = cor then (2 : ℕ) else 0) = 2 := by
    rw [Finset.sum_eq_single cor]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ cor) h
  have hrem : (∑ x : Fin n × Fin n, if Odd ((gridGraph n).degree x) ∧ x ≠ u0 ∧ x ≠ v0 then 1 else 0) =
      4 * (n - 2) - 2 := by
    rw [← Finset.card_filter]
    have hset : (Finset.univ.filter (fun x : Fin n × Fin n => Odd ((gridGraph n).degree x) ∧ x ≠ u0 ∧ x ≠ v0)) =
        (Finset.univ.filter (fun x : Fin n × Fin n => Odd ((gridGraph n).degree x))) \ ({u0, v0} : Finset _) := by
      ext x; simp
    have hsub_uv : ({u0, v0} : Finset (Fin n × Fin n)) ⊆
        Finset.univ.filter (fun x => Odd ((gridGraph n).degree x)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd_u0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd_v0⟩
    rw [hset, Finset.card_sdiff_of_subset hsub_uv, card_odd_gridGraph (by omega), Finset.card_pair huv]
  have h2e := (H_odd n).sum_degrees_eq_twice_card_edges
  have hge4 : 4 * n ≤ 2 * n * n := by nlinarith
  have hmul : 4 * n * (n - 1) = 2 * (2 * n * n - 4 * n + 4) + (2 + (4 * (n - 2) - 2)) := by
    have hge1 : 1 ≤ n := by omega
    have hge2 : 2 ≤ n := by omega
    have hge2' : 2 ≤ 4 * (n - 2) := by omega
    zify [hge1, hge2, hge4, hge2']; ring
  omega

/-! ### Part 5: Exact values of maxTrailLength and a049486, recurrence, and g.f. -/

private lemma maxTrailLength_eq {n k : ℕ}
    (hupper : ∀ (u v : Fin n × Fin n) (p : (gridGraph n).Walk u v), p.IsTrail → p.length ≤ k)
    (hlower : ∃ (u v : Fin n × Fin n) (p : (gridGraph n).Walk u v), p.IsTrail ∧ p.length = k) :
    maxTrailLength n = k := by
  unfold maxTrailLength
  apply le_antisymm
  · apply csSup_le
    · exact ⟨k, hlower⟩
    · rintro m ⟨u, v, p, hp, rfl⟩
      exact hupper u v p hp
  · apply le_csSup
    · refine ⟨k, ?_⟩
      rintro m ⟨u, v, p, hp, rfl⟩
      exact hupper u v p hp
    · exact hlower

private lemma a049486_zero : a049486 0 = 0 := by simp [a049486]
private lemma a049486_one : a049486 1 = 1 := by simp [a049486]
private lemma a049486_two : a049486 2 = 4 := by
  simp only [a049486, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  exact maxTrailLength_eq (fun _ _ _ hp => trail_length_le_two hp) exists_trail_two

private lemma a049486_closed_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    a049486 n = 2 * n * n - 4 * n + 5 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  simp only [a049486, hn0, hn1, ↓reduceIte]
  exact maxTrailLength_eq (fun _ _ _ hp => trail_length_le_even hn heven hp) (exists_trail_even hn heven)

private lemma a049486_closed_odd {m : ℕ} (hm : 1 ≤ m) :
    a049486 (2 * m + 1) = 2 * (2 * m + 1) * (2 * m + 1) - 4 * (2 * m + 1) + 4 := by
  have hn0 : 2 * m + 1 ≠ 0 := by omega
  have hn1 : 2 * m + 1 ≠ 1 := by omega
  simp only [a049486, hn0, hn1, ↓reduceIte]
  exact maxTrailLength_eq (fun _ _ _ hp => trail_length_le_odd hm hp) (exists_trail_odd hm)

private lemma a049486_formula (n : ℕ) (hn : 2 < n) :
    (a049486 n : ℤ) = (9 + (-1 : ℤ) ^ n - 8 * (n : ℤ) + 4 * (n : ℤ) ^ 2) / 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨m, rfl⟩
  · have hk : 2 ≤ k := by omega
    rw [a049486_closed_even (by omega) ⟨k, rfl⟩]
    have hpow : (-1 : ℤ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hpow]
    have hge : 4 * (k + k) ≤ 2 * (k + k) * (k + k) := by nlinarith
    zify [hge]
    have hnum : (9 + 1 - 8 * ((k : ℤ) + k) + 4 * ((k : ℤ) + k) ^ 2) =
        2 * (2 * ((k : ℤ) + k) * ((k : ℤ) + k) - 4 * ((k : ℤ) + k) + 5) := by ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  · have hm : 1 ≤ m := by omega
    rw [a049486_closed_odd hm]
    have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hpow]
    have hge : 4 * (2 * m + 1) ≤ 2 * (2 * m + 1) * (2 * m + 1) := by nlinarith
    zify [hge]
    have hnum : (9 + -1 - 8 * (2 * (m : ℤ) + 1) + 4 * (2 * (m : ℤ) + 1) ^ 2) =
        2 * (2 * (2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 1) - 4 * (2 * (m : ℤ) + 1) + 4) := by ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]

private lemma a049486_recurrence (n : ℕ) (hn : 6 < n) :
    (a049486 n : ℤ) =
      2 * (a049486 (n - 1) : ℤ) - 2 * (a049486 (n - 3) : ℤ) + (a049486 (n - 4) : ℤ) := by
  rw [a049486_formula n (by omega), a049486_formula (n - 1) (by omega),
      a049486_formula (n - 3) (by omega), a049486_formula (n - 4) (by omega)]
  have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have h3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have h4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨m, rfl⟩
  · have hp0 : (-1 : ℤ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have hp1 : (-1 : ℤ) ^ (k + k - 1) = -1 := by
      have : k + k - 1 = 2 * (k - 1) + 1 := by omega
      rw [this, pow_succ, pow_mul]; norm_num
    have hp3 : (-1 : ℤ) ^ (k + k - 3) = -1 := by
      have : k + k - 3 = 2 * (k - 2) + 1 := by omega
      rw [this, pow_succ, pow_mul]; norm_num
    have hp4 : (-1 : ℤ) ^ (k + k - 4) = 1 := by
      have : k + k - 4 = 2 * (k - 2) := by omega
      rw [this, pow_mul]; norm_num
    rw [hp0, hp1, hp3, hp4, h1, h3, h4]
    have hnum0 : (9 + 1 - 8 * ((k + k : ℕ) : ℤ) + 4 * ((k + k : ℕ) : ℤ) ^ 2) =
        2 * (5 - 4 * ((k + k : ℕ) : ℤ) + 2 * ((k + k : ℕ) : ℤ) ^ 2) := by ring
    have hnum1 : (9 + -1 - 8 * (((k + k : ℕ) : ℤ) - 1) + 4 * (((k + k : ℕ) : ℤ) - 1) ^ 2) =
        2 * (4 - 4 * (((k + k : ℕ) : ℤ) - 1) + 2 * (((k + k : ℕ) : ℤ) - 1) ^ 2) := by ring
    have hnum3 : (9 + -1 - 8 * (((k + k : ℕ) : ℤ) - 3) + 4 * (((k + k : ℕ) : ℤ) - 3) ^ 2) =
        2 * (4 - 4 * (((k + k : ℕ) : ℤ) - 3) + 2 * (((k + k : ℕ) : ℤ) - 3) ^ 2) := by ring
    have hnum4 : (9 + 1 - 8 * (((k + k : ℕ) : ℤ) - 4) + 4 * (((k + k : ℕ) : ℤ) - 4) ^ 2) =
        2 * (5 - 4 * (((k + k : ℕ) : ℤ) - 4) + 2 * (((k + k : ℕ) : ℤ) - 4) ^ 2) := by ring
    rw [hnum0, hnum1, hnum3, hnum4]
    simp only [Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    ring
  · have hp0 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hp1 : (-1 : ℤ) ^ (2 * m + 1 - 1) = 1 := by
      have : 2 * m + 1 - 1 = 2 * m := by omega
      rw [this, pow_mul]; norm_num
    have hp3 : (-1 : ℤ) ^ (2 * m + 1 - 3) = 1 := by
      have : 2 * m + 1 - 3 = 2 * (m - 1) := by omega
      rw [this, pow_mul]; norm_num
    have hp4 : (-1 : ℤ) ^ (2 * m + 1 - 4) = -1 := by
      have : 2 * m + 1 - 4 = 2 * (m - 2) + 1 := by omega
      rw [this, pow_succ, pow_mul]; norm_num
    rw [hp0, hp1, hp3, hp4, h1, h3, h4]
    have hnum0 : (9 + -1 - 8 * ((2 * m + 1 : ℕ) : ℤ) + 4 * ((2 * m + 1 : ℕ) : ℤ) ^ 2) =
        2 * (4 - 4 * ((2 * m + 1 : ℕ) : ℤ) + 2 * ((2 * m + 1 : ℕ) : ℤ) ^ 2) := by ring
    have hnum1 : (9 + 1 - 8 * (((2 * m + 1 : ℕ) : ℤ) - 1) + 4 * (((2 * m + 1 : ℕ) : ℤ) - 1) ^ 2) =
        2 * (5 - 4 * (((2 * m + 1 : ℕ) : ℤ) - 1) + 2 * (((2 * m + 1 : ℕ) : ℤ) - 1) ^ 2) := by ring
    have hnum3 : (9 + 1 - 8 * (((2 * m + 1 : ℕ) : ℤ) - 3) + 4 * (((2 * m + 1 : ℕ) : ℤ) - 3) ^ 2) =
        2 * (5 - 4 * (((2 * m + 1 : ℕ) : ℤ) - 3) + 2 * (((2 * m + 1 : ℕ) : ℤ) - 3) ^ 2) := by ring
    have hnum4 : (9 + -1 - 8 * (((2 * m + 1 : ℕ) : ℤ) - 4) + 4 * (((2 * m + 1 : ℕ) : ℤ) - 4) ^ 2) =
        2 * (4 - 4 * (((2 * m + 1 : ℕ) : ℤ) - 4) + 2 * (((2 * m + 1 : ℕ) : ℤ) - 4) ^ 2) := by ring
    rw [hnum0, hnum1, hnum3, hnum4]
    simp only [Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    ring

private lemma a049486_gf :
    PowerSeries.mk (fun n => (a049486 n : ℤ)) *
      (((PowerSeries.X : PowerSeries ℤ) - 1) ^ 3 * (PowerSeries.X + 1)) =
    -(PowerSeries.X : PowerSeries ℤ) *
      (PowerSeries.X ^ 5 - PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 3 +
        2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X + 1) := by
  let A : PowerSeries ℤ := PowerSeries.mk (fun n => (a049486 n : ℤ))
  have hden : ((PowerSeries.X : PowerSeries ℤ) - 1) ^ 3 * (PowerSeries.X + 1) =
      PowerSeries.X ^ 4 - 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X - 1 := by ring
  have hnum : -(PowerSeries.X : PowerSeries ℤ) *
      (PowerSeries.X ^ 5 - PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 3 +
        2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X + 1) =
      -PowerSeries.X ^ 6 + PowerSeries.X ^ 5 - (3 : ℤ) • PowerSeries.X ^ 4 -
        (2 : ℤ) • PowerSeries.X ^ 3 - (2 : ℤ) • PowerSeries.X ^ 2 - PowerSeries.X := by
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    ring
  change A * _ = _
  rw [hden, hnum]
  have ha0 : (a049486 0 : ℤ) = 0 := by simp [a049486_zero]
  have ha1 : (a049486 1 : ℤ) = 1 := by simp [a049486_one]
  have ha2 : (a049486 2 : ℤ) = 4 := by simp [a049486_two]
  have ha3 : (a049486 3 : ℤ) = 10 := by rw [a049486_formula 3 (by omega)]; norm_num
  have ha4 : (a049486 4 : ℤ) = 21 := by rw [a049486_formula 4 (by omega)]; norm_num
  have ha5 : (a049486 5 : ℤ) = 34 := by rw [a049486_formula 5 (by omega)]; norm_num
  have ha6 : (a049486 6 : ℤ) = 53 := by rw [a049486_formula 6 (by omega)]; norm_num
  have hmul : A * (PowerSeries.X ^ 4 - 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X - 1) =
      PowerSeries.X ^ 4 * A - (2 : ℤ) • (PowerSeries.X ^ 3 * A) +
        (2 : ℤ) • (PowerSeries.X ^ 1 * A) - A := by
    simp only [zsmul_eq_mul, Int.cast_ofNat, pow_one]
    ring
  rw [hmul]
  ext k
  have hcoeffA : ∀ m, (PowerSeries.coeff m) A = (a049486 m : ℤ) := fun m => PowerSeries.coeff_mk m _
  simp only [map_sub, map_add, map_neg, map_zsmul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X, hcoeffA, smul_eq_mul]
  by_cases hk : 6 < k
  · have hk1 : 1 ≤ k := by omega
    have hk3 : 3 ≤ k := by omega
    have hk4 : 4 ≤ k := by omega
    have hrec := a049486_recurrence k hk
    have hne : k ≠ 6 ∧ k ≠ 5 ∧ k ≠ 4 ∧ k ≠ 3 ∧ k ≠ 2 ∧ k ≠ 1 := by omega
    simp only [hk4, hk3, hk1, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
      hne.2.2.2.2.2, ↓reduceIte]
    omega
  · interval_cases k <;> simp [ha0, ha1, ha2, ha3, ha4, ha5, ha6]

end A049486Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a049486.main :=
  ⟨A049486Proof.a049486_formula, A049486Proof.a049486_recurrence, A049486Proof.a049486_gf⟩
