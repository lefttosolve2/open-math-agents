import OMAReductions.R_Erdos60_erdos_60_R1_H2_R1

/-!
# Double-Counting Proof of `2 * P ≤ 2 * U + T` (`Erdos60.erdos_60.R1.H2.R1.H1`)

Grouping length-2 paths and oriented 4-cycles by opposite endpoints `(x, z) ∈ univ.offDiag`
with `m = #(N(x) ∩ N(z))` common neighbors gives `P = ∑ m`, `U = ∑ [0 < m]`, and
`T = ∑ (m * m - m)`. Pointwise `2 * m ≤ 2 * [0 < m] + (m * m - m)` for all `m : ℕ`.
-/

open Finset SimpleGraph
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos60_erdos_60_R1_H2_R1.H1 := by
  intro n G _
  dsimp only
  let C : Fin n × Fin n → Finset (Fin n) := fun p => G.neighborFinset p.1 ∩ G.neighborFinset p.2
  let D : Finset (Fin n × Fin n) := (univ : Finset (Fin n)).offDiag
  have hP : ∑ y : Fin n, (G.degree y * G.degree y - G.degree y) =
      ∑ p ∈ D, (C p).card := by
    have h1 : ∀ y : Fin n, G.degree y * G.degree y - G.degree y =
        (G.neighborFinset y).offDiag.card := fun y => by
      rw [Finset.offDiag_card, G.card_neighborFinset_eq_degree]
    simp_rw [h1]
    have h2 : ∑ y : Fin n, (G.neighborFinset y).offDiag.card =
        ∑ y : Fin n, ∑ p ∈ D, if y ∈ C p then 1 else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext ⟨x, z⟩
      simp only [mem_offDiag, mem_neighborFinset, mem_filter, D, C, mem_univ, true_and, mem_inter]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, (G.adj_comm _ _).mp h1, (G.adj_comm _ _).mp h2⟩,
        fun ⟨h3, h1, h2⟩ => ⟨(G.adj_comm _ _).mp h1, (G.adj_comm _ _).mp h2, h3⟩⟩
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext y
    simp
  have hU : (D.filter fun p => (C p).Nonempty).card =
      ∑ p ∈ D, if 0 < (C p).card then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext p
    simp [Finset.card_pos]
  have hT : (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
      G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card =
      ∑ p ∈ D, ((C p).card * (C p).card - (C p).card) := by
    have hcard : ∑ p ∈ D, ((C p).card * (C p).card - (C p).card) =
        (D.sigma fun p => (C p).offDiag).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.offDiag_card]
    rw [hcard]
    refine Finset.card_bij
      (fun t _ => (⟨(t.1, t.2.2.1), (t.2.1, t.2.2.2)⟩ : Σ _ : Fin n × Fin n, Fin n × Fin n))
      ?_ ?_ ?_
    · intro t ht
      obtain ⟨_, _, h13, _, _, h24, _, ha1, ha2, ha3, ha4⟩ := mem_filter.mp ht
      simp only [mem_sigma, mem_offDiag, mem_univ, true_and, D, C, mem_inter, mem_neighborFinset]
      exact ⟨h13, ⟨ha1, (G.adj_comm _ _).mp ha2⟩, ⟨(G.adj_comm _ _).mp ha4, ha3⟩, h24⟩
    · intro t₁ _ t₂ _ h
      rcases t₁ with ⟨x₁, y₁, z₁, w₁⟩
      rcases t₂ with ⟨x₂, y₂, z₂, w₂⟩
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
    · intro s hs
      rcases s with ⟨⟨x, z⟩, ⟨y, w⟩⟩
      simp only [mem_sigma, mem_offDiag, mem_univ, true_and, D, C, mem_inter,
        mem_neighborFinset] at hs
      obtain ⟨hxz, ⟨hxy, hzy⟩, ⟨hxw, hzw⟩, hyw⟩ := hs
      refine ⟨(x, y, z, w), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨G.ne_of_adj hxy, hxz, G.ne_of_adj hxw, G.ne_of_adj ((G.adj_comm _ _).mp hzy), hyw,
        G.ne_of_adj hzw, hxy, (G.adj_comm _ _).mp hzy, hzw, (G.adj_comm _ _).mp hxw⟩
  change 2 * (∑ y : Fin n, (G.degree y * G.degree y - G.degree y)) ≤
    2 * (D.filter fun p => (C p).Nonempty).card +
    (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
      G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card
  rw [hP, hU, hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  set m := (C p).card
  rcases m with _ | _ | k
  · simp
  · simp
  · simp only [Nat.succ_pos, ↓reduceIte, mul_one]
    have hmul : k + 2 ≤ (k + 2) * (k + 2) := Nat.le_mul_self (k + 2)
    zify [hmul]
    nlinarith
