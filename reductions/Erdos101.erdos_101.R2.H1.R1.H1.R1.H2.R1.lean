import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1

/-! A matrix rectangle test replaces closed walks by a four-entry identity.
The two stars at a pivot give potentials on its rank-one locus. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ), (ExplicitDisjoint T ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ T, (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
    ρ*(S.card : ℝ)^2 ≤ T.card → (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
        (x,i) (x,j) → i = j) →
    ∃ g : ℝ² → ℝ² → ℝˣ, (∀ e ∈ T, g e.1 e.2.1 = b e / a e) ∧
      (T.card : ℝ) * (η * (S.card : ℝ)^2) ≤
        ∑ p ∈ T, ((T.filter (fun e => g e.1 e.2.1 * g p.1 p.2.1 =
          g e.1 p.2.1 * g p.1 e.2.1)).card : ℝ)

def H2 : Prop := ∀ (g : ℝ² → ℝ² → ℝˣ) (c : ℝ² → Fin 3) (u v : ℝ²),
  ∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
    c p.1 = 0 ∧ c q.1 = 1 ∧ g p.1 q.1 * g u v = g p.1 v * g u q.1 ∧
    g p.1 q.1 = q.2 / p.2) (x,i) (x,j) → i = j

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H2 := by
  classical
  intro count integrate ρ hρ
  obtain ⟨η, hη, N, hN⟩ := count ρ hρ
  refine ⟨η, hη, max 1 N, ?_⟩
  intro S hS cap T a b marked size bal
  obtain ⟨g, hg, hcount⟩ := hN S ((le_max_right ..).trans hS) cap T a b marked size bal
  obtain ⟨c,hc⟩ := marked.2.2.2.1
  let U (p : S × S × S) := T.filter (fun e => g e.1 e.2.1 * g p.1 p.2.1 =
    g e.1 p.2.1 * g p.1 e.2.1)
  have Spos : 0 < S.card := by omega
  have Tpos : 0 < (T.card : ℝ) := lt_of_lt_of_le (by positivity) size
  have hn : T.Nonempty := Finset.card_pos.mp (by exact_mod_cast Tpos)
  have hex : ∃ p ∈ T, η * (S.card : ℝ)^2 ≤ ((U p).card : ℝ) := by
    by_contra! h
    have lt := Finset.sum_lt_sum_of_nonempty hn h
    simp only [Finset.sum_const, nsmul_eq_mul] at lt
    exact (not_lt_of_ge hcount) lt
  obtain ⟨p, -, hp⟩ := hex
  refine ⟨U p, Finset.filter_subset .., hp, ?_⟩
  intro x i j hij
  apply integrate g c p.1 p.2.1 x i j
  refine Relation.EqvGen.mono ?_ _ _ hij
  rintro l r ⟨e, he, hx, hy, hratio⟩
  obtain ⟨heT, rect⟩ := Finset.mem_filter.mp he
  obtain ⟨cx, cy, -⟩ := hc e heT
  rw [← hx, ← hy]
  exact ⟨cx, cy, rect, (hg _ heT).trans hratio⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1
