import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Any collection of ordered pairs meeting every rich triangle pays for at least one
pair per line. The incidence bound also controls the number of vertices from below. -/
def H1 : Prop :=
  let edge (V B : Finset ℝ²) (x y : ℝ²) := x ≠ y ∧
    line[ℝ,x,y] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ b ∈ B, b ∉ line[ℝ,x,y]
  ∀ s n : ℕ, 0 < s → ∀ (V B : Finset ℝ²) (E : Finset (AffineSubspace ℝ ℝ²)),
    V.Nonempty →
    NonCollinearFor 5 (V : Set ℝ²) →
    (∀ L ∈ E, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ a ∈ B, a ∉ L) →
    (∀ p ∈ V, n ≤ 4*s*(E.filter (fun L => p ∈ L)).card) →
    ∀ D : Finset (ℝ² × ℝ²), (∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      edge V B x y → edge V B y z → edge V B z x →
      (x,y) ∈ D ∨ (y,z) ∈ D ∨ (z,x) ∈ D) → n^2 ≤ (64*s^2) * D.card

/-- Directed triangle removal in integer normalization, with an ambient size bound. -/
def H2 : Prop :=
  let triples (V : Finset ℝ²) (r : ℝ² → ℝ² → Prop) := (V ×ˢ (V ×ˢ V)).filter fun q =>
    r q.1 q.2.1 ∧ r q.2.1 q.2.2 ∧ r q.2.2 q.1
  ∀ d : ℕ, 0 < d → ∃ k : ℕ, ∀ n : ℕ, ∀ (V : Finset ℝ²) (r : ℝ² → ℝ² → Prop),
    0 < n → V.card ≤ n → (∀ D : Finset (ℝ² × ℝ²), (∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      r x y → r y z → r z x →
      (x,y) ∈ D ∨ (y,z) ∈ D ∨ (z,x) ∈ D) → n^2 ≤ d * D.card) →
    n^3 ≤ k * (triples V r).card

/-- With at most four points per line, each ordered edge extends to at most
two collinear triangles. -/
def H3 : Prop :=
  let edge (V B : Finset ℝ²) (x y : ℝ²) := x ≠ y ∧
    line[ℝ,x,y] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ b ∈ B, b ∉ line[ℝ,x,y]
  let triangles (V B : Finset ℝ²) := (V ×ˢ (V ×ˢ V)).filter fun q =>
    q.2.2 ∉ line[ℝ,q.1,q.2.1] ∧ edge V B q.1 q.2.1 ∧
      edge V B q.2.1 q.2.2 ∧ edge V B q.2.2 q.1
  let triples (V : Finset ℝ²) (r : ℝ² → ℝ² → Prop) := (V ×ˢ (V ×ˢ V)).filter fun q =>
    r q.1 q.2.1 ∧ r q.2.1 q.2.2 ∧ r q.2.2 q.1
  ∀ V B : Finset ℝ², NonCollinearFor 5 (V : Set ℝ²) →
    (triples V (edge V B)).card ≤ (triangles V B).card + 2 * V.card^2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro incidence removal collinear s hs
  obtain ⟨k, many⟩ := removal (64*s^2) (by positivity)
  refine ⟨2*k, 4*k+1, ?_⟩
  intro n V B E hn hv hne cap rich dense
  have bound := many n V _ (by omega) hv (incidence s n hs V B E hne cap rich dense)
  have total := Nat.mul_le_mul_left k (collinear V B cap)
  have sq := Nat.pow_le_pow_left hv 2
  have absorb : (4*k)*n^2 ≤ n^3 := by
    calc
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  nlinarith only [bound, total, absorb, Nat.mul_le_mul_left (2*k) sq]

end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
