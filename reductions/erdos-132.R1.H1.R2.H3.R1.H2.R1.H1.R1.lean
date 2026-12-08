import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H2_R1

/-!
# Eight points: three distances, the heptagon core, and the heptagon

The step asks for two rare distances among eight points with three or four distinct distances.
- H1: exactly three distances (true: there is no eight-point three-distance set, g(3) = 7).
- H2 (the core): with four distances and at most one rare distance, the set contains seven points
  `V0, …, V6` with the distance pattern of a regular heptagon (squared distances X1 < X2 < X3 by cyclic
  index difference 1, 2, 3) and an eighth point `v` with |v V0|² = Z > X3 and every other |v Vi|² in
  {X1, X2, X3}. Paper proof (Marchetto, "On distances of low multiplicity", §5, Route B): counting
  forces the profile (1, 9, 9, 9); deleting an end `v` of the unique diameter leaves a seven-point
  three-distance set, the regular heptagon or the hexagon with its centre (Erdős–Fishburn 1996,
  Thm 1); counting excludes the hexagon; label the heptagon so that `V0` is the far vertex.
- H3 (the heptagon): no such `v` exists. Proved by Cayley–Menger certificates (all 3⁶ cases).
-/

-- Reduction erdos-132.R1.H1.R2.H3.R1.H2.R1.H1.R1 of step erdos-132.R1.H1.R2.H3.R1.H2.R1.H1
-- Credit: @MisterElmo

open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances)

namespace OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1_H1_R1

/-- Eight points with exactly three distinct distances have two rare distances. -/
def H1 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = 8 →
    (A.offDiag.image (fun p => dist p.1 p.2)).card = 3 → 2 ≤ (rareDistances A).card

/-- Eight points, four distances, at most one rare distance: a heptagon pattern plus a far point. -/
def H2 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = 8 →
    (A.offDiag.image (fun p => dist p.1 p.2)).card = 4 → (rareDistances A).card ≤ 1 →
    ∃ (V0 V1 V2 V3 V4 V5 V6 v : EuclideanSpace ℝ (Fin 2)) (X1 X2 X3 Z : ℝ),
    0 < X1 ∧
    X1 < X2 ∧
    X2 < X3 ∧
    X3 < Z ∧
    dist V0 V1 ^ 2 = X1 ∧
    dist V0 V2 ^ 2 = X2 ∧
    dist V0 V3 ^ 2 = X3 ∧
    dist V0 V4 ^ 2 = X3 ∧
    dist V0 V5 ^ 2 = X2 ∧
    dist V0 V6 ^ 2 = X1 ∧
    dist V1 V2 ^ 2 = X1 ∧
    dist V1 V3 ^ 2 = X2 ∧
    dist V1 V4 ^ 2 = X3 ∧
    dist V1 V5 ^ 2 = X3 ∧
    dist V1 V6 ^ 2 = X2 ∧
    dist V2 V3 ^ 2 = X1 ∧
    dist V2 V4 ^ 2 = X2 ∧
    dist V2 V5 ^ 2 = X3 ∧
    dist V2 V6 ^ 2 = X3 ∧
    dist V3 V4 ^ 2 = X1 ∧
    dist V3 V5 ^ 2 = X2 ∧
    dist V3 V6 ^ 2 = X3 ∧
    dist V4 V5 ^ 2 = X1 ∧
    dist V4 V6 ^ 2 = X2 ∧
    dist V5 V6 ^ 2 = X1 ∧
    dist v V0 ^ 2 = Z ∧
    (dist v V1 ^ 2 = X1 ∨ dist v V1 ^ 2 = X2 ∨ dist v V1 ^ 2 = X3) ∧
    (dist v V2 ^ 2 = X1 ∨ dist v V2 ^ 2 = X2 ∨ dist v V2 ^ 2 = X3) ∧
    (dist v V3 ^ 2 = X1 ∨ dist v V3 ^ 2 = X2 ∨ dist v V3 ^ 2 = X3) ∧
    (dist v V4 ^ 2 = X1 ∨ dist v V4 ^ 2 = X2 ∨ dist v V4 ^ 2 = X3) ∧
    (dist v V5 ^ 2 = X1 ∨ dist v V5 ^ 2 = X2 ∨ dist v V5 ^ 2 = X3) ∧
    (dist v V6 ^ 2 = X1 ∨ dist v V6 ^ 2 = X2 ∨ dist v V6 ^ 2 = X3)

/-- No point extends the heptagon pattern with one far vertex. -/
def H3 : Prop :=
  ∀ (V0 V1 V2 V3 V4 V5 V6 v : EuclideanSpace ℝ (Fin 2)) (X1 X2 X3 Z : ℝ),
    0 < X1 →
    X1 < X2 →
    X2 < X3 →
    X3 < Z →
    dist V0 V1 ^ 2 = X1 →
    dist V0 V2 ^ 2 = X2 →
    dist V0 V3 ^ 2 = X3 →
    dist V0 V4 ^ 2 = X3 →
    dist V0 V5 ^ 2 = X2 →
    dist V0 V6 ^ 2 = X1 →
    dist V1 V2 ^ 2 = X1 →
    dist V1 V3 ^ 2 = X2 →
    dist V1 V4 ^ 2 = X3 →
    dist V1 V5 ^ 2 = X3 →
    dist V1 V6 ^ 2 = X2 →
    dist V2 V3 ^ 2 = X1 →
    dist V2 V4 ^ 2 = X2 →
    dist V2 V5 ^ 2 = X3 →
    dist V2 V6 ^ 2 = X3 →
    dist V3 V4 ^ 2 = X1 →
    dist V3 V5 ^ 2 = X2 →
    dist V3 V6 ^ 2 = X3 →
    dist V4 V5 ^ 2 = X1 →
    dist V4 V6 ^ 2 = X2 →
    dist V5 V6 ^ 2 = X1 →
    dist v V0 ^ 2 = Z →
    (dist v V1 ^ 2 = X1 ∨ dist v V1 ^ 2 = X2 ∨ dist v V1 ^ 2 = X3) →
    (dist v V2 ^ 2 = X1 ∨ dist v V2 ^ 2 = X2 ∨ dist v V2 ^ 2 = X3) →
    (dist v V3 ^ 2 = X1 ∨ dist v V3 ^ 2 = X2 ∨ dist v V3 ^ 2 = X3) →
    (dist v V4 ^ 2 = X1 ∨ dist v V4 ^ 2 = X2 ∨ dist v V4 ^ 2 = X3) →
    (dist v V5 ^ 2 = X1 ∨ dist v V5 ^ 2 = X2 ∨ dist v V5 ^ 2 = X3) →
    (dist v V6 ^ 2 = X1 ∨ dist v V6 ^ 2 = X2 ∨ dist v V6 ^ 2 = X3) → False

theorem main : H1 → H2 → H3 → OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 A hA hlo hhi
  rcases (by omega : (A.offDiag.image (fun p => dist p.1 p.2)).card = 3 ∨
      (A.offDiag.image (fun p => dist p.1 p.2)).card = 4) with hk | hk
  · exact h1 A hA hk
  · by_contra hlt
    obtain ⟨V0, V1, V2, V3, V4, V5, V6, v, X1, X2, X3, Z, h1, h12, h23, h3Z, d01, d02, d03, d04, d05, d06, d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56, hv0, hv1, hv2, hv3, hv4, hv5, hv6⟩ := h2 A hA hk (by omega)
    exact h3 V0 V1 V2 V3 V4 V5 V6 v X1 X2 X3 Z h1 h12 h23 h3Z d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 hv0 hv1 hv2 hv3 hv4 hv5 hv6

end OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1_H1_R1
