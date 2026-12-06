import OMAStatements.S_mo_84395
import Mathlib

/-!
# Proof of MathOverflow 84395 (Torsion in complexes built by successive cones)

We construct the 6-vertex triangulation of `ℝP²` as `stage L_rp2 5` on vertex set
`{0, 1, 2, 3, 4, 5}`:
- `0,1,2`, `0,2,3`, `0,3,4`, `0,4,5`, `0,1,5` around vertex `0`,
- `1,2,4`, `2,3,5`, `1,3,4`, `2,4,5`, `1,3,5` closing the antipodal identification.

We exhibit an integral 1-cycle `z_rp2` (`{1,4} - {2,4} + {2,5} - {1,5}`) and an integral
2-chain `c_rp2` (`±1` on each of the 10 triangles) such that `boundary K c_rp2 = 2 * z_rp2`.
If `z_rp2` were the boundary of an integral 2-chain `b`, then `y = c_rp2 - 2 * b` would be an
integral 2-cycle on `K`; traversing the orientation-reversing triangle loop
`012 → 023 → 034 → 045 → 245 → 124 → 012` forces `2 * y {0, 1, 2} = 0`, contradicting
`c_rp2 {0, 1, 2} = 1`.
-/

namespace OMA.P_mo_84395

open OMA.S_mo_84395

private def L_rp2 : ℕ → S_mo_84395.Complex
  | 1 => {{0}}
  | 2 => {{0, 1}}
  | 3 => {{0, 2}, {1}}
  | 4 => {{0, 3}, {1, 2}, {1, 3}}
  | 5 => {{0, 4}, {0, 1}, {2, 3}, {2, 4}, {1, 3}}
  | _ => ∅

private def c_rp2 (t : Face) : ℤ :=
  if t = {0, 1, 2} ∨ t = {0, 2, 3} ∨ t = {0, 3, 4} ∨ t = {0, 4, 5} ∨ t = {1, 3, 5} then 1
  else if t = {0, 1, 5} ∨ t = {1, 2, 4} ∨ t = {2, 3, 5} ∨ t = {1, 3, 4} ∨ t = {2, 4, 5} then -1
  else 0

private def z_rp2 (e : Face) : ℤ :=
  if e = {1, 4} ∨ e = {2, 5} then 1
  else if e = {2, 4} ∨ e = {1, 5} then -1
  else 0

private lemma boundary_sub_two_mul (K : S_mo_84395.Complex) (c b : Face → ℤ) (s : Face) :
    boundary K (fun t => c t - 2 * b t) s = boundary K c s - 2 * boundary K b s := by
  simp only [boundary, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma boundary_single_pair (K : S_mo_84395.Complex) (y : Face → ℤ) (s t₁ t₂ : Face)
    (h1 : K.filter (fun t => incidence s t = 1) = {t₁})
    (h2 : K.filter (fun t => incidence s t = -1) = {t₂}) :
    boundary K y s = y t₁ - y t₂ := by
  simp only [boundary, h1, h2, Finset.sum_singleton]

private lemma boundary_pair_empty (K : S_mo_84395.Complex) (y : Face → ℤ) (s t₁ t₂ : Face) (hne : t₁ ≠ t₂)
    (h1 : K.filter (fun t => incidence s t = 1) = {t₁, t₂})
    (h2 : K.filter (fun t => incidence s t = -1) = ∅) :
    boundary K y s = y t₁ + y t₂ := by
  simp only [boundary, h1, h2, Finset.sum_pair hne, Finset.sum_empty, sub_zero]

theorem proof_main : ¬ ∀ (L : ℕ → S_mo_84395.Complex) (n : ℕ), TorsionFreeHomology (stage L n) := by
  intro hall
  have htf := hall L_rp2 5 1 z_rp2 (Or.inr (by decide)) 2 (by decide) ⟨c_rp2, by decide⟩
  rcases htf with ⟨b, hb⟩
  let K := stage L_rp2 5
  let y : Face → ℤ := fun t => c_rp2 t - 2 * b t
  have hy_zero : ∀ e : Face, e ∈ K → e.card = 2 → boundary K y e = 0 := fun e heK hec => by
    have hcz : boundary K c_rp2 e = 2 * z_rp2 e := (by decide :
      ∀ s ∈ stage L_rp2 5, s.card = 2 → boundary (stage L_rp2 5) c_rp2 s = 2 * z_rp2 s) e heK hec
    have hbz : boundary K b e = z_rp2 e := hb e heK hec
    rw [boundary_sub_two_mul, hcz, hbz, sub_self]
  have e02 : boundary K y {0, 2} = 0 := hy_zero {0, 2} (by decide) (by decide)
  have e03 : boundary K y {0, 3} = 0 := hy_zero {0, 3} (by decide) (by decide)
  have e04 : boundary K y {0, 4} = 0 := hy_zero {0, 4} (by decide) (by decide)
  have e45 : boundary K y {4, 5} = 0 := hy_zero {4, 5} (by decide) (by decide)
  have e24 : boundary K y {2, 4} = 0 := hy_zero {2, 4} (by decide) (by decide)
  have e12 : boundary K y {1, 2} = 0 := hy_zero {1, 2} (by decide) (by decide)
  rw [boundary_single_pair K y {0, 2} {0, 2, 3} {0, 1, 2} (by decide) (by decide)] at e02
  rw [boundary_single_pair K y {0, 3} {0, 3, 4} {0, 2, 3} (by decide) (by decide)] at e03
  rw [boundary_single_pair K y {0, 4} {0, 4, 5} {0, 3, 4} (by decide) (by decide)] at e04
  rw [boundary_pair_empty K y {4, 5} {0, 4, 5} {2, 4, 5} (by decide) (by decide) (by decide)] at e45
  rw [boundary_pair_empty K y {2, 4} {1, 2, 4} {2, 4, 5} (by decide) (by decide) (by decide)] at e24
  rw [boundary_pair_empty K y {1, 2} {0, 1, 2} {1, 2, 4} (by decide) (by decide) (by decide)] at e12
  have hc : c_rp2 {0, 1, 2} = 1 := by decide
  have hy_def : y {0, 1, 2} = c_rp2 {0, 1, 2} - 2 * b {0, 1, 2} := rfl
  omega

end OMA.P_mo_84395

theorem OMA.solution : type_of% @OMA.S_mo_84395.main := @OMA.P_mo_84395.proof_main
