import OMAReductions.R_oeis_a338423_R1

-- Reduction oeis-a338423.R1.H2.R2 of step oeis-a338423.R1.H2
-- Credit: @zggf-zggf

namespace OMA.R_oeis_a338423_R1_H2_R2

open OMA.S_oeis_a338423
open scoped Classical

/-- Count components by summing distinct transverse cut parameters along one
representative of each clipped trace. A marker close to the source identifies
coincident traces using only determinants and scalar projections. -/
def H1 : Prop := ∀ n : ℕ,
  let L := Fin 4 × Fin n
  let A (a : L) := source a.1
  let U (a : L) := direction a.1 a.2
  let D (u v : ℂ) := u.re * v.im - u.im * v.re
  let P (u v : ℂ) := u.re * v.re + u.im * v.im
  let T (a b : L) := D (A b - A a) (U b) / D (U a) (U b)
  let inside (a : L) (t : ℝ) := 0 < t ∧ ∀ j : Fin 4, j ≠ a.1 →
    let d := source j - A a
    D d (U a) = 0 → 0 < P d (U a) → t * P (U a) (U a) < P d (U a)
  let cuts (a : L) := ((Finset.univ : Finset L).filter fun b =>
    D (U a) (U b) ≠ 0 ∧ inside a (T a b) ∧ inside b (T b a)).image (T a)
  let proj (a : L) (z : ℂ) := P (z - A a) (U a) / P (U a) (U a)
  let marker (a : L) :=
    let caps := (Finset.univ : Finset (Fin 4)).image fun j => proj a (source j)
    let F := insert (1 : ℝ) ((cuts a ∪ caps).filter (0 < ·))
    F.min' ⟨1, Finset.mem_insert_self _ _⟩ / 2
  let labels := (Finset.univ : Finset L).filter fun a => ∀ b : L,
    let z := A a + (marker a : ℂ) * U a
    D (z - A b) (U b) = 0 ∧ inside b (proj b z) → finProdFinEquiv a ≤ finProdFinEquiv b
  let count := ∑ a ∈ labels, ((cuts a).card + 1)
  (rayEdges n).ncard = count

/-- Evaluate this finite sum of real-arithmetic incidence tests in the
specified range of the sequence. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 642 →
  let L := Fin 4 × Fin n
  let A (a : L) := source a.1
  let U (a : L) := direction a.1 a.2
  let D (u v : ℂ) := u.re * v.im - u.im * v.re
  let P (u v : ℂ) := u.re * v.re + u.im * v.im
  let T (a b : L) := D (A b - A a) (U b) / D (U a) (U b)
  let inside (a : L) (t : ℝ) := 0 < t ∧ ∀ j : Fin 4, j ≠ a.1 →
    let d := source j - A a
    D d (U a) = 0 → 0 < P d (U a) → t * P (U a) (U a) < P d (U a)
  let cuts (a : L) := ((Finset.univ : Finset L).filter fun b =>
    D (U a) (U b) ≠ 0 ∧ inside a (T a b) ∧ inside b (T b a)).image (T a)
  let proj (a : L) (z : ℂ) := P (z - A a) (U a) / P (U a) (U a)
  let marker (a : L) :=
    let caps := (Finset.univ : Finset (Fin 4)).image fun j => proj a (source j)
    let F := insert (1 : ℝ) ((cuts a ∪ caps).filter (0 < ·))
    F.min' ⟨1, Finset.mem_insert_self _ _⟩ / 2
  let labels := (Finset.univ : Finset L).filter fun a => ∀ b : L,
    let z := A a + (marker a : ℂ) * U a
    D (z - A b) (U b) = 0 ∧ inside b (proj b z) → finProdFinEquiv a ≤ finProdFinEquiv b
  let count := ∑ a ∈ labels, ((cuts a).card + 1)
  let x : ℤ := n
  let e : ℤ := count
  if n % 4 = 2 then e = 3*x^2 - 9*x + 14
  else if n % 8 = 1 then 2*e = 6*x^2 + 5*x - 3
  else if n % 8 = 3 then 2*e = 6*x^2 + 5*x - 5
  else if n % 8 = 4 then e = 3*x^2 - 13*x + 28
  else if n % 8 = 5 then 2*e = 6*x^2 + 5*x + 25
  else if n % 8 = 7 then 2*e = 6*x^2 + 5*x - 9
  else e = 3*x^2 - 39*x + (match n % 48 with
    | 0 => -60
    | 8 | 40 => 172
    | 16 | 32 => 196
    | _ => 108)

theorem main : H1 → H2 → OMA.R_oeis_a338423_R1.H2 := by
  intro geom eval n lo hi
  have eqn := geom n
  change (rayEdges n).ncard = _ at eqn
  rw [eqn]
  exact eval n lo hi

end OMA.R_oeis_a338423_R1_H2_R2
