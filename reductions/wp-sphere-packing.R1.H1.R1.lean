import OMAReductions.R_wp_sphere_packing_R1

/-!
# A finite integer formulation of the four-dimensional upper bound

A pattern in the integer box from 0 to L with minimum distance 2q gives a
periodic unit-ball packing after division by q. The period in each coordinate
is (L + 2q) / q. The gap between adjacent copies is at least two radii.
The volume of the four-dimensional unit ball is π² / 2, so the target center
density is 1/8. H1 is an integer cardinality inequality on finite inputs.

H2 is a geometric approximation statement independent of the conjectured
density. The intended construction is to extract a dense finite cube, leave
a guard for repetition, dilate slightly, and round its centers on a fine grid.
The periodic approximation argument is in Appendix A of Cohn and Elkies,
New upper bounds on sphere packings I. The desk notes of @fqlx also develop
finite-box and grid approximation. This reduction uses no code from those
notes. The proof below covers q = 1 and uses H1 for finer grids.

Credit: @calistraCS
-/

namespace OMA.R_wp_sphere_packing_R1_H1_R1

open OMA.S_wp_sphere_packing
open scoped BigOperators

/-- A finite extremal problem with integer positions, squared distances and
cardinalities. The side length and the mesh denominator are unbounded. -/
def H1 : Prop :=
  ∀ (q L : ℕ) (F : Finset (Fin 4 → ℕ)), 2 ≤ q →
    (∀ x ∈ F, ∀ i, x i ≤ L) →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y →
      4 * q ^ 2 ≤ ∑ i, (x i - y i + (y i - x i)) ^ 2) →
    8 * (F.card * q ^ 4) ≤ (L + 2 * q) ^ 4

/-- Every upper density can be approached from below, up to any positive
error, by the density of a finite guarded grid pattern repeated periodically. -/
def H2 : Prop :=
  ∀ (C : Set (EuclideanSpace ℝ (Fin 4))), IsSpherePacking 4 C →
    ∀ ε : ℝ, 0 < ε →
      ∃ (q L : ℕ) (F : Finset (Fin 4 → ℕ)), 0 < q ∧
        (∀ x ∈ F, ∀ i, x i ≤ L) ∧
        (∀ x ∈ F, ∀ y ∈ F, x ≠ y →
          4 * q ^ 2 ≤ ∑ i, (x i - y i + (y i - x i)) ^ 2) ∧
        upperDensity 4 C ≤ (Real.pi ^ 2 / 2) *
          (((F.card * q ^ 4 : ℕ) : ℝ) / (((L + 2 * q) ^ 4 : ℕ) : ℝ)) + ε

/-- In a box of side two on the unit grid, fixing one parity coordinate
allows at most one center. Equal cell indices leave at most three coordinates
in which two such centers could differ by one. -/
lemma unit_grid_box (L : ℕ) (F : Finset (Fin 4 → ℕ))
    (hbox : ∀ x ∈ F, ∀ i, x i ≤ L)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
      4 ≤ ∑ i, (x i - y i + (y i - x i)) ^ 2) :
    8 * F.card ≤ (L + 2) ^ 4 := by
  classical
  let encode (x : ↥F) : Fin 2 × (Fin 4 → Fin (L / 2 + 1)) :=
    (⟨x.val 0 % 2, Nat.mod_lt _ (by decide)⟩, fun i =>
      ⟨x.val i / 2, by have hx := hbox x.val x.property i; omega⟩)
  have hinj : Function.Injective encode := by
    intro x y hxy
    have hcell (i : Fin 4) : x.val i / 2 = y.val i / 2 :=
      congrArg (fun p : Fin 2 × (Fin 4 → Fin (L / 2 + 1)) => (p.2 i).val) hxy
    have hbit : x.val 0 % 2 = y.val 0 % 2 :=
      congrArg (fun p : Fin 2 × (Fin 4 → Fin (L / 2 + 1)) => p.1.val) hxy
    by_contra hne
    have hval : x.val ≠ y.val := fun he => hne (Subtype.ext he)
    have hlo := hsep x.val x.property y.val y.property hval
    have hup : (∑ i, (x.val i - y.val i + (y.val i - x.val i)) ^ 2) ≤
        ∑ i : Fin 4, (if i = 0 then 0 else 1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hcell i
      by_cases hz : i = 0
      · subst i
        have he : x.val 0 = y.val 0 := by omega
        simp [he]
      · have hd : x.val i - y.val i + (y.val i - x.val i) = 0 ∨
            x.val i - y.val i + (y.val i - x.val i) = 1 := by omega
        rcases hd with hd | hd <;> simp [hz, hd]
    have hthree : (∑ i : Fin 4, (if i = 0 then 0 else 1 : ℕ)) = 3 := by decide
    omega
  have hcard : F.card ≤ 2 * (L / 2 + 1) ^ 4 := by
    simpa using Fintype.card_le_of_injective encode hinj
  have hside : 2 * (L / 2 + 1) ≤ L + 2 := by omega
  calc
    8 * F.card ≤ 8 * (2 * (L / 2 + 1) ^ 4) := Nat.mul_le_mul_left _ hcard
    _ = (2 * (L / 2 + 1)) ^ 4 := by ring
    _ ≤ (L + 2) ^ 4 := by gcongr

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R1.H1 := by
  intro harith happrox C hC
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q, L, F, hq, hbox, hsep, hnear⟩ := happrox C hC ε hε
  have hbound : 8 * (F.card * q ^ 4) ≤ (L + 2 * q) ^ 4 := by
    by_cases hone : q = 1
    · subst q
      simpa using unit_grid_box L F hbox (by simpa using hsep)
    · exact harith q L F (by omega) hbox hsep
  have hd : 0 < L + 2 * q := by omega
  have hpos : (0 : ℝ) < (((L + 2 * q) ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast (pow_pos hd 4)
  have hcast : (8 : ℝ) * ((F.card * q ^ 4 : ℕ) : ℝ) ≤
      (((L + 2 * q) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hbound
  have hquot : ((F.card * q ^ 4 : ℕ) : ℝ) / (((L + 2 * q) ^ 4 : ℕ) : ℝ) ≤
      (1 / 8 : ℝ) := (div_le_iff₀ hpos).2 (by linarith)
  have hm := mul_le_mul_of_nonneg_left hquot (by positivity : 0 ≤ Real.pi ^ 2 / 2)
  calc
    upperDensity 4 C ≤ _ := hnear
    _ ≤ (Real.pi ^ 2 / 2) * (1 / 8) + ε := by linarith only [hm]
    _ = Real.pi ^ 2 / 16 + ε := by ring

end OMA.R_wp_sphere_packing_R1_H1_R1
