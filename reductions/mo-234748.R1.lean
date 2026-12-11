import OMAStatements.S_mo_234748
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

namespace OMA.R_mo_234748_R1

open OMA.S_mo_234748
open SimpleGraph

/-- A witness whose Cayley graph excludes uniformly controlled self-maps with
pointwise displacement comparable to arbitrarily large scales. -/
def H1 : Prop :=
  ∃ (G : GrpCat.{0}) (S : Finset G),
    (mulCayley (S : Set G)).Connected ∧
    {c : ConjClasses G | c.carrier.Finite}.Infinite ∧
    let X := mulCayley (S : Set G)
    ∀ A B : ℕ, ∃ R : ℕ, ∀ (r : ℕ) (f : G → G), R ≤ r →
      (∀ x y, X.dist (f x) (f y) ≤ A * X.dist x y + B ∧
        X.dist x y ≤ A * X.dist (f x) (f y) + B) →
      (∀ x, r ≤ A * X.dist x (f x) + B ∧ X.dist x (f x) ≤ A * r + B) → False

/-- Word balls for a finite generating set in a group are finite. -/
def H2 : Prop :=
  ∀ (H : GrpCat.{0}) (T : Finset H), (mulCayley (T : Set H)).Connected →
    ∀ R : ℕ, {z : H | (mulCayley (T : Set H)).dist 1 z ≤ R}.Finite

section

private theorem leftDist {H : Type} [Group H] (T : Set H) (hc : (mulCayley T).Connected)
    (z x y : H) : (mulCayley T).dist (z * x) (z * y) = (mulCayley T).dist x y := by
  have leDist (a u v : H) :
      (mulCayley T).dist (a * u) (a * v) ≤ (mulCayley T).dist u v := by
    let f : mulCayley T →g mulCayley T :=
      ⟨fun b => a * b, fun h => mulCayley_adj_mul_iff_right.mpr h⟩
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist u v
    calc
      _ ≤ (w.map f).length := dist_le _
      _ = _ := (Walk.length_map _ _).trans hw
  exact le_antisymm (leDist z x y) (by simpa [mul_assoc] using leDist z⁻¹ (z * x) (z * y))

private theorem distNear {V : Type} {Y : SimpleGraph V} (hc : Y.Connected)
    (u v u' v' : V) (B : ℕ) (hu : Y.dist u u' ≤ B) (hv : Y.dist v v' ≤ B) :
    Y.dist u v ≤ Y.dist u' v' + (B + B) := by
  have h₁ : Y.dist u v ≤ Y.dist u u' + Y.dist u' v := hc.dist_triangle
  have h₂ : Y.dist u' v ≤ Y.dist u' v' + Y.dist v' v := hc.dist_triangle
  rw [dist_comm (u := v') (v := v)] at h₂
  omega

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_234748.main := by
  intro h1 h2
  obtain ⟨G, S, hconn, hclasses, hblock⟩ := h1
  refine ⟨G, S, hconn, hclasses, ?_⟩
  intro H T hc hcen hqi
  let X := mulCayley (S : Set G)
  let Y := mulCayley (T : Set H)
  change Y.Connected at hc
  obtain ⟨f, A, B, _, hdist, hdense⟩ := hqi
  change (∀ x y, Y.dist (f x) (f y) ≤ A * X.dist x y + B ∧
    X.dist x y ≤ A * Y.dist (f x) (f y) + B) at hdist
  choose q hq using hdense
  let C := A * A + A
  let D := A * (B + B + B) + B + B
  obtain ⟨R, hR⟩ := hblock C D
  have hzExists : ∃ z : H, z ∈ Subgroup.center H ∧ R ≤ Y.dist 1 z := by
    by_contra! hz
    apply hcen
    exact (h2 H T hc R).subset fun z hz' => (Nat.le_of_lt (hz z hz'))
  obtain ⟨z, hz, hzR⟩ := hzExists
  let r := Y.dist 1 z
  let F : G → G := fun x => q (z * f x)
  have hclose (x : G) : Y.dist (z * f x) (f (F x)) ≤ B := hq _
  have hdisplace (x : G) : Y.dist (f x) (z * f x) = r := by
    rw [← Subgroup.mem_center_iff.mp hz (f x)]
    simpa using leftDist (T : Set H) hc (f x) 1 z
  have hCD (n : ℕ) : A * n ≤ C * n := by
    exact Nat.mul_le_mul_right n (Nat.le_add_left A (A * A))
  have hCCD (n : ℕ) : A * (A * n) ≤ C * n := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (Nat.le_add_right (A * A) A)
  apply hR r F hzR
  · intro x y
    have hforward := distNear hc (f (F x)) (f (F y)) (z * f x) (z * f y) B
      (by rw [dist_comm]; exact hclose x) (by rw [dist_comm]; exact hclose y)
    have hback := distNear hc (z * f x) (z * f y) (f (F x)) (f (F y)) B
      (hclose x) (hclose y)
    rw [leftDist (T : Set H) hc] at hforward hback
    change Y.dist (f (F x)) (f (F y)) ≤ Y.dist (f x) (f y) + (B + B) at hforward
    change Y.dist (f x) (f y) ≤ Y.dist (f (F x)) (f (F y)) + (B + B) at hback
    constructor
    · calc
        X.dist (F x) (F y) ≤ A * Y.dist (f (F x)) (f (F y)) + B := (hdist _ _).2
        _ ≤ A * (A * X.dist x y + (B + B + B)) + B := by
          have hxy := (hdist x y).1
          exact Nat.add_le_add_right (Nat.mul_le_mul_left A (by omega)) B
        _ ≤ C * X.dist x y + D := by
          rw [Nat.mul_add]
          have := hCCD (X.dist x y)
          dsimp [D]
          omega
    · calc
        X.dist x y ≤ A * Y.dist (f x) (f y) + B := (hdist _ _).2
        _ ≤ A * (A * X.dist (F x) (F y) + (B + B + B)) + B := by
          have hxy := (hdist (F x) (F y)).1
          exact Nat.add_le_add_right (Nat.mul_le_mul_left A (by omega)) B
        _ ≤ C * X.dist (F x) (F y) + D := by
          rw [Nat.mul_add]
          have := hCCD (X.dist (F x) (F y))
          dsimp [D]
          omega
  · intro x
    have hnear₁ : r ≤ Y.dist (f x) (f (F x)) + B := by
      have h := hc.dist_triangle (u := f x) (v := f (F x)) (w := z * f x)
      rw [hdisplace, dist_comm (u := f (F x)) (v := z * f x)] at h
      have := hclose x
      omega
    have hnear₂ : Y.dist (f x) (f (F x)) ≤ r + B := by
      have h := hc.dist_triangle (u := f x) (v := z * f x) (w := f (F x))
      rw [hdisplace] at h
      have := hclose x
      omega
    constructor
    · change r ≤ C * X.dist x (F x) + D
      have hd := (hdist x (F x)).1
      have hm := hCD (X.dist x (F x))
      dsimp [D]
      omega
    · calc
        X.dist x (F x) ≤ A * Y.dist (f x) (f (F x)) + B := (hdist _ _).2
        _ ≤ A * (r + B) + B := Nat.add_le_add_right (Nat.mul_le_mul_left A hnear₂) B
        _ ≤ C * r + D := by
          rw [Nat.mul_add]
          have hm := hCD r
          have hb : A * B ≤ A * (B + B + B) := Nat.mul_le_mul_left A (by omega)
          dsimp [D]
          omega

end OMA.R_mo_234748_R1
