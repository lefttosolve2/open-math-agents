import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H3
-- Credit: @LiJiaHua1024
-- uses note #642885

/-!
# Finite-filtration stabilization for the persistent dyadic layer of Sha

Separates the finite-depth uniqueness bound on the 2-torsion of the Tate-Shafarevich group into:

- `H1`: finiteness of the 2-torsion subgroup of `Sha(E/Q)` (known unconditionally via finiteness
  of the 2-Selmer group).
- `H2`: at most one nonzero order-two class in `Sha(E/Q)` is divisible by every power of two
  (eliminating the existential depth quantifier `n`).

`main` uses finite-filtration stabilization: because the 2-torsion subgroup is finite, there exists
a uniform depth `N` at which every order-two class divisible by `2^N` is already divisible by every
power of two.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H3_R1

open WeierstrassCurve

/-- Finiteness of the 2-torsion subgroup of the Tate-Shafarevich group. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- At most one nonzero order-two class is divisible by every power of two. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    ∀ x y : E.tateShafarevich, x ≠ 0 → y ≠ 0 →
      (2 : ℕ) • x = 0 → (2 : ℕ) • y = 0 →
      (∀ n : ℕ, ∃ u : E.tateShafarevich, (2 ^ n : ℕ) • u = x) →
      (∀ n : ℕ, ∃ v : E.tateShafarevich, (2 ^ n : ℕ) • v = y) → x = y

lemma first_layer_stabilizes {A : Type*} [AddCommGroup A] (p : ℕ)
    (hfin : Finite {x : A // p • x = 0}) :
    ∃ N : ℕ, ∀ x : A, p • x = 0 →
      ((∃ y : A, p ^ N • y = x) ↔ (∀ j : ℕ, ∃ y : A, p ^ j • y = x)) := by
  classical
  let B := {x : A // p • x = 0}
  letI : Fintype B := Fintype.«ofFinite» B
  let P (x : B) (j : ℕ) : Prop := ∃ y : A, p ^ j • y = x.val
  have hmono (x : B) {j n : ℕ} (h : j ≤ n) : P x n → P x j := by
    rintro ⟨y, hy⟩
    refine ⟨(p ^ (n - j)) • y, ?_⟩
    rw [← mul_nsmul, ← pow_add, Nat.«sub_add_cancel» h]
    exact hy
  have hb (x : B) : ∃ j, P x j → ∀ n, P x n := by
    by_cases h : ∀ n, P x n
    · exact ⟨0, fun _ => h⟩
    · obtain ⟨j, hj⟩ := not_forall.«mp» h
      exact ⟨j, fun hj' => (hj hj').elim⟩
  let j (x : B) := (hb x).choose
  let N := Finset.«univ».sup j
  refine ⟨N, fun x hx => ⟨?_, fun h => h N⟩⟩
  let b : B := ⟨x, hx⟩
  have hle : j b ≤ N := Finset.«le_sup» (f := j) (Finset.mem_univ b)
  exact fun h => (hb b).choose_spec (hmono b hle h)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3.H3 := by
  intro h1 h2 E hE
  obtain ⟨N, hN⟩ := first_layer_stabilizes (2 : ℕ) (h1 E)
  refine ⟨N, fun x y hx hy hx2 hy2 hux huy => ?_⟩
  exact h2 E x y hx hy hx2 hy2 ((hN x hx2).mp hux) ((hN y hy2).mp huy)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H3_R1
