import OMAReductions.R_arxiv_2610_32789_R1
import Mathlib

/-!
# A trace slice for distance four over alphabets of size at most four

Credit: @tyagishubham177
Problem: https://arxiv.org/abs/2610.32789, Conjecture 1.7.

The intended colors are three moments with coefficients in a two-dimensional
binary subspace of the field of eight elements. The zeroth moment has only
four values. All coordinate labels have relative trace one. This obstructs
the sum of three roots in the disjoint case, and excludes an affine line
through zero in the overlapping cases.
-/

namespace OMA.R_arxiv_2610_32789_R1_H2_R1

open OMA.S_arxiv_2610_32789 Asymptotics Filter Finset

/-- The three triangle shapes suffice for the finite counting bound. -/
def H1 : Prop :=
  ∀ q n L : ℕ, ∀ f : (Fin n → Fin q) → ℕ,
    (∀ x, f x < L) →
    (∀ x y z, f x = f y → f x = f z →
      hammingDist x y = 4 → hammingDist x z = 4 → hammingDist y z = 4 →
      let s := (univ.filter fun i => x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i).card
      s = 0 ∨ s = 2 ∨ s = 4 → False) →
    q ^ n ≤ L * T q n 4

/-- Choose the extension degree and coordinate labels and pack the moments
into a palette of quadratic size. No distance assumption is needed. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ q : ℕ, 2 ≤ q → q ≤ 4 → ∀ n : ℕ, 1 ≤ n →
    ∃ (r : ℕ) (A B : GaloisField 2 (3 * r))
      (e : Fin q → GaloisField 2 (3 * r)) (t : Fin n → GaloisField 2 (3 * r))
      (f : (Fin n → Fin q) → ℕ),
      0 < r ∧ Nat.Coprime r 30 ∧ A ≠ 0 ∧ B ≠ 0 ∧ A ≠ B ∧
      A ^ 8 = A ∧ B ^ 8 = B ∧ Function.Injective e ∧
      (∀ i, e i = 0 ∨ e i = A ∨ e i = B ∨ e i = A + B) ∧
      Function.Injective t ∧ (∀ i, (∑ j ∈ range r, t i ^ ((8 : ℕ) ^ j)) = 1) ∧
      (∀ x, f x < C * n ^ 2) ∧
      let M := fun (x : Fin n → Fin q) (j : ℕ) => ∑ i, e (x i) * t i ^ j
      ∀ x y, f x = f y → ∀ j : ℕ, j = 0 ∨ j = 1 ∨ j = 3 → M x j = M y j

/-- Algebraic obstruction for all three possible overlap sizes. -/
def H3 : Prop :=
  ∀ (q n r : ℕ) (A B : GaloisField 2 (3 * r))
      (e : Fin q → GaloisField 2 (3 * r)) (t : Fin n → GaloisField 2 (3 * r)),
    0 < r → Nat.Coprime r 30 → A ≠ 0 → B ≠ 0 → A ≠ B →
    A ^ 8 = A → B ^ 8 = B → Function.Injective e →
    (∀ i, e i = 0 ∨ e i = A ∨ e i = B ∨ e i = A + B) →
    Function.Injective t → (∀ i, (∑ j ∈ range r, t i ^ ((8 : ℕ) ^ j)) = 1) →
    let M := fun (x : Fin n → Fin q) (j : ℕ) => ∑ i, e (x i) * t i ^ j
    ∀ x y z, (∀ j : ℕ, j = 0 ∨ j = 1 ∨ j = 3 → M x j = M y j) →
      (∀ j : ℕ, j = 0 ∨ j = 1 ∨ j = 3 → M x j = M z j) →
      hammingDist x y = 4 → hammingDist x z = 4 → hammingDist y z = 4 →
      let s := (univ.filter fun i => x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i).card
      s = 0 ∨ s = 2 ∨ s = 4 → False

/-- The remaining lower bounds, outside the binary distance-two case
and the distance-four strip covered by the trace construction. -/
def H4 : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ h : ℕ, 1 ≤ h → ¬ (q = 2 ∧ h = 1) →
    (h ≠ 2 ∨ 5 ≤ q) →
    (fun n : ℕ => (q : ℝ) ^ n / (n : ℝ) ^ h) =O[atTop]
      (fun n : ℕ => (T q n (2 * h) : ℝ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2610_32789_R1.H2 := by
  intro count palette exclude rest q hq h hh hskip
  by_cases hcase : h ≠ 2 ∨ 5 ≤ q
  · exact rest q hq h hh hskip hcase
  have hsmall : q ≤ 4 := by omega
  have he : h = 2 := by omega
  subst h
  obtain ⟨C, build⟩ := palette
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  obtain ⟨r, A, B, e, t, f, hr, cop, ha, hb, hab, powA, powB, inj, vals,
    dist, tr, bound, mom⟩ := build q hq hsmall n hn
  have forbid := exclude q n r A B e t hr cop ha hb hab powA powB inj vals dist tr
  have hfin : q ^ n ≤ C * n ^ 2 * T q n 4 := by
    refine count q n _ f bound ?_
    intro x y z hxy hxz
    exact forbid x y z (mom x y hxy) (mom x z hxz)
  have hle : (q : ℝ) ^ n ≤ (C : ℝ) * (n : ℝ) ^ 2 * (T q n 4 : ℝ) := by
    exact_mod_cast hfin
  have hn' : 0 < (n : ℝ) := by positivity
  change ‖(q : ℝ) ^ n / (n : ℝ) ^ 2‖ ≤ (C : ℝ) * ‖(T q n 4 : ℝ)‖
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mpr
    (by linarith only [hle])

end OMA.R_arxiv_2610_32789_R1_H2_R1
