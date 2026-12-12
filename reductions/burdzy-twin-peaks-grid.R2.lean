import OMAStatements.S_burdzy_twin_peaks_grid
import Mathlib

/-!
# The first split of an increasing deletion order

Credit: @tyagishubham177
Problem 9: https://sites.math.washington.edu/~burdzy/open_mathjax.php
Background: https://arxiv.org/abs/1606.08025

Delete vertices in increasing label order. At the first disconnection
there are two components. Each has a connected order rooted at its peak.
The deleted part in reverse is an extension making every strict superset
along the extension connected. Counting by these two orders and their
interleavings gives the kernel below. Both component orders are used.

C A x counts connected orders of A starting at x.
J A counts connected extensions from A to the entire square.
W is the normalized mass of the split and its two roots.
-/

namespace OMA.R_burdzy_twin_peaks_grid_R2

open OMA.S_burdzy_twin_peaks_grid Finset Filter
open scoped Classical Topology

/-- A weighted deviation bound with a different pair of centers in each stratum. -/
def H1 : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] (w : I → V → V → ℝ)
    (X : V → ℝ) (a b : I → ℝ) (t : ℝ), 0 < t → (∀ i x y, 0 ≤ w i x y) →
    2 * (∑ i, ∑ x, ∑ y, if t < |X x - X y| then w i x y else 0) ≤
      (6 / t ^ 2) * ((∑ i, ∑ x, ∑ y, w i x y * ((X x - a i) ^ 2 + (X y - b i) ^ 2)) +
        ∑ i, ∑ x, ∑ y, w i x y * (a i - b i) ^ 2)

/-- Count extensions from the first split. Use the symmetry of the two
coordinates to bound a Manhattan tail by twice a one-coordinate tail. -/
def H2 : Prop :=
  let V := fun n : ℕ => Fin n × Fin n
  let F := fun n => Finset (V n)
  ∃ (C : ∀ n, F n → V n → ℝ) (J : ∀ n, F n → ℝ)
    (W : ∀ n, F n × F n → V n → V n → ℝ),
    ∀ n : ℕ,
      let conn := fun A : F n => ((grid n).induce (A : Set (V n))).Connected
      let raw := fun (i : F n × F n) (x y : V n) =>
        if Disjoint i.1 i.2 ∧ (∀ u ∈ i.1, ∀ v ∈ i.2, ¬ (grid n).Adj u v) then
          J n (i.1 ∪ i.2) * ((i.1.card + i.2.card).choose i.1.card : ℝ) *
            C n i.1 x * C n i.2 y
        else 0
      (∀ A x, C n A x = if A = {x} then 1 else
        if conn A then ∑ u ∈ A, C n (A.erase u) x else 0) ∧
      (∀ A, J n A = if A = univ then 1 else
        ∑ u ∈ Aᶜ, if conn (insert u A) then J n (insert u A) else 0) ∧
      (∀ i x y, W n i x y = raw i x y / ∑ j, ∑ a, ∑ b, raw j a b) ∧
      (∀ i x y, 0 ≤ W n i x y) ∧
      ∀ ε : ℝ, 0 < ε →
        let X := fun x : V n => (x.1.val : ℝ) / n
        probFar n ε ≤ 2 * (∑ i, ∑ x, ∑ y,
          if ε / 2 < |X x - X y| then W n i x y else 0)

/-- Average variance of the roots inside their respective components. -/
def H3 : Prop :=
  let V := fun n : ℕ => Fin n × Fin n
  let F := fun n => Finset (V n)
  ∀ (C : ∀ n, F n → V n → ℝ) (J : ∀ n, F n → ℝ)
    (W : ∀ n, F n × F n → V n → V n → ℝ),
    (∀ n : ℕ,
      let conn := fun A : F n => ((grid n).induce (A : Set (V n))).Connected
      let raw := fun (i : F n × F n) (x y : V n) =>
        if Disjoint i.1 i.2 ∧ (∀ u ∈ i.1, ∀ v ∈ i.2, ¬ (grid n).Adj u v) then
          J n (i.1 ∪ i.2) * ((i.1.card + i.2.card).choose i.1.card : ℝ) *
            C n i.1 x * C n i.2 y
        else 0
      (∀ A x, C n A x = if A = {x} then 1 else
        if conn A then ∑ u ∈ A, C n (A.erase u) x else 0) ∧
      (∀ A, J n A = if A = univ then 1 else
        ∑ u ∈ Aᶜ, if conn (insert u A) then J n (insert u A) else 0) ∧
      (∀ i x y, W n i x y = raw i x y / ∑ j, ∑ a, ∑ b, raw j a b)) →
    Tendsto (fun n =>
      let X := fun x : V n => (x.1.val : ℝ) / n
      let μ := fun A : F n => (∑ x, X x * C n A x) / ∑ x, C n A x
      ∑ i, ∑ x, ∑ y, W n i x y * ((X x - μ i.1) ^ 2 + (X y - μ i.2) ^ 2)) atTop (𝓝 0)

/-- Mean squared displacement of the two conditional centers. -/
def H4 : Prop :=
  let V := fun n : ℕ => Fin n × Fin n
  let F := fun n => Finset (V n)
  ∀ (C : ∀ n, F n → V n → ℝ) (J : ∀ n, F n → ℝ)
    (W : ∀ n, F n × F n → V n → V n → ℝ),
    (∀ n : ℕ,
      let conn := fun A : F n => ((grid n).induce (A : Set (V n))).Connected
      let raw := fun (i : F n × F n) (x y : V n) =>
        if Disjoint i.1 i.2 ∧ (∀ u ∈ i.1, ∀ v ∈ i.2, ¬ (grid n).Adj u v) then
          J n (i.1 ∪ i.2) * ((i.1.card + i.2.card).choose i.1.card : ℝ) *
            C n i.1 x * C n i.2 y
        else 0
      (∀ A x, C n A x = if A = {x} then 1 else
        if conn A then ∑ u ∈ A, C n (A.erase u) x else 0) ∧
      (∀ A, J n A = if A = univ then 1 else
        ∑ u ∈ Aᶜ, if conn (insert u A) then J n (insert u A) else 0) ∧
      (∀ i x y, W n i x y = raw i x y / ∑ j, ∑ a, ∑ b, raw j a b)) →
    Tendsto (fun n =>
      let X := fun x : V n => (x.1.val : ℝ) / n
      let μ := fun A : F n => (∑ x, X x * C n A x) / ∑ x, C n A x
      ∑ i, ∑ x, ∑ y, W n i x y * (μ i.1 - μ i.2) ^ 2) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_burdzy_twin_peaks_grid.main := by
  intro estimate count spread centers ε hε
  obtain ⟨C, J, W, data⟩ := count
  let V := fun n : ℕ => Fin n × Fin n
  let F := fun n => Finset (V n)
  let X := fun (n : ℕ) (x : V n) => (x.1.val : ℝ) / n
  let μ := fun (n : ℕ) (A : F n) => (∑ x, X n x * C n A x) / ∑ x, C n A x
  let a := fun n => ∑ i, ∑ x, ∑ y, W n i x y *
    ((X n x - μ n i.1) ^ 2 + (X n y - μ n i.2) ^ 2)
  let b := fun n => ∑ i, ∑ x, ∑ y, W n i x y * (μ n i.1 - μ n i.2) ^ 2
  have ha : Tendsto a atTop (𝓝 0) := by
    apply spread C J W
    intro n
    obtain ⟨hc, hj, hw, _⟩ := data n
    exact ⟨hc, hj, hw⟩
  have hb : Tendsto b atTop (𝓝 0) := by
    apply centers C J W
    intro n
    obtain ⟨hc, hj, hw, _⟩ := data n
    exact ⟨hc, hj, hw⟩
  let L := 6 / (ε / 2) ^ 2
  have hu : Tendsto (fun n => L * (a n + b n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => L * (a n + b n)) atTop (𝓝 (L * (0 + 0))) :=
      tendsto_const_nhds.mul (ha.add hb)
    simpa only [zero_add, mul_zero] using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro n
    unfold probFar
    positivity
  · intro n
    obtain ⟨_, _, _, pos, tail⟩ := data n
    exact (tail ε hε).trans (estimate (F n × F n) (V n) (W n) (X n)
      (fun i => μ n i.1) (fun i => μ n i.2) (ε / 2) (by positivity) pos)

end OMA.R_burdzy_twin_peaks_grid_R2
