import OMAReductions.R_arxiv_2606_30287_R1
import Mathlib

/-!
# From a uniform slice to rational threshold vertices

Credit: @tyagishubham177
Source: https://arxiv.org/abs/2606.30287

At a maximizing vertex of the polytope of losing subsets, the tight
incidence rows span and their positive cone contains the all-ones vector.
The bias can then be tested at a single rational value for each vertex.
The arithmetic step prevents a weak bound from losing its sign in the
transfer from independent samples to sampling without replacement.
-/

namespace OMA.R_arxiv_2606_30287_R1_H2_R1

open Finset
open scoped Classical

/-- With no winning singleton, the numerator has a square divisor.
Consequently a weak inequality at a reduced slope has a discrete gap. -/
def H1 : Prop :=
  ∀ (a b m : ℕ) (F : Finset (Finset (Fin m))), 1 < a → a.Coprime b →
    (∀ S ∈ F, 2 ≤ S.card) →
    a * b ^ (m - 1) ≤ (∑ S ∈ F, a ^ S.card * (b - a) ^ (m - S.card)) →
    a * b ^ (m - 1) + a ≤ (∑ S ∈ F, a ^ S.card * (b - a) ^ (m - S.card))

/-- Sharp surplus on the finite list of small threshold vertices. -/
def H2 : Prop :=
  ∀ (m d : ℕ) (w : Fin m → ℕ), 4 ≤ m → m ≤ 9 →
    0 < d → d ≤ m.factorial → (∀ i, 0 < w i ∧ w i ≤ d) →
    3 * d < (∑ i, w i) →
    (∀ v : Fin m → ℚ, (∀ S : Finset (Fin m), (∑ i ∈ S, w i) = d →
      (∑ i ∈ S, v i) = 0) → ∀ i, v i = 0) →
    (∀ v : Fin m → ℚ, (∀ S : Finset (Fin m), (∑ i ∈ S, w i) = d →
      (∑ i ∈ S, v i) ≤ 0) → (∑ i, v i) ≤ 0) →
    let n := ∑ i, w i
    256 * (d * n ^ (m - 1)) + 3 * n ^ m ≤
      256 * (∑ S ∈ (univ : Finset (Finset (Fin m))).filter (fun S => d < ∑ i ∈ S, w i),
        d ^ S.card * (n - d) ^ (m - S.card))

/-- The remaining integer inequality, with both a rank test and a
supporting hyperplane test. The bias is fixed by the integer vector. -/
def H3 : Prop :=
  ∀ (m d : ℕ) (w : Fin m → ℕ), 10 ≤ m →
    0 < d → d ≤ m.factorial → (∀ i, 0 < w i ∧ w i ≤ d) →
    3 * d < (∑ i, w i) →
    (∀ v : Fin m → ℚ, (∀ S : Finset (Fin m), (∑ i ∈ S, w i) = d →
      (∑ i ∈ S, v i) = 0) → ∀ i, v i = 0) →
    (∀ v : Fin m → ℚ, (∀ S : Finset (Fin m), (∑ i ∈ S, w i) = d →
      (∑ i ∈ S, v i) ≤ 0) → (∑ i, v i) ≤ 0) →
    let n := ∑ i, w i
    d * n ^ (m - 1) ≤ (∑ S ∈ (univ : Finset (Finset (Fin m))).filter (fun S => d < ∑ i ∈ S, w i),
      d ^ S.card * (n - d) ^ (m - S.card))

/-- Coupling and vertex extraction. At a sufficiently large multiple, a
bad slice would force a gap smaller than A at the reduced slope or an actual
violation at a rational vertex on at most C positive coordinates. -/
def H4 : Prop :=
  ∀ a b C L : ℕ, 0 < a → 3*a < b → b < 10^46 * a → ¬ a ∣ 2*b →
    ∃ t : ℕ, L < t ∧ ∀ z : Fin (b*t) → ℝ, ∑ j, z j = 0 →
      (univ.filter (fun j => 0 ≤ z j)).card ≤ C →
      (∀ j, z j < 0 → z j = -(1 / ((b*t:ℕ):ℝ))) →
      (∀ j, z j < (((a*t:ℕ):ℝ)-1) / ((b*t:ℕ):ℝ)) →
      ((univ.powersetCard (a*t)).filter
        (fun T : Finset (Fin (b*t)) => 0 ≤ ∑ j ∈ T, z j)).card < (b*t-1).choose (a*t-1) →
      (∃ (A B m : ℕ) (F : Finset (Finset (Fin m))),
        1 < A ∧ A.Coprime B ∧ A * b = a * B ∧ m ≤ C ∧
        (∀ S ∈ F, 2 ≤ S.card) ∧
        A * B ^ (m - 1) ≤ (∑ S ∈ F, A ^ S.card * (B - A) ^ (m - S.card)) ∧
        (∑ S ∈ F, A ^ S.card * (B - A) ^ (m - S.card)) < A * B ^ (m - 1) + A) ∨
      ∃ (m d : ℕ) (w : Fin m → ℕ), 4 ≤ m ∧ m ≤ C ∧
        0 < d ∧ d ≤ m.factorial ∧ (∀ i, 0 < w i ∧ w i ≤ d) ∧
        3 * d < (∑ i, w i) ∧
        (∀ v : Fin m → ℚ, (∀ S : Finset (Fin m), (∑ i ∈ S, w i) = d →
          (∑ i ∈ S, v i) = 0) → ∀ i, v i = 0) ∧
        (∀ v : Fin m → ℚ, (∀ S : Finset (Fin m), (∑ i ∈ S, w i) = d →
          (∑ i ∈ S, v i) ≤ 0) → (∑ i, v i) ≤ 0) ∧
        let n := ∑ i, w i
        (∑ S ∈ (univ : Finset (Finset (Fin m))).filter (fun S => d < ∑ i ∈ S, w i),
          d ^ S.card * (n - d) ^ (m - S.card)) < d * n ^ (m - 1)

section

private lemma dropSurplus (x y z : ℕ) (h : 256 * x + 3 * z ≤ 256 * y) :
    x ≤ y := by omega

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2606_30287_R1.H2 := by
  intro gap small large getCert a b C L ha hp hq hdiv
  obtain ⟨t, ht, cert⟩ := getCert a b C L ha hp hq hdiv
  refine ⟨t, ht, ?_⟩
  intro z hz hc hn hu
  apply le_of_not_gt
  intro bad
  rcases cert z hz hc hn hu bad with h | h
  · obtain ⟨A, B, m, F, hA, cop, _, _, size, weak, close⟩ := h
    exact (not_lt_of_ge (gap A B m F hA cop size weak)) close
  · obtain ⟨m, d, w, hm, _, hd, bound, pos, total, rank, supp, hfail⟩ := h
    by_cases low : m ≤ 9
    · have hcheck := small m d w hm low hd bound pos total rank supp
      exact (not_lt_of_ge (dropSurplus _ _ _ hcheck)) hfail
    · exact (not_lt_of_ge (large m d w (by omega) hd bound pos total rank supp)) hfail

end OMA.R_arxiv_2606_30287_R1_H2_R1
