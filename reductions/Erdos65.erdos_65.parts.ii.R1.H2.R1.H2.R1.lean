import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1
import Mathlib

-- Reduction Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R1 of step Erdos65.erdos_65.parts.ii.R1.H2.R1.H2

/-!
# Splitting dense non-bipartite cycle spectra into Erdős–Gallai and Brandt

Reduces `Erdos65.erdos_65.parts.ii.R1.H2.R1.H2` into the two published theorems named in its
specification:

* `H1` (**Erdős–Gallai circumference theorem**, 1959): an `n`-vertex graph with
  `2 * e(G) > a * (n - 1)` (`a ≥ 2`) contains a cycle of length at least `a + 1`.
* `H2` (**Brandt's cycle-shortening theorem**, 1997, *A sufficient condition for all short cycles*,
  Discrete Appl. Math. 79, 63–66): in a non-bipartite `n`-vertex graph with
  `4 * e(G) > (n - 1)^2 + 4`, every cycle length `m ≥ 4` forces a cycle of length `m - 1`.

From `2 * a ≤ n`, `a * (n - a) ≤ e(G)`, and `(n - 2 * a)^2 + 5 < 2 * n`, we immediately get both
`a * (n - 1) < 2 * e(G)` and `(n - 1)^2 + 4 < 4 * e(G)`. Applying `H1` yields a cycle of length
`M ≥ a + 1`, and iterating `H2` downward yields every length `j + 1` for `j ∈ Finset.Icc 2 a`.
-/

namespace OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R1

open SimpleGraph Finset

/-- Erdős–Gallai circumference theorem (1959): an `n`-vertex graph with more than `a (n - 1) / 2`
edges (`a ≥ 2`) contains a cycle of length at least `a + 1`. -/
def H1 : Prop :=
  ∀ (n a : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → 2 ≤ a → a * (n - 1) < 2 * G.edgeSet.ncard →
    ∃ m ∈ G.cycleLengths, a + 1 ≤ m

/-- Brandt's cycle-shortening theorem (1997): in a non-bipartite `n`-vertex graph with more than
`(n - 1)^2 / 4 + 1` edges, every cycle length `m ≥ 4` implies cycle length `m - 1`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → ¬ G.IsBipartite → (n - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
    ∀ m ∈ G.cycleLengths, 4 ≤ m → m - 1 ∈ G.cycleLengths

lemma cycleLengths_down {V : Type} (G : SimpleGraph V)
    (hstep : ∀ m ∈ G.cycleLengths, 4 ≤ m → m - 1 ∈ G.cycleLengths) :
    ∀ d m : ℕ, 3 ≤ m → m + d ∈ G.cycleLengths → m ∈ G.cycleLengths
  | 0, m, _, hm => by simpa using hm
  | d + 1, m, hm3, hmd => by
    have hprev : m + d ∈ G.cycleLengths := by
      have h := hstep (m + (d + 1)) hmd (by omega)
      rwa [show m + (d + 1) - 1 = m + d by omega] at h
    exact cycleLengths_down G hstep d m hm3 hprev

theorem main : H1 → H2 → OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1.H2 := by
  intro h1 h2 n a V _ G hcard ha horder hedges hband hnbip j hj
  obtain ⟨hj2, hja⟩ := Finset.mem_Icc.mp hj
  have heg : a * (n - 1) < 2 * G.edgeSet.ncard := by
    have h1' : n - 1 < 2 * (n - a) := by omega
    have h2' : a * (n - 1) < a * (2 * (n - a)) := Nat.mul_lt_mul_of_pos_left h1' (by omega)
    have h3' : a * (2 * (n - a)) = 2 * (a * (n - a)) := by ring
    omega
  have hbrandt : (n - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le horder
    have hsub1 : 2 * a + d - a = a + d := by omega
    have hsub2 : 2 * a + d - 2 * a = d := by omega
    rw [hsub1] at hedges
    rw [hsub2] at hband
    have hident : (2 * a + d - 1) ^ 2 + 4 + (2 * (2 * a + d) - (d ^ 2 + 5)) =
        4 * (a * (a + d)) := by
      zify [show 1 ≤ 2 * a + d by omega, show d ^ 2 + 5 ≤ 2 * (2 * a + d) by omega]
      ring
    omega
  obtain ⟨M, hM, hMa⟩ := h1 n a V G hcard ha heg
  have hstep : ∀ m ∈ G.cycleLengths, 4 ≤ m → m - 1 ∈ G.cycleLengths :=
    h2 n V G hcard hnbip hbrandt
  have htarget : (j + 1) + (M - (j + 1)) ∈ G.cycleLengths := by
    rwa [Nat.add_sub_of_le (by omega)]
  exact cycleLengths_down G hstep (M - (j + 1)) (j + 1) (by omega) htarget

end OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R1
