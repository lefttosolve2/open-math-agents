import OMAStatements.S_mo_449579
import Mathlib

/-!
Turán's theorem from Mathlib: a `K_{p+1}`-free graph has at most as many edges as a Turán-maximal
graph, which is isomorphic to `turanGraph n p` (`isTuranMaximal_iff_nonempty_iso_turanGraph`),
and `2 p · e(turanGraph n p) ≤ (p - 1) n²` (`mul_card_edgeFinset_turanGraph_le`).
-/

open SimpleGraph Finset in
theorem OMA.solution : type_of% @OMA.S_mo_449579.main := by
  classical
  intro V _ G p hp hcf
  obtain ⟨H, _, maxH⟩ := exists_isTuranMaximal (V := V) hp
  have h1 : #G.edgeFinset ≤ #H.edgeFinset := maxH.2 hcf
  have h2 := ((isTuranMaximal_iff_nonempty_iso_turanGraph hp).mp maxH).some.card_edgeFinset_eq
  have h3 := mul_card_edgeFinset_turanGraph_le (n := Fintype.card V) (r := p)
  have hE : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h4 : 2 * p * #G.edgeFinset ≤ (p - 1) * Fintype.card V ^ 2 := by
    rw [h2] at h1
    exact le_trans (Nat.mul_le_mul_left _ h1) h3
  have h5 : (2 * (p : ℝ)) * (#G.edgeFinset : ℝ) ≤ ((p : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).2 h4
    push_cast [Nat.cast_sub (show 1 ≤ p from hp)] at this
    linarith
  rw [hE]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [show (1 - 1 / (p : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 =
    ((p : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 / (2 * p) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith
