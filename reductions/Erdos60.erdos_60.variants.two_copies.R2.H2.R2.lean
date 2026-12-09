import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R2

/-!
# Diameter-two completions at the critical orders of Erdős problem 60

Deleting one vertex leaves a graph that can be completed to a diameter-two host.
The useful question is how few edges the host can have. The attachment estimate
in H1 generalizes Lemma 2.3, equation (2.4), of Howe, Huffman, Kohlmeyer and
Kruer (https://hexagonmath.org/pdf/2611.00751v1) by counting four-cycles.
H2 asks for a sufficiently sparse host for each hypothetical one-cycle example.
-/

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H2_R2

open SimpleGraph Filter

/-- Completing the old edges to a diameter-two graph costs at least the new
degree minus two and minus the number of four-cycles. -/
def H1 : Prop :=
  ∀ {n : ℕ} (G P : SimpleGraph (Fin n)) (z : Fin n),
    G.deleteIncidenceSet z ≤ P →
    (∀ x y, x ≠ z → y ≠ z → x ≠ y →
      P.Adj x y ∨ ∃ w, w ≠ z ∧ P.Adj x w ∧ P.Adj y w) →
    G.edgeSet.ncard ≤ P.edgeSet.ncard + 2 + G.copyCount (cycleGraph 4)

/-- At critical orders, a candidate with one four-cycle admits a vertex whose
deletion has a diameter-two completion at least four edges smaller than G. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∃ q : ℕ, q.isPowerOfTwo ∧ n = q ^ 2 + q + 2) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1 →
      G.copyCount (cycleGraph 4) = 1 →
      ∃ (z : Fin n) (P : SimpleGraph (Fin n)), G.deleteIncidenceSet z ≤ P ∧
        (∀ x y, x ≠ z → y ≠ z → x ≠ y →
          P.Adj x y ∨ ∃ w, w ≠ z ∧ P.Adj x w ∧ P.Adj y w) ∧
        P.edgeSet.ncard + 4 ≤ G.edgeSet.ncard

theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_variants_two_copies_R2.H2 := by
  intro bound host
  filter_upwards [host] with n hn
  intro order G _ edges one
  rw [OMA.R_Erdos60_erdos_60_variants_two_copies_R2.cycleCount] at one
  obtain ⟨z, P, sub, diam, small⟩ := hn order G edges one
  have h := bound G P z sub diam
  omega

end OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H2_R2
