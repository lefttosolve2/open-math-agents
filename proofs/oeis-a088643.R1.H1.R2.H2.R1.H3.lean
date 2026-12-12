import OMAReductions.R_oeis_a088643_R1_H1_R2_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a088643.R1.H1.R2.H2.R1.H1.lean (via LTS Wiki)
-- The same evaluation as for the sibling step, on the next range of m.

namespace A088643FiniteC

open Finset

private def emptied (m p : ℕ) : Prop :=
  let a := p - m
  let expand (C : Finset ℕ) := C ∪ (C.filter (fun z => a ≤ z)).image (fun z => p - z)
  let step (st : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
    let choices := (expand st.2).filter (fun y => (y + st.1).Prime)
    if h : choices.Nonempty then
      let y := choices.max' h
      (if a ≤ y then p - y else y, st.2.erase (min y (p - y)))
    else st
  let C := (Icc 1 (p / 2)).erase a
  (step^[p / 2 - 1] (a, C)).2 = ∅

private instance (m p : ℕ) : Decidable (emptied m p) := by
  unfold emptied
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked :
    ∀ (m : Fin 46) (p : Fin 90), 43 ≤ m.val → 2 ≤ m.val → m.val % 2 = 0 →
      ¬ (2 * m.val - 1).Prime → m.val < p.val → p.val < 2 * m.val → p.val.Prime →
      (∀ q : Fin 90, q.val.Prime → q.val < 2 * m.val → q.val ≤ p.val) →
      emptied m.val p.val := by
  decide +kernel

end A088643FiniteC

open A088643FiniteC in
theorem OMA.solution : OMA.R_oeis_a088643_R1_H1_R2_H2_R1.H3 := by
  intro m p hlo hm hlow he hcomp hmp hpm hp hmax
  exact checked ⟨m, by omega⟩ ⟨p, by omega⟩ hlo hlow (Nat.even_iff.mp he) hcomp hmp hpm hp
    (fun q hq hlt => hmax q.val hq hlt)
