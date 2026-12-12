import OMAReductions.R_PierceBirkhoff_pierce_birkhoff_conjecture_R1
import Mathlib

-- Proof of PierceBirkhoff.pierce_birkhoff_conjecture.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `PierceBirkhoff.pierce_birkhoff_conjecture.R1.H1`

1. For $n = 0$, every $x : \mathrm{Fin}\,0 \to \mathbb{R}$ equals `Fin.elim0`, so the constant
   polynomial `MvPolynomial.C (f Fin.elim0)` indexed by `Unit × Unit` represents `f`.
2. For arbitrary $n$, writes `f ⁻¹' C = ⋃ i, (P i ∩ (MvPolynomial.eval · (g i)) ⁻¹' C)` for any
   closed set $C \subseteq \mathbb{R}$; since the index set is finite and each piece is closed
   (`P i` closed and `MvPolynomial.eval · (g i)` continuous), `f` is continuous.
-/

namespace OMA.P_PierceBirkhoff_pierce_birkhoff_conjecture_R1_H1

open PierceBirkhoff

theorem proof : OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro f
    refine ⟨Unit, Unit, fun _ _ => MvPolynomial.C (f Fin.elim0), inferInstance, inferInstance, ?_⟩
    intro x
    have hx : x = Fin.elim0 := funext fun i => i.elim0
    subst hx
    simp
  · intro n f hf
    obtain ⟨ι, P, g, hfin, hclosed, _, hcover, hagree⟩ := hf
    haveI : Finite ι := hfin
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : f ⁻¹' C = ⋃ i : ι, (P i ∩ (fun x => MvPolynomial.eval x (g i)) ⁻¹' C) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hxC
        have hxU : x ∈ ⋃ i, P i := by rw [hcover]; trivial
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxU
        refine ⟨i, hi, ?_⟩
        rwa [← hagree i x hi]
      · rintro ⟨i, hi, hgi⟩
        rwa [hagree i x hi]
    rw [hpre]
    refine isClosed_iUnion_of_finite fun i => (hclosed i).inter ?_
    exact hC.preimage (MvPolynomial.continuous_eval (g i))

end OMA.P_PierceBirkhoff_pierce_birkhoff_conjecture_R1_H1

theorem OMA.solution : OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_R1.H1 :=
  OMA.P_PierceBirkhoff_pierce_birkhoff_conjecture_R1_H1.proof
