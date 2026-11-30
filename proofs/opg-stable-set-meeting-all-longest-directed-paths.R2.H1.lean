import OMAReductions.R_opg_stable_set_meeting_all_longest_directed_paths_R2
import Mathlib.Data.Fin.Tuple.Basic

/-! The source vertices of an acyclic digraph are stable, and every longest
directed path begins at a source. This records the known acyclic case in the
exact R2.H1 obligation; it does not resolve the remaining cyclic case. -/

open OMA.S_opg_stable_set_meeting_all_longest_directed_paths

theorem OMA.solution :
    OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2.H1 := by
  intro N D hacyclic
  let S : Set (Fin N) := {v | ∀ u, ¬ D.Adj u v}
  refine ⟨S, ?_, ?_⟩
  · intro u hu v hv huv
    exact hv u
  · intro n p hp hmax
    refine ⟨0, ?_⟩
    intro u hup
    have hreach : ∀ i : Fin (n + 1), Relation.TransGen D.Adj u (p i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact Relation.TransGen.single hup
      | succ i ih => exact Relation.TransGen.tail ih (hp.2 i)
    have hout : u ∉ Set.range p := by
      rintro ⟨i, hi⟩
      apply hacyclic u
      simpa only [hi] using hreach i
    let q : Fin (n + 2) → Fin N := Fin.cons u p
    have hq : IsDirectedPath D q := by
      refine ⟨Fin.cons_injective_of_injective hout hp.1, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change D.Adj (q 0) (q (Fin.succ 0))
        simpa only [q, Fin.cons_zero, Fin.cons_succ] using hup
      · change D.Adj (q j.castSucc.succ) (q j.succ.succ)
        simpa only [q, Fin.cons_succ] using hp.2 j
    have hlong := hmax (n + 1) q hq
    omega
