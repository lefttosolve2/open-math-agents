import OMAStatements.S_mo_23369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_23369.main := by
  intro X Y _ _ q hc hs ho I
  change Topology.IsQuotientMap (Pi.map (fun _ : I => q))
  have hopen : IsOpenMap (Pi.map (fun _ : I => q)) :=
    IsOpenMap.piMap (fun _ => ho) (Filter.Eventually.of_forall fun _ => hs)
  refine hopen.isQuotientMap (Continuous.piMap fun _ => hc) ?_
  intro y
  choose x hx using fun i : I => hs (y i)
  exact ⟨x, funext hx⟩
