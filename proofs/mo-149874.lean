import OMAStatements.S_mo_149874

open Topology

theorem OMA.solution : type_of% @OMA.S_mo_149874.main := by
  intro G X Y _ _ _ _ _ _ _ _ _ e F hF
  let q : X → Y := e ∘ Quotient.mk (MulAction.orbitRel G X)
  have hq : IsOpenQuotientMap q :=
    e.isOpenQuotientMap.comp MulAction.isOpenQuotientMap_quotientMk
  let : LocallyCompactSpace (q ⁻¹' F) := (hF.preimage hq.continuous).locallyCompactSpace
  exact (hq.restrictPreimage F).baireSpace
