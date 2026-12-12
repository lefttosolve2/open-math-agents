import OMAStatements.S_oeis_a029766

open Finset OMA.S_oeis_a029766

private theorem treeBound : Nat.card (UnaryBinary 3) ≤ 9 := by
  classical
  let edges := (⊤ : SimpleGraph (Fin 3)).edgeFinset
  let choices := edges.powersetCard 2
  let encode (t : UnaryBinary 3) : ↥choices × Fin 3 :=
    (⟨t.1.1.edgeFinset, by
      refine mem_powersetCard.mpr ⟨SimpleGraph.edgeFinset_mono le_top, ?_⟩
      have hc := t.2.1.card_edgeFinset
      simpa using hc⟩, t.1.2)
  have hinj : Function.Injective encode := by
    intro s t he
    have hfst := congrArg (fun p : ↥choices × Fin 3 => p.1.val) he
    have hsnd := congrArg (fun p : ↥choices × Fin 3 => p.2) he
    apply Subtype.ext
    exact Prod.ext (SimpleGraph.edgeFinset_inj.mp hfst) hsnd
  have hbound := Nat.card_le_card_of_injective encode hinj
  calc
    Nat.card (UnaryBinary 3) ≤ Nat.card (↥choices × Fin 3) := hbound
    _ = 9 := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_fin]
      change (edges.powersetCard 2).card * 3 = 9
      rw [card_powersetCard]
      unfold edges
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a029766.main) := by
  intro h
  have hh := h 3 (by decide)
  have hb₁ : binaryPartitions 1 = 1 := by rw [binaryPartitions]; decide
  have hb₂ : binaryPartitions 2 = 2 := by rw [binaryPartitions]; norm_num [hb₁]
  have hval : a040039 (3-1) = 2 := hb₂
  rw [hval] at hh
  have hb := treeBound
  norm_num at hh
  omega
