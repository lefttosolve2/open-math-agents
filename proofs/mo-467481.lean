import OMAStatements.S_mo_467481

open OMA.S_mo_467481

private def emptyDrawing : PlaneDrawing (⊥ : SimpleGraph (Fin 1)) where
  pos := fun _ => (0, 0)
  pos_inj := by
    intro a b h
    fin_cases a
    fin_cases b
    rfl
  arc := fun u v h => False.elim h
  arc_cont := fun u v h => False.elim h
  arc_inj := fun u v h => False.elim h
  arc_start := fun u v h => False.elim h
  arc_end := fun u v h => False.elim h
  arc_symm := fun u v h => False.elim h
  arc_avoid := fun u v h => False.elim h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467481.main) := by
  classical
  intro hmain
  rcases hmain with ⟨f, hf, hmain2⟩
  rcases hmain2 1 (⊥ : SimpleGraph (Fin 1)) emptyDrawing with ⟨S, hS, hSedges, hcomp⟩
  have h0 : (0 : Fin 1) ∈
      Finset.univ.filter (fun v => (removeIntersecting emptyDrawing S).Reachable (0 : Fin 1) v) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact ⟨SimpleGraph.Walk.nil⟩
  have hcard : 1 ≤
      (Finset.univ.filter (fun v => (removeIntersecting emptyDrawing S).Reachable (0 : Fin 1) v)).card := by
    have := Finset.card_pos.mpr ⟨0, h0⟩
    omega
  have hle := hcomp (0 : Fin 1)
  have h3 : 3 ≤
      3 * (Finset.univ.filter (fun v => (removeIntersecting emptyDrawing S).Reachable (0 : Fin 1) v)).card := by
    simpa using Nat.mul_le_mul_left 3 hcard
  have hle' : 3 *
      (Finset.univ.filter (fun v => (removeIntersecting emptyDrawing S).Reachable (0 : Fin 1) v)).card ≤ 2 := by
    simpa using hle
  have : 3 ≤ 2 := le_trans h3 hle'
  omega
