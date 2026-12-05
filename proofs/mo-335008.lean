import OMAStatements.S_mo_335008
import Mathlib

open OMA.S_mo_335008

/-- Stage `{false}` on the first copy of `ℕ`, all of `Bool` on the second copy. -/
def OMA.stage335008 (i : OMA.S_mo_335008.Index) : Set Bool :=
  if (ofLex i).1 = 0 then {false} else Set.univ

theorem OMA.stage335008_pointed (i : OMA.S_mo_335008.Index) :
    false ∈ OMA.stage335008 i := by
  unfold OMA.stage335008
  split_ifs
  · exact Set.mem_singleton _
  · exact Set.mem_univ _

theorem OMA.stage335008_mono : Monotone OMA.stage335008 := by
  intro i j hij
  have h1 : (ofLex i).1 ≤ (ofLex j).1 := Prod.Lex.monotone_fst i j hij
  unfold OMA.stage335008
  by_cases hj : (ofLex j).1 = 0
  · have hi : (ofLex i).1 = 0 := by
      rw [hj] at h1
      exact le_antisymm h1 (Fin.zero_le _)
    rw [if_pos hj, if_pos hi]
  · rw [if_neg hj]
    exact Set.subset_univ _

theorem OMA.stage335008_succ (i : OMA.S_mo_335008.Index) :
    OMA.stage335008 (next i) ⊆ OMA.stage335008 i := by
  intro b hb
  exact hb

def OMA.diagram335008 : OMA.S_mo_335008.Diagram where
  stage := OMA.stage335008
  pointed := OMA.stage335008_pointed
  inclusion := OMA.stage335008_mono
  factorsAtSuccessor := OMA.stage335008_succ

theorem OMA.stage335008_first (b : Bool) (hb : b ∈ OMA.stage335008 first) : b = false := by
  have h0 : (ofLex first).1 = 0 := rfl
  unfold OMA.stage335008 at hb
  rw [if_pos h0] at hb
  exact hb

theorem OMA.stage335008_top : true ∈ OMA.stage335008 (toLex (1, 0)) := by
  have h1 : ¬ ((ofLex (toLex ((1 : Fin 2), (0 : ℕ)))).1 = 0) := by
    show ¬ ((1 : Fin 2) = 0)
    decide
  unfold OMA.stage335008
  rw [if_neg h1]
  exact Set.mem_univ _

theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  refine ⟨OMA.diagram335008, ?_⟩
  intro hsurj
  let φ : Quot (Transition OMA.diagram335008) → Bool :=
    Quot.lift (fun v : Vertex OMA.diagram335008 => v.2.val) (fun x y h => h.2)
  obtain ⟨x, hx⟩ := hsurj (Quot.mk _ ⟨toLex (1, 0), ⟨true, OMA.stage335008_top⟩⟩)
  have h2 : φ (componentAtFirst OMA.diagram335008 x) = true := by
    rw [hx]
  have h3 : x.val = true := h2
  have h4 : x.val = false := OMA.stage335008_first x.val x.2
  rw [h3] at h4
  exact Bool.noConfusion h4
