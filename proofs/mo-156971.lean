import OMAStatements.S_mo_156971
import Mathlib

open OMA.S_mo_156971

theorem OMA.solution : type_of% @OMA.S_mo_156971.main := by
  classical
  intro h
  let X : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
  have hind : LinearIndependent (ZMod 2) (fun s : X => indicator (s : Finset (Fin 4))) := by
    rw [Fintype.linearIndependent_iff]
    decide
  obtain ⟨l, hnd, hmem, h0, hstep⟩ := (h 4 X).mpr hind
  have hlen : l.length = 4 := by
    have : l.toFinset = X := by ext s; simp [hmem]
    rw [← List.toFinset_card_of_nodup hnd, this]; rfl
  have hcard3 : ∀ s ∈ X, s.card = 3 := by decide
  have hY0 : (prefixUnion l 0).card = 3 := by
    match l, hlen with
    | a :: t, _ =>
      have ha : a ∈ X := (hmem a).mp (by simp)
      simpa [prefixUnion] using hcard3 a ha
  have hgrow : ∀ j, j < 4 → j + 3 ≤ (prefixUnion l j).card := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      have := Finset.card_lt_card (hstep j (by omega))
      have := ih (by omega)
      omega
  have h3 := hgrow 3 (by omega)
  have : (prefixUnion l 3).card ≤ 4 := by
    simpa using Finset.card_le_univ (prefixUnion l 3)
  omega
