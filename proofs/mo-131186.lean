import OMAStatements.S_mo_131186
import Mathlib

-- Problem: mo-131186
-- Upstream: https://mathoverflow.net/questions/131186
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_131186
open OMA.S_mo_131186

abbrev mkGrp {A : Type} (G : AbGroupData A) (h : IsAbGroup G) : AddCommGroup A :=
  let _ : Zero A := ⟨G.zero⟩
  let _ : Add A := ⟨G.add⟩
  let _ : Neg A := ⟨G.neg⟩
  { AddGroup.ofLeftAxioms h.1 h.2.1 (fun a => (h.2.2.2.1 _ _).trans (h.2.2.2.2 a)) with
    add_comm := h.2.2.2.1 }

end OMA.Aux_mo_131186

theorem OMA.solution : type_of% @OMA.S_mo_131186.main := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro H G GH GG d frH frG hH hG hd hfH hfG hcomm
    let iH : AddCommGroup H := OMA.Aux_mo_131186.mkGrp GH hH
    let iG : AddCommGroup G := OMA.Aux_mo_131186.mkGrp GG hG
    have eH1 : ∀ x y : H, GH.add x y = x + y := fun _ _ => rfl
    have eH2 : ∀ x : H, GH.neg x = -x := fun _ => rfl
    have eH3 : GH.zero = 0 := rfl
    have eG1 : ∀ x y : G, GG.add x y = x + y := fun _ _ => rfl
    have eG2 : ∀ x : G, GG.neg x = -x := fun _ => rfl
    have eG3 : GG.zero = 0 := rfl
    simp only [OMA.S_mo_131186.IsGroupHom, OMA.S_mo_131186.langMap, OMA.S_mo_131186.HofibMor,
      OMA.S_mo_131186.HofibObj, eH1, eH2, eH3, eG1, eG2, eG3] at hd hfH hfG hcomm ⊢
    obtain ⟨d0, dadd, dneg⟩ := hd
    obtain ⟨f0, fadd, fneg⟩ := hfH
    obtain ⟨g0, gadd, gneg⟩ := hfG
    refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [f0]; abel
    · intro x y; rw [fadd]; abel
    · intro x; rw [fneg]; abel
    · rw [g0]; abel
    · intro x y; rw [gadd]; abel
    · intro x; rw [gneg]; abel
    · intro u; rw [dadd, dneg, hcomm]
    · intro obj
      constructor
      · rw [d0, zero_add]
      · rw [f0]; abel
    · rintro a b c u v ⟨h1, h2⟩ ⟨h3, h4⟩
      constructor
      · rw [← h3, ← h1, dadd]; abel
      · rw [← h4, ← h2, fadd]; abel
    · rintro a b u ⟨h1, h2⟩
      constructor
      · rw [← h1, dneg]; abel
      · rw [← h2, fneg]; abel
    · intro u
      simp only [add_zero, add_neg_eq_zero]
    · intro hd0 hsurj
      refine ⟨?_, ?_, ?_⟩
      · intro obj
        rw [hd0, zero_add, add_neg_eq_zero]
      · intro a b
        constructor
        · rintro ⟨u, h1, h2⟩
          rw [← h1, hd0, zero_add]
        · intro hab
          obtain ⟨u, hu⟩ := hsurj (b.2 + -a.2)
          refine ⟨u, ?_, ?_⟩
          · rw [hd0, zero_add]; exact hab
          · rw [hu]; abel
      · intro obj u
        rw [hd0, zero_add, add_eq_right, add_neg_eq_zero]
        simp
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
