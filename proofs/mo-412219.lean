import OMAStatements.S_mo_412219
import Mathlib

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_412219.main := by
  intro G _
  let c : G →* (G → G) :=
    { toFun := fun g _ => g, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact Subtype.finite
  · rw [Group.fg_iff_subgroup_fg]
    obtain ⟨S, hS⟩ := h.out
    refine ⟨S.image c ∪ {fun x : G => x}, ?_⟩
    unfold OMA.S_mo_412219.E
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_singleton,
      Subgroup.closure_union, Subgroup.closure_union, ← MonoidHom.map_closure, hS]
    congr 1
    have : Set.range (fun g : G => fun _ : G => g) = ((⊤ : Subgroup G).map c : Set (G → G)) := by
      ext f; simp [c]
    rw [this, Subgroup.closure_eq]
  · intro f hf
    have h1 : f.1 ≠ 1 := fun h' => hf (Subtype.ext h')
    obtain ⟨x, hx⟩ := Function.ne_iff.mp h1
    obtain ⟨N, hN, hNi, hfN⟩ := h _ hx
    let ev : (OMA.S_mo_412219.E G) →* G := (Pi.evalMonoidHom (fun _ : G => G) x).comp (OMA.S_mo_412219.E G).subtype
    refine ⟨N.comap ev, hN.comap ev, ⟨?_⟩, ?_⟩
    · rw [Subgroup.index_comap]
      intro h0
      have := Subgroup.relIndex_dvd_index_of_normal (H := N) (K := ev.range)
      rw [h0, zero_dvd_iff] at this
      exact hNi.index_ne_zero this
    · simpa [ev] using hfN
