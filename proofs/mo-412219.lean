import OMAStatements.S_mo_412219
import Mathlib

open OMA.S_mo_412219

theorem OMA.solution : type_of% @OMA.S_mo_412219.main := by
  classical
  intro G _
  refine ⟨fun h => inferInstance, ?_, ?_⟩
  · intro hfg
    let constant : G →* (G → G) :=
      { toFun := fun g _ => g
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hE : E G = (⊤ : Subgroup G).map constant ⊔ Subgroup.closure {fun x : G => x} := by
      rw [E, Subgroup.closure_union, ← MonoidHom.range_eq_map]
      change Subgroup.closure (Set.range constant) ⊔ _ = _
      rw [← MonoidHom.coe_range, Subgroup.closure_eq]
    rw [hE]
    apply (Group.fg_iff_subgroup_fg _).mpr
    obtain ⟨S, hS⟩ := Group.fg_def.mp hfg
    have hConst : ((⊤ : Subgroup G).map constant).FG :=
      ⟨S.image constant, by rw [Finset.coe_image, ← MonoidHom.map_closure, hS]⟩
    exact hConst.sup ⟨{fun x : G => x}, by simp⟩
  · intro h f hf
    have hw : ∃ x : G, f.val x ≠ 1 := by
      by_contra! h
      exact hf (Subtype.ext (funext h))
    obtain ⟨x, hx⟩ := hw
    obtain ⟨N, hN, hfN, hn⟩ := h _ hx
    let eval : E G →* G :=
      { toFun := fun g => g.val x
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let π := (QuotientGroup.mk' N).comp eval
    refine ⟨π.ker, inferInstance, inferInstance, ?_⟩
    simpa [π, eval] using hn
