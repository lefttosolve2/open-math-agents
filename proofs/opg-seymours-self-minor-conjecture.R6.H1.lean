import OMAReductions.R_opg_seymours_self_minor_conjecture_R6

namespace SeymourFinite

open Function SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- Removing all universal vertices leaves no universal vertex in the induced graph. -/
theorem core_no_universal {V : Type*} (G : SimpleGraph V) (u : ↥(G.universalVertsᶜ)) :
    ¬ (G.induce G.universalVertsᶜ).IsUniversal u := by
  classical
  intro hu
  apply u.property
  intro v huv
  by_cases hv : v ∈ G.universalVerts
  · exact ((show G.IsUniversal v from hv) huv.symm).symm
  · exact hu (w := ⟨v, hv⟩) (fun h => huv (congrArg Subtype.val h))

private theorem proper_of_infinite_universalVerts {V : Type*} [Countable V]
    (G : SimpleGraph V) (h : G.universalVerts.Infinite) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let _ := h.to_subtype
  obtain ⟨e⟩ := (inferInstance : Nonempty (G.universalVerts ≃ ℕ))
  let shift (u : G.universalVerts) := e.symm (e u).succ
  have hshift : Injective shift :=
    fun _ _ huv => e.injective (Nat.succ.inj (e.symm.injective huv))
  let f (v : V) := if hv : v ∈ G.universalVerts then (shift ⟨v, hv⟩).val else v
  have shift_eq {v : V} (hv : v ∈ G.universalVerts) : f v = (shift ⟨v, hv⟩).val :=
    dif_pos hv
  have fix {v : V} (hv : v ∉ G.universalVerts) : f v = v := dif_neg hv
  have mem {v : V} : f v ∈ G.universalVerts ↔ v ∈ G.universalVerts := by
    by_cases hv : v ∈ G.universalVerts
    · rw [shift_eq hv]
      exact iff_of_true (shift ⟨v, hv⟩).property hv
    · rw [fix hv]
  have hf : Injective f := by
    intro u v huv
    by_cases hu : u ∈ G.universalVerts
    · have hv : v ∈ G.universalVerts := mem.mp (huv ▸ mem.mpr hu)
      rw [shift_eq hu, shift_eq hv] at huv
      exact congrArg Subtype.val (hshift (Subtype.ext huv))
    · have hv : v ∉ G.universalVerts := fun hv => hu (mem.mp (huv.symm ▸ mem.mpr hv))
      rwa [fix hu, fix hv] at huv
  refine ⟨fun v => {f v}, ⟨fun _ => Connected.of_subsingleton, ?_, ?_⟩, Or.inl ?_⟩
  · intro u v huv
    exact Set.disjoint_singleton.mpr (hf.ne huv)
  · intro u v huv
    refine ⟨f u, rfl, f v, rfl, ?_⟩
    by_cases hu : u ∈ G.universalVerts
    · exact (show G.IsUniversal (f u) from mem.mpr hu) (hf.ne huv.ne)
    by_cases hv : v ∈ G.universalVerts
    · exact ((show G.IsUniversal (f v) from mem.mpr hv) (hf.ne huv.ne.symm)).symm
    · rw [fix hu, fix hv]
      exact huv
  · refine ⟨(e.symm 0).val, fun v hv => ?_⟩
    have hv' : v ∈ G.universalVerts := mem.mp ((Set.mem_singleton_iff.mp hv) ▸ (e.symm 0).property)
    have hs : e.symm 0 = shift ⟨v, hv'⟩ := Subtype.ext ((Set.mem_singleton_iff.mp hv).trans (shift_eq hv'))
    exact Nat.noConfusion (e.symm.injective hs)

private theorem proper_of_core {V : Type*} (G : SimpleGraph V)
    (h : ∃ B, IsSelfMinorModel (G.induce G.universalVertsᶜ) B ∧
      IsProperModel (G.induce G.universalVertsᶜ) B) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  obtain ⟨B, hm, hp⟩ := h
  let C (v : V) := if hv : v ∈ G.universalVerts then {v} else Subtype.val '' B ⟨v, hv⟩
  have universal {v : V} (hv : v ∈ G.universalVerts) : C v = {v} := dif_pos hv
  have core {v : V} (hv : v ∉ G.universalVerts) : C v = Subtype.val '' B ⟨v, hv⟩ := dif_neg hv
  have mem {x v : V} (hx : x ∈ C v) : x ∈ G.universalVerts ↔ v ∈ G.universalVerts := by
    by_cases hv : v ∈ G.universalVerts
    · rw [universal hv, Set.mem_singleton_iff] at hx
      rw [hx]
    · rw [core hv] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact iff_of_false y.property hv
  have conn (v : V) : (G.induce (C v)).Connected := by
    by_cases hv : v ∈ G.universalVerts
    · rw [universal hv]
      exact Connected.of_subsingleton
    · rw [core hv]
      let i : (G.induce G.universalVertsᶜ).induce (B ⟨v, hv⟩) →g
          G.induce (Subtype.val '' B ⟨v, hv⟩) :=
        { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
          map_rel' := fun h => h }
      apply (hm.1 ⟨v, hv⟩).map i
      intro y
      obtain ⟨x, hx, hxy⟩ := y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have edge_universal {u v : V} (hu : u ∈ G.universalVerts) (huv : u ≠ v) :
      ∃ x ∈ C u, ∃ y ∈ C v, G.Adj x y := by
    have hu' : G.IsUniversal u := hu
    rw [universal hu]
    by_cases hv : v ∈ G.universalVerts
    · rw [universal hv]
      exact ⟨u, rfl, v, rfl, hu' huv⟩
    · obtain ⟨y⟩ := (conn v).nonempty
      exact ⟨u, rfl, y.val, y.property, hu' (fun hy => hv ((mem y.property).mp (hy ▸ hu)))⟩
  refine ⟨C, ⟨conn, ?_, ?_⟩, ?_⟩
  · intro u v huv
    apply Set.disjoint_left.mpr
    intro x hxu hxv
    by_cases hx : x ∈ G.universalVerts
    · rw [universal ((mem hxu).mp hx), Set.mem_singleton_iff] at hxu
      rw [universal ((mem hxv).mp hx), Set.mem_singleton_iff] at hxv
      exact huv (hxu.symm.trans hxv)
    · have hu : u ∉ G.universalVerts := fun hu => hx ((mem hxu).mpr hu)
      have hv : v ∉ G.universalVerts := fun hv => hx ((mem hxv).mpr hv)
      rw [core hu] at hxu
      rw [core hv] at hxv
      exact Set.disjoint_left.mp
        (Set.disjoint_image_of_injective Subtype.val_injective
          (hm.2.1 (fun h => huv (congrArg Subtype.val h)))) hxu hxv
  · intro u v huv
    by_cases hu : u ∈ G.universalVerts
    · exact edge_universal hu huv.ne
    by_cases hv : v ∈ G.universalVerts
    · obtain ⟨y, hy, x, hx, hyx⟩ := edge_universal hv huv.ne.symm
      exact ⟨x, hx, y, hy, hyx.symm⟩
    · rw [core hu, core hv]
      obtain ⟨x, hx, y, hy, hxy⟩ := hm.2.2 ⟨u, hu⟩ ⟨v, hv⟩ huv
      exact ⟨x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hxy⟩
  · rcases hp with ⟨w, hw⟩ | ⟨v, hv⟩ | ⟨u, v, x, y, huv, hn, hx, hy, hxy⟩
    · refine Or.inl ⟨w.val, fun v hv => ?_⟩
      have hv' : v ∉ G.universalVerts := fun h => w.property ((mem hv).mpr h)
      rw [core hv'] at hv
      obtain ⟨z, hz, hzw⟩ := hv
      exact hw ⟨v, hv'⟩ (Subtype.ext hzw ▸ hz)
    · refine Or.inr (Or.inl ⟨v.val, ?_⟩)
      rw [core v.property]
      exact hv.image Subtype.val_injective
    · refine Or.inr (Or.inr ⟨u.val, v.val, x.val, y.val, fun h => huv (Subtype.ext h),
        hn, ?_, ?_, hxy⟩)
      · rw [core u.property]
        exact ⟨x, hx, rfl⟩
      · rw [core v.property]
        exact ⟨y, hy, rfl⟩

/-- A proper self-minor of the infinite core suffices when the universal vertices are finite. -/
theorem core_local (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V)
    (h : ∀ [Infinite (↥(G.universalVertsᶜ))],
      ∃ B, IsSelfMinorModel (G.induce G.universalVertsᶜ) B ∧
        IsProperModel (G.induce G.universalVertsᶜ) B) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  by_cases hu : G.universalVerts.Finite
  · let _ := hu.infinite_compl.to_subtype
    exact proper_of_core G h
  · exact proper_of_infinite_universalVerts G hu


end SeymourFinite

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R6.H1 := SeymourFinite.core_local
