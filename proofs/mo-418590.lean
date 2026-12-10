import OMAStatements.S_mo_418590
import Mathlib

open OMA.S_mo_418590 in
theorem OMA.solution : type_of% @OMA.S_mo_418590.main := by
  have hpar : ∀ {Y : Type} [TopologicalSpace Y] (f : Y → Arrow), Continuous (fun y => parity (f y)) →
      Continuous f := fun f hf => continuous_induced_rng.mpr hf
  have hp : Continuous parity := continuous_induced_dom
  refine ⟨fun x y => ?_, continuous_top, continuous_top, ?_, ?_, ?_, ?_⟩
  · rw [inseparable_iff_forall_isOpen]
    intro s hs
    rcases (TopologicalSpace.isOpen_top_iff s).mp hs with h | h <;> simp [h]
  · apply hpar; simp [identities, parity]; exact continuous_const
  · apply hpar
    have : (fun a => parity (inversion a)) = parity := by
      funext a; simp [inversion, parity, Bool.xor_comm]
    rw [this]; exact hp
  · apply hpar
    have : (fun p : Composable => parity (multiplication p)) =
        fun p => Bool.xor (parity p.val.1) (parity p.val.2) := by
      funext p
      obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, h⟩ := p
      simp only at h
      subst h
      simp [multiplication, parity]
    rw [this]
    have h1 : Continuous (fun p : Composable => parity p.val.1) :=
      hp.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous (fun p : Composable => parity p.val.2) :=
      hp.comp (continuous_snd.comp continuous_subtype_val)
    exact (continuous_of_discreteTopology (f := fun q : Bool × Bool => Bool.xor q.1 q.2)).comp
      (h1.prodMk h2)
  · rintro ⟨r, η, hη, h⟩
    have hc : Continuous (fun x => parity (η x)) := hp.comp hη
    have ho := (isOpen_discrete {parity (η ⟨false⟩)}).preimage hc
    rcases (TopologicalSpace.isOpen_top_iff _).mp ho with h' | h'
    · have : (⟨false⟩ : Objects) ∈ (fun x => parity (η x)) ⁻¹' {parity (η ⟨false⟩)} := rfl
      rw [h'] at this; exact this
    · have : (⟨true⟩ : Objects) ∈ (fun x => parity (η x)) ⁻¹' {parity (η ⟨false⟩)} := by
        rw [h']; trivial
      simp only [Set.mem_preimage, Set.mem_singleton_iff, parity, (h _).1, (h _).2] at this
      cases r.down <;> simp at this
