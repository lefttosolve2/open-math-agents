-- Upstream: statements/mo-325702.lean (declaration OMA.S_mo_325702.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_325702
import Mathlib

namespace OMA.S_mo_325702

theorem forces_lob (F : KripkeFrame) (V : ℕ → F.W → Prop) (w : F.W) :
    Forces F V w lobAxiom ↔
      ((∀ y, F.R w y → (∀ z, F.R y z → V 0 z) → V 0 y) → ∀ y, F.R w y → V 0 y) := by
  simp only [lobAxiom, Forces]

theorem cwf_min (F : KripkeFrame) (h : ConverselyWellFounded F) (S : Set F.W)
    (hS : S.Nonempty) : ∃ m ∈ S, ∀ u, F.R m u → u ∉ S := by
  obtain ⟨m, hm, hmin⟩ := h.has_min S hS
  exact ⟨m, hm, fun u hu huS => hmin u huS hu⟩

theorem lob_trans (F : KripkeFrame) (h : ValidOnFrame F lobAxiom) : TransitiveFrame F := by
  intro x y z hxy hyz
  let V : ℕ → F.W → Prop := fun _ u => F.R x u ∧ ∀ v, F.R u v → F.R x v
  have := (forces_lob F V x).1 (h V x) (fun u hxu hu => ⟨hxu, fun v huv => (hu v huv).1⟩) y hxy
  exact this.2 z hyz

theorem lob_cwf (F : KripkeFrame) (h : ValidOnFrame F lobAxiom) : ConverselyWellFounded F := by
  unfold ConverselyWellFounded
  rw [WellFounded.wellFounded_iff_has_min]
  intro S hS
  by_contra hne
  push_neg at hne
  obtain ⟨x, hx⟩ := hS
  let V : ℕ → F.W → Prop := fun _ u => u ∉ S
  have key := (forces_lob F V x).1 (h V x) (fun y _ hy hyS => by
    obtain ⟨z, hzS, hyz⟩ := hne y hyS
    exact hy z hyz hzS)
  obtain ⟨z, hzS, hxz⟩ := hne x hx
  exact key z hxz hzS

theorem trans_cwf_lob (F : KripkeFrame) (ht : TransitiveFrame F)
    (hw : ConverselyWellFounded F) : ValidOnFrame F lobAxiom := by
  intro V w
  rw [forces_lob]
  intro hyp u hwu
  induction u using hw.induction with
  | _ u IH =>
    exact hyp u hwu (fun v huv => IH v huv (ht _ _ _ hwu huv))

theorem fixpoint (F : KripkeFrame) (T : (F.W → Prop) → (F.W → Prop))
    (hw : ConverselyWellFounded F) (hT : IsModalized F T) :
    ∃ P : F.W → Prop, (∀ w, T P w ↔ P w) ∧
      ∀ Q : F.W → Prop, (∀ w, T Q w ↔ Q w) → ∀ w, Q w ↔ P w := by
  let P : F.W → Prop := hw.fix (fun w IH => T (fun u => ∃ h : F.R w u, IH u h) w)
  have hP : ∀ w, P w = T (fun u => ∃ h : F.R w u, P u) w := fun w => hw.fix_eq _ w
  have hfix : ∀ w, T P w ↔ P w := by
    intro w
    rw [hP w]
    exact hT _ _ w (fun u hu => ⟨fun h => ⟨hu, h⟩, fun ⟨_, h⟩ => h⟩)
  refine ⟨P, hfix, fun Q hQ w => ?_⟩
  induction w using hw.induction with
  | _ w IH =>
    rw [← hQ w, ← hfix w]
    exact hT Q P w (fun u hu => IH u hu)

end OMA.S_mo_325702

open OMA.S_mo_325702 in
theorem OMA.solution : type_of% @OMA.S_mo_325702.main := by
  refine ⟨fun F => ⟨fun h => ⟨lob_trans F h, lob_cwf F h⟩, fun h => trans_cwf_lob F h.1 h.2⟩,
    fun F hw => ⟨cwf_min F hw, ?_⟩, fun F T hw hT => fixpoint F T hw hT, fun F => ?_⟩
  · rintro ⟨f, hf⟩
    obtain ⟨m, ⟨n, rfl⟩, hm⟩ := cwf_min F hw (Set.range f) ⟨f 0, 0, rfl⟩
    exact hm (f (n + 1)) (hf n) ⟨n + 1, rfl⟩
  · have hmod : IsModalized F (negBoxOp F) := by
      intro P Q w h
      unfold negBoxOp
      exact not_congr (forall_congr' fun u => imp_congr_right fun hu => h u hu)
    refine ⟨hmod, fun hv => ?_⟩
    obtain ⟨P, hP, hu⟩ := fixpoint F (negBoxOp F) (lob_cwf F hv) hmod
    refine ⟨P, hP, hu, fun w hw hPw => ?_⟩
    exact ((hP w).2 hPw) (fun u hwu => absurd hwu (hw u))
