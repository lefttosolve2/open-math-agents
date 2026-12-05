import OMAStatements.S_arxiv_1805_04219
import Mathlib

open OMA.S_arxiv_1805_04219

universe u v

namespace OMAaux

variable {L : Type v} [Lattice L] [BoundedOrder L] {X : Type u}

theorem ultra_ext (d1 d2 : Ultra L X) (h : d1.dist = d2.dist) : d1 = d2 := by
  rcases d1 with ⟨a1, b1, c1, e1⟩
  rcases d2 with ⟨a2, b2, c2, e2⟩
  obtain rfl : a1 = a2 := h
  rfl

theorem eqfam_ext (F1 F2 : EqFamily L X) (h : F1.rel = F2.rel) : F1 = F2 := by
  rcases F1 with ⟨a1, b1, c1, e1⟩
  rcases F2 with ⟨a2, b2, c2, e2⟩
  obtain rfl : a1 = a2 := h
  rfl

theorem rel_mono (F : EqFamily L X) {a b : L} (hab : a ≤ b) {x y : X} (h : F.rel a x y) :
    F.rel b x y := by
  have h1 : F.rel a = F.rel a ⊓ F.rel b := by
    rw [← F.meet_rel, inf_eq_left.mpr hab]
  rw [h1] at h
  exact (Setoid.inf_iff_and.mp h).2

theorem rel_inf (F : EqFamily L X) (x y : X) (s : Finset L) (hs : ∀ a ∈ s, F.rel a x y) :
    F.rel (s.inf id) x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]
    exact Setoid.eq_top_iff.mp F.top_rel x y
  | insert a s ha ih =>
    rw [Finset.inf_insert, F.meet_rel]
    exact Setoid.inf_iff_and.mpr
      ⟨hs a (Finset.mem_insert_self a s), ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))⟩

theorem key [Finite L] (F : EqFamily L X) (x y : X) : ∃ m : L, ∀ a, m ≤ a ↔ F.rel a x y := by
  classical
  haveI := Fintype.ofFinite L
  refine ⟨(Finset.univ.filter (fun a => F.rel a x y)).inf id, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact rel_mono F h (rel_inf F x y _ (fun b hb => (Finset.mem_filter.mp hb).2))
  · exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)

theorem aux (L : Type v) [Lattice L] [BoundedOrder L] [Finite L] :
    ∃ e : ∀ X : Type u, Ultra L X ≃ EqFamily L X,
      (∀ (X : Type u) (d : Ultra L X) (a : L) (x y : X),
        (e X d).rel a x y ↔ d.dist x y ≤ a) ∧
      (∀ (X Y : Type u) (d : Ultra L X) (d' : Ultra L Y)
        (S : Set X) (f : S → Y),
        (∀ x y : S, d'.dist (f x) (f y) = d.dist x y) ↔
          Function.Injective f ∧
            ∀ (a : L) (x y : S), (e X d).rel a x y ↔ (e Y d').rel a (f x) (f y)) := by
  classical
  have hkey : ∀ (X : Type u) (F : EqFamily L X) (x y : X),
      ∃ m : L, ∀ a, m ≤ a ↔ F.rel a x y := fun X F x y => key F x y
  choose m hm using hkey
  let toF : ∀ X : Type u, Ultra L X → EqFamily L X := fun X d =>
    { rel := fun a => ⟨fun x y => d.dist x y ≤ a,
        ⟨fun x => by rw [(d.zero_iff x x).mpr rfl]; exact bot_le,
         fun {x y} h => by rw [d.symm]; exact h,
         fun {x y z} h1 h2 => (d.triangle x y z).trans (sup_le h1 h2)⟩⟩
      meet_rel := fun a b => Setoid.ext fun x y => by
        rw [Setoid.inf_iff_and]
        exact le_inf_iff
      bot_rel := Setoid.ext fun x y => by
        rw [Setoid.bot_def]
        exact le_bot_iff.trans (d.zero_iff x y)
      top_rel := Setoid.eq_top_iff.mpr fun x y => le_top }
  let invF : ∀ X : Type u, EqFamily L X → Ultra L X := fun X F =>
    { dist := m X F
      zero_iff := fun x y => by
        rw [← le_bot_iff, hm, F.bot_rel, Setoid.bot_def]
      symm := fun x y => le_antisymm
        ((hm X F x y _).mpr (Setoid.symm' _ ((hm X F y x _).mp le_rfl)))
        ((hm X F y x _).mpr (Setoid.symm' _ ((hm X F x y _).mp le_rfl)))
      triangle := fun x y z => (hm X F x z _).mpr (Setoid.trans' _
        (rel_mono F le_sup_left ((hm X F x y _).mp le_rfl))
        (rel_mono F le_sup_right ((hm X F y z _).mp le_rfl))) }
  refine ⟨fun X => ⟨toF X, invF X, ?_, ?_⟩, fun X d a x y => Iff.rfl, ?_⟩
  · intro d
    apply ultra_ext
    funext x y
    apply le_antisymm
    · exact (hm X (toF X d) x y (d.dist x y)).mpr le_rfl
    · exact (hm X (toF X d) x y (m X (toF X d) x y)).mp le_rfl
  · intro F
    apply eqfam_ext
    funext a
    apply Setoid.ext
    intro x y
    exact hm X F x y a
  · intro X Y d d' S f
    show (∀ x y : S, d'.dist (f x) (f y) = d.dist x y) ↔
      Function.Injective f ∧ ∀ (a : L) (x y : S), d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a
    constructor
    · intro h
      refine ⟨fun x y hxy => ?_, fun a x y => ?_⟩
      · have h1 := h x y
        rw [hxy, (d'.zero_iff _ _).mpr rfl] at h1
        exact Subtype.ext ((d.zero_iff _ _).mp h1.symm)
      · rw [h x y]
    · rintro ⟨-, h⟩ x y
      apply le_antisymm
      · exact (h (d.dist x y) x y).mp le_rfl
      · exact (h (d'.dist (f x) (f y)) x y).mpr le_rfl

end OMAaux

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  exact OMAaux.aux L
