import OMAStatements.S_mo_207508
import Mathlib

namespace OMA.S_mo_207508
private abbrev D (X : Type) := Option {p : X × X // p.1 ≠ p.2}
private noncomputable def dm {X Y : Type} (f : X → Y) : D X → D Y := by
  classical
  exact fun t => t.bind fun p => if h : f p.val.1 = f p.val.2 then none else some ⟨(f p.val.1, f p.val.2), h⟩
private noncomputable def F : Endofunctor where
  obj := D
  map := dm
  map_id := by
    intro X x
    rcases x with _ | ⟨⟨u,v⟩, h⟩
    · rfl
    · simp [dm,h]
  map_comp := by
    intro X Y Z f g x
    rcases x with _ | ⟨⟨u,v⟩, h⟩
    · rfl
    · by_cases e : f u = f v <;> simp [dm, Function.comp_def, e]

private theorem surj {X Y : Type} (f : X → Y) (hf : Function.Surjective f) : Function.Surjective (F.map f) := by
  obtain ⟨s,hs⟩ := hf.hasRightInverse
  intro y
  refine ⟨F.map s y, ?_⟩
  rw [← F.map_comp, show f ∘ s = id from funext hs, F.map_id]

private theorem bij {X Y : Type} (f : X → Y) (hf : Function.Bijective f) : Function.Bijective (F.map f) := by
  refine ⟨?_,surj f hf.2⟩
  obtain ⟨s,hs⟩ := hf.2.hasRightInverse
  have hl : s ∘ f = id := funext fun x => hf.1 (hs (f x))
  intro x y e
  have h := congrArg (F.map s) e
  simpa only [← F.map_comp, hl, F.map_id] using h

end OMA.S_mo_207508

open OMA.S_mo_207508 in
theorem OMA.solution : type_of% @OMA.S_mo_207508.main := by
  let a : Bool → ℕ := fun _ => 0
  let b : Bool → Bool := id
  let f : ℕ → Bool := fun n => decide (n ≠ 0)
  let g : Bool → Bool := fun _ => false
  refine ⟨F, @bij, @surj, Bool, ℕ, Bool, Bool, a,b,f,g, ?_⟩
  have hc : Cartesian a b f g := by
    refine ⟨fun _ => rfl, ?_⟩
    intro x y h
    have hx : x = 0 := by simpa [f,g] using h
    exact ⟨y, ⟨hx.symm,rfl⟩, fun _ hp => hp.2⟩
  let t : D ℕ := some ⟨(1,2), by decide⟩
  have ht : F.map f t = F.map g none := by simp [F,t,dm,f]
  have ha : ∀ z, F.map a z ≠ t := by
    intro z
    cases z <;> simp [F,dm,a,t]
  refine ⟨hc, ?_, ⟨hc.1, ?_, fun x y h => (hc.2 x y h).exists⟩, ?_⟩
  · intro h
    obtain ⟨z,hz,_⟩ := h.2 t none ht
    exact ha z hz.1
  · intro v
    cases v
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · intro h
    obtain ⟨z,hz⟩ := h.2.2 t none ht
    exact ha z hz.1
