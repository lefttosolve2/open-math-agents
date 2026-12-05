import OMAStatements.S_mo_404667
import Mathlib

open OMA.S_mo_404667

theorem OMA.solution : type_of% @OMA.S_mo_404667.main := by
  classical
  constructor
  · refine ⟨Unit, fun _ _ => True, inferInstance, ?_⟩
    refine ⟨⟨()⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intros; trivial
    · intros; trivial
    · intro x y; cases x; cases y; simp
    · intro x y h; exact False.elim (h trivial)
    · intro S hS
      refine ⟨(), ?_⟩
      intro y
      constructor
      · intro _
        obtain ⟨z, hz⟩ := hS
        exact ⟨z, hz, z, trivial, trivial⟩
      · intro _
        exact ⟨(), trivial, trivial⟩
  · intro N mem h
    by_contra hfinite
    haveI : Finite N := not_infinite_iff_finite.mp hfinite
    letI : Fintype N := Fintype.ofFinite N
    obtain ⟨hext, ⟨e, hempty⟩, hpair⟩ := h
    let f : N → N := fun x => Classical.choose (hpair e x)
    have hf (x z : N) : mem z (f x) ↔ z = e ∨ z = x :=
      Classical.choose_spec (hpair e x) z
    have hinj : Function.Injective f := by
      intro x y hxy
      by_cases hxe : x = e
      · subst x
        have hy : mem y (f y) := (hf y y).2 (Or.inr rfl)
        rw [← hxy] at hy
        have : y = e := by simpa [hf] using hy
        exact this.symm
      · have hx : mem x (f y) := by
          rw [← hxy]
          exact (hf x x).2 (Or.inr rfl)
        exact ((hf y x).1 hx).resolve_left hxe
    have hsur : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
    obtain ⟨x, hx⟩ := hsur e
    have hm : mem e (f x) := (hf x e).2 (Or.inl rfl)
    rw [hx] at hm
    exact hempty e hm
