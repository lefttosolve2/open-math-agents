import OMAStatements.S_mo_359368
import Mathlib

open OMA.S_mo_359368

private theorem adj {R : Type} [CommRing R] : GaloisConnection (differences (R := R)) onePlus := by
  intro S I
  change Ideal.span _ ≤ I ↔ S ≤ onePlus I
  rw [Ideal.span_le]
  constructor
  · intro h x hx
    exact h ⟨x, hx, rfl⟩
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h hx

theorem OMA.solution : type_of% @OMA.S_mo_359368.main := by
  let S := (onePlus (⊥ : Ideal ℤ)).saturation
  have hm : (-1 : ℤ) ∈ S.toSubmonoid := by
    apply Submonoid.mem_saturation_iff.mpr
    refine ⟨-1, ?_⟩
    change (-1 : ℤ) * -1 - 1 ∈ (⊥ : Ideal ℤ)
    norm_num
  have hd : (-1 : ℤ) - 1 ∈ differences S.toSubmonoid := Ideal.subset_span ⟨-1, hm, rfl⟩
  refine ⟨fun R _ => ⟨adj, Submonoid.gc_saturation R⟩, ?_, ?_⟩
  · intro h
    have he := ((h S ⊥).mpr le_rfl) hd
    norm_num at he
  · intro h
    let I := differences S.toSubmonoid
    have hh : (onePlus I).saturation ≤ S := (h I S).mpr le_rfl
    have hx : (3 : ℤ) ∈ onePlus I := by
      change (3 : ℤ) - 1 ∈ I
      convert I.neg_mem hd using 1 <;> norm_num
    have hs : (3 : ℤ) ∈ S := hh (Submonoid.le_toSubmonoid_saturation hx)
    obtain ⟨y, hy⟩ := Submonoid.mem_saturation_iff.mp hs
    change 3 * y - 1 ∈ (⊥ : Ideal ℤ) at hy
    simp only [Submodule.mem_bot] at hy
    omega
