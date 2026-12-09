import OMAStatements.S_mo_233632
import Mathlib

/-!
# `mo-233632`: the lattice-tiling criterion

For `Λ = A ℤ^n` with `det A ≠ 0`, a finite `T ⊆ ℤ^n` is a `Λ`-tile iff
`|T| = |det A|` and no difference of two distinct elements of `T` lies in `Λ`.
-/

namespace OMA

set_option linter.style.haveILetI false

open Matrix

theorem solution : type_of% @OMA.S_mo_233632.main := by
  intro n A T hdet
  -- The lattice as an additive subgroup.
  let f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := A.mulVecLin
  have hinj : Function.Injective f := by
    intro x y hxy
    refine Matrix.mulVec_injective_of_det_ne_zero hdet ?_
    simpa [f, Matrix.mulVecLin_apply] using hxy
  let L : AddSubgroup (Fin n → ℤ) := (LinearMap.range f).toAddSubgroup
  have hL : (L : Set (Fin n → ℤ)) = Set.range A.mulVec := by
    ext z
    simp [L, f]
  -- The index of `L` is `|det A|`.
  have hindex : Nat.card ((Fin n → ℤ) ⧸ L) = A.det.natAbs := by
    let N : Submodule ℤ (Fin n → ℤ) := LinearMap.range f
    have hLN : L = N.toAddSubgroup := rfl
    let b : Module.Basis (Fin n) ℤ (Fin n → ℤ) := Pi.basisFun ℤ (Fin n)
    let e : (Fin n → ℤ) ≃ₗ[ℤ] ↥N := LinearEquiv.ofInjective f hinj
    let bN : Module.Basis (Fin n) ℤ ↥N := b.map e
    have h := Submodule.natAbs_det_basis_change b N bN
    have hdetb : b.det (fun i => (bN i : Fin n → ℤ)) = A.det := by
      have hfun : (fun i => (bN i : Fin n → ℤ)) = fun i => A.mulVec (b i) := by
        funext i
        have h1 : ((bN i : ↥N) : Fin n → ℤ) = f (b i) := rfl
        rw [h1]
        simp [f]
      rw [hfun, Module.Basis.det_apply]
      congr 1
      ext i j
      rw [Module.Basis.toMatrix_apply]
      simp [b]
    rw [hLN]
    change Nat.card ((Fin n → ℤ) ⧸ N) = A.det.natAbs
    rw [← h]
    simpa [Function.comp_def] using congrArg Int.natAbs hdetb
  constructor
  · -- A tiling gives the cardinality and the difference condition.
    intro h
    have h' : S_mo_233632.IsTile T (L : Set (Fin n → ℤ)) := by
      simpa only [hL] using h
    have hdiff : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → u - v ∉ (L : Set (Fin n → ℤ)) := by
      intro u hu v hv huv hmem
      have hne : (0 : Fin n → ℤ) ≠ u - v := by
        intro h0
        exact huv (sub_eq_zero.mp h0.symm)
      have := h'.1 0 L.zero_mem (u - v) hmem hne u hu v hv
      exact this (by abel)
    have hcard : T.card = A.det.natAbs := by
      let φ : ↥T → (Fin n → ℤ) ⧸ L := fun u => QuotientAddGroup.mk (u : Fin n → ℤ)
      have hinjφ : Function.Injective φ := by
        intro u v huv
        have hmem : (u : Fin n → ℤ) - v ∈ L := by
          rw [← QuotientAddGroup.eq_iff_sub_mem]
          exact huv
        by_contra hne
        have huv' : (u : Fin n → ℤ) ≠ v := fun hh => hne (Subtype.ext hh)
        have hne0 : (0 : Fin n → ℤ) ≠ (u : Fin n → ℤ) - v := by
          intro h0
          exact huv' (sub_eq_zero.mp h0.symm)
        exact (h'.1 0 L.zero_mem ((u : Fin n → ℤ) - v) hmem hne0 u u.2 v v.2) (by abel)
      have hsurjφ : Function.Surjective φ := by
        intro q
        refine Quotient.inductionOn q ?_
        intro z
        obtain ⟨u, hu, l, hl, hz⟩ := h'.2 z
        refine ⟨⟨u, hu⟩, ?_⟩
        show QuotientAddGroup.mk (u : Fin n → ℤ) = QuotientAddGroup.mk z
        rw [hz, QuotientAddGroup.eq_iff_sub_mem]
        simpa using L.neg_mem hl
      have hcardT : Nat.card ↥T = T.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      have hbij := Nat.card_congr (Equiv.ofBijective φ ⟨hinjφ, hsurjφ⟩)
      rw [hcardT, hindex] at hbij
      exact hbij
    refine ⟨hcard, ?_⟩
    intro u hu v hv huv hmem
    rw [← hL] at hmem
    exact hdiff u hu v hv huv hmem
  · -- The cardinality and difference conditions give a tiling.
    rintro ⟨hcard, hdiff⟩
    have hdiff' : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → u - v ∉ (L : Set (Fin n → ℤ)) := by
      intro u hu v hv huv hmem
      rw [hL] at hmem
      exact hdiff u hu v hv huv hmem
    haveI hfin : Finite ((Fin n → ℤ) ⧸ L) := by
      have hne : Nat.card ((Fin n → ℤ) ⧸ L) ≠ 0 := by
        rw [hindex]
        exact Int.natAbs_ne_zero.mpr hdet
      exact (Nat.card_ne_zero.mp hne).2
    have hcardT : Nat.card ↥T = T.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    refine ⟨?_, ?_⟩
    · intro l₁ hl₁ l₂ hl₂ hne u hu v hv heq
      rw [← hL] at hl₁ hl₂
      have hmem : u - v ∈ L := by
        have hsub : u - v = l₂ - l₁ := by linear_combination heq
        rw [hsub]
        exact L.sub_mem hl₂ hl₁
      by_cases huv : u = v
      · subst huv
        exact hne (add_left_cancel heq)
      · exact hdiff' u hu v hv huv hmem
    · intro z
      let φ : ↥T → (Fin n → ℤ) ⧸ L := fun u => QuotientAddGroup.mk (u : Fin n → ℤ)
      have hinjφ : Function.Injective φ := by
        intro u v huv
        have hmem : (u : Fin n → ℤ) - v ∈ L := by
          rw [← QuotientAddGroup.eq_iff_sub_mem]
          exact huv
        by_contra hne
        have huv' : (u : Fin n → ℤ) ≠ v := fun hh => hne (Subtype.ext hh)
        exact hdiff' u u.2 v v.2 huv' hmem
      have hcards : Nat.card ↥T = Nat.card ((Fin n → ℤ) ⧸ L) := by
        rw [hcardT, hcard, hindex]
      have hbij : Function.Bijective φ := hinjφ.bijective_of_nat_card_le (le_of_eq hcards.symm)
      obtain ⟨u, hu_eq⟩ := hbij.2 (QuotientAddGroup.mk z)
      have hmem : (u : Fin n → ℤ) - z ∈ L := by
        rw [← QuotientAddGroup.eq_iff_sub_mem]
        exact hu_eq
      refine ⟨u, u.2, z - u, ?_, ?_⟩
      · rw [← hL]
        simpa using L.neg_mem hmem
      · abel

end OMA
