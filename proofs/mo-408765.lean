import OMAStatements.S_mo_408765
import Mathlib

private def D408765 {w : ℕ} (p : Equiv.Perm (Fin (w + 1))) : Finset (Fin (w + 1)) :=
  (Finset.univ.filter (fun i : Fin w => p i.succ < p i.castSucc)).image (fun i => p i.castSucc)

private lemma first_iff_408765 {w : ℕ} (S : Finset (Fin (w + 1)))
    (p : Equiv.Perm (Fin (w + 1))) : OMA.S_mo_408765.First S p ↔ D408765 p ⊆ S := by
  unfold OMA.S_mo_408765.First D408765
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact h i (Finset.mem_filter.mp hi).2
  · intro h i hi
    exact h (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)

private lemma second_iff_408765 {w : ℕ} (B : Finset (Fin (w + 1)))
    (p : Equiv.Perm (Fin (w + 1))) : OMA.S_mo_408765.Second B p ↔ D408765 p = B := by
  unfold OMA.S_mo_408765.Second
  constructor
  · rintro ⟨hlast, h⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (h i).mp (Finset.mem_filter.mp hi).2
    · intro hx
      obtain ⟨j, rfl⟩ := p.surjective x
      have hj : j ≠ Fin.last w := fun e => hlast (e ▸ hx)
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h i).mpr hx⟩, rfl⟩
  · intro hD
    subst hD
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have hil : i.castSucc = Fin.last w := p.injective hi
      exact (Fin.castSucc_lt_last i).ne hil
    · intro hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    · intro hmem
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
      have hji' : j = i := Fin.castSucc_injective _ (p.injective hji)
      rw [← hji']
      exact (Finset.mem_filter.mp hj).2

private lemma alt_408765 {α : Type*} [DecidableEq α] (B D : Finset α) :
    ∑ S ∈ B.powerset, (-1 : ℤ) ^ (B.card - S.card) * (if D ⊆ S then (1 : ℤ) else 0) =
      if D = B then 1 else 0 := by
  have h1 : ∑ S ∈ B.powerset, (-1 : ℤ) ^ (B.card - S.card) * (if D ⊆ S then (1 : ℤ) else 0) =
      ∑ U ∈ B.powerset, (-1 : ℤ) ^ U.card * (if D ⊆ B \ U then (1 : ℤ) else 0) := by
    refine Finset.sum_nbij' (fun S => B \ S) (fun U => B \ U) ?_ ?_ ?_ ?_ ?_
    · intro S _
      exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro U _
      exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    · intro U hU
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)
    · intro S hS
      have hS' := Finset.mem_powerset.mp hS
      rw [Finset.card_sdiff_of_subset hS', Finset.sdiff_sdiff_eq_self hS']
  rw [h1]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  by_cases hDB : D ⊆ B
  · have hf : (B.powerset.filter fun U => D ⊆ B \ U) = (B \ D).powerset := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hU, hD⟩
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hU hx, fun hxD => (Finset.mem_sdiff.mp (hD hxD)).2 hx⟩
      · intro hU
        refine ⟨fun x hx => (Finset.mem_sdiff.mp (hU hx)).1, fun x hx => ?_⟩
        exact Finset.mem_sdiff.mpr
          ⟨hDB hx, fun hxU => (Finset.mem_sdiff.mp (hU hxU)).2 hx⟩
    rw [hf, Finset.sum_powerset_neg_one_pow_card]
    by_cases hEq : D = B
    · subst hEq
      simp
    · rw [if_neg hEq, if_neg]
      intro hempty
      apply hEq
      exact Finset.Subset.antisymm hDB (Finset.sdiff_eq_empty_iff_subset.mp hempty)
  · have hf : (B.powerset.filter fun U => D ⊆ B \ U) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro U _ hD
      exact hDB (fun x hx => (Finset.mem_sdiff.mp (hD hx)).1)
    rw [hf, Finset.sum_empty, if_neg]
    intro hEq
    exact hDB (hEq ▸ Finset.Subset.refl _)

theorem OMA.solution : type_of% @OMA.S_mo_408765.main := by
  intro w B
  classical
  refine ⟨?_, ?_⟩
  · intro p
    rw [second_iff_408765]
    constructor
    · intro hD
      refine ⟨B, ⟨Finset.Subset.refl _,
        (first_iff_408765 B p).mpr (hD ▸ Finset.Subset.refl _)⟩, ?_⟩
      rintro S ⟨hSB, hS⟩
      exact Finset.Subset.antisymm hSB (hD ▸ (first_iff_408765 S p).mp hS)
    · rintro ⟨S, ⟨hSB, hS⟩, huniq⟩
      have hDS := (first_iff_408765 S p).mp hS
      have hDB : D408765 p ⊆ B := hDS.trans hSB
      have e1 := huniq (D408765 p)
        ⟨hDB, (first_iff_408765 _ p).mpr (Finset.Subset.refl _)⟩
      have e2 := huniq B ⟨Finset.Subset.refl _, (first_iff_408765 B p).mpr hDB⟩
      rw [e1, e2]
  · have hfirst : ∀ S : Finset (Fin (w + 1)), OMA.S_mo_408765.firstCount S =
        ∑ p : Equiv.Perm (Fin (w + 1)), (if D408765 p ⊆ S then (1 : ℤ) else 0) := by
      intro S
      unfold OMA.S_mo_408765.firstCount
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
      congr 2
      ext p
      simp [first_iff_408765]
    have hsecond :
        (Nat.card {p : OMA.S_mo_408765.Tour w // OMA.S_mo_408765.Second B p} : ℤ) =
          ∑ p : Equiv.Perm (Fin (w + 1)), (if D408765 p = B then (1 : ℤ) else 0) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
      congr 2
      ext p
      simp [second_iff_408765]
    rw [hsecond]
    simp_rw [hfirst, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    exact (alt_408765 B (D408765 p)).symm
