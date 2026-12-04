import OMAStatements.S_mo_480418
import Mathlib

theorem OMA.mo480418_memD (n : ℕ) (f : Fin n → Fin n) :
    f ∈ OMA.S_mo_480418.Dset n ↔ (∀ i, i ≤ f i) ∧ Monotone f := by
  unfold OMA.S_mo_480418.Dset
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨h1, fun i j hij => ?_⟩
    by_cases hj : j ≤ f i
    · exact h2 i j hij hj
    · exact le_trans (le_of_lt (lt_of_not_ge hj)) (h1 j)
  · rintro ⟨h1, h2⟩
    exact ⟨Finset.mem_univ _, h1, fun i j hij _ => h2 hij⟩

theorem OMA.mo480418_c0 : ∀ n ≤ 5,
    (OMA.S_mo_480418.Tset n).card = (OMA.S_mo_480418.Dset n).card := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_480418.main := by
  refine ⟨fun n hn => ?_, fun n => ?_⟩
  · exact OMA.mo480418_c0 n hn
  · have Psup : ∀ ⦃s t : Fin n → Fin n⦄, s ∈ OMA.S_mo_480418.Dset n →
        t ∈ OMA.S_mo_480418.Dset n → s ⊔ t ∈ OMA.S_mo_480418.Dset n := by
      intro s t hs ht
      rw [OMA.mo480418_memD] at hs ht ⊢
      exact ⟨fun i => le_trans (hs.1 i) le_sup_left, hs.2.sup ht.2⟩
    have Pinf : ∀ ⦃s t : Fin n → Fin n⦄, s ∈ OMA.S_mo_480418.Dset n →
        t ∈ OMA.S_mo_480418.Dset n → s ⊓ t ∈ OMA.S_mo_480418.Dset n := by
      intro s t hs ht
      rw [OMA.mo480418_memD] at hs ht ⊢
      exact ⟨fun i => le_inf (hs.1 i) (ht.1 i), hs.2.inf ht.2⟩
    exact ⟨Subtype.distribLattice Psup Pinf, fun f g => Iff.rfl⟩
