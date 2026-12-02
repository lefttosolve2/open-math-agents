import OMAStatements.S_mo_397528
import Mathlib

theorem OMA.gap_lt_397528 (g : ℕ) (S : AddSubmonoid ℕ)
    (hS : ((S : Set ℕ)ᶜ).encard = g) (n : ℕ) (hn : n ∉ S) : n < 2 * g := by
  have hf : ((S : Set ℕ)ᶜ).Finite := Set.finite_of_encard_eq_coe hS
  have hcard : hf.toFinset.card = g := by
    have := Set.Finite.encard_eq_coe_toFinset_card hf
    rw [hS] at this
    exact_mod_cast this.symm
  have hsub : Finset.range (n + 1) ⊆ hf.toFinset ∪ hf.toFinset.image (fun a => n - a) := by
    intro a ha
    rw [Finset.mem_range] at ha
    by_cases haS : a ∈ S
    · apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨n - a, ?_, by omega⟩
      rw [Set.Finite.mem_toFinset]
      intro h
      apply hn
      have := S.add_mem haS h
      rwa [show a + (n - a) = n by omega] at this
    · apply Finset.mem_union_left
      rw [Set.Finite.mem_toFinset]
      exact haS
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le hf.toFinset (hf.toFinset.image (fun a => n - a))
  have h3 := Finset.card_image_le (s := hf.toFinset) (f := fun a => n - a)
  simp only [Finset.card_range] at h1
  omega

theorem OMA.solution : type_of% @OMA.S_mo_397528.main := by
  intro g
  have hP : (𝒫 (Set.Iio (2 * g))).Finite := (Set.finite_Iio _).powerset
  have hinj : Function.Injective (fun S : AddSubmonoid ℕ => (S : Set ℕ)ᶜ) :=
    compl_injective.comp SetLike.coe_injective
  refine (hP.preimage hinj.injOn).subset ?_
  intro S hS
  simp only [Set.mem_preimage, Set.mem_powerset_iff]
  intro n hn
  exact OMA.gap_lt_397528 g S hS n hn

