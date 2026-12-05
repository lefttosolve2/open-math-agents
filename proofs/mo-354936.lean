import OMAStatements.S_mo_354936
import Mathlib

open Finset
open OMA.S_mo_354936

theorem OMA.solution : type_of% @OMA.S_mo_354936.main := by
  classical
  intro p q n m hp hq hpq A hA P Q vanish
  constructor
  · rintro ⟨d, h1, h2⟩
    refine ⟨(fun i => (d (.inl i)).val), (fun i => (d (.inr i)).val), h1, h2, ?_⟩
    rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
    refine ⟨d, d.injective, ?_⟩
    intro i
    cases i with
    | inl j =>
      have ht : d (.inl j) ∈ A.attach ∧
          ((d (.inl j)).val : ZMod p) = (d (.inl j)).val :=
        ⟨Finset.mem_attach A _, rfl⟩
      change d (.inl j) ∈ (Finset.univ.filter (fun x : A => compatible (fun i => ((d (.inl i)).val : ZMod p)) (fun i => ((d (.inr i)).val : ZMod q)) (.inl j) x.val))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [compatible]⟩
    | inr j =>
      have ht : d (.inr j) ∈ A.attach ∧
          ((d (.inr j)).val : ZMod q) = (d (.inr j)).val :=
        ⟨Finset.mem_attach A _, rfl⟩
      change d (.inr j) ∈ (Finset.univ.filter (fun x : A => compatible (fun i => ((d (.inl i)).val : ZMod p)) (fun i => ((d (.inr i)).val : ZMod q)) (.inr j) x.val))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [compatible]⟩
  · rintro ⟨u, v, h1, h2, hh⟩
    rw [Finset.all_card_le_biUnion_card_iff_exists_injective] at hh
    obtain ⟨f, hf, hmem⟩ := hh
    have hfin : Fintype.card (Fin n ⊕ Fin m) = Fintype.card A := by
      simp
      omega
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hfin⟩
    let d : (Fin n ⊕ Fin m) ≃ A := Equiv.ofBijective f hbij
    have hu : ∀ i, ((f (.inl i)).val : ZMod p) = u i := by
      intro i
      have ht := hmem (.inl i)
      have ht' : f (.inl i) ∈ A.attach ∧ ((f (.inl i)).val : ZMod p) = u i := by
        change f (.inl i) ∈ (Finset.univ.filter (fun x : A => compatible u v (.inl i) x.val)) at ht
        exact ⟨Finset.mem_attach A _, by simpa [compatible] using (Finset.mem_filter.mp ht).2⟩
      exact ht'.2
    have hv : ∀ i, ((f (.inr i)).val : ZMod q) = v i := by
      intro i
      have ht := hmem (.inr i)
      have ht' : f (.inr i) ∈ A.attach ∧ ((f (.inr i)).val : ZMod q) = v i := by
        change f (.inr i) ∈ (Finset.univ.filter (fun x : A => compatible u v (.inr i) x.val)) at ht
        exact ⟨Finset.mem_attach A _, by simpa [compatible] using (Finset.mem_filter.mp ht).2⟩
      exact ht'.2
    refine ⟨d, ?_, ?_⟩
    · change (MvPolynomial.eval (fun i => ((f (.inl i)).val : ZMod p)) P = 0 ↔ vanish = true)
      rw [show (fun i => ((f (.inl i)).val : ZMod p)) = u from funext hu]
      exact h1
    · change (MvPolynomial.eval (fun i => ((f (.inr i)).val : ZMod q)) Q = 0 ↔ vanish = true)
      rw [show (fun i => ((f (.inr i)).val : ZMod q)) = v from funext hv]
      exact h2
