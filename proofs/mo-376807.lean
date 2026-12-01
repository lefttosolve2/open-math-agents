import OMAStatements.S_mo_376807
import Mathlib

open FirstOrder FirstOrder.Language OMA.S_mo_376807


theorem OMA.solution : type_of% @OMA.S_mo_376807.main := by
  intro hL n hn A _ _ hA
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → groupLanguage.Sentence, S = fun m =>
      if h : 0 < m ∧ Nat.card A ∣ m then Classical.choose (hL m h.1 A h.2) else ⊥ := ⟨_, rfl⟩
  refine ⟨Formula.iSup (fun i : Fin (n + 1) =>
    (Sentence.cardGe groupLanguage (i : ℕ) ⊓ (Sentence.cardGe groupLanguage ((i : ℕ) + 1)).not)
      ⊓ S i), ?_⟩
  intro G _ _ hG
  have hc : Cardinal.mk G = (Nat.card G : Cardinal) := (Nat.cast_card).symm
  rw [show Sentence.Realize (M := G) (Formula.iSup (fun i : Fin (n + 1) =>
    (Sentence.cardGe groupLanguage (i : ℕ) ⊓ (Sentence.cardGe groupLanguage ((i : ℕ) + 1)).not)
      ⊓ S i)) ↔ ∃ i : Fin (n + 1), Sentence.Realize (M := G)
        ((Sentence.cardGe groupLanguage (i : ℕ) ⊓ (Sentence.cardGe groupLanguage ((i : ℕ) + 1)).not)
          ⊓ S i) from Formula.realize_iSup]
  simp only [Sentence.realize_inf, Sentence.realize_not, Sentence.realize_cardGe, hc]
  have hGpos : 0 < Nat.card G := Nat.card_pos
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, h3⟩
    have h1' : (i : ℕ) ≤ Nat.card G := by exact_mod_cast h1
    have h2' : ¬ ((i : ℕ) + 1 ≤ Nat.card G) := by exact_mod_cast h2
    have hi : (i : ℕ) = Nat.card G := by omega
    rw [hi, hSdef] at h3
    simp only at h3
    split_ifs at h3 with hcond
    · obtain ⟨K, hK, ⟨e⟩⟩ := (Classical.choose_spec (hL _ hcond.1 A hcond.2) G rfl).mp h3
      exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' K),
        e.surjective.comp (QuotientGroup.mk'_surjective K)⟩
    · exact absurd h3 (Sentence.not_realize_bot G)
  · rintro ⟨π, hπ⟩
    have hdiv : Nat.card A ∣ Nat.card G := by
      have e := QuotientGroup.quotientKerEquivOfSurjective π hπ
      rw [← Nat.card_congr e.toEquiv]
      exact Subgroup.card_quotient_dvd_card _
    refine ⟨⟨Nat.card G, by omega⟩, ⟨by simp, ?_⟩, ?_⟩
    · intro h
      have : Nat.card G + 1 ≤ Nat.card G := by exact_mod_cast h
      omega
    · show Sentence.Realize (M := G) (S (Nat.card G))
      rw [hSdef]
      simp only
      rw [dif_pos ⟨hGpos, hdiv⟩]
      exact (Classical.choose_spec (hL _ hGpos A hdiv) G rfl).mpr ⟨π.ker, inferInstance,
        ⟨QuotientGroup.quotientKerEquivOfSurjective π hπ⟩⟩
