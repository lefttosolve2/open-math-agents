import OMAStatements.S_mo_188609
import Mathlib

open OMA.S_mo_188609

private abbrev completeNat : Gr ℕ where
  V := Set.univ
  G := ⊤

private lemma completeNat_smallest :
    IsSmallest completeNat completeNat := by
  constructor
  · unfold HomEquiv
    exact ⟨⟨(SimpleGraph.Hom.id : completeNat.G →g completeNat.G)⟩, ⟨(SimpleGraph.Hom.id : completeNat.G →g completeNat.G)⟩⟩
  · intro D hD
    obtain ⟨_, ⟨f⟩⟩ := hD
    have hf : Function.Injective f := SimpleGraph.Hom.injective_of_top_hom f
    exact Cardinal.mk_le_of_injective hf

private abbrev isolatedNat : Gr ℕ where
  V := Set.univ
  G := SimpleGraph.fromRel (fun a b : (Set.univ : Set ℕ) => (a : ℕ) ≠ 0 ∧ (b : ℕ) ≠ 0)

private def embedCompleteToIsolated : completeNat.G →g isolatedNat.G where
  toFun v := ⟨(v : ℕ) + 1, by simp [isolatedNat]⟩
  map_rel' := by
    intro a b hab
    have hne : a ≠ b := (SimpleGraph.top_adj _ _).mp hab
    change (SimpleGraph.fromRel
      (fun a b : (Set.univ : Set ℕ) => (a : ℕ) ≠ 0 ∧ (b : ℕ) ≠ 0)).Adj _ _
    simp only [SimpleGraph.fromRel_adj]
    constructor
    · intro heq
      apply hne
      apply Subtype.ext
      have hh : (a : ℕ) + 1 = (b : ℕ) + 1 := by simpa using congrArg Subtype.val heq
      omega
    · exact Or.inl ⟨by omega, by omega⟩

private def embedIsolatedToComplete : isolatedNat.G →g completeNat.G where
  toFun v := ⟨(v : ℕ), by simp [completeNat]⟩
  map_rel' := by
    intro a b hab
    change (⊤ : SimpleGraph (Set.univ : Set ℕ)).Adj _ _
    rw [SimpleGraph.top_adj]
    intro heq
    apply (isolatedNat.G.ne_of_adj hab)
    exact Subtype.ext (congrArg Subtype.val heq)

private lemma isolatedHomEquivComplete :
    HomEquiv isolatedNat completeNat :=
  ⟨⟨embedIsolatedToComplete⟩, ⟨embedCompleteToIsolated⟩⟩

private lemma isolated_smallest :
    IsSmallest isolatedNat completeNat := by
  constructor
  · exact isolatedHomEquivComplete
  · intro D hD
    exact completeNat_smallest.2 D hD


private lemma isolated_no_iso :
    ¬ Nonempty (isolatedNat.G ≃g completeNat.G) := by
  rintro ⟨e⟩
  let z : (Set.univ : Set ℕ) := ⟨0, by simp⟩
  let w : (Set.univ : Set ℕ) := ⟨(e z : (Set.univ : Set ℕ)).val + 1, by simp⟩
  obtain ⟨v, hv⟩ := e.surjective w
  have hne : e z ≠ e v := by
    rw [hv]
    intro heq
    have hh := congrArg Subtype.val heq
    dsimp [w] at hh
    omega
  have hadj : completeNat.G.Adj (e z) (e v) :=
    (SimpleGraph.top_adj _ _).mpr hne
  have hback : isolatedNat.G.Adj z v := by
    have hh := e.symm.toHom.map_adj hadj
    simpa using hh
  have hnot : ¬ isolatedNat.G.Adj z v := by
    intro h
    change (SimpleGraph.fromRel
      (fun a b : (Set.univ : Set ℕ) => (a : ℕ) ≠ 0 ∧ (b : ℕ) ≠ 0)).Adj z v at h
    have hh := (SimpleGraph.fromRel_adj _ z v).mp h
    rcases hh.2 with ⟨h0,_⟩ | ⟨_,h0⟩
    · exact h0 rfl
    · exact h0 rfl
  exact hnot hback


private lemma no_statement1 : ¬ Statement1 ℕ := by
  intro h
  obtain ⟨X, hX, huniq⟩ := h completeNat
  obtain ⟨e₀⟩ := huniq completeNat completeNat_smallest
  obtain ⟨e₁⟩ := huniq isolatedNat isolated_smallest
  exact isolated_no_iso ⟨e₁.trans e₀.symm⟩

private def shiftComplete : completeNat.G →g completeNat.G :=
  embedIsolatedToComplete.comp embedCompleteToIsolated

private lemma shift_nosurj : ¬ Function.Surjective shiftComplete := by
  intro h
  obtain ⟨v, hv⟩ := h (⟨0, by simp⟩ : (Set.univ : Set ℕ))
  have hh := congrArg Subtype.val hv
  dsimp [shiftComplete, embedIsolatedToComplete, embedCompleteToIsolated] at hh
  omega

private lemma no_statement2 : ¬ Statement2 ℕ := by
  intro h
  exact shift_nosurj (h completeNat completeNat_smallest shiftComplete).2

theorem OMA.solution : type_of% @OMA.S_mo_188609.main := by
  constructor
  · intro h
    exact no_statement1 (h ℕ)
  · intro h
    exact no_statement2 (h ℕ)

