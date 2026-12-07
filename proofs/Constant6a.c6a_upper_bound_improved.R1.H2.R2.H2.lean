import OMAReductions.R_Constant6a_c6a_upper_bound_improved_R1_H2_R2


namespace FranklTable

open scoped Classical

/-- Strict-majority principal ideals that separate points give a union-closed family
in which each coordinate occurs in strictly fewer than half the sets. -/
theorem reconstruct {α : Type*} [Fintype α] [SemilatticeSup α]
    (hcard : 2 ≤ Fintype.card α)
    (hsep : ∀ x y : α, x ≠ y → ∃ z : α,
      Fintype.card α < 2 * (Finset.univ.filter (fun t : α => t ≤ z)).card ∧
      (x ≤ z ↔ ¬ y ≤ z)) :
    ∃ A : Finset (Finset ℕ), A.card = Fintype.card α ∧ A.Nonempty ∧ A ≠ {∅} ∧
      (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) ∧
      ∀ i : ℕ, 2 * (A.filter (fun X => i ∈ X)).card < A.card := by
  classical
  let label : α ↪ ℕ := (Fintype.equivFin α).toEmbedding.trans Fin.valEmbedding
  let majority (z : α) : Prop :=
    Fintype.card α < 2 * (Finset.univ.filter (fun t : α => t ≤ z)).card
  let encode (x : α) : Finset ℕ :=
    (Finset.univ.filter (fun z => majority z ∧ ¬ x ≤ z)).map label
  have hmem (x z : α) : label z ∈ encode x ↔ majority z ∧ ¬ x ≤ z := by
    simp [encode, Finset.mem_map']
  have hinjective : Function.Injective encode := by
    intro x y hxy
    by_contra hne
    obtain ⟨z, hz, hzy⟩ := hsep x y hne
    have hsame : (majority z ∧ ¬ x ≤ z) ↔ (majority z ∧ ¬ y ≤ z) := by
      rw [← hmem x z, ← hmem y z, hxy]
    change majority z at hz
    tauto
  have hsup (x y : α) : encode (x ⊔ y) = encode x ∪ encode y := by
    ext i
    simp only [encode, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, sup_le_iff, not_and_or]
    constructor
    · rintro ⟨z, ⟨hz, hx | hy⟩, hi⟩
      · exact Or.inl ⟨z, ⟨hz, hx⟩, hi⟩
      · exact Or.inr ⟨z, ⟨hz, hy⟩, hi⟩
    · rintro (⟨z, ⟨hz, hx⟩, hi⟩ | ⟨z, ⟨hz, hy⟩, hi⟩)
      · exact ⟨z, ⟨hz, Or.inl hx⟩, hi⟩
      · exact ⟨z, ⟨hz, Or.inr hy⟩, hi⟩
  let encoding : α ↪ Finset ℕ := ⟨encode, hinjective⟩
  let A := Finset.univ.map encoding
  have hA : A.card = Fintype.card α := by simp [A]
  refine ⟨A, hA, Finset.card_pos.mp (by omega), ?_, ?_, ?_⟩
  · intro heq
    rw [heq, Finset.card_singleton] at hA
    omega
  · intro X hX Y hY
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hX
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hY
    exact Finset.mem_map.mpr ⟨x ⊔ y, Finset.mem_univ _, hsup x y⟩
  · intro i
    rw [hA]
    change 2 * ((Finset.univ.map encoding).filter (fun X => i ∈ X)).card < Fintype.card α
    rw [Finset.filter_map, Finset.card_map]
    by_cases hi : ∃ z : α, majority z ∧ label z = i
    · obtain ⟨z, hz, rfl⟩ := hi
      have hfilter : (Finset.univ.filter ((fun X : Finset ℕ => label z ∈ X) ∘ encoding)) =
          Finset.univ.filter (fun t : α => ¬ t ≤ z) := by
        ext t
        change t ∈ Finset.univ.filter (fun x : α => label z ∈ encode x) ↔ _
        simp [hmem, hz]
      rw [hfilter]
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset α)) (p := fun t : α => t ≤ z)
      rw [Finset.card_univ] at hsum
      change Fintype.card α < 2 * (Finset.univ.filter (fun t : α => t ≤ z)).card at hz
      omega
    · have hfilter :
          (Finset.univ.filter ((fun X : Finset ℕ => i ∈ X) ∘ encoding)) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ht
        change i ∈ encode t at ht
        obtain ⟨z, hz, hzi⟩ := Finset.mem_map.mp ht
        exact hi ⟨z, (Finset.mem_filter.mp hz).2.1, hzi⟩
      rw [hfilter, Finset.card_empty]
      omega

end FranklTable

namespace FranklTable

theorem gap {A : Finset (Finset ℕ)} (hpos : 0 < A.card) (hne : A ≠ {∅})
    (huc : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (hbad : ∀ i : ℕ, 2*(A.filter (fun X => i ∈ X)).card < A.card) :
    Constant6a.C6a ≤ (((A.card - 1)/2 : ℕ) : ℝ) / A.card := by
  refine csSup_le ⟨0,by simp⟩ ?_
  intro c hc
  obtain ⟨i,hi⟩ := hc A hne huc
  apply (le_div_iff₀ (by exact_mod_cast hpos)).mpr
  apply hi.trans
  exact_mod_cast (show (A.filter (fun X => i ∈ X)).card ≤ (A.card-1)/2 by have := hbad i; omega)

theorem below_half {A : Finset (Finset ℕ)} (hpos : 0 < A.card) (hne : A ≠ {∅})
    (huc : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (hbad : ∀ i : ℕ, 2*(A.filter (fun X => i ∈ X)).card < A.card) :
    Constant6a.C6a < 1/2 := by
  apply (gap hpos hne huc hbad).trans_lt
  apply (div_lt_iff₀ (by exact_mod_cast hpos)).mpr
  have hh : 2*((A.card-1)/2) < A.card := by omega
  have hreal : (2 : ℝ)*(((A.card-1)/2 : ℕ) : ℝ) < A.card := by exact_mod_cast hh
  linarith

end FranklTable

open FranklTable

theorem OMA.solution : OMA.R_Constant6a_c6a_upper_bound_improved_R1_H2_R2.H2 := by
  classical
  intro n hn j hc ha hi hs
  letI : Max (Fin n) := ⟨j⟩
  let S : SemilatticeSup (Fin n) := SemilatticeSup.mk' hc ha hi
  have hn' : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨A,hA,hpos,hne,huc,hbad⟩ := @reconstruct (Fin n) inferInstance S hn' (by
    intro x y hxy
    obtain ⟨z,hz,h⟩ := hs x y hxy
    refine ⟨z,?_,h⟩
    rw [Fintype.card_fin]
    convert hz using 2 <;> congr 1 <;> ext t <;> simp [S,SemilatticeSup.mk'] <;> rfl)
  rw [Fintype.card_fin] at hA
  simpa only [hA] using gap (Finset.card_pos.mpr hpos) hne huc hbad
