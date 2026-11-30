import OMAStatements.S_mo_447280
import Mathlib

open OMA.S_mo_447280

namespace OMA.Am49_447280

instance (n : ℕ) (τ : Finset (Finset (Fin n))) : Decidable (IsOpenFam τ) := by
  unfold IsOpenFam; infer_instance

def mid (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s ≠ ∅ ∧ s ≠ Finset.univ)

def fam (n : ℕ) (S : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  insert ∅ (insert Finset.univ S)

def vals (n : ℕ) : Finset ℕ :=
  (((mid n).powerset.filter (fun S => IsOpenFam (fam n S))).image (fun S => S.card + 2))

lemma fam_card (n : ℕ) (S : Finset (Finset (Fin (n+1)))) (hS : ∀ s ∈ S, s ≠ ∅ ∧ s ≠ Finset.univ) :
    (fam (n+1) S).card = S.card + 2 := by
  have hne : (∅ : Finset (Fin (n+1))) ≠ Finset.univ := by
    intro h
    have : (0 : Fin (n+1)) ∈ (Finset.univ : Finset (Fin (n+1))) := Finset.mem_univ _
    rw [← h] at this; simp at this
  unfold fam
  have h1 : Finset.univ ∉ S := fun h => (hS _ h).2 rfl
  have h2 : (∅ : Finset (Fin (n+1))) ∉ insert Finset.univ S := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hne, fun h => (hS _ h).1 rfl⟩
  rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1]

lemma key (n : ℕ) :
    {m : ℕ | ∃ τ : Finset (Finset (Fin (n+1))), IsOpenFam τ ∧ τ.card = m} = ↑(vals (n+1)) := by
  have hne : (∅ : Finset (Fin (n+1))) ≠ Finset.univ := by
    intro h
    have : (0 : Fin (n+1)) ∈ (Finset.univ : Finset (Fin (n+1))) := Finset.mem_univ _
    rw [← h] at this; simp at this
  ext m
  simp only [Set.mem_setOf_eq, vals, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨τ, ht, rfl⟩
    obtain ⟨h0, h1, -, -⟩ := id ht
    refine ⟨τ.filter (fun s => s ≠ ∅ ∧ s ≠ Finset.univ), ⟨?_, ?_⟩, ?_⟩
    · intro s hs
      simp only [Finset.mem_filter] at hs
      simp [mid, hs.2]
    · have : fam (n+1) (τ.filter (fun s => s ≠ ∅ ∧ s ≠ Finset.univ)) = τ := by
        ext s
        simp only [fam, Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro (rfl | rfl | ⟨h, -⟩) <;> assumption
        · intro hs
          by_cases a : s = ∅
          · exact Or.inl a
          · by_cases b : s = Finset.univ
            · exact Or.inr (Or.inl b)
            · exact Or.inr (Or.inr ⟨hs, a, b⟩)
      rw [this]; assumption
    · have e : fam (n+1) (τ.filter (fun s => s ≠ ∅ ∧ s ≠ Finset.univ)) = τ := by
        ext s
        simp only [fam, Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro (rfl | rfl | ⟨h, -⟩) <;> assumption
        · intro hs
          by_cases a : s = ∅
          · exact Or.inl a
          · by_cases b : s = Finset.univ
            · exact Or.inr (Or.inl b)
            · exact Or.inr (Or.inr ⟨hs, a, b⟩)
      have hc := fam_card n (τ.filter (fun s => s ≠ ∅ ∧ s ≠ Finset.univ))
        (fun s hs => (Finset.mem_filter.1 hs).2)
      rw [← hc, e]
  · rintro ⟨S, ⟨hS, hT⟩, rfl⟩
    refine ⟨fam (n+1) S, hT, ?_⟩
    have hS' : ∀ s ∈ S, s ≠ ∅ ∧ s ≠ Finset.univ := by
      intro s hs
      have := hS hs
      simp [mid] at this
      exact this
    exact fam_card n S hS'

end OMA.Am49_447280

open OMA.Am49_447280 in
theorem OMA.solution : type_of% @OMA.S_mo_447280.main := by
  refine ⟨?_, ?_⟩
  · rw [key 1]
    have : vals 2 = {2, 3, 4} := by decide +kernel
    rw [this]; simp
  · rw [key 2]
    have : vals 3 = {2, 3, 4, 5, 6, 8} := by decide +kernel
    rw [this]; simp
