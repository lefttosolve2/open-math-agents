import OMAStatements.S_mo_31767
import Mathlib

open OMA.S_mo_31767

namespace OMA.P31767

theorem chk : ∀ n < 9, ∀ k < n + 1,
    ((Finset.univ.filter fun x : Fin n → Fin 2 => ∑ i, (x i : ℕ) = k).image
        (fun x => lexIdx n x + 1) = Finset.Icc 1 (Nat.choose n k)) ∧
    (Finset.univ.filter fun x : Fin n → Fin 2 => ∑ i, (x i : ℕ) = k).card = Nat.choose n k := by
  decide +kernel

theorem bij {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℕ) (m : ℕ)
    (h1 : S.image g = Finset.Icc 1 m) (h2 : S.card = m) :
    Set.BijOn g (S : Set α) (Set.Icc 1 m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have : g a ∈ S.image g := Finset.mem_image_of_mem g ha
    rw [h1] at this
    simpa using this
  · apply Finset.injOn_of_card_image_eq
    rw [h1]; simp [h2]
  · intro b hb
    have : b ∈ S.image g := by rw [h1]; simpa using hb
    simpa using this

end OMA.P31767

theorem OMA.solution : type_of% @OMA.S_mo_31767.main := by
  intro n hn k hk
  obtain ⟨h1, h2⟩ := OMA.P31767.chk n (by omega) k (by omega)
  have := OMA.P31767.bij _ (fun x => lexIdx n x + 1) _ h1 h2
  simpa using this
