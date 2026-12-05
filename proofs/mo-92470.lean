import OMAStatements.S_mo_92470
import Mathlib

open Finset OMA.S_mo_92470

lemma OMA.mo92470_card {m k : ℕ} (A : Fin m → Fin k → ℕ) : (sums A).card ≤ 2 ^ k := by
  classical
  unfold sums
  refine le_trans Finset.card_image_le ?_
  simp

lemma OMA.mo92470_mem {m k : ℕ} (A : Fin m → Fin k → ℕ) (y : Fin m → ℤ) :
    y ∈ sums A ↔ ∃ x, selectedSum A x = y := by
  classical
  unfold sums
  simp

lemma OMA.mo92470_split {m n : ℕ} (A : Fin m → Fin n → ℕ) (x : Fin n → Bool) :
    selectedSum A x =
      selectedSum (fun i j => A i (halfSplit n (Sum.inl j)))
          (fun j => x (halfSplit n (Sum.inl j))) +
        selectedSum (fun i j => A i (halfSplit n (Sum.inr j)))
          (fun j => x (halfSplit n (Sum.inr j))) := by
  funext i
  simp only [selectedSum, Pi.add_apply]
  rw [← Equiv.sum_comp (halfSplit n), Fintype.sum_sum_type]

theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  intro m n B A b _ _ L R target
  refine ⟨OMA.mo92470_card L, OMA.mo92470_card R, ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨selectedSum L (fun j => x (halfSplit n (Sum.inl j))),
      (OMA.mo92470_mem _ _).2 ⟨_, rfl⟩, ?_⟩
    rw [OMA.mo92470_mem]
    refine ⟨fun j => x (halfSplit n (Sum.inr j)), ?_⟩
    rw [← hx, OMA.mo92470_split A x]
    abel
  · rintro ⟨y, hy, hR⟩
    rw [OMA.mo92470_mem] at hy hR
    obtain ⟨u, hu⟩ := hy
    obtain ⟨v, hv⟩ := hR
    refine ⟨fun j => Sum.elim u v ((halfSplit n).symm j), ?_⟩
    rw [OMA.mo92470_split]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    change selectedSum L u + selectedSum R v = target
    rw [hu, hv]
    abel
