import OMAStatements.S_mo_92470
import Mathlib

open OMA.S_mo_92470 in
theorem OMA.key_split {m n : ℕ} (A : Fin m → Fin n → ℕ) (x : Fin n → Bool) :
    selectedSum A x =
      selectedSum (fun i j => A i (halfSplit n (Sum.inl j))) (fun j => x (halfSplit n (Sum.inl j)))
      + selectedSum (fun i j => A i (halfSplit n (Sum.inr j))) (fun j => x (halfSplit n (Sum.inr j))) := by
  funext i
  simp only [selectedSum, Pi.add_apply]
  rw [← Equiv.sum_comp (halfSplit n), Fintype.sum_sum_type]

open OMA.S_mo_92470 in
theorem OMA.card_sums_le {m k : ℕ} (A : Fin m → Fin k → ℕ) : (sums A).card ≤ 2 ^ k := by
  classical
  unfold sums
  calc _ ≤ (Finset.univ : Finset (Fin k → Bool)).card := by convert Finset.card_image_le
    _ = 2 ^ k := by simp

open OMA.S_mo_92470 in
theorem OMA.mem_sums {m k : ℕ} (A : Fin m → Fin k → ℕ) (y : Fin m → ℤ) :
    y ∈ sums A ↔ ∃ x, selectedSum A x = y := by
  classical
  unfold sums
  constructor
  · intro h
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (by convert h)
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    convert Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩

open OMA.S_mo_92470 in
theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  intro m n B A b _ _ L R target
  refine ⟨OMA.card_sums_le L, OMA.card_sums_le R, ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨selectedSum L (fun j => x (halfSplit n (Sum.inl j))), (OMA.mem_sums _ _).mpr ⟨_, rfl⟩, ?_⟩
    refine (OMA.mem_sums _ _).mpr ⟨fun j => x (halfSplit n (Sum.inr j)), ?_⟩
    rw [← hx, OMA.key_split A x]
    abel
  · rintro ⟨y, hy, hr⟩
    obtain ⟨xl, hxl⟩ := (OMA.mem_sums _ _).mp hy
    obtain ⟨xr, hxr⟩ := (OMA.mem_sums _ _).mp hr
    refine ⟨fun j => Sum.elim xl xr ((halfSplit n).symm j), ?_⟩
    rw [OMA.key_split A]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    change selectedSum L xl + selectedSum R xr = target
    rw [hxl, hxr]
    abel
