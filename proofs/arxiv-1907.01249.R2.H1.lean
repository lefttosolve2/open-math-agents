import OMAReductions.R_arxiv_1907_01249_R2

/-!
# Every color is forced in a one-hole packing

Credit: @tyagishubham177
-/

open Finset

theorem OMA.solution : OMA.R_arxiv_1907_01249_R2.H1 := by
  intro n t f allowed distinct
  let S := (univ : Finset (Fin n)).erase t
  let g := fun i => f i / 2
  have val : ∀ i ∈ S, 1 ≤ g i ∧ g i ≤ n - 1 ∧ f i = 2 * g i := by
    intro i hi
    obtain ⟨k, lo, up, eq⟩ := allowed i (mem_erase.mp hi).1
    dsimp [g]
    omega
  have inc : S.image g ⊆ Icc 1 (n - 1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨(val i hi).1, (val i hi).2.1⟩
  have inj : Set.InjOn g ↑S := by
    intro i hi j hj eq
    apply distinct i j (mem_erase.mp hi).1 (mem_erase.mp hj).1
    exact (val i hi).2.2.trans ((congrArg (fun x : ℕ => 2 * x) eq).trans
      (val j hj).2.2.symm)
  have cover : S.image g = Icc 1 (n - 1) := by
    apply eq_of_subset_of_card_le inc
    rw [card_image_of_injOn inj, Nat.card_Icc]
    unfold S
    rw [card_erase_of_mem (mem_univ t), card_univ, Fintype.card_fin] <;> omega
  intro k lo up
  have hk : k ∈ S.image g := by
    rw [cover]
    exact mem_Icc.mpr ⟨lo, up⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
  exact ⟨i, (mem_erase.mp hi).1, (val i hi).2.2⟩
