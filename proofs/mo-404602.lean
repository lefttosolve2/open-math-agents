import OMAStatements.S_mo_404602
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404602.main := by
  intro X hpm h0 horth
  have key : ∀ r0 r1 : Fin 3 → Bool, ∑ k, (![1, if r0 0 then 1 else -1, if r0 1 then 1 else -1, if r0 2 then 1 else -1] : Fin 4 → ℤ) k * (![1, if r1 0 then 1 else -1, if r1 1 then 1 else -1, if r1 2 then 1 else -1] : Fin 4 → ℤ) k = 0 →
      ∀ r2 : Fin 3 → Bool, ∑ k, (![1, if r0 0 then 1 else -1, if r0 1 then 1 else -1, if r0 2 then 1 else -1] : Fin 4 → ℤ) k * (![1, if r2 0 then 1 else -1, if r2 1 then 1 else -1, if r2 2 then 1 else -1] : Fin 4 → ℤ) k = 0 → ∑ k, (![1, if r1 0 then 1 else -1, if r1 1 then 1 else -1, if r1 2 then 1 else -1] : Fin 4 → ℤ) k * (![1, if r2 0 then 1 else -1, if r2 1 then 1 else -1, if r2 2 then 1 else -1] : Fin 4 → ℤ) k = 0 →
      ∀ r3 : Fin 3 → Bool, ∑ k, (![1, if r0 0 then 1 else -1, if r0 1 then 1 else -1, if r0 2 then 1 else -1] : Fin 4 → ℤ) k * (![1, if r3 0 then 1 else -1, if r3 1 then 1 else -1, if r3 2 then 1 else -1] : Fin 4 → ℤ) k = 0 → ∑ k, (![1, if r1 0 then 1 else -1, if r1 1 then 1 else -1, if r1 2 then 1 else -1] : Fin 4 → ℤ) k * (![1, if r3 0 then 1 else -1, if r3 1 then 1 else -1, if r3 2 then 1 else -1] : Fin 4 → ℤ) k = 0 → ∑ k, (![1, if r2 0 then 1 else -1, if r2 1 then 1 else -1, if r2 2 then 1 else -1] : Fin 4 → ℤ) k * (![1, if r3 0 then 1 else -1, if r3 1 then 1 else -1, if r3 2 then 1 else -1] : Fin 4 → ℤ) k = 0 →
      ({(![1, if r0 0 then 1 else -1, if r0 1 then 1 else -1, if r0 2 then 1 else -1] : Fin 4 → ℤ), (![1, if r1 0 then 1 else -1, if r1 1 then 1 else -1, if r1 2 then 1 else -1] : Fin 4 → ℤ), (![1, if r2 0 then 1 else -1, if r2 1 then 1 else -1, if r2 2 then 1 else -1] : Fin 4 → ℤ), (![1, if r3 0 then 1 else -1, if r3 1 then 1 else -1, if r3 2 then 1 else -1] : Fin 4 → ℤ)} : Finset (Fin 4 → ℤ)) = OMA.S_mo_404602.rows₁ ∨
      ({(![1, if r0 0 then 1 else -1, if r0 1 then 1 else -1, if r0 2 then 1 else -1] : Fin 4 → ℤ), (![1, if r1 0 then 1 else -1, if r1 1 then 1 else -1, if r1 2 then 1 else -1] : Fin 4 → ℤ), (![1, if r2 0 then 1 else -1, if r2 1 then 1 else -1, if r2 2 then 1 else -1] : Fin 4 → ℤ), (![1, if r3 0 then 1 else -1, if r3 1 then 1 else -1, if r3 2 then 1 else -1] : Fin 4 → ℤ)} : Finset (Fin 4 → ℤ)) = OMA.S_mo_404602.rows₂ := by
    decide +kernel
  have hrow : ∀ i, ∃ r : Fin 3 → Bool, X i = (![1, if r 0 then 1 else -1, if r 1 then 1 else -1, if r 2 then 1 else -1] : Fin 4 → ℤ) := by
    intro i
    refine ⟨![decide (X i 1 = 1), decide (X i 2 = 1), decide (X i 3 = 1)], ?_⟩
    funext j
    fin_cases j
    · simp [h0 i]
    · rcases hpm i 1 with h | h <;> simp [h]
    · rcases hpm i 2 with h | h <;> simp [h]
    · rcases hpm i 3 with h | h <;> simp [h]
  obtain ⟨r0, e0⟩ := hrow 0
  obtain ⟨r1, e1⟩ := hrow 1
  obtain ⟨r2, e2⟩ := hrow 2
  obtain ⟨r3, e3⟩ := hrow 3
  have himg : Finset.univ.image X = {X 0, X 1, X 2, X 3} := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have o : ∀ i j, i ≠ j → ∑ k, X i k * X j k = 0 := horth
  have o01 := o 0 1 (by decide)
  have o02 := o 0 2 (by decide)
  have o12 := o 1 2 (by decide)
  have o03 := o 0 3 (by decide)
  have o13 := o 1 3 (by decide)
  have o23 := o 2 3 (by decide)
  rw [e0, e1] at o01
  rw [e0, e2] at o02
  rw [e1, e2] at o12
  rw [e0, e3] at o03
  rw [e1, e3] at o13
  rw [e2, e3] at o23
  rw [himg, e0, e1, e2, e3]
  exact key _ _ o01 _ o02 o12 _ o03 o13 o23
