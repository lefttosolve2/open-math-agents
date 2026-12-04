import OMAStatements.S_mo_153059
import Mathlib

/-! Shifting every digit by one turns c into a base-3 digit vector f = c + 1, and the map becomes Mathlib's
base-3 equivalence `finFunctionFinEquiv : (Fin n → Fin 3) ≃ Fin (3 ^ n)`. -/

theorem OMA.solution : type_of% @OMA.S_mo_153059.main := by
  intro n
  let g : (Fin n → Fin 3) → (Fin n → ℤ) := fun f i => ((f i : ℕ) : ℤ) - 1
  have hΦg : ∀ f : Fin n → Fin 3, ∑ i, g f i * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ) =
      ((finFunctionFinEquiv f : ℕ) : ℤ) := by
    intro f
    rw [finFunctionFinEquiv_apply]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]
    ring
  have hS : {c : Fin n → ℤ | ∀ i, c i ∈ ({-1, 0, 1} : Set ℤ)} = Set.range g := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · intro hc
      refine ⟨fun i => ⟨(c i + 1).toNat, ?_⟩, ?_⟩
      · rcases hc i with h | h | h <;> rw [h] <;> decide
      · funext i
        simp only [g, Fin.val_mk]
        have h0 : 0 ≤ c i + 1 := by
          rcases hc i with h | h | h <;> rw [h] <;> norm_num
        rw [Int.toNat_of_nonneg h0]
        ring
    · rintro ⟨f, rfl⟩ i
      simp only [g]
      have := (f i).isLt
      omega
  rw [hS]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    beta_reduce
    rw [hΦg, Set.mem_Ico]
    exact ⟨by positivity, by exact_mod_cast (finFunctionFinEquiv f).isLt⟩
  · rintro _ ⟨f1, rfl⟩ _ ⟨f2, rfl⟩ h
    have h' : ((finFunctionFinEquiv f1 : ℕ) : ℤ) = ((finFunctionFinEquiv f2 : ℕ) : ℤ) := by
      rw [← hΦg, ← hΦg]
      exact h
    have h'' : finFunctionFinEquiv f1 = finFunctionFinEquiv f2 := Fin.ext (by exact_mod_cast h')
    rw [finFunctionFinEquiv.injective h'']
  · intro y hy
    obtain ⟨hy0, hy1⟩ := hy
    have hk : y.toNat < 3 ^ n := by
      have h1 : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
      have h2 : y < ((3 ^ n : ℕ) : ℤ) := by push_cast; exact hy1
      omega
    refine ⟨g (finFunctionFinEquiv.symm ⟨y.toNat, hk⟩), ⟨_, rfl⟩, ?_⟩
    beta_reduce
    rw [hΦg, Equiv.apply_symm_apply]
    exact Int.toNat_of_nonneg hy0
