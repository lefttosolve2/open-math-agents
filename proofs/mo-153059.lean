import OMAStatements.S_mo_153059
import Mathlib

/-!
Adding `∑ 3ⁱ` turns the digits `cᵢ ∈ {-1, 0, 1}` into `dᵢ = cᵢ + 1 ∈ {0, 1, 2}`, and the value becomes the
base-3 number with digits `dᵢ`. Base-3 expansion is a bijection `(Fin n → Fin 3) ≃ Fin (3 ^ n)`
(`finFunctionFinEquiv`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_153059.main := by
  intro n
  have hmem : ∀ c : Fin n → ℤ, c ∈ {c : Fin n → ℤ | ∀ i, c i ∈ ({-1, 0, 1} : Set ℤ)} ↔
      ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1 := by
    intro c
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hval : ∀ (c : Fin n → ℤ) (d : Fin n → Fin 3), (∀ i, c i = ((d i : ℕ) : ℤ) - 1) →
      (∑ i, c i * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ)) =
        ((finFunctionFinEquiv d : ℕ) : ℤ) := by
    intro c d hd
    rw [finFunctionFinEquiv_apply, ← Finset.sum_add_distrib]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [hd i]; ring
  have hdig : ∀ c : Fin n → ℤ, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) →
      ∃ d : Fin n → Fin 3, ∀ i, c i = ((d i : ℕ) : ℤ) - 1 := by
    intro c hc
    refine ⟨fun i => ⟨(c i + 1).toNat, by rcases hc i with h | h | h <;> rw [h] <;> decide⟩,
      fun i => ?_⟩
    rcases hc i with h | h | h <;> simp [h]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨d, hd⟩ := hdig c ((hmem c).1 hc)
    show (∑ i, c i * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ)) ∈ Set.Ico (0 : ℤ) (3 ^ n)
    rw [hval c d hd]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (finFunctionFinEquiv d).isLt⟩
  · intro c hc c' hc' h
    obtain ⟨d, hd⟩ := hdig c ((hmem c).1 hc)
    obtain ⟨d', hd'⟩ := hdig c' ((hmem c').1 hc')
    have h' : (∑ i, c i * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ)) =
        ∑ i, c' i * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ) := h
    rw [hval c d hd, hval c' d' hd'] at h'
    have hdd : d = d' := finFunctionFinEquiv.injective (Fin.ext (by exact_mod_cast h'))
    funext i
    rw [hd i, hd' i, hdd]
  · intro y hy
    obtain ⟨hy0, hy1⟩ := hy
    have hcast : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
    have hlt : y.toNat < 3 ^ n := by
      have h3 : ((y.toNat : ℕ) : ℤ) < ((3 ^ n : ℕ) : ℤ) := by
        rw [hcast]
        exact_mod_cast hy1
      exact_mod_cast h3
    obtain ⟨d, hd⟩ : ∃ d : Fin n → Fin 3, finFunctionFinEquiv d = ⟨y.toNat, hlt⟩ :=
      ⟨finFunctionFinEquiv.symm ⟨y.toNat, hlt⟩, Equiv.apply_symm_apply _ _⟩
    refine ⟨fun i => ((d i : ℕ) : ℤ) - 1, (hmem _).2 fun i => ?_, ?_⟩
    · have h3 := (d i).isLt
      show ((d i : ℕ) : ℤ) - 1 = -1 ∨ ((d i : ℕ) : ℤ) - 1 = 0 ∨ ((d i : ℕ) : ℤ) - 1 = 1
      omega
    · show (∑ i, (((d i : ℕ) : ℤ) - 1) * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ)) = y
      rw [hval _ d (fun i => rfl), hd]
      exact hcast
