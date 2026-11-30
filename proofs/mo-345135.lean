import OMAStatements.S_mo_345135

-- Problem: Hilbert basis of k1 + k2 = 2 k3 (MathOverflow 345135)
-- Upstream: statements/mo-345135.lean (declaration OMA.S_mo_345135.main)
-- Decompose with m = min k1 k2; split off a basis vector from any other element.

namespace OMA.P345135

open OMA.S_mo_345135

theorem decomp (k : ℕ × ℕ × ℕ) (hk : k ∈ S) :
    ∃ a b c : ℕ, k = (a + 2 * b, a + 2 * c, a + b + c) := by
  obtain ⟨k1, k2, k3⟩ := k
  simp only [S, Set.mem_ofPred_eq] at hk
  rcases le_total k1 k2 with h | h
  · obtain ⟨u, hu⟩ : ∃ u, k2 = k1 + 2 * u := ⟨(k2 - k1) / 2, by omega⟩
    exact ⟨k1, 0, u, by ext <;> simp <;> omega⟩
  · obtain ⟨u, hu⟩ : ∃ u, k1 = k2 + 2 * u := ⟨(k1 - k2) / 2, by omega⟩
    exact ⟨k2, u, 0, by ext <;> simp <;> omega⟩

theorem irr (k : ℕ × ℕ × ℕ) (hk : k ∈ S) :
    Irreducible' k ↔ k ∈ ({(1, 1, 1), (2, 0, 1), (0, 2, 1)} : Set (ℕ × ℕ × ℕ)) := by
  obtain ⟨k1, k2, k3⟩ := k
  simp only [S, Set.mem_ofPred_eq] at hk
  simp only [Irreducible', Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, hirr⟩
    have hne' : ¬ (k1 = 0 ∧ k2 = 0 ∧ k3 = 0) := by
      rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    by_cases ha : 1 ≤ k1 ∧ 1 ≤ k2
    · rcases hirr (1, 1, 1) (by simp [S]) (k1 - 1, k2 - 1, k3 - 1)
        (by simp only [S, Set.mem_ofPred_eq]; omega)
        (by ext <;> simp <;> omega) with h | h
      · simp [Prod.ext_iff] at h
      · simp [Prod.ext_iff] at h; omega
    · by_cases hb : 2 ≤ k1
      · rcases hirr (2, 0, 1) (by simp [S]) (k1 - 2, k2, k3 - 1)
          (by simp only [S, Set.mem_ofPred_eq]; omega)
          (by ext <;> simp <;> omega) with h | h
        · simp [Prod.ext_iff] at h
        · simp [Prod.ext_iff] at h; omega
      · rcases hirr (0, 2, 1) (by simp [S]) (k1, k2 - 2, k3 - 1)
          (by simp only [S, Set.mem_ofPred_eq]; omega)
          (by ext <;> simp <;> omega) with h | h
        · simp [Prod.ext_iff] at h
        · simp [Prod.ext_iff] at h; omega
  · intro h
    refine ⟨by rcases h with h | h | h <;> simp [h, Prod.ext_iff], ?_⟩
    rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy hxy
    simp only [S, Set.mem_ofPred_eq] at hx hy
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hxy
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    omega

end OMA.P345135

open OMA.P345135 in
theorem OMA.solution : type_of% @OMA.S_mo_345135.main := ⟨decomp, irr⟩
