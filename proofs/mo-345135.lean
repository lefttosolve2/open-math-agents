import OMAStatements.S_mo_345135

namespace OMA.X_mo_345135
open OMA.S_mo_345135

theorem decomp (k : ℕ × ℕ × ℕ) (hk : k ∈ S) :
    ∃ a b c : ℕ, k = (a + 2 * b, a + 2 * c, a + b + c) := by
  obtain ⟨k1, k2, k3⟩ := k
  simp only [S, Set.mem_setOf_eq] at hk
  by_cases h : k2 ≤ k1
  · obtain ⟨b, hb⟩ : ∃ b, k1 = k2 + 2 * b := ⟨(k1 - k2) / 2, by omega⟩
    exact ⟨k2, b, 0, by
      simp only [Prod.mk.injEq]; omega⟩
  · obtain ⟨c, hc⟩ : ∃ c, k2 = k1 + 2 * c := ⟨(k2 - k1) / 2, by omega⟩
    exact ⟨k1, 0, c, by
      simp only [Prod.mk.injEq]; omega⟩

end OMA.X_mo_345135

open OMA.S_mo_345135 in
theorem OMA.solution : type_of% @OMA.S_mo_345135.main := by
  refine ⟨OMA.X_mo_345135.decomp, ?_⟩
  intro k hk
  constructor
  · rintro ⟨hne, hirr⟩
    obtain ⟨a, b, c, rfl⟩ := OMA.X_mo_345135.decomp k hk
    by_cases hs : 2 ≤ a + b + c
    · exfalso
      by_cases ha : 1 ≤ a
      · have := hirr (1, 1, 1) (by simp [S]) (a - 1 + 2 * b, a - 1 + 2 * c, a - 1 + b + c)
          (by simp only [S, Set.mem_setOf_eq]; omega)
          (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
        simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at this
        omega
      · by_cases hb : 1 ≤ b
        · have := hirr (2, 0, 1) (by simp [S]) (a + 2 * (b - 1), a + 2 * c, a + (b - 1) + c)
            (by simp only [S, Set.mem_setOf_eq]; omega)
            (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
          simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at this
          omega
        · have := hirr (0, 2, 1) (by simp [S]) (a + 2 * b, a + 2 * (c - 1), a + b + (c - 1))
            (by simp only [S, Set.mem_setOf_eq]; omega)
            (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
          simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at this
          omega
    · have h1 : a + b + c = 1 := by
        by_contra h0
        apply hne
        simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
        omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      omega
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    refine ⟨?_, ?_⟩
    · rcases hmem with rfl | rfl | rfl <;> simp [Prod.ext_iff]
    · rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy hxy
      simp only [S, Set.mem_setOf_eq] at hx hy
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
      rcases hmem with rfl | rfl | rfl <;>
        simp only [Prod.mk_add_mk, Prod.mk.injEq] at hxy <;> omega
