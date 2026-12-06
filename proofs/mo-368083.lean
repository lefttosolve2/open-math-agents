import OMAStatements.S_mo_368083

open OMA.S_mo_368083 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368083.main) := by
  intro h
  have key : ∀ a : ℤ, 4 ≤ a → S (a, 1) = {((0 : ℤ), (1 : ℤ))} := by
    intro a ha
    ext ⟨x, y⟩
    simp only [S, Dual, Dot, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hx : x = 0 := by
        by_contra hne
        have hx1 : 1 ≤ x := by omega
        nlinarith
      subst hx
      omega
    · rintro ⟨rfl, rfl⟩
      omega
  have hmin : ∀ a : ℤ, 4 ≤ a → InteriorMinimal (a, 1) := by
    intro a ha
    refine ⟨⟨by norm_num, by norm_num; omega⟩, ?_⟩
    rintro ⟨p, q, hp, hq, he⟩
    have h2 := congrArg Prod.snd he
    simp only [Interior] at hp hq
    simp only at h2
    omega
  have := h (4, 1) (5, 1) (hmin 4 (by norm_num)) (hmin 5 (by norm_num))
    (by rw [key 4 (by norm_num)]; exact ⟨_, rfl⟩)
    (by rw [key 4 (by norm_num), key 5 (by norm_num)])
  simp at this
