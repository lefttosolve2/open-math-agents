import OMAStatements.S_mo_316669

/-!
# mo-316669: the image of the Hopf map for a quadratic extension

Write `N z = z * s z`. The map is `(z, w) ↦ (N z - N w, 2 z s(w))` on `N z + N w = 1`.

* The image lies in the target set. `N` takes values fixed by `s`. Also
  `(N z - N w)^2 + N(2 z s w) = (N z + N w)^2 = 1`, and `u = z` gives
  `N u = (1 + (N z - N w)) / 2`.
* Every point `(a, b)` of the target set is in the image. Pick `u` with `N u = (1 + a) / 2`.
  If `u = 0` then `a = -1` and `N b = 1 - a^2 = 0`, so `b = 0`, which is `hopf (0, 1)`.
  Otherwise `1 + a ≠ 0`; take `z = u` and `w = s b / (2 s u)`. Then
  `N w = N b / (4 N u) = (1 - a^2) / (2 (1 + a)) = (1 - a) / 2`, so `N z + N w = 1`,
  `N z - N w = a` and `2 z s w = 2 u b / (2 u) = b`.

Only `2 ≠ 0` and `s ∘ s = id` are used.
-/

open OMA.S_mo_316669

theorem OMA.solution : type_of% @OMA.S_mo_316669.main := by
  intro F E _ _ _ _ h2 s _ hinv
  have s2 : s 2 = 2 := map_ofNat s 2
  ext ⟨a, b⟩
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨⟨z, w⟩, hzw⟩, h⟩
    simp only [hopf, normVal, Prod.mk.injEq] at h hzw
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_, z, ?_⟩
    · rw [map_sub, map_mul, map_mul, hinv z, hinv w]
      ring
    · simp only [normVal, map_mul, s2, hinv w]
      linear_combination (z * s z + w * s w + 1) * hzw
    · simp only [normVal]
      rw [eq_div_iff h2]
      linear_combination hzw
  · rintro ⟨ha, hb, u, hu⟩
    simp only [normVal] at hb hu
    by_cases hu0 : u = 0
    · subst hu0
      have ha' : a = -1 := by
        rw [map_zero, mul_zero, eq_comm, div_eq_zero_iff] at hu
        rcases hu with hu | hu
        · linear_combination hu
        · exact absurd hu h2
      subst ha'
      have hb0 : b = 0 := by
        have : b * s b = 0 := by linear_combination hb
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact (map_eq_zero_iff s s.injective).mp h
      subst hb0
      refine ⟨⟨(0, 1), by simp [normVal]⟩, ?_⟩
      simp [hopf, normVal]
    · have hsu : s u ≠ 0 := (map_ne_zero_iff s s.injective).mpr hu0
      have hNu : u * s u ≠ 0 := mul_ne_zero hu0 hsu
      have h1a : 1 + a ≠ 0 := by
        intro h
        rw [h, zero_div] at hu
        exact hNu hu
      let w : E := s b / (2 * s u)
      have hsw : s w = b / (2 * u) := by
        simp only [w, map_div₀, map_mul, s2]
        rw [hinv b, hinv u]
      have hNw : w * s w = (1 - a) / 2 := by
        rw [hsw]
        simp only [w]
        have hden : 2 * s u * (2 * u) ≠ 0 := mul_ne_zero (mul_ne_zero h2 hsu) (mul_ne_zero h2 hu0)
        rw [div_mul_div_comm, div_eq_div_iff hden h2]
        rw [eq_div_iff h2] at hu
        linear_combination 2 * hb - 2 * (1 - a) * hu
      refine ⟨⟨(u, w), ?_⟩, ?_⟩
      · show u * s u + w * s w = 1
        rw [hu, hNw]
        field_simp
        ring
      · simp only [hopf, normVal, Prod.mk.injEq]
        constructor
        · rw [hu, hNw]
          field_simp
          ring
        · rw [hsw]
          field_simp
