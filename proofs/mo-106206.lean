import OMAStatements.S_mo_106206

open OMA.S_mo_106206

theorem OMA.solution : type_of% @OMA.S_mo_106206.main := by
  intro k hk B _ S
  have hk_ne : (k : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  -- In coordinates, Elkies's rank-two argument uses the isotropic axis containing the fiber.
  have hfiber_axis : S.fiber.1 = 0 ∨ S.fiber.2 = 0 := by
    have h := S.isotropic
    rw [intersection, mul_comm S.fiber.2 S.fiber.1, ← two_mul] at h
    rw [mul_eq_zero_iff_left hk_ne, mul_eq_zero_iff_left (by decide : (2 : ℤ) ≠ 0),
      mul_eq_zero] at h
    exact h
  have hkind (b : B) : S.kind b = .I 0 ∨ S.kind b = .II := by
    by_contra! h
    obtain ⟨c, horth, hsquare⟩ := S.component b h.1 h.2
    have hzero : intersection k c c = 0 := by
      rcases hfiber_axis with hx | hy
      · have hy_ne : S.fiber.2 ≠ 0 := fun hy => S.nonzero (Prod.ext hx hy)
        have hc : c.1 = 0 := by
          simpa only [intersection, hx, zero_mul, zero_add, mul_eq_zero_iff_left hk_ne,
            mul_eq_zero_iff_left hy_ne] using horth
        simp [intersection, hc]
      · have hx_ne : S.fiber.1 ≠ 0 := fun hx => S.nonzero (Prod.ext hx hy)
        have hc : c.2 = 0 := by
          simpa only [intersection, hy, zero_mul, add_zero, mul_eq_zero_iff_left hk_ne,
            mul_eq_zero_iff_left hx_ne] using horth
        simp [intersection, hc]
    rw [hzero] at hsquare
    norm_num at hsquare
  refine ⟨hkind, ?_⟩
  have heuler (b : B) : (S.kind b).euler =
      (if S.kind b = .I 0 then 1 else 0) + (if S.kind b = .II then 2 else 0) := by
    rcases hkind b with h | h <;> simp [h, Kodaira.euler]
  have htotal := S.euler_total
  simp_rw [heuler] at htotal
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at htotal
  simpa [nsmul_eq_mul, Nat.mul_comm] using htotal
