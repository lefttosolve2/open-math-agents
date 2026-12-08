import OMAStatements.S_mo_425858

-- Problem: MathOverflow 425858, integer solutions of z^2 - x^2 - y^2 = 2.
-- Upstream: statements/mo-425858.lean (declaration OMA.S_mo_425858.main)
-- (a) the family x = 2k+1, y = 2k^2+2k+1, z = 2k^2+2k+2 is injective in k.
-- (b) z >= x+y+1 forces z^2 - x^2 - y^2 >= 2xy+2x+2y+1 > 2.

theorem OMA.solution : type_of% @OMA.S_mo_425858.main := by
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (fun k : ℕ => ((2 * (k : ℤ) + 1),
        (2 * (k : ℤ) ^ 2 + 2 * k + 1), (2 * (k : ℤ) ^ 2 + 2 * k + 2))) := by
      intro a b h
      simp only [Prod.mk.injEq] at h
      omega
    refine Set.infinite_of_injective_forall_mem hinj ?_
    intro k
    show _ = _
    ring
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    nlinarith [mul_pos hx hy]
