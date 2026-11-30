import OMAStatements.S_mo_320157

-- (e, e) is a fixed point of T, so Tⁿ(e, e) = (e, e) = (1, r) gives e = 1.

theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hT he
  obtain ⟨n, r, hn⟩ := hT.2.2 e e
  have hfix : Function.IsFixedPt T (e, e) := (he e).1
  rw [Function.iterate_fixed hfix n] at hn
  exact (Prod.mk.inj hn).1
