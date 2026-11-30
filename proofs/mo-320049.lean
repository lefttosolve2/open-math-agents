import OMAStatements.S_mo_320049

open OMA.S_mo_320049

theorem OMA.solution : type_of% @OMA.S_mo_320049.main := by
  intro R _ τ hτ hinj
  constructor
  · rintro ⟨he, ho⟩ x y
    have hex : τ (x + τ x) = x + τ x := by rw [map_add, hτ, add_comm]
    have hey : τ (y + τ y) = y + τ y := by rw [map_add, hτ, add_comm]
    have hox : τ (x - τ x) = -(x - τ x) := by rw [map_sub, hτ, neg_sub]
    have hoy : τ (y - τ y) = -(y - τ y) := by rw [map_sub, hτ, neg_sub]
    let a := x + τ x
    let b := x - τ x
    let c := y + τ y
    let d := y - τ y
    have h1 : a * c = c * a := he _ _ hex
    have h2 : a * d = d * a := he _ _ hex
    have h3 : c * b = b * c := he _ _ hey
    have h4 : d * b = -(b * d) := ho _ _ hoy hox
    have ha : x + x = a + b := by dsimp [a, b]; abel
    have hb : y + y = c + d := by dsimp [c, d]; abel
    have hh : (x + x) * (y + y) - (y + y) * (x + x) = b * d + b * d := by
      rw [ha, hb]
      calc
        _ = (a*c + a*d + b*c + b*d) - (c*a + c*b + d*a + d*b) := by noncomm_ring
        _ = _ := by rw [h1, h2, h3, h4]; abel
    apply hinj
    calc
      _ = (x + x) * (y + y) - (y + y) * (x + x) := by noncomm_ring
      _ = _ := hh
  · intro h
    refine ⟨?_, ?_⟩
    · intro x y hx
      have hxy := h x y
      rw [hx, sub_self, zero_mul] at hxy
      have : x * y - y * x = 0 := hinj (by simpa using hxy)
      exact sub_eq_zero.mp this
    · intro x y hx hy
      have hxy := h x y
      rw [hx, hy] at hxy
      have hzero : (x * y + y * x) + (x * y + y * x) = 0 := by
        calc
          _ = (x - -x) * (y - -y) -
              ((x * y - y * x) + (x * y - y * x)) := by noncomm_ring
          _ = 0 := sub_eq_zero.mpr hxy.symm
      have := hinj (show _ = (0 : R) + 0 by simpa using hzero)
      exact eq_neg_of_add_eq_zero_left this
