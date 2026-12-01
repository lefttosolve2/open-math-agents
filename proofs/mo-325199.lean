import OMAStatements.S_mo_325199

open Set

theorem OMA.solution : type_of% @OMA.S_mo_325199.main := by
  intro n f hf _ _
  have hle (u v : EuclideanSpace ℝ (Fin n)) (c : ℝ)
      (hu : f u ≤ c) (hv : f v ≤ c) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : a + b = 1) : f (a • u + b • v) ≤ c := by
    calc
      _ ≤ a • f u + b • f v := hf.2 (mem_univ _) (mem_univ _) ha hb hab
      _ ≤ c := by
        simp only [smul_eq_mul]
        calc
          _ ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hu ha)
            (mul_le_mul_of_nonneg_left hv hb)
          _ = c := by rw [← add_mul, hab, one_mul]
  have hlt (u v : EuclideanSpace ℝ (Fin n)) (c : ℝ)
      (hu : f u < c) (hv : f v ≤ c) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
      (hab : a + b = 1) : f (a • u + b • v) < c := by
    calc
      _ ≤ a • f u + b • f v := hf.2 (mem_univ _) (mem_univ _) ha.le hb hab
      _ < c := by
        simp only [smul_eq_mul]
        calc
          _ < a * c + b * c := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu ha)
            (mul_le_mul_of_nonneg_left hv hb)
          _ = c := by rw [← add_mul, hab, one_mul]
  constructor
  · intro hs c x hx
    change f x = c at hx
    apply mem_extremePoints.mpr
    refine ⟨hx.le, fun u hu v hv hseg => ?_⟩
    change f u ≤ c at hu
    change f v ≤ c at hv
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have hflat (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ segment ℝ u v) : f z = c := by
      obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
      apply (hle u v c hu hv p q hp hq hpq).antisymm
      by_contra h
      have hltz : f (p • u + q • v) < c := lt_of_not_ge h
      by_cases hap : a ≤ p
      · have hp' : 0 < p := ha.trans_le hap
        have hcombo : (a / p) • (p • u + q • v) + (1 - a / p) • v = a • u + b • v := by
          rw [smul_add, add_assoc, smul_smul, smul_smul, ← add_smul, div_mul_cancel₀ _ hp'.ne']
          have he : a / p * q + (1 - a / p) = b := by
            rw [show q = 1 - p by linarith, show b = 1 - a by linarith]
            field_simp
            <;> ring
          rw [he]
        have hh := hlt _ v c hltz hv (a / p) (1 - a / p)
          (div_pos ha hp') (sub_nonneg.mpr ((div_le_one hp').mpr hap)) (by ring)
        rw [hcombo, hx] at hh
        exact (lt_irrefl c) hh
      · have hbq : b ≤ q := by linarith
        have hq' : 0 < q := hb.trans_le hbq
        have hcombo : (b / q) • (p • u + q • v) + (1 - b / q) • u = a • u + b • v := by
          rw [smul_add, add_right_comm, smul_smul, smul_smul, ← add_smul, div_mul_cancel₀ _ hq'.ne']
          have he : b / q * p + (1 - b / q) = a := by
            rw [show p = 1 - q by linarith, show a = 1 - b by linarith]
            field_simp
            <;> ring
          rw [he]
        have hh := hlt _ u c hltz hu (b / q) (1 - b / q)
          (div_pos hb hq') (sub_nonneg.mpr ((div_le_one hq').mpr hbq)) (by ring)
        rw [hcombo, hx] at hh
        exact (lt_irrefl c) hh
    have huv : u = v := by
      by_contra hne
      exact hs u v hne fun z hz => (hflat z hz).trans (hflat u (left_mem_segment ℝ u v)).symm
    subst v
    rw [← add_smul, hab, one_smul]
    exact ⟨rfl, rfl⟩
  · intro hs u v hne hflat
    let x := midpoint ℝ u v
    have hx : x ∈ openSegment ℝ u v := midpoint_mem_openSegment _ _
    have hfx := hflat x (openSegment_subset_segment ℝ u v hx)
    have hxu : u ∈ {z | f z ≤ f u} := by change f u ≤ f u; rfl
    have hxv : v ∈ {z | f z ≤ f u} := (hflat v (right_mem_segment ℝ u v)).le
    have he := (mem_extremePoints.mp (hs (f u) hfx)).2 u hxu v hxv hx
    exact hne (he.1.trans he.2.symm)
