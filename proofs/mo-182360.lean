import OMAStatements.S_mo_182360

/-- Proof verifying tangency, nonvanishing, and torus invariance for the Hopf-related vector
field `(-b, a, -k*d, k*c)` on `S³`. -/
theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk hsphere
  refine ⟨by ring, ?_, fun t => ⟨?_, ?_⟩⟩
  · by_cases hb : -b ≠ 0
    · exact Or.inl hb
    · right
      by_cases ha : a ≠ 0
      · exact Or.inl ha
      · right
        by_cases hd : -k * d ≠ 0
        · exact Or.inl hd
        · right
          intro hkc
          have hb0 : b = 0 := by linarith [not_ne_iff.mp hb]
          have ha0 : a = 0 := not_ne_iff.mp ha
          have hd0 : d = 0 := by
            have : (-k) * d = 0 := by linarith [not_ne_iff.mp hd]
            exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hk.ne')
          have hc0 : c = 0 := (mul_eq_zero.mp hkc).resolve_left hk.ne'
          subst ha0 hb0 hc0 hd0
          norm_num at hsphere
  · calc
      (a * Real.cos t - b * Real.sin t) ^ 2 + (a * Real.sin t + b * Real.cos t) ^ 2
        = (a ^ 2 + b ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
      _ = (a ^ 2 + b ^ 2) * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = a ^ 2 + b ^ 2 := mul_one _
  · calc
      (c * Real.cos (k * t) - d * Real.sin (k * t)) ^ 2 +
          (c * Real.sin (k * t) + d * Real.cos (k * t)) ^ 2
        = (c ^ 2 + d ^ 2) * (Real.sin (k * t) ^ 2 + Real.cos (k * t) ^ 2) := by ring
      _ = (c ^ 2 + d ^ 2) * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = c ^ 2 + d ^ 2 := mul_one _
