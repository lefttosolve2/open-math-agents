import OMAStatements.S_mo_372112

open Set OMA.S_mo_372112

private theorem cosineMode_deriv (k : ℂ) (a x : ℝ) :
    HasDerivAt (cosineMode k a) (-k^2 * sineMode k a x) x := by
  have h := ((hasDerivAt_id (x : ℂ)).sub_const (a : ℂ)).const_mul k
  have g := ((Complex.hasDerivAt_cos (k * ((x : ℂ) - a))).comp (x : ℂ) h).comp_ofReal
  change HasDerivAt (fun y : ℝ => Complex.cos (k * ((y : ℂ) - a)))
    (-k^2 * sineMode k a x) x
  convert g using 1
  · rfl
  · simp only [sineMode, id_eq, mul_one]
    split_ifs with hk
    · simp [hk]
    · field_simp
      <;> ring

private theorem sineMode_deriv (k : ℂ) (a x : ℝ) :
    HasDerivAt (sineMode k a) (cosineMode k a x) x := by
  by_cases hk : k = 0
  · subst k
    have e : sineMode 0 a = fun y : ℝ => (y : ℂ) - a := by
      funext y
      simp [sineMode]
    rw [e]
    have h : HasDerivAt (fun y : ℂ => y - (a : ℂ)) 1 (x : ℂ) :=
      (hasDerivAt_id (x : ℂ)).sub_const (a : ℂ)
    simpa [cosineMode] using h.comp_ofReal
  · have e : sineMode k a = fun y : ℝ => Complex.sin (k * ((y : ℂ) - a)) / k := by
      funext y
      simp [sineMode, hk]
    rw [e]
    have h := ((hasDerivAt_id (x : ℂ)).sub_const (a : ℂ)).const_mul k
    have g := ((((Complex.hasDerivAt_sin (k * ((x : ℂ) - a))).comp (x : ℂ) h).div_const k)).comp_ofReal
    simpa [hk, cosineMode] using g

private theorem trig_identity (k : ℂ) (a x : ℝ) :
    cosineMode k a x ^ 2 + k ^ 2 * sineMode k a x ^ 2 = 1 := by
  by_cases hk : k = 0
  · simp [hk, cosineMode]
  · unfold cosineMode sineMode
    rw [if_neg hk, div_pow, mul_div_cancel₀]
    · exact Complex.cos_sq_add_sin_sq _
    · exact pow_ne_zero _ hk

private theorem sine_start (k : ℂ) (a : ℝ) : sineMode k a a = 0 := by
  simp [sineMode]

private theorem cos_start (k : ℂ) (a : ℝ) : cosineMode k a a = 1 := by
  simp [cosineMode]

private theorem constant_on {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℂ}
    (hf : ∀ x ∈ s, HasDerivWithinAt f 0 s x) {a x : ℝ} (ha : a ∈ s) (hx : x ∈ s) :
    f x = f a := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℂ)) (C := 0) hf (by simp) hs ha hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _)))

private theorem mode_unique {s : Set ℝ} (hs : Convex ℝ s) {a : ℝ} (ha : a ∈ s)
    (k : ℂ) {f p : ℝ → ℂ}
    (hf : ∀ x ∈ s, HasDerivWithinAt f (p x) s x ∧
      HasDerivWithinAt p (-(k^2) * f x) s x) (hfa : f a = 0) :
    ∀ x ∈ s, f x = p a * sineMode k a x ∧ p x = p a * cosineMode k a x := by
  let C := cosineMode k a
  let S := sineMode k a
  have hJ : ∀ x ∈ s, HasDerivWithinAt (fun t => f t * C t - p t * S t) 0 s x := by
    intro x hx
    convert (((hf x hx).1.mul (cosineMode_deriv k a x).hasDerivWithinAt).sub
      ((hf x hx).2.mul (sineMode_deriv k a x).hasDerivWithinAt)) using 1 <;> first | rfl | ring
  have hW : ∀ x ∈ s, HasDerivWithinAt (fun t => p t * C t + k^2 * f t * S t) 0 s x := by
    intro x hx
    convert (((hf x hx).2.mul (cosineMode_deriv k a x).hasDerivWithinAt).add
      (((hf x hx).1.const_mul (k^2)).mul (sineMode_deriv k a x).hasDerivWithinAt)) using 1 <;> first | rfl | ring
  intro x hx
  have j : f x * C x - p x * S x = 0 := by
    simpa [C, S, hfa, sine_start, cos_start] using constant_on hs hJ ha hx
  have w : p x * C x + k^2 * f x * S x = p a := by
    simpa [C, S, hfa, sine_start, cos_start] using constant_on hs hW ha hx
  have t : C x^2 + k^2 * S x^2 = 1 := trig_identity k a x
  constructor
  · change f x = p a * S x
    linear_combination C x * j + S x * w - f x * t
  · change p x = p a * C x
    linear_combination -(k^2 * S x) * j + C x * w - p x * t

private theorem matching (P Q V D : ℂ) :
    (∃ A B : ℂ, P * A = Q * B ∧ D * A + V * B = 0 ∧ (A ≠ 0 ∨ B ≠ 0)) ↔
      P * V + Q * D = 0 := by
  constructor
  · rintro ⟨A, B, h, g, hA | hB⟩
    · apply (mul_eq_zero.mp (show (P * V + Q * D) * A = 0 by
        linear_combination V * h + Q * g)).resolve_right hA
    · apply (mul_eq_zero.mp (show (P * V + Q * D) * B = 0 by
        linear_combination P * g - D * h)).resolve_right hB
  · intro h
    by_cases hQ : Q = 0
    · by_cases hP : P = 0
      · by_cases hV : V = 0
        · exact ⟨0, 1, by simp [hP, hQ], by simp [hV], Or.inr one_ne_zero⟩
        · exact ⟨V, -D, by simp [hP, hQ], by ring, Or.inl hV⟩
      · exact ⟨Q, P, by ring, by linear_combination h, Or.inr hP⟩
    · exact ⟨Q, P, by ring, by linear_combination h, Or.inl hQ⟩

theorem OMA.solution : type_of% @OMA.S_mo_372112.main := by
  intro a c b hac hcb α k plus
  have ha : a ∈ Icc a c := ⟨le_rfl, hac.le⟩
  have hcl : c ∈ Icc a c := ⟨hac.le, le_rfl⟩
  have hb : b ∈ Icc c b := ⟨hcb.le, le_rfl⟩
  have hcr : c ∈ Icc c b := ⟨le_rfl, hcb.le⟩
  rw [← matching]
  constructor
  · rintro ⟨u, p, v, q, hu, hv, hua, hvb, hpq, hj, hn⟩
    have hl := mode_unique (convex_Icc a c) ha k hu hua
    have hr := mode_unique (convex_Icc c b) hb k hv hvb
    refine ⟨p a, q b, ?_, ?_, ?_⟩
    · rw [(hl c hcl).2, (hr c hcr).2] at hpq
      linear_combination hpq
    · rw [(hl c hcl).1, (hl c hcl).2, (hr c hcr).1] at hj
      cases plus <;> simp at hj ⊢ <;> linear_combination hj
    · rcases hn with ⟨x, hx, hn⟩ | ⟨x, hx, hn⟩
      · exact Or.inl fun h => by rcases hn with h' | h' <;> simp [(hl x hx).1, (hl x hx).2, h] at h'
      · exact Or.inr fun h => by rcases hn with h' | h' <;> simp [(hr x hx).1, (hr x hx).2, h] at h'
  · rintro ⟨A, B, hpq, hj, hn⟩
    refine ⟨fun x => A * sineMode k a x, fun x => A * cosineMode k a x,
      fun x => B * sineMode k b x, fun x => B * cosineMode k b x,
      ?_, ?_, by simp [sine_start], by simp [sine_start], ?_, ?_, ?_⟩
    · intro x _
      refine ⟨((sineMode_deriv k a x).const_mul A).hasDerivWithinAt, ?_⟩
      convert ((cosineMode_deriv k a x).const_mul A).hasDerivWithinAt using 1 <;> first | rfl | ring
    · intro x _
      refine ⟨((sineMode_deriv k b x).const_mul B).hasDerivWithinAt, ?_⟩
      convert ((cosineMode_deriv k b x).const_mul B).hasDerivWithinAt using 1 <;> first | rfl | ring
    · linear_combination hpq
    · cases plus <;> simp at hj ⊢ <;> linear_combination hj
    · rcases hn with h | h
      · exact Or.inl ⟨a, ha, Or.inr (by simpa [cos_start] using h)⟩
      · exact Or.inr ⟨b, hb, Or.inr (by simpa [cos_start] using h)⟩
