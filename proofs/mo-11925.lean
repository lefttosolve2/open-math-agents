import OMAStatements.S_mo_11925

open OMA.S_mo_11925

theorem OMA.solution : type_of% @OMA.S_mo_11925.main := by
  intro T ρ a b x y t W u hT hρ ha hb hx hy hne hR
  obtain ⟨q, v, hd, hs, hb1, hb2⟩ := hR
  set ω : ℝ := Real.sqrt (T / ρ * 2) with hω
  have hω2 : ω * ω = T / ρ * 2 := Real.mul_self_sqrt (by positivity)
  have he : eigen ((0, 0) : Index) = 2 := by
    simp [eigen]; norm_num
  have hphi0 : ∀ y', phi ((0, 0) : Index) 0 y' = 0 := by
    intro y'; simp [phi]
  have hphiπ : ∀ y', phi ((0, 0) : Index) Real.pi y' = 0 := by
    intro y'; simp [phi]
  have hphi0' : ∀ x', phi ((0, 0) : Index) x' 0 = 0 := by
    intro x'; simp [phi]
  have hphiπ' : ∀ x', phi ((0, 0) : Index) x' Real.pi = 0 := by
    intro x'; simp [phi]
  refine ⟨fun x' y' s => u x' y' s + Real.cos (ω * (s - t)) * phi ((0, 0) : Index) x' y', ?_, ?_⟩
  · refine ⟨fun i s => q i s + (if i = ((0, 0) : Index) then Real.cos (ω * (s - t)) else 0),
      fun i s => v i s + (if i = ((0, 0) : Index) then -(ω * Real.sin (ω * (s - t))) else 0),
      ?_, ?_, ?_, ?_⟩
    · intro i s
      obtain ⟨h1, h2⟩ := hd i s
      by_cases hi : i = ((0, 0) : Index)
      · subst hi
        simp only [if_true]
        have hl : HasDerivAt (fun s => ω * (s - t)) ω s :=
          (((hasDerivAt_id' s).sub_const t).const_mul ω).congr_deriv (mul_one ω)
        have hc : HasDerivAt (fun s => Real.cos (ω * (s - t))) (-(ω * Real.sin (ω * (s - t)))) s :=
          hl.cos.congr_deriv (by ring)
        have hsn : HasDerivAt (fun s => -(ω * Real.sin (ω * (s - t))))
            (-(T / ρ) * eigen ((0, 0) : Index) * Real.cos (ω * (s - t))) s :=
          ((hl.sin).const_mul ω).neg.congr_deriv (by
            rw [he]; linear_combination (-Real.cos (ω * (s - t))) * hω2)
        refine ⟨h1.add hc, ?_⟩
        have h3 := h2.add hsn
        have heqf : (fun s => (v ((0, 0) : Index) s + -(ω * Real.sin (ω * (s - t))))
            - 4 / (Real.pi ^ 2 * ρ) * phi ((0, 0) : Index) a b * W s)
            = (fun s => v ((0, 0) : Index) s - 4 / (Real.pi ^ 2 * ρ) * phi ((0, 0) : Index) a b * W s)
              + (fun s => -(ω * Real.sin (ω * (s - t)))) := by
          funext r; simp only [Pi.add_apply]; ring
        rw [heqf]
        exact h3.congr_deriv (by ring)
      · simp only [hi, if_false, add_zero]
        exact ⟨h1, h2⟩
    · intro x' hx' y' hy' s
      have h := (hs x' hx' y' hy' s).add
        (hasSum_ite_eq ((0, 0) : Index) (Real.cos (ω * (s - t)) * phi ((0, 0) : Index) x' y'))
      have heq : (fun i => (q i s + (if i = ((0, 0) : Index) then Real.cos (ω * (s - t)) else 0))
          * phi i x' y') = (fun i => q i s * phi i x' y' +
            (if i = ((0, 0) : Index) then Real.cos (ω * (s - t)) * phi ((0, 0) : Index) x' y' else 0)) := by
        funext i
        by_cases hi : i = ((0, 0) : Index)
        · subst hi; simp only [if_true]; ring
        · simp only [hi, if_false, add_zero]
      rw [heq]
      exact h
    · intro y' s
      obtain ⟨h1, h2⟩ := hb1 y' s
      simp [h1, h2, hphi0, hphiπ]
    · intro x' s
      obtain ⟨h1, h2⟩ := hb2 x' s
      simp [h1, h2, hphi0', hphiπ']
  · simp only [sub_self, mul_zero, Real.cos_zero, one_mul]
    intro h
    have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    have hp : phi ((0, 0) : Index) x y = Real.sin x * Real.sin y := by simp [phi]
    have : phi ((0, 0) : Index) x y = 0 := by linarith
    rw [hp] at this
    have := mul_pos hsx hsy
    linarith
