import OMAStatements.S_mo_125266

open OMA.S_mo_125266

theorem OMA.solution : type_of% @OMA.S_mo_125266.main := by
  intro C u v
  have dot_e : ∀ (w : V) (i : Fin 2), dotProduct w (e i) = w i := by
    intro w i
    fin_cases i <;> simp [dotProduct, e, Fin.sum_univ_two]
  have hpair_transpose :
      pairingMatrix C u v = (outputMatrix C u v).transpose := by
    ext i j
    change dotProduct (C.R u v (e i)) (e j) = C.R u v (e i) j
    exact dot_e _ _
  have hpair_neg : pairingMatrix C u v = -outputMatrix C u v := by
    ext i j
    change dotProduct (C.R u v (e i)) (e j) = -(C.R u v (e j) i)
    rw [← dot_e (C.R u v (e j)) i]
    exact C.skew u v (e i) (e j)
  have hswap : ∀ (a b w : V), C.R b a w = -C.R a b w := by
    intro a b w
    have h := C.alternate (a + b) w
    have h₁ := C.linear₁ 1 1 a b (a + b) w
    have h₂ := C.linear₂ 1 1 a a b w
    have h₃ := C.linear₂ 1 1 b a b w
    simp only [one_smul] at h₁ h₂ h₃
    rw [h₁, h₂, h₃] at h
    simp only [C.alternate, zero_add, add_zero] at h
    apply add_eq_zero_iff_eq_neg.mp
    simpa only [add_comm] using h
  have hu : u = u 0 • e 0 + u 1 • e 1 := by
    funext i
    fin_cases i <;> simp [e]
  have hv : v = v 0 • e 0 + v 1 • e 1 := by
    funext i
    fin_cases i <;> simp [e]
  have hexpand (w : V) :
      C.R u v w =
        (u 0 * v 0) • C.R (e 0) (e 0) w +
          (u 0 * v 1) • C.R (e 0) (e 1) w +
            (u 1 * v 0) • C.R (e 1) (e 0) w +
              (u 1 * v 1) • C.R (e 1) (e 1) w := by
    conv_lhs => rw [hu, hv]
    rw [C.linear₁ (u 0) (u 1) (e 0) (e 1)
      (v 0 • e 0 + v 1 • e 1) w]
    rw [C.linear₂ (v 0) (v 1) (e 0) (e 0) (e 1) w,
      C.linear₂ (v 0) (v 1) (e 1) (e 0) (e 1) w]
    simp only [smul_add, smul_smul]
    abel
  have hR (w : V) : C.R u v w = area u v • C.R (e 0) (e 1) w := by
    rw [hexpand w, C.alternate (e 0) w, C.alternate (e 1) w,
      hswap (e 0) (e 1) w]
    simp only [smul_zero, zero_add, add_zero, smul_neg, area, sub_smul]
    abel
  have h01 : outputMatrix C u v 0 1 = area u v * gaussian C := by
    change C.R u v (e 1) 0 = area u v * gaussian C
    rw [hR (e 1)]
    simp [gaussian]
  have hout_transpose :
      (outputMatrix C u v).transpose = -outputMatrix C u v := by
    rw [← hpair_transpose]
    exact hpair_neg
  have hout_skew (i j : Fin 2) :
      outputMatrix C u v i j = -outputMatrix C u v j i := by
    have h := congrFun (congrFun hout_transpose j) i
    exact h
  have h10 : outputMatrix C u v 1 0 = -(area u v * gaussian C) := by
    have h := hout_skew 0 1
    rw [h01] at h
    linarith
  refine ⟨hpair_transpose, hpair_neg, ?_, ?_⟩
  · rw [hpair_neg]
    simp only [pf, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, h01, h10]
    ring
  · simp only [pf, Matrix.smul_apply, smul_eq_mul, h01, h10]
    ring
