import OMAStatements.S_mo_171803

open OMA.S_mo_171803

lemma cone_abs_eq_height_aux {i : Fin 3} {b : Bool} {x : Point}
    (hx : cone i b x) : |x i| = height i b x := by
  have h0 := hx.1
  cases b with
  | false =>
      have hi : x i < 0 := by
        have h : 0 < -x i := by simpa [height] using h0
        linarith
      simp [height, abs_of_neg hi]
  | true =>
      have hi : 0 < x i := by simpa [height] using h0
      simp [height, abs_of_pos hi]

lemma cone_abs_lt_height_aux {i j : Fin 3} {b : Bool} {x : Point}
    (hx : cone i b x) (hji : j ≠ i) : |x j| < height i b x := by
  rcases hx with ⟨h0, _, hs⟩
  have hj : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have hle : (x j) ^ 2 ≤ ∑ k ∈ Finset.univ.erase i, (x k) ^ 2 := by
    exact Finset.single_le_sum (fun k _ => sq_nonneg (x k)) hj
  have hsq : (x j) ^ 2 < (height i b x) ^ 2 := lt_of_le_of_lt hle hs
  have hup : x j < height i b x := by
    by_contra! hge
    have hp : 0 ≤ (x j - height i b x) * (x j + height i b x) := by
      exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hlow : -height i b x < x j := by
    by_contra! hle'
    have hp : 0 ≤ (height i b x - x j) * (-height i b x - x j) := by
      exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact abs_lt.mpr ⟨hlow, hup⟩

lemma translated_abs_lt_one_aux (e : Label) (x : Point) (hx : translated e x)
    (k : Fin 3) : |x k - 2 * (e.1 k : ℝ)| < 1 := by
  let y : Point := fun j => x j - 2 * (e.1 j : ℝ)
  change |y k| < 1
  have hy : cone e.2.1 e.2.2 y := hx
  by_cases hki : k = e.2.1
  · subst k
    rw [cone_abs_eq_height_aux hy]
    exact hy.2.1
  · exact (cone_abs_lt_height_aux hy hki).trans hy.2.1

theorem OMA.solution : type_of% @OMA.S_mo_171803.main := by
  classical
  constructor
  · rintro ⟨c, i, b⟩ ⟨d, j, a⟩ hne x hboth
    rcases hboth with ⟨hc, hd⟩
    by_cases hcd : c = d
    · subst d
      by_cases hij : i = j
      · subst j
        have hba : b ≠ a := by
          intro hba
          subst a
          exact hne rfl
        have hc0 : 0 < height i b (fun k => x k - 2 * (c k : ℝ)) := hc.1
        have ha0 : 0 < height i a (fun k => x k - 2 * (c k : ℝ)) := hd.1
        cases b with
        | false =>
            cases a with
            | false => exact (hba rfl).elim
            | true =>
                have hc' : 0 < -(x i - 2 * (c i : ℝ)) := by
                  simpa [height] using hc0
                have ha' : 0 < x i - 2 * (c i : ℝ) := by
                  simpa [height] using ha0
                linarith
        | true =>
            cases a with
            | false =>
                have hc' : 0 < x i - 2 * (c i : ℝ) := by
                  simpa [height] using hc0
                have ha' : 0 < -(x i - 2 * (c i : ℝ)) := by
                  simpa [height] using ha0
                linarith
            | true => exact (hba rfl).elim
      · let y : Point := fun k => x k - 2 * (c k : ℝ)
        have hc' : cone i b y := hc
        have ha' : cone j a y := hd
        have hfirst : |y j| < height i b y :=
          cone_abs_lt_height_aux hc' (Ne.symm hij)
        have hsecond : |y i| < height j a y :=
          cone_abs_lt_height_aux ha' hij
        have efirst : |y i| = height i b y := cone_abs_eq_height_aux hc'
        have esecond : |y j| = height j a y := cone_abs_eq_height_aux ha'
        rw [esecond] at hfirst
        rw [efirst] at hsecond
        linarith
    · obtain ⟨k, hk⟩ : ∃ k, c k ≠ d k := by
        by_contra! h
        exact hcd (funext h)
      rcases abs_lt.mp (translated_abs_lt_one_aux (c, i, b) x hc k) with ⟨hcl, hcu⟩
      rcases abs_lt.mp (translated_abs_lt_one_aux (d, j, a) x hd k) with ⟨hdl, hdu⟩
      have hcr : (c k : ℝ) < (d k : ℝ) + 1 := by
        dsimp only at hcl hcu hdl hdu
        nlinarith
      have hdr : (d k : ℝ) < (c k : ℝ) + 1 := by
        dsimp only at hcl hcu hdl hdu
        nlinarith
      have hci : c k < d k + 1 := by exact_mod_cast hcr
      have hdi : d k < c k + 1 := by exact_mod_cast hdr
      omega
  · have hInt : (∫ t in (0 : ℝ)..1, Real.pi * t ^ 2) = Real.pi / 3 := by
      norm_num [intervalIntegral.integral_const_mul, integral_pow] <;> ring
    rw [hInt]
    ring
