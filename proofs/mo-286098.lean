import OMAStatements.S_mo_286098

open OMA.S_mo_286098 Filter Topology

namespace MaxAux

theorem tendsto_neg_gt : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[<] 0) := by
  simpa using tendsto_neg_nhdsGT_neg (a := (0 : ℝ))

/-- a nonzero second difference along a line forbids differentiability -/
theorem not_diff_of_second_diff {g : ℝ × ℝ → ℝ} {p e : ℝ × ℝ} {c δ : ℝ} (hc : c ≠ 0)
    (hδ : 0 < δ)
    (h : ∀ ε : ℝ, 0 < ε → ε < δ → g (p + ε • e) + g (p - ε • e) - 2 * g p = c * ε) :
    ¬ DifferentiableAt ℝ g p := by
  intro hd
  have h1 : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have h2 : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • e) := by simpa using hd.hasFDerivAt
  have hφ := h2.comp_hasDerivAt (0 : ℝ) h1
  have hr := hφ.tendsto_slope_zero_right
  have hl := (hφ.tendsto_slope_zero_left).comp tendsto_neg_gt
  have hsub := hr.sub hl
  rw [sub_self] at hsub
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, c = (ε⁻¹ • (g (p + (0 + ε) • e) - g (p + (0:ℝ) • e))) -
      ((fun t : ℝ => t⁻¹ • (g (p + (0 + t) • e) - g (p + (0:ℝ) • e))) ∘ (fun ε : ℝ => -ε)) ε := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have := h ε hε.1 hε.2
    have hε0 : ε ≠ 0 := hε.1.ne'
    simp only [Function.comp, smul_eq_mul, zero_add, zero_smul, add_zero, inv_neg]
    have e1 : p + -ε • e = p - ε • e := by rw [neg_smul, ← sub_eq_add_neg]
    rw [e1]
    have hc' : c = (g (p + ε • e) + g (p - ε • e) - 2 * g p) / ε := by
      rw [this]
      field_simp
    rw [hc']
    field_simp
    ring
  have hlim : Tendsto (fun _ : ℝ => c) (𝓝[>] 0) (𝓝 0) :=
    hsub.congr' (hev.mono fun ε h => h.symm)
  exact hc (tendsto_nhds_unique tendsto_const_nhds hlim)


theorem sd_x0_pos {y ε : ℝ} (h0 : 0 < ε) (h1 : ε < y) :
    F (ε, y) + F (-ε, y) - 2 * F (0, y) = 2 * ε := by
  dsimp only [F]
  have f0 : |ε| = ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f1 : |-ε| = ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f2 : |y| = y := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f3 : |ε - y| = y - ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f4 : |-ε - y| = y + ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f5 : |(0:ℝ) - y| = y := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f6 : max 0 (max ε y) = y := by
    simp only [max_def]
    split_ifs <;> linarith
  have f7 : max 0 (max (-ε) y) = y := by
    simp only [max_def]
    split_ifs <;> linarith
  have f8 : max 0 (max (0:ℝ) y) = y := by
    simp only [max_def]
    split_ifs <;> linarith
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8]
  ring

theorem sd_x0_neg {y ε : ℝ} (h0 : 0 < ε) (h1 : ε < -y) :
    F (ε, y) + F (-ε, y) - 2 * F (0, y) = 3 * ε := by
  dsimp only [F]
  have f0 : |ε| = ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f1 : |-ε| = ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f2 : |y| = -y := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f3 : |ε - y| = ε - y := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f4 : |-ε - y| = -ε - y := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f5 : |(0:ℝ) - y| = -y := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f6 : max 0 (max ε y) = ε := by
    simp only [max_def]
    split_ifs <;> linarith
  have f7 : max 0 (max (-ε) y) = 0 := by
    simp only [max_def]
    split_ifs <;> linarith
  have f8 : max 0 (max (0:ℝ) y) = 0 := by
    simp only [max_def]
    split_ifs <;> linarith
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8]
  ring

theorem sd_y0_pos {x ε : ℝ} (h0 : 0 < ε) (h1 : ε < x) :
    F (x, ε) + F (x, -ε) - 2 * F (x, 0) = 2 * ε := by
  dsimp only [F]
  have f0 : |x| = x := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f1 : |ε| = ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f2 : |-ε| = ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f3 : |x - ε| = x - ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f4 : |x - -ε| = x + ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f5 : |x - 0| = x := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f6 : |(0:ℝ)| = 0 := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f7 : max 0 (max x ε) = x := by
    simp only [max_def]
    split_ifs <;> linarith
  have f8 : max 0 (max x (-ε)) = x := by
    simp only [max_def]
    split_ifs <;> linarith
  have f9 : max 0 (max x 0) = x := by
    simp only [max_def]
    split_ifs <;> linarith
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
  ring

theorem sd_y0_neg {x ε : ℝ} (h0 : 0 < ε) (h1 : ε < -x) :
    F (x, ε) + F (x, -ε) - 2 * F (x, 0) = 3 * ε := by
  dsimp only [F]
  have f0 : |x| = -x := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f1 : |ε| = ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f2 : |-ε| = ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f3 : |x - ε| = ε - x := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f4 : |x - -ε| = -x - ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f5 : |x - 0| = -x := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f6 : |(0:ℝ)| = 0 := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f7 : max 0 (max x ε) = ε := by
    simp only [max_def]
    split_ifs <;> linarith
  have f8 : max 0 (max x (-ε)) = 0 := by
    simp only [max_def]
    split_ifs <;> linarith
  have f9 : max 0 (max x 0) = 0 := by
    simp only [max_def]
    split_ifs <;> linarith
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
  ring

theorem sd_diag_pos {t ε : ℝ} (h0 : 0 < ε) (h1 : ε < t) :
    F (t + ε, t) + F (t - ε, t) - 2 * F (t, t) = 3 * ε := by
  dsimp only [F]
  have f0 : |t + ε| = t + ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f1 : |t| = t := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f2 : |t + ε - t| = ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f3 : |t - ε| = t - ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f4 : |t - ε - t| = ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f5 : |t - t| = 0 := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f6 : max 0 (max (t + ε) t) = t + ε := by
    simp only [max_def]
    split_ifs <;> linarith
  have f7 : max 0 (max (t - ε) t) = t := by
    simp only [max_def]
    split_ifs <;> linarith
  have f8 : max 0 (max t t) = t := by
    simp only [max_def]
    split_ifs <;> linarith
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8]
  ring

theorem sd_diag_neg {t ε : ℝ} (h0 : 0 < ε) (h1 : ε < -t) :
    F (t + ε, t) + F (t - ε, t) - 2 * F (t, t) = 2 * ε := by
  dsimp only [F]
  have f0 : |t + ε| = -t - ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f1 : |t| = -t := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f2 : |t + ε - t| = ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f3 : |t - ε| = ε - t := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f4 : |t - ε - t| = ε := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f5 : |t - t| = 0 := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have f6 : max 0 (max (t + ε) t) = 0 := by
    simp only [max_def]
    split_ifs <;> linarith
  have f7 : max 0 (max (t - ε) t) = 0 := by
    simp only [max_def]
    split_ifs <;> linarith
  have f8 : max 0 (max t t) = 0 := by
    simp only [max_def]
    split_ifs <;> linarith
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8]
  ring


theorem F_not_diff (p : ℝ × ℝ) (hp : p ≠ 0) (hw : p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2) :
    ¬ DifferentiableAt ℝ F p := by
  obtain ⟨x, y⟩ := p
  simp only at hw
  rcases hw with h | h | h
  · subst h
    have hy : y ≠ 0 := fun hy => hp (by simp [hy])
    rcases lt_or_gt_of_ne hy with hy | hy
    · refine not_diff_of_second_diff (e := (1, 0)) (c := 3) (δ := -y) (by norm_num) (by linarith) ?_
      intro ε h0 h1
      have e1 : ((0 : ℝ), y) + ε • ((1 : ℝ), (0 : ℝ)) = (ε, y) := by ext <;> simp
      have e2 : ((0 : ℝ), y) - ε • ((1 : ℝ), (0 : ℝ)) = (-ε, y) := by ext <;> simp
      rw [e1, e2]
      exact sd_x0_neg h0 h1
    · refine not_diff_of_second_diff (e := (1, 0)) (c := 2) (δ := y) (by norm_num) hy ?_
      intro ε h0 h1
      have e1 : ((0 : ℝ), y) + ε • ((1 : ℝ), (0 : ℝ)) = (ε, y) := by ext <;> simp
      have e2 : ((0 : ℝ), y) - ε • ((1 : ℝ), (0 : ℝ)) = (-ε, y) := by ext <;> simp
      rw [e1, e2]
      exact sd_x0_pos h0 h1
  · subst h
    have hx : x ≠ 0 := fun hx => hp (by simp [hx])
    rcases lt_or_gt_of_ne hx with hx | hx
    · refine not_diff_of_second_diff (e := (0, 1)) (c := 3) (δ := -x) (by norm_num) (by linarith) ?_
      intro ε h0 h1
      have e1 : (x, (0 : ℝ)) + ε • ((0 : ℝ), (1 : ℝ)) = (x, ε) := by ext <;> simp
      have e2 : (x, (0 : ℝ)) - ε • ((0 : ℝ), (1 : ℝ)) = (x, -ε) := by ext <;> simp
      rw [e1, e2]
      exact sd_y0_neg h0 h1
    · refine not_diff_of_second_diff (e := (0, 1)) (c := 2) (δ := x) (by norm_num) hx ?_
      intro ε h0 h1
      have e1 : (x, (0 : ℝ)) + ε • ((0 : ℝ), (1 : ℝ)) = (x, ε) := by ext <;> simp
      have e2 : (x, (0 : ℝ)) - ε • ((0 : ℝ), (1 : ℝ)) = (x, -ε) := by ext <;> simp
      rw [e1, e2]
      exact sd_y0_pos h0 h1
  · subst h
    have hx : x ≠ 0 := fun hx => hp (by simp [hx])
    rcases lt_or_gt_of_ne hx with hx | hx
    · refine not_diff_of_second_diff (e := (1, 0)) (c := 2) (δ := -x) (by norm_num) (by linarith) ?_
      intro ε h0 h1
      have e1 : (x, x) + ε • ((1 : ℝ), (0 : ℝ)) = (x + ε, x) := by ext <;> simp
      have e2 : (x, x) - ε • ((1 : ℝ), (0 : ℝ)) = (x - ε, x) := by ext <;> simp
      rw [e1, e2]
      exact sd_diag_neg h0 h1
    · refine not_diff_of_second_diff (e := (1, 0)) (c := 3) (δ := x) (by norm_num) hx ?_
      intro ε h0 h1
      have e1 : (x, x) + ε • ((1 : ℝ), (0 : ℝ)) = (x + ε, x) := by ext <;> simp
      have e2 : (x, x) - ε • ((1 : ℝ), (0 : ℝ)) = (x - ε, x) := by ext <;> simp
      rw [e1, e2]
      exact sd_diag_pos h0 h1

theorem F_cont : Continuous F := by
  unfold F
  fun_prop

theorem F_sector (e₁ e₂ e₃ : ℝ) (he₁ : e₁ = 1 ∨ e₁ = -1) (he₂ : e₂ = 1 ∨ e₂ = -1)
    (he₃ : e₃ = 1 ∨ e₃ = -1) :
    ∃ A B C : ℝ, ∀ x y : ℝ, 0 < e₁ * x → 0 < e₂ * y → 0 < e₃ * (x - y) →
      F (x, y) = A * x + B * y + C := by
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> rcases he₃ with rfl | rfl
  · refine ⟨3, 0, 0, fun x y h1 h2 h3 => ?_⟩
    dsimp only [F]
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  · refine ⟨0, 3, 0, fun x y h1 h2 h3 => ?_⟩
    dsimp only [F]
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  · refine ⟨3, -2, 0, fun x y h1 h2 h3 => ?_⟩
    dsimp only [F]
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  · refine ⟨0, 0, 0, fun x y h1 h2 h3 => ?_⟩
    dsimp only [F]
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  · refine ⟨0, 0, 0, fun x y h1 h2 h3 => ?_⟩
    dsimp only [F]
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  · refine ⟨-2, 3, 0, fun x y h1 h2 h3 => ?_⟩
    dsimp only [F]
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  · refine ⟨0, -2, 0, fun x y h1 h2 h3 => ?_⟩
    dsimp only [F]
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  · refine ⟨-2, 0, 0, fun x y h1 h2 h3 => ?_⟩
    dsimp only [F]
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith


theorem F_rep3 : IsMaxPlusRep 3 F := by
  refine ⟨7, 4, ![1, -1, 0, 0, 1, -1, 0], ![0, 0, 1, -1, -1, 1, 0], ![0, 0, 0, 0, 0, 0, 0],
    ![{0, 1}, {2, 3}, {4, 5}, {6, 0, 2}], fun _ => 1, ?_, fun _ => Or.inl rfl, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro z
    obtain ⟨x, y⟩ := z
    simp [Fin.sum_univ_four, Finset.sup'_insert, F, abs_eq_max_neg]
    congr 1
    ring


theorem max_form (A B : ℝ) : max A B = (A + B) / 2 + |A - B| / 2 := by
  rcases le_total A B with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    ring

theorem sd_max (a1 a2 b1 b2 c1 c2 y ε : ℝ) :
    max (a1 * ε + b1 * y + c1) (a2 * ε + b2 * y + c2) +
      max (a1 * -ε + b1 * y + c1) (a2 * -ε + b2 * y + c2) -
      2 * max (a1 * 0 + b1 * y + c1) (a2 * 0 + b2 * y + c2) =
    (|((b1 - b2) * y + (c1 - c2)) + (a1 - a2) * ε| +
      |((b1 - b2) * y + (c1 - c2)) - (a1 - a2) * ε| - 2 * |(b1 - b2) * y + (c1 - c2)|) / 2 := by
  rw [max_form, max_form, max_form]
  have h1 : (a1 * ε + b1 * y + c1) - (a2 * ε + b2 * y + c2) =
      ((b1 - b2) * y + (c1 - c2)) + (a1 - a2) * ε := by ring
  have h2 : (a1 * -ε + b1 * y + c1) - (a2 * -ε + b2 * y + c2) =
      ((b1 - b2) * y + (c1 - c2)) - (a1 - a2) * ε := by ring
  have h3 : (a1 * 0 + b1 * y + c1) - (a2 * 0 + b2 * y + c2) = (b1 - b2) * y + (c1 - c2) := by ring
  rw [h1, h2, h3]
  ring

theorem abs_term_zero (α t ε : ℝ) (hε : 0 < ε) (h : |α| * ε < |t|) :
    |t + α * ε| + |t - α * ε| - 2 * |t| = 0 := by
  have hαε : |α * ε| < |t| := by rwa [abs_mul, abs_of_pos hε]
  rw [abs_lt] at hαε
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hαε
    rw [abs_of_nonneg ht, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    ring
  · rw [abs_of_nonpos ht] at hαε
    rw [abs_of_nonpos ht, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    ring

theorem sup'_two (k : ℕ) (S : Finset (Fin k)) (hS : S.Nonempty ∧ S.card ≤ 2) :
    ∃ u v : Fin k, ∀ ℓ : Fin k → ℝ,
      (if h : S.Nonempty then S.sup' h ℓ else 0) = max (ℓ u) (ℓ v) := by
  obtain ⟨hne, hc⟩ := hS
  have h1 : 1 ≤ S.card := Finset.card_pos.2 hne
  have h12 : S.card = 1 ∨ S.card = 2 := by omega
  rcases h12 with h | h
  · obtain ⟨a', ha'⟩ := Finset.card_eq_one.1 h
    refine ⟨a', a', fun ℓ => ?_⟩
    subst ha'
    simp
  · obtain ⟨x, y, hxy, hS'⟩ := Finset.card_eq_two.1 h
    refine ⟨x, y, fun ℓ => ?_⟩
    subst hS'
    simp [Finset.sup'_insert]

theorem not_rep2 : ¬ IsMaxPlusRep 2 F := by
  rintro ⟨k, p, a, b, c, S, s, hS, hs, hF⟩
  choose u v hM using fun j => sup'_two k (S j) (hS j)
  have hF' : ∀ z : ℝ × ℝ, F z = ∑ j, s j * max (a (u j) * z.1 + b (u j) * z.2 + c (u j))
      (a (v j) * z.1 + b (v j) * z.2 + c (v j)) := by
    intro z
    rw [hF z]
    exact Finset.sum_congr rfl (fun j _ => by rw [hM j (fun i => a i * z.1 + b i * z.2 + c i)])
  obtain ⟨α, hα⟩ : ∃ α : Fin p → ℝ, ∀ j, α j = a (u j) - a (v j) := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin p → ℝ, ∀ j, β j = b (u j) - b (v j) := ⟨_, fun _ => rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin p → ℝ, ∀ j, γ j = c (u j) - c (v j) := ⟨_, fun _ => rfl⟩
  have hD : ∀ y ε : ℝ, F (ε, y) + F (-ε, y) - 2 * F (0, y) =
      ∑ j, s j * ((|(β j * y + γ j) + α j * ε| + |(β j * y + γ j) - α j * ε| -
        2 * |β j * y + γ j|) / 2) := by
    intro y ε
    rw [hF' (ε, y), hF' (-ε, y), hF' (0, y), Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only
    have := sd_max (a (u j)) (a (v j)) (b (u j)) (b (v j)) (c (u j)) (c (v j)) y ε
    rw [hα, hβ, hγ]
    calc _ = s j * (max (a (u j) * ε + b (u j) * y + c (u j)) (a (v j) * ε + b (v j) * y + c (v j)) +
          max (a (u j) * -ε + b (u j) * y + c (u j)) (a (v j) * -ε + b (v j) * y + c (v j)) -
          2 * max (a (u j) * 0 + b (u j) * y + c (u j)) (a (v j) * 0 + b (v j) * y + c (v j))) := by
            ring
      _ = _ := by rw [this]
  have hBad : ∀ y : ℝ, y ∉ Finset.univ.image (fun j : Fin p => -(γ j) / β j) →
      ∀ j, ¬(β j = 0 ∧ γ j = 0) → β j * y + γ j ≠ 0 := by
    intro y hy j hN h0
    by_cases hb : β j = 0
    · exact hN ⟨hb, by simpa [hb] using h0⟩
    · apply hy
      rw [Finset.mem_image]
      exact ⟨j, Finset.mem_univ _, by rw [div_eq_iff hb]; linarith⟩
  have key : ∀ y : ℝ, y ∉ Finset.univ.image (fun j : Fin p => -(γ j) / β j) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (ε, y) + F (-ε, y) - 2 * F (0, y) =
        (∑ j, if β j = 0 ∧ γ j = 0 then s j * |α j| else 0) * ε := by
    intro y hy
    have hj : ∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        s j * ((|(β j * y + γ j) + α j * ε| + |(β j * y + γ j) - α j * ε| -
          2 * |β j * y + γ j|) / 2) = (if β j = 0 ∧ γ j = 0 then s j * |α j| else 0) * ε := by
      intro j
      by_cases hN : β j = 0 ∧ γ j = 0
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε' : 0 < ε := hε
        rw [if_pos hN, hN.1, hN.2]
        simp only [zero_mul, zero_add, abs_zero, mul_zero, sub_zero, zero_sub, abs_neg, abs_mul,
          abs_of_pos hε']
        ring
      · have ht : β j * y + γ j ≠ 0 := hBad y hy j hN
        have hpos : 0 < |β j * y + γ j| / (|α j| + 1) := by
          have := abs_pos.2 ht
          positivity
        filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
        have hlt := (lt_div_iff₀ (by positivity)).1 hε.2
        rw [if_neg hN, abs_term_zero (α j) _ ε hε.1 (by have := hε.1; nlinarith [abs_nonneg (α j)])]
        simp
    have hall := Filter.eventually_all.2 hj
    filter_upwards [hall] with ε h
    rw [hD y ε, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => h j)
  obtain ⟨y1, hy1, hy1'⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset
    (Finset.univ.image (fun j : Fin p => -(γ j) / β j))
  obtain ⟨y2, hy2, hy2'⟩ := (Set.Iio_infinite (0 : ℝ)).exists_notMem_finset
    (Finset.univ.image (fun j : Fin p => -(γ j) / β j))
  have hy1p : 0 < y1 := hy1
  have hy2n : y2 < 0 := hy2
  have e1' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (ε, y1) + F (-ε, y1) - 2 * F (0, y1) = 2 * ε := by
    filter_upwards [Ioo_mem_nhdsGT hy1p] with ε hε
    exact sd_x0_pos hε.1 hε.2
  have e2' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (ε, y2) + F (-ε, y2) - 2 * F (0, y2) = 3 * ε := by
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hy2n)] with ε hε
    exact sd_x0_neg hε.1 hε.2
  obtain ⟨ε1, ⟨h11, h12⟩, h13⟩ := (((key y1 hy1').and e1').and self_mem_nhdsWithin).exists
  obtain ⟨ε2, ⟨h21, h22⟩, h23⟩ := (((key y2 hy2').and e2').and self_mem_nhdsWithin).exists
  have hε1 : 0 < ε1 := h13
  have hε2 : 0 < ε2 := h23
  have c1 := mul_right_cancel₀ hε1.ne' (h11.symm.trans h12)
  have c2 := mul_right_cancel₀ hε2.ne' (h21.symm.trans h22)
  linarith

end MaxAux

theorem OMA.solution : type_of% @OMA.S_mo_286098.main := by
  exact ⟨⟨MaxAux.F_cont, fun e₁ e₂ e₃ h1 h2 h3 => MaxAux.F_sector e₁ e₂ e₃ h1 h2 h3,
    MaxAux.F_not_diff⟩, MaxAux.F_rep3, MaxAux.not_rep2⟩
