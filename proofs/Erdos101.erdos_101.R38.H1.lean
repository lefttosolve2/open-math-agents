import OMAReductions.R_Erdos101_erdos_101_R38

private lemma r38_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r38_part1 (q₀ q₁ q₂ q₃ : EuclideanSpace ℝ (Fin 2))
    (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ q₂) (h03 : q₀ ≠ q₃)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    Collinear ℝ ({q₀, q₁, q₂, q₃} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ w₀ w₁ w₂ w₃ : ℝ,
        w₀ ≠ 0 ∧ w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ w₃ ≠ 0 ∧
        w₀ + w₁ + w₂ + w₃ = 0 ∧
        w₀ * q₀ 0 + w₁ * q₁ 0 + w₂ * q₂ 0 + w₃ * q₃ 0 = 0 ∧
        w₀ * q₀ 1 + w₁ * q₁ 1 + w₂ * q₂ 1 + w₃ * q₃ 1 = 0 ∧
        w₀ * q₀ 0 ^ 2 + w₁ * q₁ 0 ^ 2 + w₂ * q₂ 0 ^ 2 + w₃ * q₃ 0 ^ 2 = 0 ∧
        w₀ * (q₀ 0 * q₀ 1) + w₁ * (q₁ 0 * q₁ 1) + w₂ * (q₂ 0 * q₂ 1) + w₃ * (q₃ 0 * q₃ 1) = 0 ∧
        w₀ * q₀ 1 ^ 2 + w₁ * q₁ 1 ^ 2 + w₂ * q₂ 1 ^ 2 + w₃ * q₃ 1 ^ 2 = 0 := by
  constructor
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, v, hv⟩ := hcol
    obtain ⟨t₀, ht₀⟩ := hv q₀ (by simp)
    obtain ⟨t₁, ht₁⟩ := hv q₁ (by simp)
    obtain ⟨t₂, ht₂⟩ := hv q₂ (by simp)
    obtain ⟨t₃, ht₃⟩ := hv q₃ (by simp)
    have h01t : t₀ ≠ t₁ := fun h => h01 (by rw [ht₀, ht₁, h])
    have h02t : t₀ ≠ t₂ := fun h => h02 (by rw [ht₀, ht₂, h])
    have h03t : t₀ ≠ t₃ := fun h => h03 (by rw [ht₀, ht₃, h])
    have h12t : t₁ ≠ t₂ := fun h => h12 (by rw [ht₁, ht₂, h])
    have h13t : t₁ ≠ t₃ := fun h => h13 (by rw [ht₁, ht₃, h])
    have h23t : t₂ ≠ t₃ := fun h => h23 (by rw [ht₂, ht₃, h])
    have d01 : t₀ - t₁ ≠ 0 := sub_ne_zero.mpr h01t
    have d02 : t₀ - t₂ ≠ 0 := sub_ne_zero.mpr h02t
    have d03 : t₀ - t₃ ≠ 0 := sub_ne_zero.mpr h03t
    have d10 : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr h01t.symm
    have d12 : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr h12t
    have d13 : t₁ - t₃ ≠ 0 := sub_ne_zero.mpr h13t
    have d20 : t₂ - t₀ ≠ 0 := sub_ne_zero.mpr h02t.symm
    have d21 : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h12t.symm
    have d23 : t₂ - t₃ ≠ 0 := sub_ne_zero.mpr h23t
    have d30 : t₃ - t₀ ≠ 0 := sub_ne_zero.mpr h03t.symm
    have d31 : t₃ - t₁ ≠ 0 := sub_ne_zero.mpr h13t.symm
    have d32 : t₃ - t₂ ≠ 0 := sub_ne_zero.mpr h23t.symm
    set w₀ := (1 : ℝ) / ((t₀ - t₁) * (t₀ - t₂) * (t₀ - t₃))
    set w₁ := (1 : ℝ) / ((t₁ - t₀) * (t₁ - t₂) * (t₁ - t₃))
    set w₂ := (1 : ℝ) / ((t₂ - t₀) * (t₂ - t₁) * (t₂ - t₃))
    set w₃ := (1 : ℝ) / ((t₃ - t₀) * (t₃ - t₁) * (t₃ - t₂))
    have hw0 : w₀ ≠ 0 := one_div_ne_zero (mul_ne_zero (mul_ne_zero d01 d02) d03)
    have hw1 : w₁ ≠ 0 := one_div_ne_zero (mul_ne_zero (mul_ne_zero d10 d12) d13)
    have hw2 : w₂ ≠ 0 := one_div_ne_zero (mul_ne_zero (mul_ne_zero d20 d21) d23)
    have hw3 : w₃ ≠ 0 := one_div_ne_zero (mul_ne_zero (mul_ne_zero d30 d31) d32)
    have hs0 : w₀ + w₁ + w₂ + w₃ = 0 := by
      dsimp only [w₀, w₁, w₂, w₃]; field_simp [d01, d02, d03, d10, d12, d13, d20, d21, d23, d30, d31, d32]; ring
    have hs1 : w₀ * t₀ + w₁ * t₁ + w₂ * t₂ + w₃ * t₃ = 0 := by
      dsimp only [w₀, w₁, w₂, w₃]; field_simp [d01, d02, d03, d10, d12, d13, d20, d21, d23, d30, d31, d32]; ring
    have hs2 : w₀ * t₀ ^ 2 + w₁ * t₁ ^ 2 + w₂ * t₂ ^ 2 + w₃ * t₃ ^ 2 = 0 := by
      dsimp only [w₀, w₁, w₂, w₃]; field_simp [d01, d02, d03, d10, d12, d13, d20, d21, d23, d30, d31, d32]; ring
    have hc : ∀ (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ), q = t • v +ᵥ p₀ →
        q 0 = t * v 0 + p₀ 0 ∧ q 1 = t * v 1 + p₀ 1 := by
      intro q t hq; subst hq; simp [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    obtain ⟨x0, y0⟩ := hc q₀ t₀ ht₀
    obtain ⟨x1, y1⟩ := hc q₁ t₁ ht₁
    obtain ⟨x2, y2⟩ := hc q₂ t₂ ht₂
    obtain ⟨x3, y3⟩ := hc q₃ t₃ ht₃
    refine ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hs0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [x0, x1, x2, x3]; linear_combination p₀ 0 * hs0 + v 0 * hs1
    · rw [y0, y1, y2, y3]; linear_combination p₀ 1 * hs0 + v 1 * hs1
    · rw [x0, x1, x2, x3]; linear_combination (p₀ 0) ^ 2 * hs0 + 2 * p₀ 0 * v 0 * hs1 + (v 0) ^ 2 * hs2
    · rw [x0, x1, x2, x3, y0, y1, y2, y3]
      linear_combination (p₀ 0 * p₀ 1) * hs0 + (p₀ 0 * v 1 + p₀ 1 * v 0) * hs1 + (v 0 * v 1) * hs2
    · rw [y0, y1, y2, y3]; linear_combination (p₀ 1) ^ 2 * hs0 + 2 * p₀ 1 * v 1 * hs1 + (v 1) ^ 2 * hs2
  · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, h0, hx, hy, hxx, hxy, hyy⟩
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun q =>
      (q₁ 1 - q₀ 1) * (q 0 - q₀ 0) - (q₁ 0 - q₀ 0) * (q 1 - q₀ 1)
    have hL0 : L q₀ = 0 := by dsimp only [L]; ring
    have hL1 : L q₁ = 0 := by dsimp only [L]; ring
    have hsumL : w₂ * L q₂ + w₃ * L q₃ = 0 := by
      have : w₀ * L q₀ + w₁ * L q₁ + w₂ * L q₂ + w₃ * L q₃ = 0 := by
        dsimp only [L]
        linear_combination (q₁ 1 - q₀ 1) * hx - (q₁ 0 - q₀ 0) * hy +
          ((q₁ 0 - q₀ 0) * q₀ 1 - (q₁ 1 - q₀ 1) * q₀ 0) * h0
      rw [hL0, hL1] at this; linarith
    have hsumLx : w₂ * q₂ 0 * L q₂ + w₃ * q₃ 0 * L q₃ = 0 := by
      have : w₀ * q₀ 0 * L q₀ + w₁ * q₁ 0 * L q₁ + w₂ * q₂ 0 * L q₂ + w₃ * q₃ 0 * L q₃ = 0 := by
        dsimp only [L]
        linear_combination (q₁ 1 - q₀ 1) * hxx - (q₁ 0 - q₀ 0) * hxy +
          ((q₁ 0 - q₀ 0) * q₀ 1 - (q₁ 1 - q₀ 1) * q₀ 0) * hx
      rw [hL0, hL1] at this; linarith
    have hsumLy : w₂ * q₂ 1 * L q₂ + w₃ * q₃ 1 * L q₃ = 0 := by
      have : w₀ * q₀ 1 * L q₀ + w₁ * q₁ 1 * L q₁ + w₂ * q₂ 1 * L q₂ + w₃ * q₃ 1 * L q₃ = 0 := by
        dsimp only [L]
        linear_combination (q₁ 1 - q₀ 1) * hxy - (q₁ 0 - q₀ 0) * hyy +
          ((q₁ 0 - q₀ 0) * q₀ 1 - (q₁ 1 - q₀ 1) * q₀ 0) * hy
      rw [hL0, hL1] at this; linarith
    have hL2 : L q₂ = 0 := by
      have ex : w₂ * L q₂ * (q₂ 0 - q₃ 0) = 0 := by linear_combination hsumLx - q₃ 0 * hsumL
      have ey : w₂ * L q₂ * (q₂ 1 - q₃ 1) = 0 := by linear_combination hsumLy - q₃ 1 * hsumL
      by_cases hdx : q₂ 0 - q₃ 0 = 0
      · have hdy : q₂ 1 - q₃ 1 ≠ 0 := by
          intro hdy; apply h23; ext i; fin_cases i
          · exact sub_eq_zero.mp hdx
          · exact sub_eq_zero.mp hdy
        exact (mul_eq_zero.mp ((mul_eq_zero.mp ey).resolve_right hdy)).resolve_left hw2
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp ex).resolve_right hdx)).resolve_left hw2
    have hL3 : L q₃ = 0 := by
      rw [hL2, mul_zero, zero_add] at hsumL
      exact (mul_eq_zero.mp hsumL).resolve_left hw3
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨q₀, q₁ -ᵥ q₀, fun q hq => ?_⟩
    have hLq : L q = 0 := by
      rcases hq with rfl | rfl | rfl | rfl
      · exact hL0
      · exact hL1
      · exact hL2
      · exact hL3
    have hD : (q₁ 0 - q₀ 0) ^ 2 + (q₁ 1 - q₀ 1) ^ 2 ≠ 0 := by
      intro hd
      have h0sq : (q₁ 0 - q₀ 0) ^ 2 = 0 := by linarith only [hd, sq_nonneg (q₁ 0 - q₀ 0), sq_nonneg (q₁ 1 - q₀ 1)]
      have h1sq : (q₁ 1 - q₀ 1) ^ 2 = 0 := by linarith only [hd, sq_nonneg (q₁ 0 - q₀ 0), sq_nonneg (q₁ 1 - q₀ 1)]
      apply h01; ext i; fin_cases i
      · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq)).symm
      · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)).symm
    set t := ((q 0 - q₀ 0) * (q₁ 0 - q₀ 0) + (q 1 - q₀ 1) * (q₁ 1 - q₀ 1)) /
      ((q₁ 0 - q₀ 0) ^ 2 + (q₁ 1 - q₀ 1) ^ 2)
    refine ⟨t, ?_⟩
    have e0 : q 0 = (t • (q₁ -ᵥ q₀) +ᵥ q₀) 0 := by
      simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      dsimp only [t]; field_simp [hD]; dsimp only [L] at hLq; linear_combination (q₁ 1 - q₀ 1) * hLq
    have e1 : q 1 = (t • (q₁ -ᵥ q₀) +ᵥ q₀) 1 := by
      simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      dsimp only [t]; field_simp [hD]; dsimp only [L] at hLq; linear_combination -(q₁ 0 - q₀ 0) * hLq
    ext i; fin_cases i
    · exact e0
    · exact e1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R38.H1 := by
  classical
  refine ⟨r38_part1, fun S B hB => ?_⟩
  have hex : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      ∃ d : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
             EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
            (ℝ × ℝ × ℝ × ℝ),
        L ∈ B →
          let (q₀, q₁, q₂, q₃) := d.1
          let (w₀, w₁, w₂, w₃) := d.2
          S.filter (fun p => p ∈ L) = {q₀, q₁, q₂, q₃} ∧
          w₀ < 0 ∧ 0 < w₁ ∧ w₂ < 0 ∧ 0 < w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 0 ∧
          w₀ * q₀ 0 + w₁ * q₁ 0 + w₂ * q₂ 0 + w₃ * q₃ 0 = 0 ∧
          w₀ * q₀ 1 + w₁ * q₁ 1 + w₂ * q₂ 1 + w₃ * q₃ 1 = 0 ∧
          w₀ * q₀ 0 ^ 2 + w₁ * q₁ 0 ^ 2 + w₂ * q₂ 0 ^ 2 + w₃ * q₃ 0 ^ 2 = 0 ∧
          w₀ * (q₀ 0 * q₀ 1) + w₁ * (q₁ 0 * q₁ 1) + w₂ * (q₂ 0 * q₂ 1) + w₃ * (q₃ 0 * q₃ 1) = 0 ∧
          w₀ * q₀ 1 ^ 2 + w₁ * q₁ 1 ^ 2 + w₂ * q₂ 1 ^ 2 + w₃ * q₃ 1 ^ 2 = 0 := by
    intro L
    by_cases hL : L ∈ B
    · have hL4 := hB L hL
      have hcard : (S.filter (fun p => p ∈ L)).card = 4 := by
        have he : ((S.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
            (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ S := by
          ext p; simp [and_comm]
        have hnc := hL4.2
        rw [← he, Set.ncard_coe_finset] at hnc
        exact hnc
      rcases hL4.1 with ⟨p, _, q, _, hpq, hLeq⟩
      have hDpos : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
        by_contra hle; push_neg at hle
        have h0sq : (q 0 - p 0) ^ 2 = 0 := by linarith only [hle, sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
        have h1sq : (q 1 - p 1) ^ 2 = 0 := by linarith only [hle, sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
        apply hpq; ext i; fin_cases i
        · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq)).symm
        · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)).symm
      let coord : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
        ((x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1)) /
          ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2)
      have hlin : ∀ x ∈ L, AffineMap.lineMap p q (coord x) = x := by
        intro x hx
        rw [← hLeq, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx
        obtain ⟨r, rfl⟩ := hx
        have hr : coord (AffineMap.lineMap p q r) = r := by
          dsimp only [coord]
          rw [r38_lineMap_coord, r38_lineMap_coord]
          field_simp [hDpos.ne']
          ring
        rw [hr]
      have hinj : Set.InjOn coord (S.filter (fun x => x ∈ L) : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro x hx y hy hxy
        have hxL : x ∈ L := (Finset.mem_filter.mp hx).2
        have hyL : y ∈ L := (Finset.mem_filter.mp hy).2
        rw [← hlin x hxL, ← hlin y hyL, hxy]
      let T : Finset ℝ := (S.filter (fun x => x ∈ L)).image coord
      have hTcard : T.card = 4 := by
        rw [Finset.card_image_of_injOn hinj, hcard]
      let emb : Fin 4 ↪o ℝ := T.orderEmbOfFin hTcard
      set t₀ := emb 0
      set t₁ := emb 1
      set t₂ := emb 2
      set t₃ := emb 3
      have h01 : t₀ < t₁ := emb.strictMono (by decide : (0 : Fin 4) < 1)
      have h12 : t₁ < t₂ := emb.strictMono (by decide : (1 : Fin 4) < 2)
      have h23 : t₂ < t₃ := emb.strictMono (by decide : (2 : Fin 4) < 3)
      have h02 : t₀ < t₂ := h01.trans h12
      have h03 : t₀ < t₃ := h02.trans h23
      have h13 : t₁ < t₃ := h12.trans h23
      set q₀ := AffineMap.lineMap p q t₀
      set q₁ := AffineMap.lineMap p q t₁
      set q₂ := AffineMap.lineMap p q t₂
      set q₃ := AffineMap.lineMap p q t₃
      have hset : S.filter (fun x => x ∈ L) = {q₀, q₁, q₂, q₃} := by
        have hT_eq : T = {t₀, t₁, t₂, t₃} := by
          ext r
          constructor
          · intro hr
            have hmem : r ∈ Set.range emb := by
              rw [Finset.range_orderEmbOfFin]; exact hr
            obtain ⟨i, rfl⟩ := hmem
            fin_cases i <;> simp [t₀, t₁, t₂, t₃]
          · intro hr
            rcases Finset.mem_insert.mp hr with rfl | hr
            · exact Finset.orderEmbOfFin_mem T hTcard 0
            · rcases Finset.mem_insert.mp hr with rfl | hr
              · exact Finset.orderEmbOfFin_mem T hTcard 1
              · rcases Finset.mem_insert.mp hr with rfl | hr
                · exact Finset.orderEmbOfFin_mem T hTcard 2
                · rw [Finset.mem_singleton.mp hr]
                  exact Finset.orderEmbOfFin_mem T hTcard 3
        ext x
        constructor
        · intro hx
          have hcx : coord x ∈ T := Finset.mem_image_of_mem coord hx
          rw [hT_eq] at hcx
          have hxe := (hlin x (Finset.mem_filter.mp hx).2).symm
          rcases Finset.mem_insert.mp hcx with h | h
          · rw [hxe, h]; simp [q₀]
          · rcases Finset.mem_insert.mp h with h | h
            · rw [hxe, h]; simp [q₁]
            · rcases Finset.mem_insert.mp h with h | h
              · rw [hxe, h]; simp [q₂]
              · rw [hxe, Finset.mem_singleton.mp h]; simp [q₃]
        · intro hx
          have him : ∀ i : Fin 4, AffineMap.lineMap p q (emb i) ∈ S.filter (fun x => x ∈ L) := by
            intro i
            have hm : emb i ∈ T := Finset.orderEmbOfFin_mem T hTcard i
            obtain ⟨y, hy, hyr⟩ := Finset.mem_image.mp hm
            rw [← hyr, hlin y (Finset.mem_filter.mp hy).2]
            exact hy
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact him 0
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact him 1
            · rcases Finset.mem_insert.mp hx with rfl | hx
              · exact him 2
              · rw [Finset.mem_singleton.mp hx]; exact him 3
      have d01 : t₀ - t₁ ≠ 0 := by linarith
      have d02 : t₀ - t₂ ≠ 0 := by linarith
      have d03 : t₀ - t₃ ≠ 0 := by linarith
      have d10 : t₁ - t₀ ≠ 0 := by linarith
      have d12 : t₁ - t₂ ≠ 0 := by linarith
      have d13 : t₁ - t₃ ≠ 0 := by linarith
      have d20 : t₂ - t₀ ≠ 0 := by linarith
      have d21 : t₂ - t₁ ≠ 0 := by linarith
      have d23 : t₂ - t₃ ≠ 0 := by linarith
      have d30 : t₃ - t₀ ≠ 0 := by linarith
      have d31 : t₃ - t₁ ≠ 0 := by linarith
      have d32 : t₃ - t₂ ≠ 0 := by linarith
      set w₀ := (1 : ℝ) / ((t₀ - t₁) * (t₀ - t₂) * (t₀ - t₃))
      set w₁ := (1 : ℝ) / ((t₁ - t₀) * (t₁ - t₂) * (t₁ - t₃))
      set w₂ := (1 : ℝ) / ((t₂ - t₀) * (t₂ - t₁) * (t₂ - t₃))
      set w₃ := (1 : ℝ) / ((t₃ - t₀) * (t₃ - t₁) * (t₃ - t₂))
      have hw0 : w₀ < 0 := by
        apply div_neg_of_pos_of_neg (by norm_num)
        exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
      have hw1 : 0 < w₁ := by
        apply div_pos (by norm_num)
        exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
      have hw2 : w₂ < 0 := by
        apply div_neg_of_pos_of_neg (by norm_num)
        exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
      have hw3 : 0 < w₃ := by
        apply div_pos (by norm_num)
        exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      have hs0 : w₀ + w₁ + w₂ + w₃ = 0 := by
        dsimp only [w₀, w₁, w₂, w₃]; field_simp [d01, d02, d03, d10, d12, d13, d20, d21, d23, d30, d31, d32]; ring
      have hs1 : w₀ * t₀ + w₁ * t₁ + w₂ * t₂ + w₃ * t₃ = 0 := by
        dsimp only [w₀, w₁, w₂, w₃]; field_simp [d01, d02, d03, d10, d12, d13, d20, d21, d23, d30, d31, d32]; ring
      have hs2 : w₀ * t₀ ^ 2 + w₁ * t₁ ^ 2 + w₂ * t₂ ^ 2 + w₃ * t₃ ^ 2 = 0 := by
        dsimp only [w₀, w₁, w₂, w₃]; field_simp [d01, d02, d03, d10, d12, d13, d20, d21, d23, d30, d31, d32]; ring
      refine ⟨((q₀, q₁, q₂, q₃), (w₀, w₁, w₂, w₃)), fun _ => ?_⟩
      refine ⟨hset, hw0, hw1, hw2, hw3, hs0, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [q₀, q₁, q₂, q₃, r38_lineMap_coord]
        linear_combination p 0 * hs0 + (q 0 - p 0) * hs1
      · simp only [q₀, q₁, q₂, q₃, r38_lineMap_coord]
        linear_combination p 1 * hs0 + (q 1 - p 1) * hs1
      · simp only [q₀, q₁, q₂, q₃, r38_lineMap_coord]
        linear_combination (p 0) ^ 2 * hs0 + 2 * p 0 * (q 0 - p 0) * hs1 + (q 0 - p 0) ^ 2 * hs2
      · simp only [q₀, q₁, q₂, q₃, r38_lineMap_coord]
        linear_combination (p 0 * p 1) * hs0 + (p 0 * (q 1 - p 1) + p 1 * (q 0 - p 0)) * hs1 +
          ((q 0 - p 0) * (q 1 - p 1)) * hs2
      · simp only [q₀, q₁, q₂, q₃, r38_lineMap_coord]
        linear_combination (p 1) ^ 2 * hs0 + 2 * p 1 * (q 1 - p 1) * hs1 + (q 1 - p 1) ^ 2 * hs2
    · exact ⟨((0, 0, 0, 0), (0, 0, 0, 0)), fun h => absurd h hL⟩
  choose d hd using hex
  exact ⟨fun L => (d L).1.1, fun L => (d L).1.2.1, fun L => (d L).1.2.2.1, fun L => (d L).1.2.2.2,
    fun L => (d L).2.1, fun L => (d L).2.2.1, fun L => (d L).2.2.2.1, fun L => (d L).2.2.2.2,
    fun L hL => hd L hL⟩
