import OMAStatements.S_mo_221599
import Mathlib

open MeasureTheory Set OMA.S_mo_221599
open scoped BigOperators

private lemma volume_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume ((Set.Icc a b) ×ˢ (Set.Icc c d)) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  change (volume.prod volume) ((Set.Icc a b) ×ˢ (Set.Icc c d)) = _
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

theorem OMA.solution : type_of% @OMA.S_mo_221599.main := by
  rintro ⟨C, hC⟩
  obtain ⟨δ, hδ_pos, hδ_le8, hδ_leC⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ δ ≤ 1 / (64 * (max C 0 + 1)) :=
    ⟨min (1 / 8) (1 / (64 * (max C 0 + 1))),
      lt_min (by norm_num) (by positivity), min_le_left _ _, min_le_right _ _⟩
  let a1 : Plane := (1, 0)
  let a2 : Plane := (-1, 0)
  let b1 : Plane := (0, δ)
  let b2 : Plane := (0, -2 / δ)
  let s : Finset Plane := {a1, a2, b1, b2}
  let p : Plane → ℝ := fun z => if z = a1 then 1 else 0
  let x : Plane := (0, 0)
  let y : Plane := b1
  have hs_ne : s.Nonempty := ⟨a1, by simp [s]⟩
  have hxy : x ≠ y := by
    intro h
    have : (0 : ℝ) = δ := congr_arg Prod.snd h
    linarith
  have hdist_xy : euclidDist x y = δ := by
    simp only [euclidDist, sqDist, x, y, b1, zero_sub, neg_sq, zero_pow (by norm_num : 2 ≠ 0),
      zero_add]
    exact Real.sqrt_sq (le_of_lt hδ_pos)
  -- Cell of x = (0, 0) is exactly [-1/2, 1/2] × [-1/δ, δ/2]
  have hcell_x : cell s x = Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / δ) (δ / 2) := by
    ext ⟨u, v⟩
    simp only [cell, mem_setOf_eq, s, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, sqDist, x, a1, a2, b1, b2, mem_prod, mem_Icc, sub_zero]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hu1 : u ≤ 1 / 2 := by nlinarith
      have hu2 : -1 / 2 ≤ u := by nlinarith
      have hv1 : v ≤ δ / 2 := by
        have : 2 * δ * v ≤ δ ^ 2 := by nlinarith
        nlinarith
      have hv2 : -1 / δ ≤ v := by
        have hmul : (0 : ℝ) < 4 / δ := by positivity
        have hneg4 : -4 / δ ^ 2 = -(4 / δ ^ 2) := by ring
        have : -4 / δ ^ 2 ≤ (4 / δ) * v := by
          have : 0 ≤ (4 / δ) * v + 4 / δ ^ 2 := by
            have heq : (v - -2 / δ) ^ 2 = v ^ 2 + (4 / δ) * v + 4 / δ ^ 2 := by ring
            nlinarith
          linarith
        have hstep : (-1 / δ) * (4 / δ) ≤ v * (4 / δ) := by
          have heq : (-1 / δ) * (4 / δ) = -4 / δ ^ 2 := by ring
          linarith
        exact le_of_mul_le_mul_right hstep hmul
      exact ⟨⟨hu2, hu1⟩, ⟨hv2, hv1⟩⟩
    · rintro ⟨⟨hu2, hu1⟩, ⟨hv2, hv1⟩⟩
      refine ⟨by nlinarith, by nlinarith, by nlinarith [hδ_pos], ?_⟩
      have hmul : (0 : ℝ) < 4 / δ := by positivity
      have hstep : (-1 / δ) * (4 / δ) ≤ v * (4 / δ) := mul_le_mul_of_nonneg_right hv2 (le_of_lt hmul)
      have heq1 : (-1 / δ) * (4 / δ) = -(4 / δ ^ 2) := by ring
      have heq2 : (v - -2 / δ) ^ 2 = v ^ 2 + (4 / δ) * v + 4 / δ ^ 2 := by ring
      nlinarith
  -- Volume of cell s x
  have hvol_x : volume (cell s x) = ENNReal.ofReal (1 / δ + δ / 2) := by
    rw [hcell_x, volume_rect (by norm_num) (by
      have hpos : (0 : ℝ) < 1 / δ := by positivity
      have hneg : -1 / δ = -(1 / δ) := by ring
      linarith)]
    have h1 : (1 / 2 : ℝ) - (-1 / 2) = 1 := by norm_num
    have h2 : δ / 2 - (-1 / δ) = 1 / δ + δ / 2 := by ring
    rw [h1, h2, ENNReal.ofReal_one, one_mul]
  have hvol_x_pos : 0 < volume (cell s x) := by
    rw [hvol_x]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hvol_x_lt : volume (cell s x) < ⊤ := by
    rw [hvol_x]
    exact ENNReal.ofReal_lt_top
  have hvol_x_toReal : (volume (cell s x)).toReal = 1 / δ + δ / 2 := by
    rw [hvol_x]
    exact ENNReal.toReal_ofReal (by positivity)
  have hx_dom : inDomain s x := Or.inr ⟨hvol_x_pos, hvol_x_lt⟩
  have hy_dom : inDomain s y := Or.inl (by simp [s, y])
  -- Sub-rectangle R1 ⊆ cell s x ∩ cell s a1
  let R1 : Set Plane := Set.Icc (1 / 4 : ℝ) (1 / 2) ×ˢ Set.Icc (-3 / (4 * δ)) (-1 / (2 * δ))
  have hR1_sub : R1 ⊆ cell s x ∩ cell s a1 := by
    rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    have hinv_pos : (0 : ℝ) < 1 / δ := by positivity
    constructor
    · rw [hcell_x]
      refine ⟨⟨by linarith, hu2⟩, ⟨?_, ?_⟩⟩
      · have : -1 / δ ≤ -3 / (4 * δ) := by
          have : -1 * (1 / δ) ≤ -(3 / 4) * (1 / δ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hinv_pos)
          have h1 : -1 * (1 / δ) = -1 / δ := by ring
          have h2 : -(3 / 4) * (1 / δ) = -3 / (4 * δ) := by ring
          linarith
        linarith
      · have : -1 / (2 * δ) ≤ δ / 2 := by
          have hpos : (0 : ℝ) < 1 / (2 * δ) := by positivity
          have hneg : -1 / (2 * δ) = -(1 / (2 * δ)) := by ring
          linarith
        linarith
    · simp only [cell, mem_setOf_eq, s, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
        forall_eq, sqDist, a1, a2, b1, b2, sub_zero]
      refine ⟨le_refl _, by nlinarith, ?_, ?_⟩
      · have h2δv : 2 * δ * v ≤ -1 := by
          have := mul_le_mul_of_nonneg_left hv2 (by positivity : (0 : ℝ) ≤ 2 * δ)
          have heq : 2 * δ * (-1 / (2 * δ)) = -1 := by field_simp
          linarith
        nlinarith
      · have h4δv : -3 / δ ^ 2 ≤ (4 / δ) * v := by
          have := mul_le_mul_of_nonneg_left hv1 (by positivity : (0 : ℝ) ≤ 4 / δ)
          have heq : (4 / δ) * (-3 / (4 * δ)) = -3 / δ ^ 2 := by field_simp
          linarith
        have hδsq : (1 : ℝ) ≤ 1 / δ ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [hδ_le8, hδ_pos]
        have heq : (v - -2 / δ) ^ 2 = v ^ 2 + (4 / δ) * v + 4 / δ ^ 2 := by ring
        have hcomb : -3 / δ ^ 2 + 4 / δ ^ 2 = 1 / δ ^ 2 := by ring
        nlinarith
  have hR1_vol : volume R1 = ENNReal.ofReal (1 / (16 * δ)) := by
    rw [volume_rect (by norm_num) (by
      have hinv : (0 : ℝ) < 1 / δ := by positivity
      have h1 : -3 / (4 * δ) = -(3 / 4) * (1 / δ) := by ring
      have h2 : -1 / (2 * δ) = -(1 / 2) * (1 / δ) := by ring
      rw [h1, h2]; nlinarith)]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hinter_le : 1 / (16 * δ) ≤ (volume (cell s x ∩ cell s a1)).toReal := by
    have hle : volume R1 ≤ volume (cell s x ∩ cell s a1) := measure_mono hR1_sub
    have hfin : volume (cell s x ∩ cell s a1) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hvol_x_lt)
    have hto := ENNReal.toReal_mono hfin hle
    rw [hR1_vol, ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  -- x ∉ s
  have hx_not_mem : x ∉ s := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton, x, a1, a2, b1, b2, Prod.mk.injEq]
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · norm_num at h
    · norm_num at h
    · linarith
    · have hpos : (0 : ℝ) < 2 / δ := by positivity
      have hneg : -2 / δ = -(2 / δ) := by ring
      linarith
  -- Lower bound on interpolant s p x
  have hinterp_x : 1 / 32 ≤ interpolant s p x := by
    simp only [interpolant, hx_not_mem, ↓reduceIte]
    have hterm_nonneg : ∀ a ∈ s,
        0 ≤ ((volume (cell s x ∩ cell s a)).toReal / (volume (cell s x)).toReal) * p a := by
      intro a _
      have hp_nn : 0 ≤ p a := by dsimp only [p]; split_ifs <;> norm_num
      exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hp_nn
    have hsingle := Finset.single_le_sum hterm_nonneg (show a1 ∈ s by simp [s])
    simp only [p, ↓reduceIte, mul_one] at hsingle
    have hden_pos : 0 < 1 / δ + δ / 2 := by positivity
    have hden_le : 1 / δ + δ / 2 ≤ 2 / δ := by
      have h1 : δ / 2 ≤ 1 / δ := by
        rw [le_div_iff₀ hδ_pos]
        nlinarith [hδ_le8, hδ_pos]
      have h2 : 1 / δ + 1 / δ = 2 / δ := by ring
      linarith
    have hratio : 1 / 32 ≤ (1 / (16 * δ)) / (1 / δ + δ / 2) := by
      rw [le_div_iff₀ hden_pos]
      have : (1 / 32 : ℝ) * (2 / δ) = 1 / (16 * δ) := by ring
      nlinarith
    have hdiv : (1 / (16 * δ)) / (1 / δ + δ / 2) ≤
        (volume (cell s x ∩ cell s a1)).toReal / (volume (cell s x)).toReal := by
      rw [hvol_x_toReal]
      exact div_le_div_of_nonneg_right hinter_le (le_of_lt hden_pos)
    linarith
  -- interpolant s p y = 0
  have hinterp_y : interpolant s p y = 0 := by
    have hy_mem : y ∈ s := by simp [s, y]
    simp only [interpolant, hy_mem, ↓reduceIte, p, y, b1, a1, Prod.mk.injEq]
    split_ifs with h
    · norm_num at h
    · rfl
  -- Upper bound on dataLip s p ≤ 1
  have hlip_le : dataLip s p ≤ 1 := by
    unfold dataLip
    apply csSup_le
    · exact ⟨0, a1, by simp [s], a1, by simp [s], by simp⟩
    · rintro r ⟨a, ha, b, hb, rfl⟩
      by_cases hab : a = b
      · subst hab; simp
      · by_cases ha1 : a = a1
        · subst ha1
          have hb_ne : b ≠ a1 := Ne.symm hab
          have hpb : p b = 0 := by simp [p, hb_ne]
          have hpa : p a1 = 1 := by simp [p]
          rw [hpa, hpb, sub_zero, abs_one]
          have hdist_ge : 1 ≤ euclidDist a1 b := by
            rw [euclidDist, Real.le_sqrt (by norm_num) (by unfold sqDist; positivity)]
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact absurd rfl hb_ne
            · simp only [sqDist, a1, a2]; norm_num
            · simp only [sqDist, a1, b1]; nlinarith [sq_nonneg δ]
            · simp only [sqDist, a1, b2]; nlinarith [sq_nonneg (2 / δ)]
          exact div_le_one_of_le₀ hdist_ge (by linarith)
        · by_cases hb1 : b = a1
          · subst hb1
            have hpa : p a = 0 := by simp [p, ha1]
            have hpb : p a1 = 1 := by simp [p]
            rw [hpa, hpb, zero_sub, abs_neg, abs_one]
            have hdist_ge : 1 ≤ euclidDist a a1 := by
              rw [euclidDist, Real.le_sqrt (by norm_num) (by unfold sqDist; positivity)]
              simp only [s, Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl | rfl | rfl
              · exact absurd rfl ha1
              · simp only [sqDist, a1, a2]; norm_num
              · simp only [sqDist, a1, b1]; nlinarith [sq_nonneg δ]
              · simp only [sqDist, a1, b2]; nlinarith [sq_nonneg (2 / δ)]
            exact div_le_one_of_le₀ hdist_ge (by linarith)
          · simp [p, ha1, hb1]
  have hlip_nn : 0 ≤ dataLip s p := by
    unfold dataLip
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro r ⟨a, ha, b, hb, rfl⟩
      by_cases hab : a = b
      · subst hab; simp
      · by_cases ha1 : a = a1
        · subst ha1
          have hb_ne : b ≠ a1 := Ne.symm hab
          rw [show p a1 = 1 by simp [p], show p b = 0 by simp [p, hb_ne], sub_zero, abs_one]
          have hdist_ge : 1 ≤ euclidDist a1 b := by
            rw [euclidDist, Real.le_sqrt (by norm_num) (by unfold sqDist; positivity)]
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact absurd rfl hb_ne
            · simp only [sqDist, a1, a2]; norm_num
            · simp only [sqDist, a1, b1]; nlinarith [sq_nonneg δ]
            · simp only [sqDist, a1, b2]; nlinarith [sq_nonneg (2 / δ)]
          exact div_le_one_of_le₀ hdist_ge (by linarith)
        · by_cases hb1 : b = a1
          · subst hb1
            rw [show p a = 0 by simp [p, ha1], show p a1 = 1 by simp [p], zero_sub, abs_neg, abs_one]
            have hdist_ge : 1 ≤ euclidDist a a1 := by
              rw [euclidDist, Real.le_sqrt (by norm_num) (by unfold sqDist; positivity)]
              simp only [s, Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl | rfl | rfl
              · exact absurd rfl ha1
              · simp only [sqDist, a1, a2]; norm_num
              · simp only [sqDist, a1, b1]; nlinarith [sq_nonneg δ]
              · simp only [sqDist, a1, b2]; nlinarith [sq_nonneg (2 / δ)]
            exact div_le_one_of_le₀ hdist_ge (by linarith)
          · simp [p, ha1, hb1]
    · exact ⟨a1, by simp [s], a1, by simp [s], by simp⟩
  have hmain := hC s hs_ne p x y hx_dom hy_dom hxy
  rw [hinterp_y, sub_zero, hdist_xy, abs_of_nonneg (by linarith)] at hmain
  have h1 : 1 / (32 * δ) ≤ interpolant s p x / δ := by
    have : (1 / 32 : ℝ) / δ = 1 / (32 * δ) := by ring
    rw [← this]
    exact div_le_div_of_nonneg_right hinterp_x (le_of_lt hδ_pos)
  have h2 : 2 * (max C 0 + 1) ≤ 1 / (32 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hδ_leC (by positivity : (0 : ℝ) ≤ 64 * (max C 0 + 1))
    have heq : (64 * (max C 0 + 1)) * (1 / (64 * (max C 0 + 1))) = 1 := by
      have : (0 : ℝ) < 64 * (max C 0 + 1) := by positivity
      field_simp
    have hmul2 : 64 * (max C 0 + 1) * δ ≤ 1 := by linarith
    linarith
  have h3 : C * dataLip s p ≤ max C 0 := by
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have hmax_nn : 0 ≤ max C 0 := le_max_right C 0
    calc C * dataLip s p ≤ max C 0 * dataLip s p := mul_le_mul_of_nonneg_right hC_le hlip_nn
      _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hlip_le hmax_nn
      _ = max C 0 := mul_one _
  have hmax_nn : 0 ≤ max C 0 := le_max_right C 0
  linarith
