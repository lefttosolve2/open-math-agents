import OMAStatements.S_mo_257788
import Mathlib
open MeasureTheory ProbabilityTheory Set OMA.S_mo_257788

private theorem empirical_mid_bound {k : ℕ} (hk : 0 < k) (s : Coloring (2*k-1) (2*k)) : |empirical s (1/2)| ≤ 1 := by
  have h1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := s.1) (s₂ := Finset.Icc 1 k))
  have h2 := Finset.card_le_card (Finset.union_subset s.2.1 (Finset.Icc_subset_Icc_right (by omega : k ≤ 2*k)))
  have h3 := Finset.card_union_add_card_inter s.1 (Finset.Icc 1 k)
  simp only [Nat.card_Icc, s.2.2, add_tsub_cancel_right] at h1 h2 h3
  have e : ⌊(1/2 : ℝ) * ((2*k : ℕ) : ℝ)⌋₊ = k := by push_cast; rw [show (1/2:ℝ) * (2*k) = k by ring, Nat.floor_natCast]
  have hm : ((2*k-1 : ℕ) : ℝ) = 2*k-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ha : ((s.1 ∩ Finset.Icc 1 k).card : ℝ) ≤ k := by exact_mod_cast h1
  have hb : (k : ℝ) ≤ (s.1 ∩ Finset.Icc 1 k).card + 1 := by exact_mod_cast (by omega : k ≤ (s.1 ∩ Finset.Icc 1 k).card + 1)
  have hxx := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (2*k-1))
  have hx : 1 ≤ √((2*k-1 : ℕ) : ℝ) := Real.one_le_sqrt.2 (by rw [hm]; linarith [show (1:ℝ) ≤ k by exact_mod_cast hk])
  rw [empirical, e]
  generalize √((2*k-1 : ℕ) : ℝ) = x at *
  generalize ((2*k-1 : ℕ) : ℝ) = m at *
  subst hxx
  rw [show x * (_ / (x*x) - 1/2) = (2 * (s.1 ∩ Finset.Icc 1 k).card - x * x) / (2*x) by field_simp, abs_div, div_le_one (by positivity), abs_le]
  constructor <;> nlinarith [abs_of_pos (show 0 < 2*x by linarith)]
theorem OMA.solution : type_of% @OMA.S_mo_257788.main := by
  let G := gaussianReal 0 (1/4)
  refine ⟨G (Ioi 2), ?_, ?_⟩
  · apply pos_iff_ne_zero.mpr
    intro h
    have hz := gaussianReal_absolutelyContinuous' 0 (v := 1/4) (by norm_num) h
    exact Measure.IsOpenPosMeasure.open_pos (μ := (volume : Measure ℝ)) _ isOpen_Ioi nonempty_Ioi hz
  · intro k hk Ω _ μ _ C _ _ B hB hLaw
    change gaussianReal 0 (1/4) (Ioi 2) ≤ _
    rw [← hLaw, Measure.map_apply hB measurableSet_Ioi]
    apply measure_mono
    intro ω hω
    change 2 < B (1/2) ω at hω
    change 1 < |empirical (C ω) (1/2) - B (1/2) ω|
    have h := (abs_le.mp (empirical_mid_bound hk (C ω))).2
    rw [abs_of_neg (by linarith)]
    linarith
