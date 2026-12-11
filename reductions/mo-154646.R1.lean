import OMAStatements.S_mo_154646

namespace OMA.R_mo_154646_R1

open Filter MeasureTheory
open scoped ENNReal

open OMA.S_mo_154646

/-- A weak `L²` bound for the circular maximal operator on differences. -/
def H1 : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f g : UnitAddTorus (Fin 2) → ℂ),
    MemLp f 2 torusMeasure → MemLp g 2 torusMeasure → ∀ r : ℝ≥0∞, 0 < r → r < ∞ →
    r ^ 2 * torusMeasure {x | ∃ N : ℕ, r ≤ ‖spectralSum f N x - spectralSum g N x‖ₑ}
      ≤ C * eLpNorm (f - g) 2 torusMeasure ^ 2

/-- Functions fixed by every sufficiently large circular projection are dense in `L²`.
Trigonometric polynomials give the natural approximants. -/
def H2 : Prop :=
  ∀ (f : UnitAddTorus (Fin 2) → ℂ), MemLp f 2 torusMeasure → ∀ δ : ℝ≥0∞, 0 < δ →
    ∃ g : UnitAddTorus (Fin 2) → ℂ,
      MemLp g 2 torusMeasure ∧ eLpNorm (f - g) 2 torusMeasure ^ 2 < δ ∧
        ∃ M : ℕ, ∀ N ≥ M, ∀ x, spectralSum g N x = g x

theorem main : H1 → H2 → type_of% @OMA.S_mo_154646.main := by
  rintro ⟨C, hC, hmax⟩ happrox f hf
  have hthreshold (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ x ∂torusMeasure, ∀ᶠ N in atTop, dist (spectralSum f N x) (f x) < ε := by
    let bad : Set (UnitAddTorus (Fin 2)) :=
      {x | ¬ ∀ᶠ N in atTop, dist (spectralSum f N x) (f x) < ε}
    rw [ae_iff]
    change torusMeasure bad = 0
    let r := ENNReal.ofReal (ε / 3)
    have hthird : 0 < ε / 3 := by positivity
    have hr : 0 < r := ENNReal.ofReal_pos.mpr hthird
    have hrfin : r < ∞ := ENNReal.ofReal_lt_top
    suffices hzero : r ^ 2 * torusMeasure bad = 0 by
      exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hr.ne')
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add ?_) bot_le
    intro η hη _
    have hη' : (η : ℝ≥0∞) ≠ 0 := by exact_mod_cast hη.ne'
    have hC' : C + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hC, by simp⟩
    obtain ⟨δ, hδ, hbudget⟩ := ENNReal.exists_pos_mul_lt hC' hη'
    obtain ⟨g, hg, hclose, M, hM⟩ := happrox f hf δ hδ
    let A : Set (UnitAddTorus (Fin 2)) :=
      {x | ∃ N : ℕ, r ≤ ‖spectralSum f N x - spectralSum g N x‖ₑ}
    let D : Set (UnitAddTorus (Fin 2)) := {x | r ≤ ‖f x - g x‖ₑ}
    have hsmall (z : ℂ) (hz : ‖z‖ₑ < r) : ‖z‖ < ε / 3 :=
      (ENNReal.ofReal_lt_ofReal_iff hthird).mp (by simpa only [ofReal_norm] using hz)
    have hsubset : bad ⊆ A ∪ D := by
      intro x hx
      by_contra hx'
      have hA : x ∉ A := fun h => hx' (Or.inl h)
      have hD : x ∉ D := fun h => hx' (Or.inr h)
      change ¬ ∃ N : ℕ, r ≤ ‖spectralSum f N x - spectralSum g N x‖ₑ at hA
      change ¬ r ≤ ‖f x - g x‖ₑ at hD
      apply hx
      filter_upwards [eventually_ge_atTop M] with N hN
      have ha := hsmall _ (lt_of_not_ge fun h => hA ⟨N, h⟩)
      have hd := hsmall _ (lt_of_not_ge hD)
      rw [hM N hN x] at ha
      have htri := dist_triangle_right (spectralSum f N x) (f x) (g x)
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
      rw [dist_eq_norm]
      linarith only [htri, ha, hd, hε]
    have hA : r ^ 2 * torusMeasure A ≤ C * eLpNorm (f - g) 2 torusMeasure ^ 2 :=
      hmax f g hf hg r hr hrfin
    have hD : r ^ 2 * torusMeasure D ≤ eLpNorm (f - g) 2 torusMeasure ^ 2 := by
      have htwo : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
      simpa only [htwo, ENNReal.rpow_natCast, D, Pi.sub_apply] using
        mul_meas_ge_le_pow_eLpNorm' torusMeasure (p := 2) (by norm_num) (by simp)
          (hf.sub hg).aestronglyMeasurable r
    have hmeasure : torusMeasure bad ≤ torusMeasure A + torusMeasure D :=
      (measure_mono hsubset).trans (measure_union_le A D)
    calc
      r ^ 2 * torusMeasure bad ≤ r ^ 2 * (torusMeasure A + torusMeasure D) := by gcongr
      _ = r ^ 2 * torusMeasure A + r ^ 2 * torusMeasure D := mul_add _ _ _
      _ ≤ C * eLpNorm (f - g) 2 torusMeasure ^ 2 + eLpNorm (f - g) 2 torusMeasure ^ 2 :=
        add_le_add hA hD
      _ = eLpNorm (f - g) 2 torusMeasure ^ 2 * (C + 1) := by rw [mul_add, mul_one, mul_comm C]
      _ ≤ δ * (C + 1) := by gcongr
      _ ≤ 0 + (η : ℝ≥0∞) := by simpa only [zero_add] using hbudget.le
  have hq : ∀ᵐ x ∂torusMeasure, ∀ q : ℚ, 0 < (q : ℝ) →
      ∀ᶠ N in atTop, dist (spectralSum f N x) (f x) < (q : ℝ) := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 < (q : ℝ)
    · exact (hthreshold q hq).mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [hq] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q, hqpos, hqε⟩ := exists_rat_btwn hε
  exact (hx q hqpos).mono fun _ h => h.trans hqε

end OMA.R_mo_154646_R1
