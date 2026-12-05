import OMAStatements.S_arxiv_2005_08831
import Mathlib

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08831.main := by
  intro d p q hq hqp b hb s t hst hfin
  have hset : Iio t = Iio s ∪ (Ioo s t ∪ ({s} : Set ℝ)) := by
    ext x
    constructor
    · intro hx
      by_cases hxs : x < s
      · exact Or.inl hxs
      · right
        by_cases hxe : x = s
        · exact Or.inr hxe
        · left
          exact ⟨lt_of_le_of_ne (le_of_not_gt hxs) (Ne.symm hxe), hx⟩
    · intro hx
      rcases hx with hx | hx
      · exact lt_trans hx hst
      · rcases hx with hx | rfl
        · exact hx.2
        · exact hst
  have hd1 : Disjoint (Iio s) (Ioo s t ∪ ({s} : Set ℝ)) := by
    rw [Set.disjoint_left]
    intro x hxs hx
    rcases hx with hx | hx
    · exact (not_lt_of_ge (le_of_lt hx.1)) hxs
    · exact (ne_of_lt hxs) hx
  have hd2 : Disjoint (Ioo s t) ({s} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro x hx hxs
    exact (ne_of_gt hx.1) hxs
  have hadd : OMA.S_arxiv_2005_08831.mixedPower p q b (Iio t) =
      OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s) + OMA.S_arxiv_2005_08831.mixedPower p q b (Ioo s t) := by
    unfold OMA.S_arxiv_2005_08831.mixedPower
    rw [hset, lintegral_union (measurableSet_Ioo.union (measurableSet_singleton s)) hd1,
      lintegral_union (measurableSet_singleton s) hd2]
    simp
  have hmono_s : OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s) ≤ OMA.S_arxiv_2005_08831.mixedPower p q b (Iio t) := by
    unfold OMA.S_arxiv_2005_08831.mixedPower
    exact lintegral_mono_set (by intro x hx; exact lt_trans hx hst)
  have hmono_x : OMA.S_arxiv_2005_08831.mixedPower p q b (Ioo s t) ≤ OMA.S_arxiv_2005_08831.mixedPower p q b (Iio t) := by
    unfold OMA.S_arxiv_2005_08831.mixedPower
    exact lintegral_mono_set (by intro x hx; exact hx.2)
  have htop_s : OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s) ≠ ⊤ := ne_top_of_le_ne_top hfin hmono_s
  have htop_x : OMA.S_arxiv_2005_08831.mixedPower p q b (Ioo s t) ≠ ⊤ := ne_top_of_le_ne_top hfin hmono_x
  have hreal : (OMA.S_arxiv_2005_08831.mixedPower p q b (Ioo s t)).toReal =
      (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio t)).toReal - (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s)).toReal := by
    rw [hadd, ENNReal.toReal_add htop_s htop_x]
    ring
  refine ⟨hreal, ?_⟩
  have hle : (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s)).toReal ≤
      (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio t)).toReal := ENNReal.toReal_mono hfin hmono_s
  have ha : 0 ≤ (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s)).toReal := ENNReal.toReal_nonneg
  have hb' : 0 ≤ (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio t)).toReal := ENNReal.toReal_nonneg
  rw [hreal]
  nlinarith
