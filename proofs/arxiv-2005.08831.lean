import OMAStatements.S_arxiv_2005_08831
import Mathlib

open OMA.S_arxiv_2005_08831

namespace OMA.P_arxiv_2005_08831

open MeasureTheory Set
open scoped ENNReal

theorem solution_main : type_of% @OMA.S_arxiv_2005_08831.main := by
  intro d p q _ _ b _ s t hst htop
  have hT : mixedPower p q b (Iio t) =
      mixedPower p q b (Iio s) +
        mixedPower p q b (Ioo s t) := by
    unfold mixedPower
    have hdis : Disjoint (Iio s) (Ico s t) :=
      Set.disjoint_left.2 fun _ hx hx2 => (not_le.2 hx) hx2.1
    rw [← Iio_union_Ico_eq_Iio hst.le, lintegral_union measurableSet_Ico hdis,
      setLIntegral_congr (Ioo_ae_eq_Ico (a := s) (b := t))]
  rw [hT] at htop ⊢
  have hA : mixedPower p q b (Iio s) ≠ ⊤ :=
    fun h => htop (by rw [h, top_add])
  have hB : mixedPower p q b (Ioo s t) ≠ ⊤ :=
    fun h => htop (by rw [h, add_top])
  rw [ENNReal.toReal_add hA hB]
  have h0 : 0 ≤ (mixedPower p q b (Iio s)).toReal := ENNReal.toReal_nonneg
  have h1 : 0 ≤ (mixedPower p q b (Ioo s t)).toReal := ENNReal.toReal_nonneg
  refine ⟨by ring, ?_⟩
  nlinarith [mul_nonneg h0 h1]

end OMA.P_arxiv_2005_08831

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08831.main :=
  OMA.P_arxiv_2005_08831.solution_main
