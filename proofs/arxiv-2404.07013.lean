import OMAStatements.S_arxiv_2404_07013
import Mathlib

namespace X240407013

theorem part1 (H s t : ℝ) (hH : 0 < H) (hH2 : H ≤ 1 / 2) (hs : 0 ≤ s) (hst : s ≤ t) :
    |t ^ (2 * H) - s ^ (2 * H)| ≤ |t - s| ^ (2 * H) := by
  have hα : 0 ≤ 2 * H := by linarith
  have hmono : s ^ (2 * H) ≤ t ^ (2 * H) := Real.rpow_le_rpow hs hst hα
  rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hst)]
  have := Real.rpow_add_le_add_rpow hs (sub_nonneg.mpr hst) hα (by linarith)
  rw [add_sub_cancel] at this
  linarith

theorem part2 (H T s t : ℝ) (hH : 1 / 2 < H) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    |t ^ (2 * H) - s ^ (2 * H)| ≤ 2 * H * T ^ (2 * H - 1) * |t - s| := by
  have hα : 0 ≤ 2 * H := by linarith
  have hmono : s ^ (2 * H) ≤ t ^ (2 * H) := Real.rpow_le_rpow hs hst hα
  rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hst)]
  rcases eq_or_lt_of_le hst with h | h
  · subst h; simp
  have hcont : ContinuousOn (fun x : ℝ => x ^ (2 * H)) (Set.Icc s t) :=
    (Real.continuous_rpow_const hα).continuousOn
  have hder : ∀ x ∈ Set.Ioo s t, HasDerivAt (fun x : ℝ => x ^ (2 * H)) (2 * H * x ^ (2 * H - 1)) x :=
    fun x hx => Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (2 * H))
    (fun x => 2 * H * x ^ (2 * H - 1)) h hcont hder
  have hc0 : 0 ≤ c := by linarith [hc.1]
  have hcT : c ^ (2 * H - 1) ≤ T ^ (2 * H - 1) :=
    Real.rpow_le_rpow hc0 (by linarith [hc.2]) (by linarith)
  have hts : 0 < t - s := by linarith
  rw [eq_div_iff hts.ne'] at hc'
  rw [← hc']
  have : 0 ≤ 2 * H := hα
  nlinarith [mul_le_mul_of_nonneg_left hcT this]

end X240407013

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07013.main := by
  intro H T t s hH ht hs
  rcases le_total s t with hst | hts
  · exact ⟨fun h => X240407013.part1 H s t hH h hs.1 hst,
      fun h => X240407013.part2 H T s t h hs.1 hst ht.2⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [abs_sub_comm, abs_sub_comm t s]; exact X240407013.part1 H t s hH h ht.1 hts
    · rw [abs_sub_comm, abs_sub_comm t s]; exact X240407013.part2 H T t s h ht.1 hts hs.2
