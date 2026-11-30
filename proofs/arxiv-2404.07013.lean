import OMAStatements.S_arxiv_2404_07013
import Mathlib

-- Lemma "2H power difference" of arXiv:2404.07013. Take s ≤ t (the other case by symmetry), p = 2H.
-- For p ≤ 1: t^p = (s + (t - s))^p ≤ s^p + (t - s)^p (Real.rpow_add_le_add_rpow) and s^p ≤ t^p.
-- For p > 1: the mean value theorem gives t^p - s^p = p c^(p-1) (t - s) with c ≤ T.

namespace OMA.Proof_arxiv_2404_07013

lemma ordered (H T t s : ℝ) (hH : 0 < H) (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T)
    (hst : s ≤ t) :
    (H ≤ 1 / 2 → |t ^ (2 * H) - s ^ (2 * H)| ≤ |t - s| ^ (2 * H)) ∧
    (1 / 2 < H → |t ^ (2 * H) - s ^ (2 * H)| ≤ 2 * H * T ^ (2 * H - 1) * |t - s|) := by
  obtain ⟨ht0, htT⟩ := ht
  obtain ⟨hs0, hsT⟩ := hs
  have hmono : s ^ (2 * H) ≤ t ^ (2 * H) := Real.rpow_le_rpow hs0 hst (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 hmono), abs_of_nonneg (sub_nonneg.2 hst)]
  refine ⟨fun hH2 => ?_, fun hH2 => ?_⟩
  · have := Real.rpow_add_le_add_rpow hs0 (sub_nonneg.2 hst) (p := 2 * H) (by linarith)
      (by linarith)
    rw [add_sub_cancel] at this
    linarith
  · rcases eq_or_lt_of_le hst with heq | hlt
    · rw [heq]; simp
    have hp : 0 ≤ 2 * H := by linarith
    obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (2 * H))
      (fun x => 2 * H * x ^ (2 * H - 1)) hlt
      ((Real.continuous_rpow_const hp).continuousOn)
      (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1])))
    have hcT : c ^ (2 * H - 1) ≤ T ^ (2 * H - 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hts : 0 < t - s := by linarith
    rw [eq_div_iff hts.ne'] at hc
    rw [← hc]
    have : 0 ≤ 2 * H := hp
    nlinarith [mul_le_mul_of_nonneg_left hcT this]

theorem main_proof : ∀ H T t s : ℝ, 0 < H → t ∈ Set.Icc 0 T → s ∈ Set.Icc 0 T →
    (H ≤ 1 / 2 → |t ^ (2 * H) - s ^ (2 * H)| ≤ |t - s| ^ (2 * H)) ∧
    (1 / 2 < H → |t ^ (2 * H) - s ^ (2 * H)| ≤ 2 * H * T ^ (2 * H - 1) * |t - s|) := by
  intro H T t s hH ht hs
  rcases le_total s t with hst | hts
  · exact ordered H T t s hH ht hs hst
  · have := ordered H T s t hH hs ht hts
    rw [abs_sub_comm (t ^ (2 * H)), abs_sub_comm t]
    exact this

end OMA.Proof_arxiv_2404_07013

open OMA.Proof_arxiv_2404_07013 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07013.main := main_proof
