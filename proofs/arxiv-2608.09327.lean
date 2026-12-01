import OMAStatements.S_arxiv_2608_09327
import Mathlib

namespace OMA.P2608

open OMA.S_arxiv_2608_09327

theorem comb_pos {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < a * x + b * y := by
  rcases ha.eq_or_lt with h | h
  · have hb1 : b = 1 := by linarith
    rw [← h, hb1]
    linarith
  · have h1 := mul_pos h hx
    have h2 := mul_nonneg hb hy.le
    linarith

theorem margin_concave (d : ℕ) : ConcaveOn ℝ Set.univ (margin (d := d)) := by
  refine ⟨convex_univ, fun U _ V _ a b ha hb _ => ?_⟩
  simp only [margin, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have h1 : ‖a • U.1 + b • V.1‖ ≤ a * ‖U.1‖ + b * ‖V.1‖ := by
    calc ‖a • U.1 + b • V.1‖ ≤ ‖a • U.1‖ + ‖b • V.1‖ := norm_add_le _ _
      _ = a * ‖U.1‖ + b * ‖V.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  nlinarith [h1]

theorem admissible_open (d : ℕ) : IsOpen (admissible d) := by
  have h1 : IsOpen {U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ | 0 < U.1 0} :=
    isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ | 0 < U.2 - ‖U.1‖} :=
    isOpen_lt continuous_const (continuous_snd.sub continuous_fst.norm)
  exact h1.inter h2

theorem admissible_convex (d : ℕ) : Convex ℝ (admissible d) := by
  intro U hU V hV a b ha hb hab
  obtain ⟨hU1, hU2⟩ := hU
  obtain ⟨hV1, hV2⟩ := hV
  show 0 < (a • U + b • V).1 0 ∧ 0 < margin (a • U + b • V)
  refine ⟨?_, ?_⟩
  · have e : (a • U + b • V).1 0 = a * U.1 0 + b * V.1 0 := by
      simp
    rw [e]
    exact comb_pos ha hb hab hU1 hV1
  · have hc := (margin_concave d).2 (Set.mem_univ U) (Set.mem_univ V) ha hb hab
    simp only [smul_eq_mul] at hc
    have hp : 0 < a * margin U + b * margin V := comb_pos ha hb hab hU2 hV2
    linarith

end OMA.P2608

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09327.main := by
  intro d
  exact ⟨OMA.P2608.margin_concave d, OMA.P2608.admissible_open d,
    OMA.P2608.admissible_convex d⟩
