import OMAStatements.S_mo_283304
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CapCurvatures
open OMA.S_mo_283304 Real

private theorem track (qs : List ℝ) (hq : ∀ q ∈ qs, -1 ≤ q ∧ q ≤ 1) :
    (rotation qs).1 = cos (totalAngle qs / 2) ∧
    (rotation qs).2.1 = sin (totalAngle qs / 2) ∧
    (0 ≤ totalAngle qs / 2) ∧
    ((rotation qs).2.2 ↔ totalAngle qs / 2 ≤ π) := by
  induction qs with
  | nil => simp [rotation, totalAngle, Real.pi_pos.le]
  | cons q qs ih =>
    have h := ih (fun z hz => hq z (List.mem_cons_of_mem _ hz))
    obtain ⟨hlo,hhi⟩ := hq q (List.mem_cons_self ..)
    have a := arccos_nonneg q
    have b := arccos_le_pi q
    have hcos := cos_half (x := arccos q) (by linarith [pi_pos]) b
    have hsin := sin_half_eq_sqrt (x := arccos q) a (by linarith [pi_pos])
    rw [cos_arccos hlo hhi] at hcos hsin
    have ht : totalAngle (q :: qs) / 2 = arccos q / 2 + totalAngle qs / 2 := by
      simp only [totalAngle, List.map_cons, List.sum_cons]
      ring
    simp only [rotation, ← hcos, ← hsin, h.1, h.2.1, ht, ← cos_add, ← sin_add,
      h.2.2.2]
    refine ⟨True.intro, True.intro, by linarith [h.2.2.1], ?_⟩
    constructor
    · rintro ⟨htail, hs⟩
      by_contra! over
      have pos := sin_pos_of_pos_of_lt_pi (x := arccos q / 2 + totalAngle qs / 2 - π)
        (by linarith) (by linarith [pi_pos])
      rw [sin_sub, sin_pi, cos_pi] at pos
      linarith
    · intro hall
      exact ⟨by linarith, sin_nonneg_of_nonneg_of_le_pi (by linarith [h.2.2.1]) hall⟩

private theorem localTest (qs : List ℝ) (hq : ∀ z ∈ qs, -1 ≤ z ∧ z ≤ 1)
    (k : ℝ) (hk : 0 ≤ k ∧ k ≤ 2*π) :
    k = 2*π-totalAngle qs ↔ (rotation qs).2.2 ∧ (rotation qs).1 = -cos (k/2) := by
  obtain ⟨hc, _, ha, hv⟩ := track qs hq
  rw [hc, hv, ← cos_pi_sub]
  constructor
  · intro he
    exact ⟨by linarith [hk.1], congrArg cos (by linarith)⟩
  · rintro ⟨hb, he⟩
    have e := congrArg arccos he
    rw [arccos_cos ha hb, arccos_cos (by linarith [hk.2]) (by linarith [hk.1])] at e
    linarith

theorem classify : type_of% @OMA.S_mo_283304.main := by
  intro n m P k hk
  have bounds (h : Fin n → ℝ) (v : Fin n) :
      ∀ z ∈ (P.corners v).map (cornerCos P h v), -1 ≤ z ∧ z ≤ 1 := by
    intro z hz
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
    exact ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
  constructor
  · rintro ⟨h, cap, eqs⟩
    exact ⟨h, cap, fun v hi => (localTest _ (bounds h v) _ (hk v hi)).mp (eqs v hi)⟩
  · rintro ⟨h, cap, eqs⟩
    exact ⟨h, cap, fun v hi => (localTest _ (bounds h v) _ (hk v hi)).mpr (eqs v hi)⟩
end CapCurvatures

theorem OMA.solution : type_of% @OMA.S_mo_283304.main := CapCurvatures.classify
