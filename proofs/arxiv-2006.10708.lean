import OMAStatements.S_arxiv_2006_10708
import Mathlib

namespace OMA.P_arxiv_2006_10708
open OMA.S_arxiv_2006_10708

theorem term (x t : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) :
    f (t - x) = (if x ≤ t then 1 else 0) - 1 / 2 - t + x := by
  unfold f
  split_ifs with h
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; ring
  · have : Int.fract (t - x) = t - x + 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by push_neg at h; linarith, by push_neg at h; linarith, -1, by push_cast; ring⟩
    rw [this]; ring

theorem sumx (m : ℕ) (x : ℕ → ℝ) (hpair : ∀ k < m, x (2 * k + 1) = 1 - x (2 * k)) :
    ∀ m' ≤ m, ∑ k ∈ Finset.range (2 * m'), x k = m' := by
  intro m' hm'
  induction m' with
  | zero => simp
  | succ m' ih =>
    rw [show 2 * (m' + 1) = 2 * m' + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih (by omega), hpair m' (by omega)]
    push_cast; ring

end OMA.P_arxiv_2006_10708

open OMA.S_arxiv_2006_10708 OMA.P_arxiv_2006_10708 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10708.main := by
  intro m x hx hpair t ht0 ht1
  rw [Finset.sum_congr rfl (fun k hk => term (x k) t (hx k (Finset.mem_range.mp hk)).1
    (hx k (Finset.mem_range.mp hk)).2 ht0 ht1)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [sumx m x hpair m le_rfl]
  push_cast
  ring
