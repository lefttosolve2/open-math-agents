import Mathlib
import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R2

namespace OMAR3DigAux
open Finset

theorem digit_mod (p c m r : ℕ) (hp : 0 < p) (hr : r < m) :
    (c % p ^ m) / p ^ r % p = c / p ^ r % p := by
  have h : p ^ m = p ^ r * p ^ (m - r) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

theorem dcount (q : ℕ) (hq : 2 ≤ q) :
    ∀ m, ((range (q ^ m)).filter (fun c => ∀ r ∈ range m, 2 * (c / q ^ r % q) < q)).card
      ≤ ((q + 1) / 2) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hG : ((range q).filter (fun d => 2 * d < q)).card ≤ (q + 1) / 2 := by
      calc _ ≤ (range ((q + 1) / 2)).card := by
            apply card_le_card
            intro d hd
            rw [mem_filter, mem_range] at hd
            rw [mem_range]; omega
        _ = (q + 1) / 2 := card_range _
    calc _ ≤ ((((range (q ^ m)).filter (fun c => ∀ r ∈ range m, 2 * (c / q ^ r % q) < q)) ×ˢ
          ((range q).filter (fun d => 2 * d < q))).image (fun x => x.1 + q ^ m * x.2)).card := by
          apply card_le_card
          intro c hc
          rw [mem_filter, mem_range] at hc
          rw [mem_image]
          have hpm : 0 < q ^ m := pow_pos (by omega) m
          have htop : c / q ^ m < q := by
            rw [Nat.div_lt_iff_lt_mul hpm, mul_comm, ← pow_succ]; exact hc.1
          refine ⟨(c % q ^ m, c / q ^ m), ?_, Nat.mod_add_div c (q ^ m)⟩
          rw [mem_product, mem_filter, mem_range, mem_filter, mem_range]
          refine ⟨⟨Nat.mod_lt _ hpm, fun r hr => ?_⟩, htop, ?_⟩
          · rw [mem_range] at hr
            rw [digit_mod q c m r (by omega) hr]; exact hc.2 r (mem_range.mpr (by omega))
          · have := hc.2 m (mem_range.mpr (by omega))
            rwa [Nat.mod_eq_of_lt htop] at this
      _ ≤ _ := card_image_le
      _ = _ := card_product _ _
      _ ≤ ((q + 1) / 2) ^ m * ((q + 1) / 2) := Nat.mul_le_mul ih hG

end OMAR3DigAux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro p d hp
  exact OMAR3DigAux.dcount p hp d
