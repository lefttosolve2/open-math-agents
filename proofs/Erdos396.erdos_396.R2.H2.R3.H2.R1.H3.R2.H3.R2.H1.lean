import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R2_H3_R2
import Mathlib

open Finset

namespace Go1

lemma digit_card (p : ℕ) : ((range p).filter (fun x => 2 * x < p)).card ≤ (p + 1) / 2 := by
  calc ((range p).filter (fun x => 2 * x < p)).card ≤ (range ((p + 1) / 2)).card := by
        apply card_le_card
        intro x hx
        simp only [mem_filter, mem_range] at hx ⊢
        omega
    _ = (p + 1) / 2 := card_range _

end Go1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R2_H3_R2.H1 := by
  intro p d hp
  induction d with
  | zero => simp
  | succ d ih =>
    have hp0 : 0 < p := by omega
    refine le_trans (card_le_card_of_injOn (t := ((range p).filter (fun x => 2 * x < p)) ×ˢ
      ((range (p ^ d)).filter (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p)))
      (fun c => (c % p, c / p)) ?_ ?_) ?_
    · intro c hc
      simp only [mem_coe, mem_filter, mem_range] at hc
      obtain ⟨hc1, hc2⟩ := hc
      simp only [mem_coe, mem_product, mem_filter, mem_range]
      refine ⟨⟨Nat.mod_lt _ hp0, ?_⟩, ?_, ?_⟩
      · have := hc2 0 (by omega)
        simpa using this
      · rw [Nat.div_lt_iff_lt_mul hp0]
        rw [pow_succ] at hc1
        exact hc1
      · intro r hr
        have := hc2 (r + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      rw [← Nat.mod_add_div a p, ← Nat.mod_add_div b p, h.1, h.2]
    · rw [card_product, pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul ih (Go1.digit_card p)
