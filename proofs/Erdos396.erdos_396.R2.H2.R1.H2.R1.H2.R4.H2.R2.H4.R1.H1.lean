import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1
import Mathlib

theorem erdos396_aux (p : ℕ) (hp : 2 ≤ p) : ∀ d : ℕ,
    ((Finset.range (p ^ d)).filter (fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p)).card ≤ ((p + 1) / 2) ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    classical
    have hp0 : 0 < p := by omega
    have key : ((Finset.range (p ^ (d+1))).filter (fun c => ∀ r ∈ Finset.range (d+1), 2 * ((c / p ^ r) % p) < p)).card
        ≤ ((Finset.range ((p+1)/2)) ×ˢ ((Finset.range (p ^ d)).filter (fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p))).card := by
      apply Finset.card_le_card_of_injOn (fun c => (c % p, c / p))
      · intro c hc
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hc
        obtain ⟨hc1, hc2⟩ := hc
        simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_coe, Finset.mem_range, Set.mem_prod, Set.mem_setOf_eq]
        refine ⟨?_, ?_, ?_⟩
        · have := hc2 0 (by simp)
          simp at this
          omega
        · rw [pow_succ] at hc1
          exact Nat.div_lt_of_lt_mul (by linarith [mul_comm (p^d) p])
        · intro r hr
          have := hc2 (r+1) (by simp at hr ⊢; omega)
          have e : c / p ^ (r+1) = c / p / p ^ r := by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          rw [e] at this
          exact this
      · intro a _ b _ h
        simp only [Prod.mk.injEq] at h
        rw [← Nat.mod_add_div a p, ← Nat.mod_add_div b p, h.1, h.2]
    rw [Finset.card_product] at key
    simp only [Finset.card_range] at key
    have h2 := Nat.mul_le_mul_left ((p+1)/2) ih
    have h3 : ((p+1)/2) * ((p+1)/2)^d = ((p+1)/2)^(d+1) := by ring
    convert Nat.le_trans key (Nat.le_trans h2 h3.le)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1.H1 := by
  intro p d hp
  exact erdos396_aux p hp d
