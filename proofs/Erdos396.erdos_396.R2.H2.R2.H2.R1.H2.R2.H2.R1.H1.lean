import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1
import Mathlib

private lemma digit_mod_aux (p q d r : ℕ) (hr : r < d) :
    ((q % p ^ d) / p ^ r) % p = (q / p ^ r) % p := by
  have hsplit : p ^ d = p ^ r * p ^ (d - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro p d hp2
  have hp : 0 < p := by omega
  induction d with
  | zero => simp
  | succ d ih =>
    let low (m : ℕ) := (Finset.range (p ^ m)).filter (fun c => ∀ r ∈ Finset.range m, 2 * ((c / p ^ r) % p) < p)
    change (low (d + 1)).card ≤ ((p + 1) / 2) ^ (d + 1)
    have hsub : (low (d + 1)).card ≤ (low d ×ˢ Finset.range ((p + 1) / 2)).card := by
      refine Finset.card_le_card_of_injOn (fun c => (c % p ^ d, c / p ^ d)) ?_ ?_
      · intro c hc
        dsimp only
        obtain ⟨hc_lt, hdig⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hc)
        have hc_lt' : c < p ^ d * p := by rw [← pow_succ]; exact Finset.mem_range.mp hc_lt
        have hpd : 0 < p ^ d := pow_pos hp d
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c hpd), ?_⟩, ?_⟩)
        · intro r hr
          rw [digit_mod_aux p c d r (Finset.mem_range.mp hr)]
          exact hdig r (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr)))
        · have hq_lt : c / p ^ d < p := Nat.div_lt_of_lt_mul hc_lt'
          have hd_top := hdig d (Finset.mem_range.mpr (Nat.lt_succ_self d))
          rw [Nat.mod_eq_of_lt hq_lt] at hd_top
          exact Finset.mem_range.mpr (by omega)
      · intro a _ b _ hab
        dsimp only at hab
        have ha := Nat.mod_add_div a (p ^ d)
        have hb := Nat.mod_add_div b (p ^ d)
        have h1 : a % p ^ d = b % p ^ d := congrArg Prod.fst hab
        have h2 : a / p ^ d = b / p ^ d := congrArg Prod.snd hab
        rw [← ha, ← hb, h1, h2]
    calc
      (low (d + 1)).card ≤ (low d ×ˢ Finset.range ((p + 1) / 2)).card := hsub
      _ = (low d).card * ((p + 1) / 2) := by rw [Finset.card_product, Finset.card_range]
      _ ≤ ((p + 1) / 2) ^ d * ((p + 1) / 2) := Nat.mul_le_mul_right _ ih
      _ = ((p + 1) / 2) ^ (d + 1) := (pow_succ ((p + 1) / 2) d).symm
