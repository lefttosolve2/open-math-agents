import OMAReductions.R_Erdos1201_erdos_1201_R1

namespace OMA.R_Erdos1201_erdos_1201_R1_H2_R1
open Filter Erdos1201 Finset
open scoped Classical

/- Count shifts with a large prime divisor, normalized by the predicted mean.
Exclude zero starting points since their product vanishes. -/
/-- First moment. For fixed shifts this is a one-variable prime sum:
above the square root the large prime factor is unique. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
  ∀ᶠ x : ℕ in atTop, (1 - δ) * x ≤ ∑ n ∈ range x,
      (((range (k + 1)).filter fun i => 0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧
        (n : ℝ) ^ (1 - ε) < (p : ℝ)).card / ((k + 1 : ℝ) * (-Real.log (1 - ε))))

/-- Averaged pair estimate. Only one sufficiently good window is needed
for each tolerance. The square includes the diagonal. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ δ : ℝ, 0 < δ →
  ∃ k : ℕ, ∀ᶠ x : ℕ in atTop, (∑ n ∈ range x,
      (((range (k + 1)).filter fun i => 0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧
        (n : ℝ) ^ (1 - ε) < (p : ℝ)).card / ((k + 1 : ℝ) * (-Real.log (1 - ε)))) ^ 2) ≤ (1 + δ) * x

lemma support (ε : ℝ) (k n : ℕ) (hn : n ∉ Erdos1201Set ε k) :
      (((range (k + 1)).filter fun i => 0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧
        (n : ℝ) ^ (1 - ε) < (p : ℝ)).card / ((k + 1 : ℝ) * (-Real.log (1 - ε)))) = 0 := by
  suffices h : ((range (k + 1)).filter fun i => 0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧
      (n : ℝ) ^ (1 - ε) < (p : ℝ)) = ∅ by simp [h]
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hi', hn', p, hp, hd, hlt⟩ := mem_filter.mp hi
  apply hn
  let m := ∏ j ∈ range (k + 1), (n + j)
  have hm : 0 < m := Finset.prod_pos fun j _ => by omega
  have hb : BddAbove {q : ℕ | q.Prime ∧ q ∣ m} :=
    ⟨m, fun q hq => Nat.le_of_dvd hm hq.2⟩
  have hd' : p ∣ m := hd.trans (dvd_prod_of_mem (fun j => n + j) hi')
  exact hlt.trans_le (Nat.cast_le.mpr (le_csSup hb (show p ∈ {q : ℕ | q.Prime ∧ q ∣ m}
    from ⟨hp, hd'⟩)))

theorem main : H1 → H2 → OMA.R_Erdos1201_erdos_1201_R1.H2 := by
  let hits := fun (ε : ℝ) (k n : ℕ) => ((range (k + 1)).filter fun i => 0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧
    (n : ℝ) ^ (1 - ε) < (p : ℝ)).card / ((k + 1 : ℝ) * (-Real.log (1 - ε)))
  intro h₁ h₂ ε he hu η hη
  obtain ⟨r, hr, hrη⟩ := EReal.exists_between_coe_real hη
  have hr' : 0 < r := by exact_mod_cast hr
  obtain ⟨k, hk⟩ := h₂ ε he hu (r / 3) (by positivity)
  refine ⟨k, le_trans (EReal.sub_le_sub (le_refl (1 : EReal)) hrη.le) ?_⟩
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hk, h₁ ε he hu k (r / 3) (by positivity), eventually_gt_atTop 0]
    with x hB hA hx
  rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < x)).mpr
  rw [Nat.count_eq_card_filter_range]
  have h : (∑ n ∈ range x, (2 * hits ε k n - hits ε k n ^ 2)) ≤
      ∑ n ∈ range x, if n ∈ Erdos1201Set ε k then (1 : ℝ) else 0 := by
    apply sum_le_sum
    intro n _
    split
    · nlinarith [sq_nonneg (hits ε k n - 1)]
    · rename_i hn
      rw [show hits ε k n = 0 from support ε k n hn]; norm_num
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  change (1 - r / 3) * (x : ℝ) ≤ ∑ n ∈ range x, hits ε k n at hA
  change (∑ n ∈ range x, hits ε k n ^ 2) ≤ (1 + r / 3) * (x : ℝ) at hB
  linarith

end OMA.R_Erdos1201_erdos_1201_R1_H2_R1
