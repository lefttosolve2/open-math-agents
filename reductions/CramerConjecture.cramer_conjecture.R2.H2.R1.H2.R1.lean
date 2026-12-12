import OMAReductions.R_CramerConjecture_cramer_conjecture_R2_H2_R1

/- Aligned cells suffice. Count all prime powers, then discount at most
one composite per prime exponent. A cell may straddle a dyadic boundary. -/

namespace OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1_H2_R1

open Finset Filter

def H1 : Prop :=
  ∀ a h : ℕ, h^2 ≤ a →
    ((Ioc a (a+h)).filter fun n => IsPrimePow n ∧ ¬ n.Prime).card ≤
      (Nat.log 2 (a+h)).primeCounting

def H2 : Prop :=
  ∃ C K : ℕ, 0 < C ∧ ∀ k ≥ K, ∀ j : ℕ,
    let h := C * k^2
    2^k ≤ j*h → j*h < 2^(k+1) + h →
      (k+1).primeCounting < ((Ioc (j*h) (j*h+h)).filter IsPrimePow).card

lemma eventually_short (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, (C * k^2)^2 ≤ 2^k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ) < 2)).const_mul
    ((C:ℝ)^2)
  filter_upwards [h.eventually (gt_mem_nhds (show (C:ℝ)^2 * 0 < 1 by simp))] with k hk
  change (C:ℝ)^2 * ((k:ℝ)^4 / 2^k) < 1 at hk
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hk
  have : ((C:ℝ) * (k:ℝ)^2)^2 ≤ 2^k := by nlinarith
  exact_mod_cast this

theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1.H2 := by
  rintro bound ⟨C, K, hC, density⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 (eventually_short C)
  refine ⟨2*C, max (max K L) 2, ?_⟩
  intro k hk x hx htop
  let h := C*k^2
  have hs : h^2 ≤ 2^k := hL k (by omega)
  have htwo : 2 ≤ h := by
    have hk2 : 2 ≤ k := by omega
    exact le_trans (by nlinarith : 2 ≤ k^2) (Nat.le_mul_of_pos_left _ hC)
  let j := x / h + 1
  have hj : x < j*h := by
    dsimp [j]
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add (by omega)
  have hu : j*h ≤ x+h := by
    dsimp [j]
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self x h) _
  have hstart := hx.trans hj.le
  have hd := density k (by omega) j hstart (by change j*h < 2^(k+1)+h; omega)
  have hsmall := bound (j*h) h (hs.trans hstart)
  have hend : j*h+h < 2^(k+2) := by
    have : 2*h ≤ 2^k := le_trans (by nlinarith : 2*h ≤ h^2) hs
    rw [pow_succ, pow_succ]
    rw [pow_succ] at htop
    omega
  have hlog : Nat.log 2 (j*h+h) ≤ k+1 :=
    Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega : j*h+h ≠ 0)).mpr hend)
  by_contra! noPrime
  have sub : (Ioc (j*h) (j*h+h)).filter IsPrimePow ⊆
      (Ioc (j*h) (j*h+h)).filter fun n => IsPrimePow n ∧ ¬ n.Prime := by
    intro n hn
    obtain ⟨hi, hp⟩ := mem_filter.mp hn
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hi
    refine mem_filter.mpr ⟨hi, hp, fun hprime => ?_⟩
    have := noPrime n hprime (by omega)
    rw [mul_assoc] at this
    change x + 2*h < n at this
    omega
  exact hd.not_ge ((card_le_card sub).trans (hsmall.trans (Nat.monotone_primeCounting hlog)))

end OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1_H2_R1
