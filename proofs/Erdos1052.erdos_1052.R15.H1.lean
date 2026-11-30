import OMAReductions.R_Erdos1052_erdos_1052_R15
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R15.H1`: `{3, 5}`-free repeated Euler ceiling (`≤ 6 / 5`)
for primes `q ≥ 7` via a telescoping `m² / (m² - 1)` bound, and the `< 80 / 51` `2`-adic
budget bound for primes `p ≥ 7` with `p % 6 = 1 ∧ p % 5 ≠ 4` and `∑ v₂(1 + p) ≤ 33`.
-/

namespace OMA_Erdos1052_R15_H1

open Finset

private lemma prod_subset_le_of_one_le {s t : Finset ℕ} {f : ℕ → ℚ}
    (h : s ⊆ t) (hf : ∀ x ∈ t, (1 : ℚ) ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff h]
  have hs_nn : (0 : ℚ) ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (h hx))
  have hd_ge1 : (1 : ℚ) ≤ ∏ x ∈ t \ s, f x := by
    refine Finset.prod_induction f (fun y => (1 : ℚ) ≤ y)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun x hx => hf x (Finset.mem_sdiff.mp hx).1)
  exact le_mul_of_one_le_left hs_nn hd_ge1

private lemma prod_Ico_sq_div_sq_sub_one (a : ℕ) (ha : 2 ≤ a) (k : ℕ) :
    ∏ m ∈ Finset.Ico a (a + k), (((m : ℚ) ^ 2) / ((m : ℚ) ^ 2 - 1)) =
      ((a : ℚ) / ((a : ℚ) - 1)) * (((a : ℚ) + (k : ℚ) - 1) / ((a : ℚ) + (k : ℚ))) := by
  induction k with
  | zero =>
    simp only [Finset.Ico_self, Finset.prod_empty, Nat.cast_zero, add_zero]
    have ha0 : (a : ℚ) ≠ 0 := by positivity
    have ha1 : (a : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      linarith
    field_simp
  | succ k ih =>
    have hle : a ≤ a + k := Nat.le_add_right a k
    rw [show a + (k + 1) = (a + k) + 1 by omega, Finset.prod_Ico_succ_top hle, ih]
    push_cast
    have ha1 : (a : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      linarith
    have hx_ge : (2 : ℚ) ≤ (a : ℚ) + (k : ℚ) := by
      have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      have : (0 : ℚ) ≤ (k : ℚ) := by positivity
      linarith
    have hx0 : (a : ℚ) + (k : ℚ) ≠ 0 := by linarith
    have hx1 : (a : ℚ) + (k : ℚ) - 1 ≠ 0 := by linarith
    have hx2 : (a : ℚ) + (k : ℚ) + 1 ≠ 0 := by linarith
    have hsq : ((a : ℚ) + (k : ℚ)) ^ 2 - 1 ≠ 0 := by
      have : ((a : ℚ) + (k : ℚ)) ^ 2 - 1 = ((a : ℚ) + (k : ℚ) - 1) * ((a : ℚ) + (k : ℚ) + 1) := by ring
      rw [this]
      exact mul_ne_zero hx1 hx2
    have h3 : (a : ℚ) + ((k : ℚ) + 1) ≠ 0 := by linarith
    field_simp [ha1, hx0, hsq, h3]
    ring

private lemma prod_pow_le_telescoping (a : ℕ) (ha : 2 ≤ a) (R : Finset ℕ) (e : ℕ → ℕ)
    (hR : ∀ q ∈ R, a ≤ q ∧ 2 ≤ e q) :
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
  let M : ℕ := R.sup id + 1 + a
  let k : ℕ := M - a
  have hsub : R ⊆ Finset.Ico a (a + k) := by
    intro q hq
    have hqa : a ≤ q := (hR q hq).1
    have hqle : q ≤ R.sup id := Finset.le_sup (f := id) hq
    rw [Finset.mem_Ico]
    omega
  have h1 : ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤
      ∏ q ∈ R, (1 + 1 / ((q ^ 2 : ℕ) : ℚ)) := by
    refine Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => ?_)
    have ⟨hqa, hqe⟩ := hR q hq
    have hqpos : 0 < q := by omega
    have hpow : q ^ 2 ≤ q ^ e q := Nat.pow_le_pow_right hqpos hqe
    have hpow_q : ((q ^ 2 : ℕ) : ℚ) ≤ ((q ^ e q : ℕ) : ℚ) := by exact_mod_cast hpow
    have hpos_q : (0 : ℚ) < ((q ^ 2 : ℕ) : ℚ) := by positivity
    have hdiv : 1 / ((q ^ e q : ℕ) : ℚ) ≤ 1 / ((q ^ 2 : ℕ) : ℚ) :=
      one_div_le_one_div_of_le hpos_q hpow_q
    linarith
  have h2 : ∏ q ∈ R, (1 + 1 / ((q ^ 2 : ℕ) : ℚ)) ≤
      ∏ m ∈ Finset.Ico a (a + k), (1 + 1 / ((m ^ 2 : ℕ) : ℚ)) :=
    prod_subset_le_of_one_le hsub (fun m _ => by
      have : (0 : ℚ) ≤ 1 / ((m ^ 2 : ℕ) : ℚ) := by positivity
      linarith)
  have h3 : ∏ m ∈ Finset.Ico a (a + k), (1 + 1 / ((m ^ 2 : ℕ) : ℚ)) ≤
      ∏ m ∈ Finset.Ico a (a + k), (((m : ℚ) ^ 2) / ((m : ℚ) ^ 2 - 1)) := by
    refine Finset.prod_le_prod (fun m _ => by positivity) (fun m hm => ?_)
    have hma : a ≤ m := (Finset.mem_Ico.mp hm).1
    have hm2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show 2 ≤ m by omega)
    have hm_sq_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
    have hm_sub_pos : (0 : ℚ) < (m : ℚ) ^ 2 - 1 := by nlinarith
    push_cast
    rw [show (1 : ℚ) + 1 / (m : ℚ) ^ 2 = ((m : ℚ) ^ 2 + 1) / (m : ℚ) ^ 2 by field_simp]
    rw [div_le_div_iff₀ hm_sq_pos hm_sub_pos]
    nlinarith
  have h4 := prod_Ico_sq_div_sq_sub_one a ha k
  have hfac_le : (((a : ℚ) + (k : ℚ) - 1) / ((a : ℚ) + (k : ℚ))) ≤ 1 := by
    have hpos : (0 : ℚ) < (a : ℚ) + (k : ℚ) := by
      have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      positivity
    rw [div_le_one hpos]
    linarith
  have ha_pos : (0 : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
    have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have : (0 : ℚ) < (a : ℚ) - 1 := by linarith
    positivity
  calc
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ))
        ≤ ∏ m ∈ Finset.Ico a (a + k), (((m : ℚ) ^ 2) / ((m : ℚ) ^ 2 - 1)) :=
      h1.trans (h2.trans h3)
    _ = ((a : ℚ) / ((a : ℚ) - 1)) * (((a : ℚ) + (k : ℚ) - 1) / ((a : ℚ) + (k : ℚ))) := h4
    _ ≤ ((a : ℚ) / ((a : ℚ) - 1)) * 1 := mul_le_mul_of_nonneg_left hfac_le ha_pos
    _ = (a : ℚ) / ((a : ℚ) - 1) := mul_one _

private def smallB15 : Finset ℕ := {7, 13, 31, 37, 43, 61, 67, 73, 97, 157, 181, 193}

private def v0_15 (p : ℕ) : ℕ :=
  if p = 7 then 3
  else if p = 31 then 5
  else if p = 43 ∨ p = 67 then 2
  else 1

private lemma small_eligible_lt200 :
    ∀ p ∈ Finset.range 200,
      Nat.Prime p → 7 ≤ p → p % 6 = 1 → p % 5 ≠ 4 →
      p ∈ smallB15 ∨ p ∈ ({103, 127, 151, 163} : Finset ℕ) := by
  decide +kernel

private lemma v0_le_fact (p : ℕ) (hp : p ∈ smallB15) :
    v0_15 p ≤ (1 + p).factorization 2 := by
  have hdvd : 2 ^ v0_15 p ∣ 1 + p := by
    fin_cases hp <;> norm_num [v0_15]
  have hne : 1 + p ≠ 0 := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hdvd

theorem h1_proof : OMA.R_Erdos1052_erdos_1052_R15.H1 := by
  constructor
  · intro R e hR
    have h := prod_pow_le_telescoping 7 (by omega) R e (fun q hq => ⟨(hR q hq).2.1, (hR q hq).2.2⟩)
    linarith [show (7 : ℚ) / ((7 : ℚ) - 1) ≤ 6 / 5 by norm_num]
  · intro S hS hsum
    let r : ℚ := 201 / 200
    let w : ℕ → ℚ := fun p => if p ∈ smallB15 then (1 + 1 / (p : ℚ)) / r ^ v0_15 p else 1
    have hw_ge1 : ∀ p, (1 : ℚ) ≤ w p := by
      intro p
      by_cases hp : p ∈ smallB15
      · simp only [w, if_pos hp]
        fin_cases hp <;> norm_num [r, v0_15]
      · simp only [w, if_neg hp, le_refl]
    have hterm : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ w p * r ^ ((1 + p).factorization 2) := by
      intro p hpS
      obtain ⟨hprime, h7, hmod6, hmod5⟩ := hS p hpS
      by_cases hpB : p ∈ smallB15
      · simp only [w, if_pos hpB]
        have hv := v0_le_fact p hpB
        have hpow : r ^ v0_15 p ≤ r ^ ((1 + p).factorization 2) :=
          pow_le_pow_right₀ (by norm_num [r]) hv
        have hrpos : (0 : ℚ) < r ^ v0_15 p := by positivity
        have hnum_nn : (0 : ℚ) ≤ 1 + 1 / (p : ℚ) := by positivity
        calc
          1 + 1 / (p : ℚ) = ((1 + 1 / (p : ℚ)) / r ^ v0_15 p) * r ^ v0_15 p := by
            field_simp [hrpos.ne']
          _ ≤ ((1 + 1 / (p : ℚ)) / r ^ v0_15 p) * r ^ ((1 + p).factorization 2) :=
            mul_le_mul_of_nonneg_left hpow (div_nonneg hnum_nn hrpos.le)
      · simp only [w, if_neg hpB, one_mul]
        by_cases hlt : p < 200
        · have hmem := small_eligible_lt200 p (Finset.mem_range.mpr hlt) hprime h7 hmod6 hmod5
          rcases hmem with hB | hfour
          · exact absurd hB hpB
          · rcases (by simpa using hfour : p = 103 ∨ p = 127 ∨ p = 151 ∨ p = 163) with
              rfl | rfl | rfl | rfl
            · have hv : 3 ≤ (1 + 103).factorization 2 :=
                (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by norm_num)
              have h1 : (1 + 1 / (103 : ℚ)) ≤ r ^ 3 := by norm_num [r]
              exact h1.trans (pow_le_pow_right₀ (by norm_num [r]) hv)
            · have hv : 7 ≤ (1 + 127).factorization 2 :=
                (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by norm_num)
              have h1 : (1 + 1 / (127 : ℚ)) ≤ r ^ 7 := by norm_num [r]
              exact h1.trans (pow_le_pow_right₀ (by norm_num [r]) hv)
            · have hv : 3 ≤ (1 + 151).factorization 2 :=
                (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by norm_num)
              have h1 : (1 + 1 / (151 : ℚ)) ≤ r ^ 3 := by norm_num [r]
              exact h1.trans (pow_le_pow_right₀ (by norm_num [r]) hv)
            · have hv : 2 ≤ (1 + 163).factorization 2 :=
                (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by norm_num)
              have h1 : (1 + 1 / (163 : ℚ)) ≤ r ^ 2 := by norm_num [r]
              exact h1.trans (pow_le_pow_right₀ (by norm_num [r]) hv)
        · have hge200 : (200 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 200 ≤ p by omega)
          have h2dvd : 2 ∣ 1 + p := by omega
          have hv1 : 1 ≤ (1 + p).factorization 2 := by
            have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
              (show 2 ^ 1 ∣ 1 + p by simpa using h2dvd)
            exact this
          have hstep1 : 1 + 1 / (p : ℚ) ≤ r := by
            have hdiv : 1 / (p : ℚ) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) hge200
            have : r = 1 + 1 / 200 := by norm_num [r]
            linarith
          have hstep2 : r ≤ r ^ ((1 + p).factorization 2) := by
            simpa only [pow_one] using pow_le_pow_right₀ (by norm_num [r]) hv1
          exact hstep1.trans hstep2
    have hprod_le : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
        (∏ p ∈ S, w p) * r ^ (∑ p ∈ S, (1 + p).factorization 2) := by
      calc
        ∏ p ∈ S, (1 + 1 / (p : ℚ))
            ≤ ∏ p ∈ S, (w p * r ^ ((1 + p).factorization 2)) :=
          Finset.prod_le_prod (fun p _ => by positivity) hterm
        _ = (∏ p ∈ S, w p) * ∏ p ∈ S, r ^ ((1 + p).factorization 2) := Finset.prod_mul_distrib
        _ = (∏ p ∈ S, w p) * r ^ (∑ p ∈ S, (1 + p).factorization 2) := by rw [Finset.prod_pow_eq_pow_sum]
    have hw_prod : ∏ p ∈ S, w p ≤ ∏ p ∈ smallB15, w p := by
      have h1 : ∏ p ∈ S, w p = ∏ p ∈ S ∩ smallB15, w p := by
        symm
        refine Finset.prod_subset Finset.inter_subset_left fun p hpS hpnot => ?_
        have hpnotB : p ∉ smallB15 := fun hB => hpnot (Finset.mem_inter.mpr ⟨hpS, hB⟩)
        simp [w, hpnotB]
      rw [h1]
      exact prod_subset_le_of_one_le Finset.inter_subset_right (fun p _ => hw_ge1 p)
    have hr_sum : r ^ (∑ p ∈ S, (1 + p).factorization 2) ≤ r ^ 33 :=
      pow_le_pow_right₀ (by norm_num [r]) hsum
    have hbound : (∏ p ∈ smallB15, w p) * r ^ 33 < 80 / 51 := by
      norm_num [smallB15, w, r, v0_15]
    have hB_nn : (0 : ℚ) ≤ ∏ p ∈ smallB15, w p :=
      Finset.prod_nonneg fun p _ => le_trans (by norm_num) (hw_ge1 p)
    have hr_nn : (0 : ℚ) ≤ r ^ (∑ p ∈ S, (1 + p).factorization 2) := by positivity
    calc
      ∏ p ∈ S, (1 + 1 / (p : ℚ))
          ≤ (∏ p ∈ S, w p) * r ^ (∑ p ∈ S, (1 + p).factorization 2) := hprod_le
      _ ≤ (∏ p ∈ smallB15, w p) * r ^ (∑ p ∈ S, (1 + p).factorization 2) :=
        mul_le_mul_of_nonneg_right hw_prod hr_nn
      _ ≤ (∏ p ∈ smallB15, w p) * r ^ 33 := mul_le_mul_of_nonneg_left hr_sum hB_nn
      _ < 80 / 51 := hbound

end OMA_Erdos1052_R15_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R15.H1 :=
  OMA_Erdos1052_R15_H1.h1_proof
