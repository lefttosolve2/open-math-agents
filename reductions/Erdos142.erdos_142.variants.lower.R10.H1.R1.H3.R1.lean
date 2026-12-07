import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R10.H1.R1.H3.R1 of step Erdos142.erdos_142.variants.lower.R10.H1.R1.H3
-- Credit: @jktcv2kz4f-cyber

/-!
# Gowers U^(2m-1) generalized von Neumann reduction for ZMod p polylog bound
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1

open Erdos142 Filter Real
open scoped Topology

/-- General Gowers `U^s` generalized von Neumann inequality on `ZMod p`. -/
def H1 : Prop :=
  ∀ (s p : ℕ) [Fact p.Prime], 1 ≤ s →
    ∀ (c : Fin (s + 1) → ZMod p), Function.Injective c →
    ∀ (f : Fin (s + 1) → ZMod p → ℝ),
      (∀ i : Fin s, ∀ x : ZMod p, |f i.castSucc x| ≤ 1) →
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
      (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool,
            f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0)

/-- Gowers `U^(2m-1)` polylog inverse bound on `ZMod p` for `m >= 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime], ∀ E : Finset (ZMod p),
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (p : ℝ) ^ (2 * m) * (α ^ (2 * m) / (2 * ((2 * m : ℕ) : ℝ))) ^ (2 ^ (2 * m - 1)) ≤
      ∑ x : ZMod p, ∑ h : Fin (2 * m - 1) → ZMod p,
        ∏ ω : Fin (2 * m - 1) → Bool,
          f (x + ∑ j : Fin (2 * m - 1), if ω j then h j else 0) →
    (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (3 : ℕ)

lemma prod_sub_prod_eq_sum : ∀ (k : ℕ) (u v : Fin k → ℝ),
    (∏ i : Fin k, u i) - (∏ i : Fin k, v i) =
    ∑ m : Fin k, ∏ i : Fin k,
      if i < m then v i else if i = m then u i - v i else u i := by
  intro k
  induction k with
  | zero => intro u v; simp
  | succ k ih =>
    intro u v
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin k, u i.castSucc) * u (Fin.last k) -
        (∏ i : Fin k, v i.castSucc) * v (Fin.last k) =
        ((∏ i : Fin k, u i.castSucc) - (∏ i : Fin k, v i.castSucc)) * u (Fin.last k) +
        (∏ i : Fin k, v i.castSucc) * (u (Fin.last k) - v (Fin.last k)) := by ring
    rw [hsplit, ih (fun i => u i.castSucc) (fun i => v i.castSucc), Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro m _
      rw [Fin.prod_univ_castSucc]
      have hlast1 : ¬ (Fin.last k < m.castSucc) := not_lt.mpr (Fin.le_last _)
      have hlast2 : Fin.last k ≠ m.castSucc := (Fin.castSucc_lt_last m).ne'
      simp only [hlast1, hlast2, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    · rw [Fin.prod_univ_castSucc]
      have hlast1 : ¬ (Fin.last k < Fin.last k) := lt_irrefl _
      simp only [hlast1, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [Fin.castSucc_lt_last i]

lemma ap_count_no_nontriv {k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (S : Finset (ZMod p))
    (hfree : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ S) → d = 0) :
    (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k,
      (if x + (i.val : ZMod p) * d ∈ S then (1 : ℝ) else 0)) = (S.card : ℝ) := by
  classical
  have hinner : ∀ x : ZMod p,
      (∑ d : ZMod p, ∏ i : Fin k, (if x + (i.val : ZMod p) * d ∈ S then (1 : ℝ) else 0)) =
      if x ∈ S then (1 : ℝ) else 0 := by
    intro x
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · by_cases hx : x ∈ S
      · simp [hx]
      · simp only [mul_zero, add_zero, hx, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k)) rfl
    · intro d _ hd0
      have hnot : ¬ ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ S := fun h => hd0 (hfree x d h)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    · intro h; exact (h (Finset.mem_univ 0)).elim
  simp_rw [hinner]
  simp

lemma large_u_norm_of_free {k p : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (hkp : k < p)
    (hvn : ∀ (s p : ℕ) [Fact p.Prime], 1 ≤ s →
      ∀ (c : Fin (s + 1) → ZMod p), Function.Injective c →
      ∀ (f : Fin (s + 1) → ZMod p → ℝ),
        (∀ i : Fin s, ∀ x : ZMod p, |f i.castSucc x| ≤ 1) →
        (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
        (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
          ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
            ∏ ω : Fin s → Bool,
              f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0))
    (S : Finset (ZMod p))
    (hfree : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ S) → d = 0)
    (hdense : (2 : ℝ) ≤ (p : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ (k - 1)) :
    let α : ℝ := (S.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
    (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
      ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
        ∏ ω : Fin (k - 1) → Bool,
          f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) := by
  classical
  intro α f
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : α ≤ 1 := by
    rw [div_le_one hp_pos]
    have hc : S.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ S
    rw [ZMod.card] at hc
    exact_mod_cast hc
  let indS : ZMod p → ℝ := fun x => if x ∈ S then 1 else 0
  let g : Fin k → Fin k → ZMod p → ℝ := fun m i y =>
    if i < m then α else if i = m then f y else indS y
  have hcount : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, indS (x + (i.val : ZMod p) * d)) =
      (S.card : ℝ) := ap_count_no_nontriv (by omega) S hfree
  have hconst : (∑ _x : ZMod p, ∑ _d : ZMod p, ∏ _i : Fin k, α) = (p : ℝ) ^ 2 * α ^ k := by
    simp [ZMod.card, sq, mul_assoc]
  have htele : (S.card : ℝ) - (p : ℝ) ^ 2 * α ^ k =
      ∑ m : Fin k, ∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d) := by
    rw [← hcount, ← hconst, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, prod_sub_prod_eq_sum]
    trans ∑ x : ZMod p, ∑ m : Fin k, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)
    · apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
    · exact Finset.sum_comm
  have hcard_le : (S.card : ℝ) ≤ (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) := by
    have hS_eq : (S.card : ℝ) = (p : ℝ) * α := by dsimp [α]; field_simp
    have hpow : α ^ k = α * α ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    rw [hS_eq, hpow]
    have hmul := mul_le_mul_of_nonneg_left hdense (mul_nonneg hp_pos.le hα0)
    linarith
  have hdisc : (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) ≤
      ∑ m : Fin k, |∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| := by
    have h1 : (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) ≤ |(S.card : ℝ) - (p : ℝ) ^ 2 * α ^ k| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    exact h1.trans (htele ▸ Finset.abs_sum_le_sum_abs _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hex_m : ∃ m : Fin k, (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) ≤
      |∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| := by
    by_contra hno
    push Not at hno
    have hsum_lt : ∑ m : Fin k, |∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| <
        ∑ _m : Fin k, (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      · intro m _; exact hno m
    have hrhs : (∑ _m : Fin k, (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) =
        (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) := by
      simp [Fintype.card_fin]; field_simp
    linarith
  obtain ⟨m, hm⟩ := hex_m
  let s : ℕ := k - 1
  have hsk : s + 1 = k := by omega
  let e : Fin (s + 1) ≃ Fin k := finCongr hsk
  let σ : Fin (s + 1) ≃ Fin (s + 1) := Equiv.swap (e.symm m) (Fin.last s)
  let c' : Fin (s + 1) → ZMod p := fun i => ((e (σ i)).val : ZMod p)
  have hc'_inj : Function.Injective c' := by
    intro i j hij
    have hi : (e (σ i)).val < p := lt_trans (e (σ i)).isLt hkp
    have hj : (e (σ j)).val < p := lt_trans (e (σ j)).isLt hkp
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact σ.injective (e.injective (Fin.ext hval))
  let f' : Fin (s + 1) → ZMod p → ℝ := fun i y => g m (e (σ i)) y
  have hf'_bdd : ∀ i : Fin s, ∀ y : ZMod p, |f' i.castSucc y| ≤ 1 := by
    intro i y
    have hne : e (σ i.castSucc) ≠ m := by
      intro heq
      have h1 : σ i.castSucc = e.symm m := by rw [← heq, Equiv.symm_apply_apply]
      have h2 : i.castSucc = Fin.last s := by
        apply σ.injective; rw [h1, Equiv.swap_apply_right]
      exact (Fin.castSucc_lt_last i).ne h2
    dsimp [f', g]
    by_cases hlt : e (σ i.castSucc) < m
    · rw [if_pos hlt, abs_of_nonneg hα0]; exact hα1
    · rw [if_neg hlt, if_neg hne]; dsimp [indS]; split_ifs <;> norm_num
  have hf'_last : f' (Fin.last s) = f := by
    ext y
    have heq : e (σ (Fin.last s)) = m := by
      dsimp [σ]; rw [Equiv.swap_apply_right, Equiv.apply_symm_apply]
    dsimp [f', g]; rw [heq, if_neg (lt_irrefl _), if_pos rfl]
  have hsum_eq : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f' i (x + c' i * d)) =
      ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d) := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro d _
    exact Fintype.prod_equiv (σ.trans e) _ _ (fun _ => rfl)
  have hvn_app := hvn s p (by omega) c' hc'_inj f' hf'_bdd
  rw [hf'_last, hsum_eq] at hvn_app
  have heven : Even (2 ^ s) := by
    rw [show s = (s - 1) + 1 by omega, pow_succ']; exact even_two_mul _
  have hnn_lhs : 0 ≤ (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hα0 k)) (mul_nonneg (by norm_num) hk_pos.le)
  have hpow_le : ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) ≤
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)) ^ (2 ^ s) := by
    calc ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s)
        ≤ |∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| ^ (2 ^ s) :=
          pow_le_pow_left₀ hnn_lhs hm (2 ^ s)
      _ = (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)) ^ (2 ^ s) :=
          heven.pow_abs _
  have hcomb := hpow_le.trans hvn_app
  have hexp_eq : 2 * (2 ^ s) = (2 ^ (s + 1) - s - 1) + k := by
    have hpow2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
    have hge : s + 1 ≤ 2 ^ (s + 1) := by
      have : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
      omega
    omega
  have hlhs_rewrite : ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) =
      (p : ℝ) ^ (2 ^ (s + 1) - s - 1) * ((p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ s)) := by
    rw [mul_div_assoc, mul_pow, ← pow_mul, hexp_eq, pow_add, mul_assoc]
  rw [hlhs_rewrite] at hcomb
  exact le_of_mul_le_mul_left hcomb (pow_pos hp_pos _)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1.H3 := by
  intro hvn hinv
  refine ⟨1, zero_lt_one, fun m hm => ⟨1, zero_lt_one, ?_⟩⟩
  let deg : ℕ := 3 * (2 * m - 1)
  have htend : Tendsto (fun y : ℝ => y ^ deg * Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero deg
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp ((tendsto_order.1 htend).2 (1 / 2) (by norm_num))
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hinv m hm, eventually_ge_atTop (max (2 * m + 1) 4),
    hlog.eventually_ge_atTop (max 1 Y₀)] with p hp_inv hp_ge hlog_ge hp_prime E hE_free
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hlogp_ge1 : 1 ≤ Real.log (p : ℝ) := (le_max_left 1 Y₀).trans hlog_ge
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  have hrpow : Real.log (p : ℝ) ^ (1 + 2 * (1 : ℝ)) = Real.log (p : ℝ) ^ (3 : ℕ) := by
    rw [show (1 : ℝ) + 2 * 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [one_mul, hrpow]
  by_contra hgt; push_neg at hgt
  have hα_gt : (Real.log (p : ℝ) ^ (3 : ℕ))⁻¹ < (E.card : ℝ) / (p : ℝ) := by
    rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hp_pos]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < Real.log (p : ℝ) ^ (3 : ℕ))).mp hgt
    linarith
  have hα2 : (2 : ℝ) ≤ (p : ℝ) * ((E.card : ℝ) / (p : ℝ)) ^ (2 * m - 1) := by
    have hY := (hY₀ (Real.log (p : ℝ)) ((le_max_right 1 Y₀).trans hlog_ge)).le
    rw [Real.exp_neg, Real.exp_log hp_pos] at hY
    have h2le : 2 * Real.log (p : ℝ) ^ deg ≤ (p : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hY (mul_pos (by norm_num : (0 : ℝ) < 2) hp_pos).le
      have hL : Real.log (p : ℝ) ^ deg * (p : ℝ)⁻¹ * (2 * (p : ℝ)) = 2 * Real.log (p : ℝ) ^ deg := by
        field_simp [hp_pos.ne']
      linarith
    have hpow_eq : (Real.log (p : ℝ) ^ (3 : ℕ)) ^ (2 * m - 1) = Real.log (p : ℝ) ^ deg := by
      rw [← pow_mul]
    have hpow_lb : (Real.log (p : ℝ) ^ deg)⁻¹ ≤ ((E.card : ℝ) / (p : ℝ)) ^ (2 * m - 1) := by
      rw [← hpow_eq, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hα_gt.le (2 * m - 1)
    calc (2 : ℝ) = (2 * Real.log (p : ℝ) ^ deg) * (Real.log (p : ℝ) ^ deg)⁻¹ := by
          field_simp [(pow_pos hlogp_pos deg).ne']
      _ ≤ (p : ℝ) * ((E.card : ℝ) / (p : ℝ)) ^ (2 * m - 1) := mul_le_mul h2le hpow_lb (by positivity) hp_pos.le
  have hE_free' : ∀ a d : ZMod p, (∀ i : Fin (2 * m), a + (i.val : ZMod p) * d ∈ E) → d = 0 := by
    intro a d hAP; by_contra hd; exact hE_free ⟨a, d, hd, fun i hi => hAP ⟨i, hi⟩⟩
  have hU := large_u_norm_of_free (k := 2 * m) (by omega) (by have := le_trans (le_max_left (2 * m + 1) 4) hp_ge; omega) hvn E hE_free' hα2
  have hle := hp_inv E hU
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1
