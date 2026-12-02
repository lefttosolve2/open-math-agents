import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2
/- References:
yhay81, Erdos968 explicit Chebyshev estimates, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos968.erdos_968.variants.infinite_increasingTriples.R2.H1.lean
Mathlib contributors, Bertrand's postulate, https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Bertrand.html
-/
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev

open Finset Nat Chebyshev
open scoped BigOperators

private lemma log_le_four_mul_rpow_quarter {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (t ^ (1 / 4 : ℝ)) ≤ t ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht _)
  rw [Real.log_rpow ht] at h1
  linarith

private lemma rpow_quarter_ge_of_ge {x a : ℝ} (ha : 0 ≤ a) (hx : a ^ 4 ≤ x) :
    a ≤ x ^ (1 / 4 : ℝ) := by
  have h1 : (a ^ 4) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hx (by norm_num)
  rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha] at h1
  norm_num at h1
  exact h1

private lemma theta_lower {x : ℕ} (hx : 10 ^ 10 ≤ x) :
    (0.6 : ℝ) * x ≤ theta x := by
  have hxR : (200 : ℝ) ^ 4 ≤ (x : ℝ) := by
    have : (10 ^ 10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hpsi := Chebyshev.psi_ge x
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
  have hsub : psi x - theta x ≤ 2 * Real.sqrt x * Real.log x := (le_abs_self _).trans hdiff
  have hxq : (200 : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := rpow_quarter_ge_of_ge (by norm_num) hxR
  have hlogx : Real.log x ≤ 4 * (x : ℝ) ^ (1 / 4 : ℝ) := log_le_four_mul_rpow_quarter hxpos
  have h34 : (x : ℝ) ^ (3 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) = (x : ℝ) := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hsqrt : Real.sqrt x * (x : ℝ) ^ (1 / 4 : ℝ) = (x : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]; norm_num
  have h34pos : 0 ≤ (x : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hxpos.le _
  have hterm1 : 2 * Real.sqrt x * Real.log x ≤ 0.04 * x := by
    have h1 : 2 * Real.sqrt x * Real.log x ≤ 8 * (x : ℝ) ^ (3 / 4 : ℝ) := by
      calc 2 * Real.sqrt x * Real.log x
          ≤ 2 * Real.sqrt x * (4 * (x : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogx (by positivity)
        _ = 8 * (Real.sqrt x * (x : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = 8 * (x : ℝ) ^ (3 / 4 : ℝ) := by rw [hsqrt]
    nlinarith
  have hterm2 : Real.log ((x : ℝ) + 1) ≤ 0.05 * x := by
    have hle : Real.log ((x : ℝ) + 1) ≤ Real.log (2 * (x : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hxpos.ne'] at hle
    have hq_le : (x : ℝ) ^ (1 / 4 : ℝ) ≤ (x : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hlog2 : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

private lemma theta_sub_eq_sum_filter {a b : ℕ} (hab : a ≤ b) :
    theta b - theta a = ∑ p ∈ (primesLE b).filter (fun p => a < p), Real.log p := by
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log]
  have hsub : primesLE a ⊆ primesLE b := fun p hp => by
    rw [mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hab, hp.2⟩
  have hsdiff : primesLE b \ primesLE a = (primesLE b).filter (fun p => a < p) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      by_contra hle
      exact h3 ⟨by omega, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2⟩, fun h => by omega⟩
  rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]

private def window (n : ℕ) : Finset ℕ :=
  (primesLE (4 * n)).filter (fun p => n < p)

private lemma window_bound (j : ℕ) :
    ((2 ^ j : ℕ) : ℝ) ≤ 10^10 * ((window (2 ^ j)).card : ℝ) * (j + 1) := by
  let n : ℕ := 2 ^ j
  change (n : ℝ) ≤ 10^10 * ((window n).card : ℝ) * (j + 1)
  have hn : 0 < n := by dsimp [n]; positivity
  by_cases h : 10^10 ≤ 4 * n
  · have hlow := theta_lower h
    push_cast at hlow
    have hhigh := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have hsum : theta (4 * n : ℕ) - theta n ≤
        ((window n).card : ℝ) * Real.log (4 * n : ℕ) := by
      rw [theta_sub_eq_sum_filter (by omega : n ≤ 4*n)]
      calc
        _ ≤ ∑ _p ∈ window n, Real.log (4 * n : ℕ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hm := (Finset.mem_filter.mp hp).1
          exact Real.log_le_log (by exact_mod_cast (prime_of_mem_primesLE hm).pos)
            (by exact_mod_cast le_of_mem_primesLE hm)
        _ = _ := by simp
    push_cast at hsum
    have hlog : Real.log (4 * (n : ℝ)) ≤ 2 * ((j : ℝ) + 1) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      dsimp [n]
      push_cast
      rw [Real.log_pow]
      nlinarith [Real.log_two_lt_d9, mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
        (sub_nonneg.mpr (le_of_lt Real.log_two_lt_d9))]
    have hd := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (window n).card)
    have hcap := mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg n)
    nlinarith [mul_nonneg (Nat.cast_nonneg (window n).card : (0 : ℝ) ≤ _) (Nat.cast_nonneg j)]
  · obtain ⟨p, hp, hnp, hpn⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
    have hmem : p ∈ window n := Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, hnp⟩
    have hc : (1 : ℝ) ≤ (window n).card := by
      exact_mod_cast (Finset.card_pos.mpr ⟨p, hmem⟩ : 1 ≤ (window n).card)
    have hsmall : (n : ℝ) ≤ 10^10 := by exact_mod_cast (by omega : n ≤ 10^10)
    nlinarith [mul_nonneg (Nat.cast_nonneg (window n).card : (0 : ℝ) ≤ _) (Nat.cast_nonneg j)]
private lemma shift_count (n : ℕ) (hn : 0 < n) (S : Finset ℕ) (hS : S ⊆ Icc 1 n) :
    ∃ (t : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≤ 4*n ∧ ∃ s ∈ S, p = t+s) ∧
      S.card * (window n).card ≤ P.card * (4*n) := by
  classical
  let A := S ×ˢ window n
  let f (x : ℕ × ℕ) := x.2 - x.1
  let F (t : ℕ) := A.filter (fun x => f x = t)
  have bounds (x : ℕ × ℕ) (hx : x ∈ A) :
      x.1 ∈ S ∧ x.1 < x.2 ∧ x.2.Prime ∧ x.2 ≤ 4*n ∧ 1 ≤ x.1 := by
    obtain ⟨hs,hp⟩ := mem_product.mp hx
    obtain ⟨hp,hnp⟩ := mem_filter.mp hp
    obtain ⟨hpn,hpr⟩ := Nat.mem_primesLE.mp hp
    obtain ⟨hs1,hsn⟩ := mem_Icc.mp (hS hs)
    exact ⟨hs, lt_of_le_of_lt hsn hnp, hpr, hpn, hs1⟩
  have hmap (x : ℕ × ℕ) (hx : x ∈ A) : f x ∈ range (4*n) := by
    have h := bounds x hx
    simp only [f, mem_range]
    omega
  obtain ⟨t, _, ht⟩ := exists_max_image (range (4*n)) (fun k => (F k).card)
    ⟨0, mem_range.mpr (by omega)⟩
  have hcount := card_le_mul_card_image_of_maps_to hmap (F t).card ht
  let P := (F t).image Prod.snd
  have hft (x : ℕ × ℕ) (hx : x ∈ F t) : x.1 ∈ S ∧ x.2.Prime ∧ x.2 ≤ 4*n ∧ x.2 = t + x.1 := by
    obtain ⟨ha,he⟩ := mem_filter.mp hx
    have h := bounds x ha
    change x.2 - x.1 = t at he
    exact ⟨h.1,h.2.2.1,h.2.2.2.1,by omega⟩
  have hc : P.card = (F t).card := by
    apply Finset.card_image_of_injOn
    rintro ⟨s,p⟩ hx ⟨u,q⟩ hy he
    have hx' := (hft _ hx).2.2.2
    have hy' := (hft _ hy).2.2.2
    change p = q at he
    change p = t + s at hx'
    change q = t + u at hy'
    congr 1 <;> omega
  refine ⟨t,P,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hs,hp,hpn,he⟩ := hft x hx
    exact ⟨hp,hpn,x.1,hs,he⟩
  · rw [hc]
    simpa only [A, card_product, card_range] using hcount

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2.H2 := by
  refine ⟨4 * 10^10, by norm_num, ?_⟩
  intro j S hS
  let n : ℕ := 2 ^ j
  have hn : 0 < n := by dsimp [n]; positivity
  obtain ⟨t,P,hP,hc⟩ := shift_count n hn S hS
  refine ⟨t,P,hP,?_⟩
  have hb : (n : ℝ) ≤ 10^10 * ((window n).card : ℝ) * (j + 1) := window_bound j
  have hcr : (S.card : ℝ) * (window n).card ≤ P.card * (4 * (n : ℝ)) := by exact_mod_cast hc
  apply le_of_mul_le_mul_right (a := (n : ℝ)) _ (by exact_mod_cast hn)
  calc
    (S.card : ℝ) * n ≤ S.card * (10^10 * ((window n).card : ℝ) * (j + 1)) :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ = (S.card * ((window n).card : ℝ)) * (10^10 * (j + 1)) := by ring
    _ ≤ (P.card * (4 * (n : ℝ))) * (10^10 * (j + 1)) :=
      mul_le_mul_of_nonneg_right hcr (by positivity)
    _ = _ := by ring
