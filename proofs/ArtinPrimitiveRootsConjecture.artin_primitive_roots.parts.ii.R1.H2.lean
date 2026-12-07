import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1
import Mathlib

namespace OMA.ArtinH2

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical

noncomputable section

private def sIdx (q R : ℕ) := (Icc 1 R).filter fun d => Squarefree d ∧ d.Coprime q
private lemma mem_sIdx {q R d : ℕ} : d ∈ sIdx q R ↔ 1 ≤ d ∧ d ≤ R ∧ Squarefree d ∧ d.Coprime q := by simp [sIdx, and_assoc]
private lemma sIdx_dvd {q R d r : ℕ} (hr : r ∈ sIdx q R) (hd : d ∣ r) : d ∈ sIdx q R := by
  obtain ⟨h1, hR, hs, hq⟩ := mem_sIdx.1 hr
  exact mem_sIdx.2 ⟨Nat.pos_of_dvd_of_pos hd h1, (Nat.le_of_dvd h1 hd).trans hR, hs.squarefree_of_dvd hd, hq.coprime_dvd_left hd⟩

private def mR (n : ℕ) : ℝ := (μ n : ℝ)
private lemma abs_mR (n : ℕ) : |mR n| ≤ 1 := by simp only [mR]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
private lemma abs_mR_sf {n : ℕ} (hn : Squarefree n) : |mR n| = 1 := by simp only [mR]; exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hn
private lemma sq_mR_sf {n : ℕ} (hn : Squarefree n) : mR n ^ 2 = 1 := by simp only [mR]; exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn
private lemma sum_mR (n : ℕ) : ∑ d ∈ n.divisors, mR d = if n = 1 then 1 else 0 := by
  simp only [mR, ← ArithmeticFunction.intCoe_apply, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private lemma m_iv {D : Finset ℕ} (hD : ∀ r ∈ D, ∀ d, d ∣ r → d ∈ D) {r : ℕ} (hr : r ∈ D) (hr0 : 0 < r) (l : ℕ) :
    ∑ d ∈ D, (if l ∣ d ∧ d ∣ r then mR (r / d) else 0) = if l = r then 1 else 0 := by
  by_cases hl : l ∣ r
  · have hl0 := Nat.pos_of_dvd_of_pos hl hr0
    rw [← sum_filter]
    calc ∑ d ∈ D.filter (fun d => l ∣ d ∧ d ∣ r), mR (r / d) = ∑ k ∈ (r / l).divisors, mR ((r / l) / k) :=
          sum_bij' (fun d _ => d / l) (fun k _ => l * k)
            (fun d hd => Nat.mem_divisors.2 ⟨(Nat.dvd_div_iff_mul_dvd hl).2 (by rw [mul_comm, Nat.div_mul_cancel (mem_filter.1 hd).2.1]; exact (mem_filter.1 hd).2.2),
              (Nat.div_pos (Nat.le_of_dvd hr0 hl) hl0).ne'⟩)
            (fun k hk => have hkr := (Nat.dvd_div_iff_mul_dvd hl).1 (Nat.dvd_of_mem_divisors hk); mem_filter.2 ⟨hD r hr _ hkr, dvd_mul_right _ _, hkr⟩)
            (fun d hd => by rw [mul_comm, Nat.div_mul_cancel (mem_filter.1 hd).2.1])
            (fun k _ => Nat.mul_div_cancel_left k hl0)
            (fun d hd => by rw [Nat.div_div_eq_div_mul, mul_comm l, Nat.div_mul_cancel (mem_filter.1 hd).2.1])
      _ = if r / l = 1 then 1 else 0 := by rw [Nat.sum_div_divisors, sum_mR]
      _ = if l = r then 1 else 0 := by congr 1; exact propext ⟨fun h => by simpa [h] using Nat.div_mul_cancel hl, fun h => by subst h; exact Nat.div_self hr0⟩
  · rw [if_neg fun h => hl (by subst h; exact dvd_rfl)]
    exact sum_eq_zero fun _ _ => if_neg fun h => hl (h.1.trans h.2)

private lemma sum_mw {D : Finset ℕ} (hD : ∀ r ∈ D, ∀ d, d ∣ r → d ∈ D) (hp : ∀ r ∈ D, 0 < r) (y : ℕ → ℝ) {l : ℕ} (hl : l ∈ D) :
    ∑ d ∈ D, (if l ∣ d then ∑ r ∈ D, (if d ∣ r then mR (r / d) * y r else 0) else 0) = y l := by
  calc _ = ∑ r ∈ D, ∑ d ∈ D, (if l ∣ d ∧ d ∣ r then mR (r / d) else 0) * y r := by
        rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
        by_cases h : l ∣ d
        · simp only [h, if_true, true_and]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp
        · simp [h]
    _ = ∑ r ∈ D, (if l = r then 1 else 0) * y r := by simp_rw [← sum_mul]; exact sum_congr rfl fun r hr => by rw [m_iv hD hr (hp r hr)]
    _ = y l := by simp [ite_mul, hl]

private lemma s_diag {D : Finset ℕ} (hD : ∀ r ∈ D, ∀ d, d ∣ r → d ∈ D) (hp : ∀ r ∈ D, 0 < r) (v : ℕ → ℝ) :
    ∑ d ∈ D, ∑ e ∈ D, ((d : ℝ) * v d) * ((e : ℝ) * v e) / (d.lcm e : ℝ) =
      ∑ l ∈ D, (l.totient : ℝ) * (∑ d ∈ D, if l ∣ d then v d else 0) ^ 2 := by
  calc _ = ∑ d ∈ D, ∑ e ∈ D, ∑ l ∈ D, if l ∣ d ∧ l ∣ e then (l.totient : ℝ) * v d * v e else 0 := by
        refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
        have hg : (d.gcd e).divisors = D.filter (fun l => l ∣ d ∧ l ∣ e) := by
          ext l; rw [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
          exact ⟨fun h => ⟨hD d hd l h.1.1, h.1⟩, fun h => ⟨h.2, (Nat.gcd_pos_of_pos_left e (hp d hd)).ne'⟩⟩
        rw [← sum_filter, ← sum_mul, ← sum_mul, ← hg, show ∑ l ∈ (d.gcd e).divisors, (l.totient : ℝ) = d.gcd e by exact_mod_cast Nat.sum_totient _]
        have hl : 0 < (d.lcm e : ℝ) := by exact_mod_cast Nat.lcm_pos (hp d hd) (hp e he)
        have h : (d.gcd e : ℝ) * d.lcm e = d * e := by exact_mod_cast Nat.gcd_mul_lcm d e
        exact (div_eq_iff hl.ne').2 (by linear_combination -(v d * v e) * h)
    _ = ∑ l ∈ D, ∑ d ∈ D, ∑ e ∈ D, if l ∣ d ∧ l ∣ e then (l.totient : ℝ) * v d * v e else 0 := by
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun l _ => by
        simp only [sq, mul_sum, sum_mul]
        exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by by_cases hd : l ∣ d <;> by_cases he : l ∣ e <;> simp [hd, he, mul_assoc, mul_comm (v d)]

private def sSum (q R : ℕ) : ℝ := ∑ r ∈ sIdx q R, (r.totient : ℝ)⁻¹

private lemma sSum_pos (q : ℕ) {R : ℕ} (hR : 1 ≤ R) : 0 < sSum q R :=
  sum_pos (fun _ hr => inv_pos.2 (by exact_mod_cast Nat.totient_pos.2 (mem_sIdx.1 hr).1))
    ⟨1, mem_sIdx.2 ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left _⟩⟩

private lemma sum_sq (A D : Finset ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ A, (∑ d ∈ D, if d ∣ n then w d else 0) ^ 2 = ∑ d ∈ D, ∑ e ∈ D, w d * w e * ((A.filter fun n => d.lcm e ∣ n).card : ℝ) := by
  calc _ = ∑ n ∈ A, ∑ d ∈ D, ∑ e ∈ D, if d.lcm e ∣ n then w d * w e else 0 := sum_congr rfl fun n _ => by
        simp only [sq, mul_sum, sum_mul, Nat.lcm_dvd_iff]
        exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [hd, he, mul_comm (w e)]
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ A, if d.lcm e ∣ n then w d * w e else 0 := by rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun d _ => sum_congr rfl fun e _ => by rw [← sum_boole, mul_sum]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp

private lemma selberg (q R : ℕ) (hR : 1 ≤ R) (A : Finset ℕ) (X : ℝ)
    (hc : ∀ m, 0 < m → m.Coprime q → |((A.filter fun n => m ∣ n).card : ℝ) - X / m| ≤ 1) :
    ((A.filter fun p => p.Prime ∧ R < p).card : ℝ) ≤ X / sSum q R + (R : ℝ) ^ 4 := by
  let D := sIdx q R; let G := sSum q R
  have hD : ∀ r ∈ D, ∀ d, d ∣ r → d ∈ D := fun _ hr _ hd => sIdx_dvd (q := q) (R := R) hr hd
  have hp r (hr : r ∈ D) : 0 < r := (mem_sIdx.1 hr).1
  have hG : 0 < G := sSum_pos q hR
  have hφ r (hr : r ∈ D) : 0 < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (hp r hr)
  let y r : ℝ := mR r * (r.totient : ℝ)⁻¹ / G
  let v d : ℝ := ∑ r ∈ D, if d ∣ r then mR (r / d) * y r else 0
  let w d : ℝ := d * v d
  have hw1 : w 1 = 1 := by
    simp only [w, v, Nat.cast_one, one_mul, one_dvd, if_true, Nat.div_one, y]
    calc _ = ∑ r ∈ D, (r.totient : ℝ)⁻¹ / G := sum_congr rfl fun r hr => by
          rw [← mul_div_assoc, ← mul_assoc, ← sq, sq_mR_sf (mem_sIdx.1 hr).2.2.1, one_mul]
      _ = 1 := by rw [← sum_div]; exact div_self hG.ne'
  have hw d (hd : d ∈ D) : |w d| ≤ R := by
    have hv : |v d| ≤ 1 := (abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum (g := fun r => (r.totient : ℝ)⁻¹ / G) fun r hr => by
        split_ifs
        · rw [abs_mul, show |y r| = (r.totient : ℝ)⁻¹ / G by
            simp [y, abs_div, abs_mul, abs_mR_sf (mem_sIdx.1 hr).2.2.1, abs_of_pos hG, abs_of_pos (inv_pos.2 (hφ r hr))]]
          exact mul_le_of_le_one_left (by positivity) (abs_mR _)
        · simp; exact div_nonneg (inv_nonneg.2 (hφ r hr).le) hG.le).trans_eq (by rw [← sum_div]; exact div_self hG.ne')
    change |(d : ℝ) * v d| ≤ R; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg d) hv).trans (Nat.cast_le.2 (mem_sIdx.1 hd).2.1)
  have hmaj : ((A.filter fun p => p.Prime ∧ R < p).card : ℝ) ≤ ∑ n ∈ A, (∑ d ∈ D, if d ∣ n then w d else 0) ^ 2 := by
    rw [← sum_boole]; refine sum_le_sum fun p _ => ?_
    split_ifs with hp'
    · have ho d (hd : d ∈ D) : d ∣ p ↔ d = 1 :=
        ⟨fun h => (hp'.1.eq_one_or_self_of_dvd d h).elim id fun h' => by have := (mem_sIdx.1 hd).2.1; omega, fun h => h ▸ one_dvd p⟩
      have h1 : 1 ∈ D := mem_sIdx.2 ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left _⟩
      have hs : ∑ d ∈ D, (if d ∣ p then w d else 0) = 1 := by
        rw [sum_congr rfl fun d hd => if_congr (ho d hd) rfl rfl, sum_ite_eq', if_pos h1, hw1]
      rw [hs, one_pow]
    · exact sq_nonneg _
  have hmain : ∑ d ∈ D, ∑ e ∈ D, w d * w e / (d.lcm e : ℝ) = 1 / G := by
    rw [show (∑ d ∈ D, ∑ e ∈ D, w d * w e / (d.lcm e : ℝ)) = ∑ l ∈ D, (l.totient : ℝ) * (∑ d ∈ D, if l ∣ d then v d else 0) ^ 2 from s_diag hD hp v]
    calc _ = ∑ r ∈ D, (r.totient : ℝ)⁻¹ / G ^ 2 := sum_congr rfl fun r hr => by
          rw [show (∑ d ∈ D, if r ∣ d then v d else 0) = y r from sum_mw hD hp y hr]
          simp only [y, div_pow, mul_pow, sq_mR_sf (mem_sIdx.1 hr).2.2.1, one_mul]; field_simp [(hφ r hr).ne', hG.ne']
      _ = 1 / G := by rw [← sum_div]; change G / G ^ 2 = 1 / G; field_simp [hG.ne']
  have herr d (hd : d ∈ D) e (he : e ∈ D) :
      w d * w e * ((A.filter fun n => d.lcm e ∣ n).card : ℝ) ≤ X * (w d * w e / (d.lcm e : ℝ)) + (R : ℝ) ^ 2 := by
    have hcop := ((mem_sIdx.1 hd).2.2.2.mul_left (mem_sIdx.1 he).2.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have h := hc (d.lcm e) (Nat.lcm_pos (hp d hd) (hp e he)) hcop
    set er := ((A.filter fun n => d.lcm e ∣ n).card : ℝ) - X / (d.lcm e : ℝ)
    have hle : |w d * w e * er| ≤ (R : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, sq]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by rw [mul_one]; exact mul_le_mul (hw d hd) (hw e he) (abs_nonneg _) (Nat.cast_nonneg _))
    calc _ = X * (w d * w e / (d.lcm e : ℝ)) + w d * w e * er := by dsimp [er]; ring
      _ ≤ _ := add_le_add_right ((le_abs_self _).trans hle) _
  have hcard : (D.card : ℝ) ≤ R := by
    have := card_le_card (filter_subset (fun d => Squarefree d ∧ d.Coprime q) (Icc 1 R)); simp only [Nat.card_Icc, Nat.add_sub_cancel] at this; exact_mod_cast this
  refine hmaj.trans ?_; rw [sum_sq]
  calc _ ≤ ∑ d ∈ D, ∑ e ∈ D, (X * (w d * w e / (d.lcm e : ℝ)) + (R : ℝ) ^ 2) := sum_le_sum fun d hd => sum_le_sum fun e he => herr d hd e he
    _ = X / G + (D.card : ℝ) ^ 2 * (R : ℝ) ^ 2 := by simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hmain]; ring
    _ ≤ _ := by change X / G + (D.card : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ X / G + (R : ℝ) ^ (2 + 2); rw [pow_add]; gcongr

private lemma abs_modEq (N m a : ℕ) (hm : 0 < m) : |(((range N).filter (· ≡ a [MOD m])).card : ℝ) - (N : ℝ) / m| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hm a, Nat.cast_add]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : (N : ℝ) / m = ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) / m := by
    have h : (m : ℝ) * (N / m : ℕ) + (N % m : ℕ) = N := by exact_mod_cast Nat.div_add_mod N m
    exact (div_eq_iff hm'.ne').2 (by rw [add_mul, div_mul_cancel₀ _ hm'.ne', mul_comm ((N / m : ℕ) : ℝ)]; exact h.symm)
  have h0 : 0 ≤ ((N % m : ℕ) : ℝ) / m := by positivity
  have h1 : ((N % m : ℕ) : ℝ) / m < 1 := (div_lt_iff₀ hm').2 (by rw [one_mul]; exact_mod_cast Nat.mod_lt N hm)
  rw [hr, abs_le]; split_ifs <;> push_cast <;> constructor <;> linarith

private lemma ap_cnt (q N m : ℕ) (hq : 0 < q) (hm : 0 < m) (hc : m.Coprime q) :
    |((((range N).filter (· ≡ 1 [MOD q])).filter (fun n => m ∣ n)).card : ℝ) - (N : ℝ) / q / m| ≤ 1 := by
  let c := Nat.chineseRemainder hc.symm 1 0
  have heq n : (n ≡ 1 [MOD q] ∧ m ∣ n) ↔ n ≡ c.1 [MOD q * m] := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => Nat.chineseRemainder_modEq_unique hc.symm h.1 h.2, fun h =>
      let ht := (Nat.modEq_and_modEq_iff_modEq_mul hc.symm).2 h; ⟨ht.1.trans c.2.1, ht.2.trans c.2.2⟩⟩
  rw [show ((range N).filter (· ≡ 1 [MOD q])).filter (fun n => m ∣ n) = (range N).filter (· ≡ c.1 [MOD q * m]) by
    ext n; simp only [mem_filter, and_assoc, heq]]
  simpa only [Nat.cast_mul, div_div] using abs_modEq N (q * m) c.1 (Nat.mul_pos hq hm)

private lemma harm_le (q R : ℕ) (hq : q.Prime) (hR : 1 ≤ R) : (harmonic R : ℝ) ≤ 4 * sSum q R := by
  let S := (Icc 1 R).filter fun n => n.Coprime q
  have hcop : (∑ n ∈ Icc 1 R, (n : ℝ)⁻¹) ≤ 2 * ∑ n ∈ S, (n : ℝ)⁻¹ := by
    have hc n : n.Coprime q ↔ ¬ q ∣ n := Nat.coprime_comm.trans hq.coprime_iff_not_dvd
    have hadd := sum_filter_add_sum_filter_not (Icc 1 R) (fun n => n.Coprime q) fun n => (n : ℝ)⁻¹
    simp only [hc, not_not] at hadd
    have hsum : ∑ r ∈ (Icc 1 R).filter (fun r => q ∣ r), (r : ℝ)⁻¹ = ∑ n ∈ Icc 1 (R / q), (q : ℝ)⁻¹ * (n : ℝ)⁻¹ :=
      sum_bij' (fun r _ => r / q) (fun n _ => q * n)
        (fun r hr => by obtain ⟨hI, hd⟩ := mem_filter.1 hr; obtain ⟨h1, hR'⟩ := mem_Icc.1 hI; exact mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd h1 hd) hq.pos, Nat.div_le_div_right hR'⟩)
        (fun n hn => by obtain ⟨h1, hR'⟩ := mem_Icc.1 hn; exact mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hq.pos h1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq.pos).1 hR'⟩, dvd_mul_right _ _⟩)
        (fun r hr => by rw [mul_comm, Nat.div_mul_cancel (mem_filter.1 hr).2])
        (fun n _ => Nat.mul_div_cancel_left n hq.pos)
        (fun r hr => by rw [← mul_inv, ← Nat.cast_mul, mul_comm, Nat.div_mul_cancel (mem_filter.1 hr).2])
    have hle : (∑ r ∈ (Icc 1 R).filter (fun r => q ∣ r), (r : ℝ)⁻¹) ≤ (1 / 2 : ℝ) * ∑ n ∈ Icc 1 R, (n : ℝ)⁻¹ := by
      rw [hsum, ← mul_sum]
      exact mul_le_mul (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hq.two_le))
        (sum_le_sum_of_subset_of_nonneg (fun n hn => let ⟨h1, hr⟩ := mem_Icc.1 hn; mem_Icc.2 ⟨h1, hr.trans (Nat.div_le_self _ _)⟩) fun _ _ _ => by positivity)
        (sum_nonneg fun _ _ => by positivity) (by norm_num)
    rw [show (∑ n ∈ S, (n : ℝ)⁻¹) = ∑ n ∈ (Icc 1 R).filter (fun n => ¬ q ∣ n), (n : ℝ)⁻¹ by simp only [S, hc]]; linarith
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hS : (∑ n ∈ S, (n : ℝ)⁻¹) ≤ 2 * sSum q R := by
    choose a b hab hsf using Nat.sq_mul_squarefree
    let f n := (a n, b n); let wt (p : ℕ × ℕ) : ℝ := (p.1.totient : ℝ)⁻¹ * ((p.2 : ℝ) ^ 2)⁻¹
    have hinj : Function.Injective f := fun m n he => by
      rw [← hab m, ← hab n, show a m = a n from congrArg Prod.fst he, show b m = b n from congrArg Prod.snd he]
    have hsub : S.image f ⊆ sIdx q R ×ˢ Icc 1 R := fun _ hp => by
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hp; obtain ⟨hI, hc⟩ := mem_filter.1 hn; obtain ⟨h1, hR'⟩ := mem_Icc.1 hI
      have ha : a n ∣ n := ⟨b n ^ 2, by rw [mul_comm, hab]⟩
      have hb : b n ∣ n := ⟨b n * a n, by rw [← mul_assoc, ← sq, hab]⟩
      exact mem_product.2 ⟨mem_sIdx.2 ⟨Nat.pos_of_dvd_of_pos ha h1, (Nat.le_of_dvd h1 ha).trans hR', hsf n, hc.coprime_dvd_left ha⟩,
        mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos hb h1, (Nat.le_of_dvd h1 hb).trans hR'⟩⟩
    have hsq : ∑ i ∈ Icc 1 R, ((i : ℝ) ^ 2)⁻¹ ≤ 2 := by
      rw [← sum_erase_add (Icc 1 R) _ (left_mem_Icc.2 hR), Icc_erase_left]
      have := sum_Ioc_inv_sq_le_sub (α := ℝ) (by decide : (1 : ℕ) ≠ 0) hR
      norm_num at this ⊢; linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) R)]
    calc ∑ n ∈ S, (n : ℝ)⁻¹ ≤ ∑ n ∈ S, wt (f n) := sum_le_sum fun n _ => by
          have hc : (n : ℝ) = (b n : ℝ) ^ 2 * a n := by exact_mod_cast (hab n).symm
          dsimp [wt, f]; rw [hc, mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (by exact_mod_cast Nat.totient_pos.2 (hsf n).ne_zero.bot_lt)
            (by exact_mod_cast Nat.totient_le (a n))) (by positivity)
      _ = ∑ p ∈ S.image f, wt p := (sum_image hinj.injOn).symm
      _ ≤ ∑ p ∈ sIdx q R ×ˢ Icc 1 R, wt p := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp [wt]; positivity
      _ = sSum q R * ∑ i ∈ Icc 1 R, ((i : ℝ) ^ 2)⁻¹ := by simp only [sum_product, wt, ← mul_sum, ← sum_mul, sSum]
      _ ≤ 2 * sSum q R := by rw [mul_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left hsq (sSum_pos _ hR).le
  linarith

private lemma prime_ap (q x : ℕ) (hq : q.Prime) (hqx : (q : ℝ) < x) :
    (((range (x + 1)).filter fun p => p.Prime ∧ p ≡ 1 [MOD q]).card : ℝ) ≤
      72 * (x : ℝ) / ((q - 1 : ℝ) * Real.log ((x : ℝ) / q)) := by
  let t : ℝ := (x : ℝ) / q; let X : ℝ := ((x + 1 : ℕ) : ℝ) / q
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have ht : 1 < t := (one_lt_div hq0).2 hqx
  have htX : t ≤ X := by dsimp [t, X]; push_cast; gcongr; linarith
  have hX2 : X ≤ 2 * t := by dsimp [t, X]; rw [← mul_div_assoc, Nat.cast_add, Nat.cast_one]; gcongr; linarith
  have hX : 1 < X := ht.trans_le htX; have hX0 : 0 < X := zero_lt_one.trans hX
  have hlX := Real.log_pos hX; have hlt := Real.log_pos ht
  let z := X ^ (1 / 8 : ℝ); let R := ⌊z⌋₊
  have hz : 1 ≤ z := Real.one_le_rpow hX.le (by norm_num); have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hR : 1 ≤ R := Nat.le_floor (by simpa using hz); have hRz : (R : ℝ) ≤ z := Nat.floor_le hz0
  let A := (range (x + 1)).filter (· ≡ 1 [MOD q]); let B := A.filter fun p => p.Prime ∧ R < p
  let P := (range (x + 1)).filter fun p => p.Prime ∧ p ≡ 1 [MOD q]
  have hcard : (P.card : ℝ) ≤ (B.card : ℝ) + R := by
    have hs : P ⊆ B ∪ Icc 1 R := fun p hp => by
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp; rw [mem_union]
      by_cases h : R < p
      · exact .inl (mem_filter.2 ⟨mem_filter.2 ⟨h1, h3⟩, h2, h⟩)
      · exact .inr (mem_Icc.2 ⟨h2.pos, Nat.le_of_not_gt h⟩)
    have := (card_le_card hs).trans (card_union_le B (Icc 1 R))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at this; exact_mod_cast this
  have hB : (B.card : ℝ) ≤ X / sSum q R + (R : ℝ) ^ 4 := selberg q R hR A X fun m hm hc => ap_cnt q (x + 1) m hq.pos hm hc
  have hG := sSum_pos q hR
  have hlG : Real.log X / 32 ≤ sSum q R := by
    have := log_le_harmonic_floor z hz0; rw [Real.log_rpow hX0] at this; linarith only [this, harm_le q R hq hR]
  have hmain : (X / sSum q R) * Real.log X ≤ 32 * X := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hG]; linarith only [mul_le_mul_of_nonneg_left hlG hX0.le]
  have hz4 : z ^ 4 = Real.sqrt X := by dsimp [z]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hX0.le]; norm_num
  have hR4 : (R : ℝ) ^ 4 ≤ Real.sqrt X := by rw [← hz4]; gcongr
  have hR1 : (R : ℝ) ≤ Real.sqrt X := hRz.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num))
  have hL : Real.log X ≤ 2 * Real.sqrt X := by have := Real.log_le_rpow_div hX0.le (by norm_num : (0 : ℝ) < 1 / 2); rw [← Real.sqrt_eq_rpow] at this; linarith
  have herr : ((R : ℝ) ^ 4 + R) * Real.log X ≤ 4 * X :=
    (mul_le_mul (add_le_add hR4 hR1) hL hlX.le (by positivity)).trans_eq (by nlinarith only [Real.sq_sqrt hX0.le])
  have hsc : (P.card : ℝ) * Real.log t ≤ 72 * t :=
    calc _ ≤ (P.card : ℝ) * Real.log X := mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans ht) htX) (Nat.cast_nonneg _)
      _ ≤ (X / sSum q R + ((R : ℝ) ^ 4 + R)) * Real.log X := mul_le_mul_of_nonneg_right (by linarith only [hcard, hB]) hlX.le
      _ ≤ 36 * X := by rw [add_mul]; linarith only [hmain, herr]
      _ ≤ 72 * t := by linarith only [hX2]
  change (P.card : ℝ) ≤ 72 * (x : ℝ) / (((q : ℝ) - 1) * Real.log t)
  refine (le_div_iff₀ (mul_pos (by linarith : (0 : ℝ) < q - 1) hlt)).2 ?_
  calc _ = ((P.card : ℝ) * Real.log t) * (q - 1) := by ring
    _ ≤ (72 * t) * q := mul_le_mul hsc (by linarith) (by linarith) (by positivity)
    _ = 72 * x := by rw [mul_assoc, show t * q = x from div_mul_cancel₀ _ hq0.ne']

end
end OMA.ArtinH2

theorem OMA.solution : OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1.H2 :=
  ⟨72, by norm_num, OMA.ArtinH2.prime_ap⟩
