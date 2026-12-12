import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Erdos470Batch2Leaf15

private noncomputable def factorRatio (n p : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) / (p : ℚ) ^ n.factorization p

private noncomputable def ratLim (q : ℕ) : ℚ :=
  (q : ℚ) / ((q : ℚ) - 1)

private lemma abundancyIndex_eq_prod {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex = ∏ p ∈ n.primeFactors, factorRatio n p := by
  have hsigma :=
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn
  rw [ArithmeticFunction.sigma_one_apply] at hsigma
  simp only [mul_one] at hsigma
  have hpow := Nat.prod_primeFactors_pow_factorization hn
  rw [Nat.abundancyIndex, hsigma]
  conv_lhs =>
    arg 2
    rw [hpow]
  simp only [factorRatio, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]

private lemma factorRatio_nonneg (n p : ℕ) : 0 ≤ factorRatio n p := by
  unfold factorRatio
  positivity

private lemma factorRatio_le {n p q : ℕ} (hq : 1 < q) (hqp : q ≤ p) :
    factorRatio n p ≤ ratLim q := by
  unfold factorRatio ratLim
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  have hp' : (1 : ℚ) < p := by exact_mod_cast (hq.trans_le hqp)
  have hqp' : (q : ℚ) ≤ p := by exact_mod_cast hqp
  have hq1 : (0 : ℚ) < q - 1 := sub_pos.mpr hq'
  have hp1 : (0 : ℚ) < p - 1 := sub_pos.mpr hp'
  have hpow : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by positivity
  calc
    (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) / (p : ℚ) ^ n.factorization p
      ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        rw [div_le_div_iff₀ hpow hp1, geom_sum_mul, pow_succ]
        linarith
    _ ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        rw [div_le_div_iff₀ hp1 hq1]
        linarith

private lemma prime_ge_of_gt {a b p : ℕ} (hp : p.Prime) (ha : a < p)
    (hb : ∀ x ∈ Finset.Ioo a b, ¬ x.Prime) : b ≤ p := by
  by_contra! h
  exact hb p (Finset.mem_Ioo.mpr ⟨ha, h⟩) hp

private lemma step_gt {a b : ℕ} {t : List ℕ} (h : (a :: b :: t).Pairwise (· < ·)) :
    a < b ∧ (b :: t).Pairwise (· < ·) := by
  rw [List.pairwise_cons] at h
  exact ⟨h.1 b (by simp), h.2⟩

private lemma step_mul {n p q : ℕ} {rhs bnd : ℚ} (hq : 1 < q) (hqp : q ≤ p)
    (h : 0 ≤ rhs ∧ rhs ≤ bnd) :
    0 ≤ factorRatio n p * rhs ∧ factorRatio n p * rhs ≤ ratLim q * bnd := by
  have hp : 0 ≤ factorRatio n p := factorRatio_nonneg n p
  have hle : factorRatio n p ≤ ratLim q := factorRatio_le hq hqp
  exact ⟨mul_nonneg hp h.1, mul_le_mul hle h.2 h.1 (hp.trans hle)⟩

private lemma list_eq_eight {α : Type*} :
    ∀ {L : List α}, L.length = 8 →
      ∃ p0 p1 p2 p3 p4 p5 p6 p7, L = [p0, p1, p2, p3, p4, p5, p6, p7]
  | [p0, p1, p2, p3, p4, p5, p6, p7], _ =>
    ⟨p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩
  | [], h => by simp only [List.length_nil] at h; omega
  | [_], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by
    simp only [List.length_cons] at h
    omega

theorem vacuous :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ ho ha _ h3 hcard h9 h5 h7 _ _ ⟨h11, h13, h17, h19, h23, h29, h31⟩
  have hn : n ≠ 0 := ha.pos.ne'
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn⟩
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn⟩
  have h5mem' : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5mem⟩
  have hf3 : n.factorization 3 = 1 := by
    have hge1 : 1 ≤ n.factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd hn h3
    have hlt2 : n.factorization 3 < 2 := by
      by_contra! hge2
      have hdvd : 3 ^ 2 ∣ n :=
        (Nat.prime_three.pow_dvd_iff_le_factorization hn).mpr hge2
      exact h9 (by simpa using hdvd)
    omega
  have hr3 : factorRatio n 3 = 4 / 3 := by
    unfold factorRatio
    rw [hf3]
    norm_num [Finset.sum_range_succ]
  let S := (n.primeFactors.erase 3).erase 5
  let L := S.sort (· ≤ ·)
  have hprod : n.abundancyIndex = factorRatio n 3 * (factorRatio n 5 * (L.map (factorRatio n)).prod) := by
    rw [abundancyIndex_eq_prod hn, ← Finset.insert_erase h3mem,
      Finset.prod_insert (Finset.notMem_erase 3 n.primeFactors),
      ← Finset.insert_erase h5mem',
      Finset.prod_insert (Finset.notMem_erase 5 (n.primeFactors.erase 3))]
    congr 2
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hmem : ∀ p ∈ L, p.Prime ∧ 37 ≤ p := by
    intro p hp
    have hps : p ∈ S := by simpa [L] using hp
    have ⟨hp5, hps1⟩ := Finset.mem_erase.mp hps
    have ⟨hp3, hpf⟩ := Finset.mem_erase.mp hps1
    have hprime := Nat.prime_of_mem_primeFactors hpf
    have hdvd := Nat.dvd_of_mem_primeFactors hpf
    have hp7 : p ≠ 7 := fun h => h7 (h ▸ hdvd)
    have hp11 : p ≠ 11 := fun h => h11 (h ▸ hdvd)
    have hp13 : p ≠ 13 := fun h => h13 (h ▸ hdvd)
    have hp17 : p ≠ 17 := fun h => h17 (h ▸ hdvd)
    have hp19 : p ≠ 19 := fun h => h19 (h ▸ hdvd)
    have hp23 : p ≠ 23 := fun h => h23 (h ▸ hdvd)
    have hp29 : p ≠ 29 := fun h => h29 (h ▸ hdvd)
    have hp31 : p ≠ 31 := fun h => h31 (h ▸ hdvd)
    have hodd : Odd p := ho.of_dvd_nat hdvd
    refine ⟨hprime, ?_⟩
    by_contra! hlt
    have h2 := hprime.two_le
    interval_cases p <;> first | exact absurd hodd (by decide) | exact absurd hprime (by decide) | contradiction
  have hpair : L.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S)
  have hlen : L.length = 8 := by
    rw [Finset.length_sort, Finset.card_erase_of_mem h5mem', Finset.card_erase_of_mem h3mem, hcard]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hL⟩ := list_eq_eight hlen
  rw [hL] at hprod hmem hpair
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
  obtain ⟨h01, t1⟩ := step_gt hpair
  obtain ⟨h12, t2⟩ := step_gt t1
  obtain ⟨h23, t3⟩ := step_gt t2
  obtain ⟨h34, t4⟩ := step_gt t3
  obtain ⟨h45, t5⟩ := step_gt t4
  obtain ⟨h56, t6⟩ := step_gt t5
  obtain ⟨h67, _⟩ := step_gt t6
  obtain ⟨pr0, q0⟩ := hmem p0 (by simp)
  obtain ⟨pr1, _⟩ := hmem p1 (by simp)
  obtain ⟨pr2, _⟩ := hmem p2 (by simp)
  obtain ⟨pr3, _⟩ := hmem p3 (by simp)
  obtain ⟨pr4, _⟩ := hmem p4 (by simp)
  obtain ⟨pr5, _⟩ := hmem p5 (by simp)
  obtain ⟨pr6, _⟩ := hmem p6 (by simp)
  obtain ⟨pr7, _⟩ := hmem p7 (by simp)
  have q1 : 41 ≤ p1 := prime_ge_of_gt pr1 (by omega : 37 < p1) (by decide)
  have q2 : 43 ≤ p2 := prime_ge_of_gt pr2 (by omega : 41 < p2) (by decide)
  have q3 : 47 ≤ p3 := prime_ge_of_gt pr3 (by omega : 43 < p3) (by decide)
  have q4 : 53 ≤ p4 := prime_ge_of_gt pr4 (by omega : 47 < p4) (by decide)
  have q5 : 59 ≤ p5 := prime_ge_of_gt pr5 (by omega : 53 < p5) (by decide)
  have q6 : 61 ≤ p6 := prime_ge_of_gt pr6 (by omega : 59 < p6) (by decide)
  have q7 : 67 ≤ p7 := prime_ge_of_gt pr7 (by omega : 61 < p7) (by decide)
  have s7 : 0 ≤ factorRatio n p7 ∧ factorRatio n p7 ≤ ratLim 67 :=
    ⟨factorRatio_nonneg n p7, factorRatio_le (by decide) q7⟩
  have s6 := step_mul (n := n) (by decide) q6 s7
  have s5 := step_mul (n := n) (by decide) q5 s6
  have s4 := step_mul (n := n) (by decide) q4 s5
  have s3 := step_mul (n := n) (by decide) q3 s4
  have s2 := step_mul (n := n) (by decide) q2 s3
  have s1 := step_mul (n := n) (by decide) q1 s2
  have s0 := step_mul (n := n) (by decide) q0 s1
  have s5f := step_mul (n := n) (by decide) (le_refl 5) s0
  have hlt : (4 : ℚ) / 3 * (ratLim 5 * (ratLim 37 * (ratLim 41 * (ratLim 43 *
      (ratLim 47 * (ratLim 53 * (ratLim 59 * (ratLim 61 * ratLim 67)))))))) < 2 := by
    norm_num [ratLim]
  have hab2 : 2 < n.abundancyIndex := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  exfalso
  have hbound : n.abundancyIndex ≤ (4 : ℚ) / 3 * (ratLim 5 * (ratLim 37 * (ratLim 41 *
      (ratLim 43 * (ratLim 47 * (ratLim 53 * (ratLim 59 * (ratLim 61 * ratLim 67)))))))) := by
    rw [hprod, hr3]
    exact mul_le_mul_of_nonneg_left s5f.2 (by norm_num)
  linarith

end OMA.Erdos470Batch2Leaf15

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.Erdos470Batch2Leaf15.vacuous
