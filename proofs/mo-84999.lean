import OMAStatements.S_mo_84999
import Mathlib

open Filter Topology

namespace OMA.MO84999

open OMA.S_mo_84999

lemma sum_prodProb {k : ℕ} (P : Fin k → ℝ) (hP : ∑ a, P a = 1) (n : ℕ) :
    ∑ x : Fin n → Fin k, prodProb P x = 1 := by
  have h := Finset.prod_univ_sum (fun (_ : Fin n) => (Finset.univ : Finset (Fin k)))
    (fun _ j => P j)
  rw [Fintype.piFinset_univ] at h
  simp only [prodProb]
  rw [← h, hP]
  simp

lemma prod_sqrt {n k : ℕ} (P Q : Fin k → ℝ) (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a)
    (x : Fin n → Fin k) :
    Real.sqrt (prodProb P x * prodProb Q x) = ∏ i, Real.sqrt (P (x i) * Q (x i)) := by
  have hnn : 0 ≤ ∏ i, Real.sqrt (P (x i) * Q (x i)) :=
    Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnn, ← Finset.prod_pow]
  congr 1
  simp only [prodProb, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.sq_sqrt (mul_nonneg (hP _) (hQ _))]

lemma key_bound {k : ℕ} (P Q : Fin k → ℝ) (hP : ∀ a, 0 < P a) (hQ : ∀ a, 0 < Q a)
    (hP1 : ∑ a, P a = 1) (hQ1 : ∑ a, Q a = 1) (A : ∀ n : ℕ, Finset (Fin n → Fin k)) (n : ℕ) :
    (∑ a, Real.sqrt (P a * Q a)) ^ (2 * n) / 2 ≤ alpha P A n + beta Q A n := by
  have hp0 : ∀ x : Fin n → Fin k, 0 ≤ prodProb P x :=
    fun x => Finset.prod_nonneg (fun i _ => (hP _).le)
  have hq0 : ∀ x : Fin n → Fin k, 0 ≤ prodProb Q x :=
    fun x => Finset.prod_nonneg (fun i _ => (hQ _).le)
  have h1 : ∑ x : Fin n → Fin k, min (prodProb P x) (prodProb Q x) ≤ alpha P A n + beta Q A n := by
    rw [← Finset.sum_compl_add_sum (A n)]
    simp only [alpha, beta]
    exact add_le_add (Finset.sum_le_sum fun x _ => min_le_left _ _)
      (Finset.sum_le_sum fun x _ => min_le_right _ _)
  have h2 : ∑ x : Fin n → Fin k, max (prodProb P x) (prodProb Q x) ≤ 2 := by
    calc ∑ x : Fin n → Fin k, max (prodProb P x) (prodProb Q x) ≤ ∑ x : Fin n → Fin k, (prodProb P x + prodProb Q x) :=
          Finset.sum_le_sum fun x _ =>
            max_le (le_add_of_nonneg_right (hq0 x)) (le_add_of_nonneg_left (hp0 x))
      _ = 2 := by
          rw [Finset.sum_add_distrib, sum_prodProb P hP1, sum_prodProb Q hQ1]; norm_num
  have h3 : (∑ a, Real.sqrt (P a * Q a)) ^ n =
      ∑ x : Fin n → Fin k, Real.sqrt (prodProb P x * prodProb Q x) := by
    have h := Finset.prod_univ_sum (fun (_ : Fin n) => (Finset.univ : Finset (Fin k)))
      (fun _ j => Real.sqrt (P j * Q j))
    rw [Fintype.piFinset_univ] at h
    rw [← Fin.prod_const, h]
    apply Finset.sum_congr rfl
    intro x _
    rw [prod_sqrt P Q (fun a => (hP a).le) (fun a => (hQ a).le)]
  have h4 : (∑ x : Fin n → Fin k, Real.sqrt (prodProb P x * prodProb Q x)) ^ 2 ≤
      (∑ x : Fin n → Fin k, min (prodProb P x) (prodProb Q x)) * ∑ x : Fin n → Fin k, max (prodProb P x) (prodProb Q x) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Fin k))
      (fun x : Fin n → Fin k => Real.sqrt (min (prodProb P x) (prodProb Q x)))
      (fun x : Fin n → Fin k => Real.sqrt (max (prodProb P x) (prodProb Q x)))
    have e1 : ∀ x : Fin n → Fin k, Real.sqrt (min (prodProb P x) (prodProb Q x)) *
        Real.sqrt (max (prodProb P x) (prodProb Q x)) =
          Real.sqrt (prodProb P x * prodProb Q x) := by
      intro x; rw [← Real.sqrt_mul (le_min (hp0 x) (hq0 x)), min_mul_max]
    have e2 : ∀ x : Fin n → Fin k, Real.sqrt (min (prodProb P x) (prodProb Q x)) ^ 2 =
        min (prodProb P x) (prodProb Q x) := fun x => Real.sq_sqrt (le_min (hp0 x) (hq0 x))
    have e3 : ∀ x : Fin n → Fin k, Real.sqrt (max (prodProb P x) (prodProb Q x)) ^ 2 =
        max (prodProb P x) (prodProb Q x) :=
      fun x => Real.sq_sqrt (le_max_of_le_left (hp0 x))
    simp only [e1, e2, e3] at hcs
    exact hcs
  have hmin0 : 0 ≤ ∑ x : Fin n → Fin k, min (prodProb P x) (prodProb Q x) :=
    Finset.sum_nonneg fun x _ => le_min (hp0 x) (hq0 x)
  calc (∑ a, Real.sqrt (P a * Q a)) ^ (2 * n) / 2
        = ((∑ a, Real.sqrt (P a * Q a)) ^ n) ^ 2 / 2 := by rw [← pow_mul, mul_comm]
    _ = (∑ x : Fin n → Fin k, Real.sqrt (prodProb P x * prodProb Q x)) ^ 2 / 2 := by rw [h3]
    _ ≤ (∑ x : Fin n → Fin k, min (prodProb P x) (prodProb Q x)) *
          (∑ x : Fin n → Fin k, max (prodProb P x) (prodProb Q x)) / 2 := by gcongr
    _ ≤ (∑ x : Fin n → Fin k, min (prodProb P x) (prodProb Q x)) * 2 / 2 := by gcongr
    _ = ∑ x : Fin n → Fin k, min (prodProb P x) (prodProb Q x) := by ring
    _ ≤ _ := h1

noncomputable def P1 : Fin 2 → ℝ := ![1/2, 1/2]
noncomputable def P2 : Fin 2 → ℝ := ![1/4, 3/4]

lemma P1_pos : ∀ a, 0 < P1 a := by
  intro a; fin_cases a <;> simp [P1]

lemma P2_pos : ∀ a, 0 < P2 a := by
  intro a; fin_cases a <;> simp [P2]

lemma P1_sum : ∑ a, P1 a = 1 := by
  simp [P1, Fin.sum_univ_two]; norm_num

lemma P2_sum : ∑ a, P2 a = 1 := by
  simp [P2, Fin.sum_univ_two]; norm_num

lemma P12_ne : P1 ≠ P2 := by
  intro h
  have := congrFun h 0
  simp [P1, P2] at this

lemma s_bound : 933 / 1000 ≤ (∑ a, Real.sqrt (P1 a * P2 a)) ^ 2 := by
  simp only [Fin.sum_univ_two, P1, P2, Matrix.cons_val_zero, Matrix.cons_val_one]
  have ha : Real.sqrt (1 / 2 * (1 / 4)) ^ 2 = 1 / 8 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hb : Real.sqrt (1 / 2 * (3 / 4)) ^ 2 = 3 / 8 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hab : 2165 / 10000 ≤ Real.sqrt (1 / 2 * (1 / 4)) * Real.sqrt (1 / 2 * (3 / 4)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    calc (2165 / 10000 : ℝ) = Real.sqrt ((2165 / 10000) ^ 2) :=
          (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 / 2 * (1 / 4) * (1 / 2 * (3 / 4))) := Real.sqrt_le_sqrt (by norm_num)
  have hexp : (Real.sqrt (1 / 2 * (1 / 4)) + Real.sqrt (1 / 2 * (3 / 4))) ^ 2 =
      Real.sqrt (1 / 2 * (1 / 4)) ^ 2 + Real.sqrt (1 / 2 * (3 / 4)) ^ 2 +
        2 * (Real.sqrt (1 / 2 * (1 / 4)) * Real.sqrt (1 / 2 * (3 / 4))) := by ring
  rw [hexp, ha, hb]
  linarith

lemma KL21 : 76 / 1000 < KL P2 P1 := by
  simp only [KL, Fin.sum_univ_two, P1, P2, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e1 : (1 / 4 : ℝ) / (1 / 2) = 1 / 2 := by norm_num
  have e2 : (3 / 4 : ℝ) / (1 / 2) = 3 / 2 := by norm_num
  rw [e1, e2]
  have hl2 : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
  have hl32 : 1 / 3 ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have e : (1 : ℝ) - (3 / 2)⁻¹ = 1 / 3 := by norm_num
    linarith
  have := Real.log_two_lt_d9
  rw [hl2]
  linarith

lemma KL12 : 76 / 1000 < KL P1 P2 := by
  simp only [KL, Fin.sum_univ_two, P1, P2, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e1 : (1 / 2 : ℝ) / (1 / 4) = 2 := by norm_num
  have e2 : (1 / 2 : ℝ) / (3 / 4) = 2 / 3 := by norm_num
  rw [e1, e2]
  have hl23 : -(1 / 2) ≤ Real.log (2 / 3) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    have e : (1 : ℝ) - (2 / 3)⁻¹ = -(1 / 2) := by norm_num
    linarith
  have := Real.log_two_gt_d9
  linarith

lemma rate_bound {a c : ℝ} {n : ℕ} (hn : 0 < n) (ha : 0 ≤ a) (hc : 0 < c)
    (h : c < -(1 / (n : ℝ)) * Real.log a) : a < Real.exp (-(c * n)) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : Real.log a < -(c * n) := by
    have h' : c * n < -(1 / (n : ℝ)) * Real.log a * n := by
      exact mul_lt_mul_of_pos_right h hnr
    have e : -(1 / (n : ℝ)) * Real.log a * n = - Real.log a := by
      field_simp
    linarith
  have hapos : 0 < a := by
    rcases ha.lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      rw [← h0, Real.log_zero] at hlog
      have : 0 < c * n := mul_pos hc hnr
      linarith
  exact (Real.log_lt_iff_lt_exp hapos).mp hlog

end OMA.MO84999

open OMA.MO84999 OMA.S_mo_84999 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84999.main) := by
  intro h
  obtain ⟨A, -, -, hα, hβ⟩ := h 2 P1 P2 P1_pos P2_pos P1_sum P2_sum P12_ne
  have ev1 := hα.eventually (eventually_gt_nhds KL21)
  have ev2 := hβ.eventually (eventually_gt_nhds KL12)
  set s2 : ℝ := (∑ a, Real.sqrt (P1 a * P2 a)) ^ 2 with hs2
  set c : ℝ := 76 / 1000 with hc
  have hr : 1 < s2 * Real.exp c := by
    have h1 := s_bound
    have h2 : c + 1 ≤ Real.exp c := Real.add_one_le_exp c
    have : (933 / 1000 : ℝ) * (c + 1) ≤ s2 * Real.exp c :=
      mul_le_mul h1 h2 (by rw [hc]; norm_num) (le_trans (by norm_num) h1)
    have hc1 : (1 : ℝ) < 933 / 1000 * (c + 1) := by rw [hc]; norm_num
    exact lt_of_lt_of_le hc1 this
  have ev3 := (tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_gt_atTop 4)
  obtain ⟨n, h1, h2, h3, hn⟩ := (ev1.and (ev2.and (ev3.and (eventually_gt_atTop 0)))).exists
  have hα0 : 0 ≤ alpha P1 A n := Finset.sum_nonneg fun x _ =>
    Finset.prod_nonneg fun i _ => (P1_pos _).le
  have hβ0 : 0 ≤ beta P2 A n := Finset.sum_nonneg fun x _ =>
    Finset.prod_nonneg fun i _ => (P2_pos _).le
  have hcpos : (0 : ℝ) < c := by rw [hc]; norm_num
  have b1 := rate_bound hn hα0 hcpos h1
  have b2 := rate_bound hn hβ0 hcpos h2
  have kb := key_bound P1 P2 P1_pos P2_pos P1_sum P2_sum A n
  rw [pow_mul] at kb
  rw [← hs2] at kb
  have hlt : s2 ^ n < 4 * Real.exp (-(c * n)) := by linarith
  have hexp : Real.exp (-(c * n)) * Real.exp c ^ n = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : -(c * n) + n * c = 0 := by ring
    rw [this, Real.exp_zero]
  have hpos : 0 < Real.exp c ^ n := pow_pos (Real.exp_pos c) n
  have : (s2 * Real.exp c) ^ n < 4 := by
    rw [mul_pow]
    calc s2 ^ n * Real.exp c ^ n < 4 * Real.exp (-(c * n)) * Real.exp c ^ n :=
          mul_lt_mul_of_pos_right hlt hpos
      _ = 4 := by rw [mul_assoc, hexp, mul_one]
  linarith
