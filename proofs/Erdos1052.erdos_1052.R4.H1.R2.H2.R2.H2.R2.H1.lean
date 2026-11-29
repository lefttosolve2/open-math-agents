import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2
import Mathlib

/-! Odd-part unitary abundancy bound 15/8 with exactly two simple odd prime factors via squared-prime baseline promotion and telescoping above 7. -/

private lemma step_ineq7 (y : ℚ) (hy : 0 ≤ y) :
    (7 / 6 : ℚ) * ((6 + y) / (7 + y)) * (1 + 1 / (7 + y) ^ 2) ≤
      (7 / 6 : ℚ) * ((6 + (y + 1)) / (7 + (y + 1))) := by
  have h7 : (0 : ℚ) < 7 + y := by linarith
  have h8 : (0 : ℚ) < 7 + (y + 1) := by linarith
  have key :
      (7 / 6 : ℚ) * ((6 + (y + 1)) / (7 + (y + 1))) -
        (7 / 6 : ℚ) * ((6 + y) / (7 + y)) * (1 + 1 / (7 + y) ^ 2) =
      (7 / 6 : ℚ) * (1 / ((7 + y) ^ 3 * (7 + (y + 1)))) := by
    field_simp [h7.ne', h8.ne']
    ring
  have hpos : (0 : ℚ) ≤ (7 / 6 : ℚ) * (1 / ((7 + y) ^ 3 * (7 + (y + 1)))) := by positivity
  linarith

private lemma tele7 (N : ℕ) :
    ∏ k ∈ Finset.Ico 7 (7 + N), (1 + 1 / ((k : ℚ) ^ 2)) ≤
      (7 / 6 : ℚ) * ((6 + (N : ℚ)) / (7 + (N : ℚ))) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [show 7 + (N + 1) = 7 + N + 1 from rfl, Finset.prod_Ico_succ_top (by omega)]
    have h2 : (0 : ℚ) ≤ 1 + 1 / (((7 + N : ℕ) : ℚ) ^ 2) := by positivity
    have h3 := mul_le_mul_of_nonneg_right ih h2
    have h4 := step_ineq7 (N : ℚ) (Nat.cast_nonneg N)
    push_cast at h3 ⊢
    linarith

private lemma bound7 (W : Finset ℕ) (hW : ∀ k ∈ W, 7 ≤ k) :
    ∏ k ∈ W, (1 + 1 / ((k : ℚ) ^ 2)) ≤ 7 / 6 := by
  obtain ⟨M, hM⟩ := W.exists_nat_subset_range
  have hsub : W ⊆ Finset.Ico 7 (7 + M) := fun k hk =>
    Finset.mem_Ico.mpr ⟨hW k hk, by have := Finset.mem_range.mp (hM hk); omega⟩
  have h1 : ∏ k ∈ W, (1 + 1 / ((k : ℚ) ^ 2)) =
      ∏ k ∈ Finset.Ico 7 (7 + M), (if k ∈ W then (1 + 1 / ((k : ℚ) ^ 2)) else 1) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub]
  rw [h1]
  refine le_trans (Finset.prod_le_prod (fun _ _ => by split_ifs <;> positivity) fun k _ => ?_)
    (le_trans (tele7 M) ?_)
  · split_ifs
    · exact le_rfl
    · have : (0 : ℚ) ≤ 1 / ((k : ℚ) ^ 2) := by positivity
      linarith
  · have hM0 : (0 : ℚ) ≤ M := Nat.cast_nonneg M
    have h7 : (0 : ℚ) < 7 + M := by linarith
    have : (6 + (M : ℚ)) / (7 + M) ≤ 1 := by rw [div_le_one h7]; linarith
    linarith

private lemma promote3 {x : ℚ} (hx : 3 ≤ x) :
    1 + 1 / x ≤ (6 / 5 : ℚ) * (1 + 1 / x ^ 2) := by
  have hx0 : (0 : ℚ) < x := by linarith
  have hsq : (0 : ℚ) < x ^ 2 := by positivity
  suffices h : x ^ 2 * (1 + 1 / x) ≤ x ^ 2 * ((6 / 5 : ℚ) * (1 + 1 / x ^ 2)) by
    exact le_of_mul_le_mul_left h hsq
  have e1 : x ^ 2 * (1 + 1 / x) = x ^ 2 + x := by field_simp [hx0.ne']
  have e2 : x ^ 2 * ((6 / 5 : ℚ) * (1 + 1 / x ^ 2)) = (6 / 5 : ℚ) * (x ^ 2 + 1) := by
    field_simp [hx0.ne']
  rw [e1, e2]
  nlinarith [mul_nonneg (show (0 : ℚ) ≤ x - 2 by linarith) (show (0 : ℚ) ≤ x - 3 by linarith)]

private lemma promote5 {x : ℚ} (hx : 5 ≤ x) :
    1 + 1 / x ≤ (15 / 13 : ℚ) * (1 + 1 / x ^ 2) := by
  have hx0 : (0 : ℚ) < x := by linarith
  have hsq : (0 : ℚ) < x ^ 2 := by positivity
  suffices h : x ^ 2 * (1 + 1 / x) ≤ x ^ 2 * ((15 / 13 : ℚ) * (1 + 1 / x ^ 2)) by
    exact le_of_mul_le_mul_left h hsq
  have e1 : x ^ 2 * (1 + 1 / x) = x ^ 2 + x := by field_simp [hx0.ne']
  have e2 : x ^ 2 * ((15 / 13 : ℚ) * (1 + 1 / x ^ 2)) = (15 / 13 : ℚ) * (x ^ 2 + 1) := by
    field_simp [hx0.ne']
  rw [e1, e2]
  nlinarith [mul_nonneg (show (0 : ℚ) ≤ x - 5 by linarith) (show (0 : ℚ) ≤ 2 * x - 3 by linarith)]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2.H1 := by
  classical
  intro n hcard
  let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let T := n.primeFactors.erase 2
  obtain ⟨a, b, hab, hS₁_eq⟩ := Finset.card_eq_two.mp (show S₁.card = 2 from hcard)
  obtain ⟨q₁, q₂, hlt, hpair⟩ : ∃ q₁ q₂ : ℕ, q₁ < q₂ ∧ S₁ = {q₁, q₂} := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hS₁_eq⟩
    · refine ⟨b, a, h, ?_⟩
      rw [hS₁_eq, Finset.pair_comm]
  have hS₁_sub : S₁ ⊆ T := fun p hp =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).1⟩
  have hq₁S₁ : q₁ ∈ S₁ := by rw [hpair]; simp
  have hq₂S₁ : q₂ ∈ S₁ := by rw [hpair]; simp
  have hq₁T : q₁ ∈ T := hS₁_sub hq₁S₁
  have hq₂T_er : q₂ ∈ T.erase q₁ := Finset.mem_erase.mpr ⟨hlt.ne', hS₁_sub hq₂S₁⟩
  have hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n.factorization p ∧
      (p ≠ q₁ → p ≠ q₂ → 2 ≤ n.factorization p) := by
    intro p hp
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpp, hpd, hn0⟩ := Nat.mem_primeFactors.mp hpm
    refine ⟨hpp, hp2, hpp.factorization_pos_of_dvd hn0 hpd, fun h1 h2 => ?_⟩
    by_contra hlt2
    have he1 : n.factorization p = 1 := by
      have := hpp.factorization_pos_of_dvd hn0 hpd
      omega
    have hpS₁ : p ∈ S₁ := Finset.mem_filter.mpr ⟨hpm, hp2, he1⟩
    rw [hpair] at hpS₁
    rcases Finset.mem_insert.mp hpS₁ with rfl | hpq2
    · exact h1 rfl
    · exact h2 (Finset.mem_singleton.mp hpq2)
  have hq₁3 : 3 ≤ q₁ := by
    have := (hTp q₁ hq₁T).1.two_le
    have := (hTp q₁ hq₁T).2.1
    omega
  have hq₂5 : 5 ≤ q₂ := by
    have hq₂p := (hTp q₂ (hS₁_sub hq₂S₁)).1
    have h4 : q₂ ≠ 4 := fun h => by rw [h] at hq₂p; norm_num at hq₂p
    omega
  let f : ℕ → ℚ := fun p => 1 + 1 / ((p : ℚ) ^ n.factorization p)
  let base : ℕ → ℚ := fun p => 1 + 1 / ((p : ℚ) ^ 2)
  have hbase_one : ∀ p : ℕ, 1 ≤ base p := fun p => by
    dsimp only [base]
    have : (0 : ℚ) ≤ 1 / ((p : ℚ) ^ 2) := by positivity
    linarith
  have hf_q₁ : f q₁ ≤ (6 / 5 : ℚ) * base q₁ := by
    have h1 : (q₁ : ℚ) ≤ (q₁ : ℚ) ^ n.factorization q₁ := by
      calc (q₁ : ℚ) = (q₁ : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (q₁ : ℚ) ^ n.factorization q₁ :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q₁)) (hTp q₁ hq₁T).2.2.1
    have h2 := one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < q₁)) h1
    have h3 := promote3 (show (3 : ℚ) ≤ q₁ by exact_mod_cast hq₁3)
    dsimp only [f, base]
    linarith
  have hf_q₂ : f q₂ ≤ (15 / 13 : ℚ) * base q₂ := by
    have h1 : (q₂ : ℚ) ≤ (q₂ : ℚ) ^ n.factorization q₂ := by
      calc (q₂ : ℚ) = (q₂ : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (q₂ : ℚ) ^ n.factorization q₂ :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q₂))
            (hTp q₂ (hS₁_sub hq₂S₁)).2.2.1
    have h2 := one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < q₂)) h1
    have h3 := promote5 (show (5 : ℚ) ≤ q₂ by exact_mod_cast hq₂5)
    dsimp only [f, base]
    linarith
  let R := (T.erase q₁).erase q₂
  have hR_le : ∏ p ∈ R, f p ≤ ∏ p ∈ R, base p := by
    refine Finset.prod_le_prod (fun p _ => by dsimp only [f]; positivity) fun p hpR => ?_
    obtain ⟨hpq₂, hp_er1⟩ := Finset.mem_erase.mp hpR
    obtain ⟨hpq₁, hpT⟩ := Finset.mem_erase.mp hp_er1
    obtain ⟨hpp, _, _, hge2⟩ := hTp p hpT
    have he := hge2 hpq₁ hpq₂
    have h1 : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p :=
      pow_le_pow_right₀ (by exact_mod_cast hpp.one_lt.le) he
    have hpos : (0 : ℚ) < (p : ℚ) ^ 2 := by exact_mod_cast pow_pos hpp.pos 2
    have h2 := one_div_le_one_div_of_le hpos h1
    dsimp only [f, base]
    linarith
  have hprod_f : ∏ p ∈ T, f p ≤ (18 / 13 : ℚ) * ∏ p ∈ T, base p := by
    have ef : ∏ p ∈ T, f p = f q₁ * (f q₂ * ∏ p ∈ R, f p) := by
      rw [← Finset.mul_prod_erase T f hq₁T, ← Finset.mul_prod_erase (T.erase q₁) f hq₂T_er]
    have eb : ∏ p ∈ T, base p = base q₁ * (base q₂ * ∏ p ∈ R, base p) := by
      rw [← Finset.mul_prod_erase T base hq₁T, ← Finset.mul_prod_erase (T.erase q₁) base hq₂T_er]
    have hR0 : (0 : ℚ) ≤ ∏ p ∈ R, f p := Finset.prod_nonneg fun _ _ => by dsimp only [f]; positivity
    have hb2_0 : (0 : ℚ) ≤ (15 / 13 : ℚ) * base q₂ := by
      have := hbase_one q₂; positivity
    have hm1 : f q₂ * ∏ p ∈ R, f p ≤ ((15 / 13 : ℚ) * base q₂) * ∏ p ∈ R, base p :=
      mul_le_mul hf_q₂ hR_le hR0 hb2_0
    have hm2 : f q₁ * (f q₂ * ∏ p ∈ R, f p) ≤
        ((6 / 5 : ℚ) * base q₁) * (((15 / 13 : ℚ) * base q₂) * ∏ p ∈ R, base p) :=
      mul_le_mul hf_q₁ hm1 (mul_nonneg (by dsimp only [f]; positivity) hR0)
        (by have := hbase_one q₁; positivity)
    rw [ef, eb]
    linarith
  let T₇ := T.filter (fun p => 7 ≤ p)
  have hT_sub : T ⊆ insert 3 (insert 5 T₇) := by
    intro p hpT
    obtain ⟨hpp, hp2, _, _⟩ := hTp p hpT
    by_cases hp7 : 7 ≤ p
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpT, hp7⟩))
    · have hp_ge2 := hpp.two_le
      interval_cases p
      · exact (hp2 rfl).elim
      · exact Finset.mem_insert_self 3 _
      · exfalso; norm_num at hpp
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 5 _)
      · exfalso; norm_num at hpp
  have hbase_bound : ∏ p ∈ T, base p ≤ 182 / 135 := by
    have hle1 : ∏ p ∈ T, base p ≤ ∏ p ∈ insert 3 (insert 5 T₇), base p :=
      Finset.prod_le_prod_of_subset_of_one_le hT_sub
        (fun p _ => ( zero_le_one.trans (hbase_one p))) (fun p _ _ => hbase_one p)
    have h3not : 3 ∉ insert 5 T₇ := by
      intro hm
      rcases Finset.mem_insert.mp hm with h35 | h37
      · norm_num at h35
      · have := (Finset.mem_filter.mp h37).2; omega
    have h5not : 5 ∉ T₇ := fun hm => by have := (Finset.mem_filter.mp hm).2; omega
    rw [Finset.prod_insert h3not, Finset.prod_insert h5not] at hle1
    have hT₇ : ∏ p ∈ T₇, base p ≤ 7 / 6 :=
      bound7 T₇ fun k hk => (Finset.mem_filter.mp hk).2
    have hb3 : base 3 = 10 / 9 := by dsimp only [base]; norm_num
    have hb5 : base 5 = 26 / 25 := by dsimp only [base]; norm_num
    rw [hb3, hb5] at hle1
    linarith
  have hkey : ∏ p ∈ T, f p ≤ 15 / 8 := by linarith
  have hfac : ∏ p ∈ T, (1 + (p : ℚ) ^ n.factorization p) =
      (∏ p ∈ T, f p) * ∏ p ∈ T, (p : ℚ) ^ n.factorization p := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hx : (p : ℚ) ^ n.factorization p ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (hTp p hp).1.ne_zero)
    dsimp only [f]
    rw [add_mul, one_mul, one_div, inv_mul_cancel₀ hx, add_comm]
  have hB0 : (0 : ℚ) ≤ ∏ p ∈ T, (p : ℚ) ^ n.factorization p :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hq' : (8 : ℚ) * ∏ p ∈ T, (1 + (p : ℚ) ^ n.factorization p) ≤
      15 * ∏ p ∈ T, (p : ℚ) ^ n.factorization p := by
    rw [hfac]
    linarith [mul_le_mul_of_nonneg_right hkey hB0]
  exact_mod_cast hq'
