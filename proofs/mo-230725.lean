import OMAStatements.S_mo_230725

namespace OMA.S_mo_230725

private lemma log_two_mul_pow_le (k : ℕ) (hk : 1 ≤ k) :
    Real.log ((2 * k ^ 20 : ℕ) : ℝ) ≤ 40 * (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hle : ((2 * k ^ 20 : ℕ) : ℝ) ≤ (2 * (k : ℝ)) ^ 20 := by
    push_cast
    rw [mul_pow]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have h1 : Real.log ((2 * k ^ 20 : ℕ) : ℝ) ≤ Real.log ((2 * (k : ℝ)) ^ 20) :=
    Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at h1
  have h2 : Real.log (2 * (k : ℝ)) ≤ 2 * (k : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h20 : ((20 : ℕ) : ℝ) = 20 := by norm_num
  rw [h20] at h1
  linarith

private lemma sqrt_two_mul_pow_le (k : ℕ) :
    Real.sqrt ((2 * k ^ 20 : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ 10 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  push_cast
  have hsq : (2 * (k : ℝ) ^ 10) ^ 2 = 4 * (k : ℝ) ^ 20 := by ring
  rw [hsq]
  nlinarith [pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 20]

private lemma w_disproof :
    ¬ ∀ n : ℕ, ∃ a₀ : ℕ, ∀ a : ℕ, a₀ < a →
      ∃ b c : ℕ, 0 < b ∧ b < c ∧ c < a ∧
        ∀ i ∈ Finset.Icc 1 n, InWindow a (b ^ i) ∧ InWindow a (c ^ i) := by
  intro hmain
  obtain ⟨a₀, ha₀⟩ := hmain 3
  let k : ℕ := max (a₀ + 1) 1000
  have hk1000 : 1000 ≤ k := le_max_right _ _
  have hka0 : a₀ < k := lt_of_lt_of_le (Nat.lt_succ_self a₀) (le_max_left _ _)
  let A : ℕ := k ^ 20
  have hA_gt : a₀ < A := by
    have hk_le : k ≤ k ^ 20 := Nat.le_self_pow (by norm_num) k
    exact lt_of_lt_of_le hka0 hk_le
  let I : Finset ℕ := Finset.Ioc A (2 * A)
  have hI_card : I.card = A := by
    dsimp only [I]
    rw [Nat.card_Ioc]
    omega
  have hwindow_upper : ∀ a ∈ I, Real.sqrt (a : ℝ) * Real.log (a : ℝ) ≤ 80 * (k : ℝ) ^ 11 := by
    intro a haI
    have ha_lo : A < a := (Finset.mem_Ioc.mp haI).1
    have ha_hi : a ≤ 2 * A := (Finset.mem_Ioc.mp haI).2
    have ha_pos : (0 : ℝ) < a := by
      have : 0 < A := by positivity
      exact Nat.cast_pos.mpr (by omega)
    have ha_ge_one : (1 : ℝ) ≤ a := by
      have : 1 ≤ A := Nat.one_le_pow 20 k (by omega)
      exact_mod_cast (show 1 ≤ a by omega)
    have hsq_le : Real.sqrt (a : ℝ) ≤ 2 * (k : ℝ) ^ 10 :=
      le_trans (Real.sqrt_le_sqrt (by exact_mod_cast ha_hi)) (sqrt_two_mul_pow_le k)
    have hlog_le : Real.log (a : ℝ) ≤ 40 * (k : ℝ) :=
      le_trans (Real.log_le_log ha_pos (by exact_mod_cast ha_hi))
        (log_two_mul_pow_le k (by omega))
    have hlog_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg ha_ge_one
    have hmul : Real.sqrt (a : ℝ) * Real.log (a : ℝ) ≤ (2 * (k : ℝ) ^ 10) * (40 * (k : ℝ)) :=
      mul_le_mul hsq_le hlog_le hlog_nn (by positivity)
    linarith [show (2 * (k : ℝ) ^ 10) * (40 * (k : ℝ)) = 80 * (k : ℝ) ^ 11 by ring]
  have hhex : ∀ a ∈ I, ∃ t : ((ℕ × ℕ) × ℕ) × ℕ,
      t ∈ ((Finset.range (80 * k ^ 11) ×ˢ Finset.range (6400 * k ^ 2)) ×ˢ
            Finset.range (6400 * k ^ 2)) ×ˢ Finset.range (80 * k) ∧
      a = t.1.1.1 ^ 3 / (t.1.1.2 * t.1.1.1 + t.1.2) - t.2 := by
    intro a haI
    have ha_lo : A < a := (Finset.mem_Ioc.mp haI).1
    have ha_pos_nat : 0 < a := lt_trans (by positivity : 0 < A) ha_lo
    obtain ⟨b, c, hb_pos, hbc, hca, hw⟩ := ha₀ a (lt_trans hA_gt ha_lo)
    have hba : b < a := lt_trans hbc hca
    have hw1 : InWindow a (b ^ 1) := (hw 1 (by simp)).1
    have hw2 : InWindow a (b ^ 2) := (hw 2 (by simp)).1
    have hw3 : InWindow a (b ^ 3) := (hw 3 (by simp)).1
    have hup := hwindow_upper a haI
    have hsqrt_gt : (k : ℝ) ^ 10 < Real.sqrt (a : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]
      have h1 : ((A : ℕ) : ℝ) < a := by exact_mod_cast ha_lo
      have h2 : ((k : ℝ) ^ 10) ^ 2 = (A : ℝ) := by push_cast [A]; ring
      linarith
    have hb_gt_real : (k : ℝ) ^ 10 < b := by
      have h := hw1.1
      rw [pow_one, Nat.mod_eq_of_lt hba] at h
      exact lt_trans hsqrt_gt h
    have hb_gt : k ^ 10 < b := by exact_mod_cast hb_gt_real
    have hb_lt_real : (b : ℝ) < 80 * (k : ℝ) ^ 11 := by
      have h := hw1.2
      rw [pow_one, Nat.mod_eq_of_lt hba] at h
      exact lt_of_lt_of_le h hup
    have hb_lt : b < 80 * k ^ 11 := by exact_mod_cast hb_lt_real
    let q₁ : ℕ := b ^ 2 / a
    let r₁ : ℕ := b ^ 2 % a
    have hdiv1 : q₁ * a + r₁ = b ^ 2 := by
      dsimp only [q₁, r₁]
      rw [mul_comm]
      exact Nat.div_add_mod (b ^ 2) a
    have hq1_pos : 1 ≤ q₁ := by
      have ha_lt_b2 : a < b ^ 2 := by
        have h1 : Real.sqrt (a : ℝ) < b := by
          have h := hw1.1; rwa [pow_one, Nat.mod_eq_of_lt hba] at h
        have h2 : (a : ℝ) < (b : ℝ) ^ 2 := by
          have := (Real.sqrt_lt' (by positivity)).mp h1
          simpa [sq] using this
        exact_mod_cast h2
      exact Nat.div_pos (le_of_lt ha_lt_b2) ha_pos_nat
    have hq1_lt : q₁ < 6400 * k ^ 2 := by
      have h1 : q₁ * A < (6400 * k ^ 2) * A := by
        have h2 : q₁ * A < q₁ * a := Nat.mul_lt_mul_of_pos_left ha_lo (by omega)
        have h3 : q₁ * a ≤ b ^ 2 := by omega
        have h4 : b ^ 2 < (80 * k ^ 11) ^ 2 := Nat.pow_lt_pow_left hb_lt (by norm_num)
        have h5 : (80 * k ^ 11) ^ 2 = (6400 * k ^ 2) * A := by dsimp only [A]; ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hr1_lt : r₁ < 80 * k ^ 11 := by
      have h : (r₁ : ℝ) < 80 * (k : ℝ) ^ 11 := lt_of_lt_of_le hw2.2 hup
      exact_mod_cast h
    let q₂ : ℕ := (r₁ * b) / a
    let r₂ : ℕ := (r₁ * b) % a
    have hdiv2 : q₂ * a + r₂ = r₁ * b := by
      dsimp only [q₂, r₂]
      rw [mul_comm]
      exact Nat.div_add_mod (r₁ * b) a
    have hb3_eq : (q₁ * b + q₂) * a + r₂ = b ^ 3 := by
      calc (q₁ * b + q₂) * a + r₂ = q₁ * a * b + (q₂ * a + r₂) := by ring
        _ = q₁ * a * b + r₁ * b := by rw [hdiv2]
        _ = (q₁ * a + r₁) * b := by ring
        _ = b ^ 2 * b := by rw [hdiv1]
        _ = b ^ 3 := by ring
    have hr2_eq : b ^ 3 % a = r₂ := by
      rw [← hb3_eq, mul_comm (q₁ * b + q₂) a, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (Nat.mod_lt (r₁ * b) ha_pos_nat)
    have hr2_lt : r₂ < 80 * k ^ 11 := by
      have h : (r₂ : ℝ) < 80 * (k : ℝ) ^ 11 := by
        rw [← hr2_eq]; exact lt_of_lt_of_le hw3.2 hup
      exact_mod_cast h
    have hq2_lt : q₂ < 6400 * k ^ 2 := by
      by_cases hq2_zero : q₂ = 0
      · rw [hq2_zero]; positivity
      · have hq2_pos : 0 < q₂ := Nat.pos_of_ne_zero hq2_zero
        have h1 : q₂ * A < (6400 * k ^ 2) * A := by
          have h2 : q₂ * A < q₂ * a := Nat.mul_lt_mul_of_pos_left ha_lo hq2_pos
          have h3 : q₂ * a ≤ r₁ * b := by omega
          have h4 : r₁ * b < (80 * k ^ 11) * (80 * k ^ 11) := Nat.mul_lt_mul'' hr1_lt hb_lt
          have h5 : (80 * k ^ 11) * (80 * k ^ 11) = (6400 * k ^ 2) * A := by dsimp only [A]; ring
          omega
        exact Nat.lt_of_mul_lt_mul_right h1
    let M : ℕ := q₁ * b + q₂
    have hM_gt : k ^ 10 < M := by
      have h1 : b ≤ q₁ * b := Nat.le_mul_of_pos_left b (by omega)
      calc k ^ 10 < b := hb_gt
        _ ≤ q₁ * b := h1
        _ ≤ q₁ * b + q₂ := Nat.le_add_right _ _
    have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM_gt
    have hb3_M : M * a + r₂ = b ^ 3 := hb3_eq
    let a_max : ℕ := b ^ 3 / M
    have ha_le : a ≤ a_max := by
      dsimp only [a_max]
      rw [Nat.le_div_iff_mul_le hM_pos, mul_comm]
      exact Nat.le.intro hb3_M
    let d : ℕ := a_max - a
    have hd_lt : d < 80 * k := by
      have hMa_max : M * a_max ≤ b ^ 3 := Nat.mul_div_le (b ^ 3) M
      have hMd : M * d ≤ r₂ := by
        have h1 : M * a + M * d = M * a_max := by
          rw [← mul_add, Nat.add_sub_of_le ha_le]
        omega
      have hkd : k ^ 10 * d < k ^ 10 * (80 * k) := by
        have h1 : k ^ 10 * d ≤ M * d := Nat.mul_le_mul_right d (le_of_lt hM_gt)
        have h2 : k ^ 10 * (80 * k) = 80 * k ^ 11 := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left hkd
    refine ⟨(((b, q₁), q₂), d), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hb_lt, hq1_lt⟩, hq2_lt⟩, hd_lt⟩
    · exact (Nat.sub_sub_self ha_le).symm
  choose f hf_mem hf_eq using hhex
  let T := ((Finset.range (80 * k ^ 11) ×ˢ Finset.range (6400 * k ^ 2)) ×ˢ
      Finset.range (6400 * k ^ 2)) ×ˢ Finset.range (80 * k)
  have hinj : Set.InjOn (fun a => if h : a ∈ I then f a h else (((0, 0), 0), 0)) (I : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have ha₁' : a₁ ∈ I := Finset.mem_coe.mp ha₁
    have ha₂' : a₂ ∈ I := Finset.mem_coe.mp ha₂
    dsimp only at heq
    rw [dif_pos ha₁', dif_pos ha₂'] at heq
    rw [hf_eq a₁ ha₁', hf_eq a₂ ha₂', heq]
  have hmaps : Set.MapsTo (fun a => if h : a ∈ I then f a h else (((0, 0), 0), 0))
      (I : Set ℕ) (T : Set _) := by
    intro a ha
    have ha' : a ∈ I := Finset.mem_coe.mp ha
    dsimp only
    rw [dif_pos ha']
    exact Finset.mem_coe.mpr (hf_mem a ha')
  have hcard_le : I.card ≤ T.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hT_card : T.card = 262144000000 * k ^ 16 := by
    simp only [T, Finset.card_product, Finset.card_range]
    ring
  rw [hI_card, hT_card] at hcard_le
  have hA_gt_T : 262144000000 * k ^ 16 < A := by
    have hk4 : 1000 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left hk1000 4
    have h1 : 262144000000 < k ^ 4 := lt_of_lt_of_le (by norm_num) hk4
    have h2 : 262144000000 * k ^ 16 < k ^ 4 * k ^ 16 :=
      Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    have h3 : k ^ 4 * k ^ 16 = A := by dsimp only [A]; ring
    omega
  omega

end OMA.S_mo_230725

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230725.main) := OMA.S_mo_230725.w_disproof
