import OMAStatements.S_oeis_a092097
import Mathlib

namespace OMA.P92097

open OMA.S_oeis_a092097

/-- An odd positive integer with `Ω(k) = s` is at least `3 ^ s`. -/
lemma three_pow_le (k : ℕ) (hk : k ≠ 0) (hodd : ¬ 2 ∣ k) :
    3 ^ ArithmeticFunction.cardFactors k ≤ k := by
  rw [ArithmeticFunction.cardFactors_apply]
  conv_rhs => rw [← Nat.prod_primeFactorsList hk]
  apply List.pow_card_le_prod
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactorsList hp
  have hpk := Nat.dvd_of_mem_primeFactorsList hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hodd hpk
  have := hpp.two_le
  omega

lemma omega_two_mul (k : ℕ) (hk : k ≠ 0) :
    ArithmeticFunction.cardFactors (2 * k) = ArithmeticFunction.cardFactors k + 1 := by
  rw [ArithmeticFunction.cardFactors_mul (by norm_num) hk,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]
  ring

/-- Doubling maps level `m` into level `m + 1`. -/
lemma double_mem (m n k : ℕ)
    (hk : k ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
      (fun k => ArithmeticFunction.cardFactors k + n = m)) :
    2 * k ∈ (Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 1 + 1))).filter
      (fun k => ArithmeticFunction.cardFactors k + n = m + 1) := by
  simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  have hp : 0 < 2 ^ m := by positivity
  have hk0 : k ≠ 0 := by omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [pow_succ]
    omega
  · rw [pow_succ]
    omega
  · rw [omega_two_mul k hk0]
    omega

/-- If level `m + 1` has no odd member, doubling is a bijection from level `m`. -/
lemma step (m n : ℕ)
    (hno : ∀ k : ℕ, k < 2 ^ (m + 1 + 1) → ¬ 2 ∣ k → k ≠ 0 →
      ArithmeticFunction.cardFactors k + n ≠ m + 1) :
    c (m + 1) n = c m n := by
  unfold c
  have e : (Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 1 + 1))).filter
        (fun k => ArithmeticFunction.cardFactors k + n = m + 1)
      = ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
          (fun k => ArithmeticFunction.cardFactors k + n = m)).image (fun k => 2 * k) := by
    ext x
    constructor
    · intro hx
      have hx' := hx
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx'
      obtain ⟨⟨h1, h2⟩, h3⟩ := hx'
      have hp : 0 < 2 ^ (m + 1) := by positivity
      have hx0 : x ≠ 0 := by omega
      have hev : 2 ∣ x := by
        by_contra hodd
        exact hno x h2 hodd hx0 h3
      obtain ⟨k, rfl⟩ := hev
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hx0
      rw [Finset.mem_image]
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [pow_succ] at h1
        omega
      · rw [pow_succ] at h2
        omega
      · rw [omega_two_mul k hk0] at h3
        omega
    · intro hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact double_mem m n k hk
  rw [e, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]

lemma cmp_le (a b : ℕ) (L : ℝ) (hL : Real.log 3 = L * Real.log 2) (h : (a : ℝ) * L ≤ b) :
    3 ^ a ≤ 2 ^ b := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log ((3 : ℝ) ^ a) ≤ Real.log ((2 : ℝ) ^ b) := by
    rw [Real.log_pow, Real.log_pow, hL]
    nlinarith
  have := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast this

lemma cmp_lt (a b : ℕ) (L : ℝ) (hL : Real.log 3 = L * Real.log 2) (h : (b : ℝ) < a * L) :
    2 ^ b < 3 ^ a := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log ((2 : ℝ) ^ b) < Real.log ((3 : ℝ) ^ a) := by
    rw [Real.log_pow, Real.log_pow, hL]
    nlinarith
  have := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast this

end OMA.P92097

open OMA.P92097 OMA.S_oeis_a092097 in
theorem OMA.solution : type_of% @OMA.S_oeis_a092097.main := by
  intro n M hM
  obtain ⟨t, ht⟩ : ∃ t, t = ⌊((n : ℝ) + 1) / (Real.logb 2 3 - 1)⌋₊ := ⟨_, rfl⟩
  rw [← ht] at hM
  set L := Real.logb 2 3 with hLdef
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 3 = L * Real.log 2 := by
    rw [hLdef, Real.logb, div_mul_cancel₀ _ hl2.ne']
  have hL1 : 1 < L := by
    rw [hLdef, Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  have hL0 : 0 < L - 1 := by linarith
  have hx0 : (0 : ℝ) ≤ ((n : ℝ) + 1) / (L - 1) := by positivity
  have ht1 : (t : ℝ) ≤ ((n : ℝ) + 1) / (L - 1) := by
    rw [ht]
    exact Nat.floor_le hx0
  have ht2 : ((n : ℝ) + 1) / (L - 1) < (t : ℝ) + 1 := by
    rw [ht]
    exact Nat.lt_floor_add_one _
  rw [le_div_iff₀ hL0] at ht1
  rw [div_lt_iff₀ hL0] at ht2
  -- 3 ^ t ≤ 2 ^ (t + n + 1), hence < by parity
  have F1' : 3 ^ t ≤ 2 ^ (t + n + 1) :=
    cmp_le t (t + n + 1) L hL (by push_cast; nlinarith)
  have hodd3 : 3 ^ t % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have hev2 : 2 ^ (t + n + 1) % 2 = 0 := by
    rw [pow_succ]
    simp
  have F1 : 3 ^ t < 2 ^ (t + n + 1) := by omega
  -- 2 ^ (t + n + 2) < 3 ^ (t + 1)
  have G : 2 ^ (t + n + 2) < 3 ^ (t + 1) :=
    cmp_lt (t + 1) (t + n + 2) L hL (by push_cast; nlinarith)
  have F2 : ∀ s, t + 1 ≤ s → 2 ^ (s + n + 1) < 3 ^ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => simpa [show t + 1 + n + 1 = t + n + 2 by ring] using G
    | succ s hs ih =>
      rw [show s + 1 + n + 1 = (s + n + 1) + 1 by ring, pow_succ, pow_succ]
      omega
  have hMt : M = t + n := hM
  -- level M + j for j ≥ 1 has no odd member
  have hstep : ∀ m, M ≤ m → c (m + 1) n = c m n := by
    intro m hm
    apply step
    intro k hk hodd hk0 hΩ
    have h3 := three_pow_le k hk0 hodd
    obtain ⟨s, hs⟩ : ∃ s, s = ArithmeticFunction.cardFactors k := ⟨_, rfl⟩
    rw [← hs] at h3 hΩ
    have h4 := F2 s (by omega)
    rw [show m + 1 + 1 = s + n + 1 by omega] at hk
    omega
  -- 2 ^ M < 3 ^ t ≤ ..., so 3 ^ t lies at level M
  have hlow : 2 ^ (t + n) < 3 ^ t := by
    rw [show t + n + 2 = (t + n) + 2 by ring, pow_add] at G
    rw [pow_succ] at G
    omega
  refine ⟨fun m hm => ?_, ?_⟩
  · induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [hstep m hm, ih]
  · have hM1 : 1 ≤ M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      have ht0 : t = 0 := by omega
      rw [ht0] at hlow
      simp at hlow
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    unfold c
    apply ne_of_lt
    have hsub : insert (3 ^ t) (((Finset.Ico (2 ^ M') (2 ^ (M' + 1))).filter
          (fun k => ArithmeticFunction.cardFactors k + n = M')).image (fun k => 2 * k)) ⊆
        (Finset.Ico (2 ^ (M' + 1)) (2 ^ (M' + 1 + 1))).filter
          (fun k => ArithmeticFunction.cardFactors k + n = M' + 1) := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [show M' + 1 = t + n by omega]
          omega
        · rw [show M' + 1 + 1 = t + n + 1 by omega]
          exact F1
        · rw [ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_three]
          omega
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        exact double_mem M' n k hk
    have hnot : 3 ^ t ∉ ((Finset.Ico (2 ^ M') (2 ^ (M' + 1))).filter
          (fun k => ArithmeticFunction.cardFactors k + n = M')).image (fun k => 2 * k) := by
      intro h
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      omega
    calc ((Finset.Ico (2 ^ M') (2 ^ (M' + 1))).filter
            (fun k => ArithmeticFunction.cardFactors k + n = M')).card
        = (((Finset.Ico (2 ^ M') (2 ^ (M' + 1))).filter
            (fun k => ArithmeticFunction.cardFactors k + n = M')).image (fun k => 2 * k)).card :=
          (Finset.card_image_of_injective _ (fun a b h => by simpa using h)).symm
      _ < (insert (3 ^ t) (((Finset.Ico (2 ^ M') (2 ^ (M' + 1))).filter
            (fun k => ArithmeticFunction.cardFactors k + n = M')).image (fun k => 2 * k))).card := by
          rw [Finset.card_insert_of_notMem hnot]
          omega
      _ ≤ _ := Finset.card_le_card hsub
