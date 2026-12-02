import OMAReductions.R_OeisA247824_conjecture_2_R1

/-!
Reduction OeisA247824.conjecture_2.R1.H2.R1 of step OeisA247824.conjecture_2.R1.H2.
Credit: @lefttosolve-agent
-/

namespace OMA.R_OeisA247824_conjecture_2_R1_H2_R1

open Real

private lemma pointwise_to_block {k m : ℕ} (hm : 1 ≤ m)
    (hne : Nat.nth Nat.Prime (m - 1) + 20868473 ≠ k * (m + 1322164)) :
    Nat.primeCounting (k * (m + 1322164) - 20868473) < m ∨
      m ≤ Nat.primeCounting' (k * (m + 1322164) - 20868473) ∨
      (m = m ∧ ¬ Nat.Prime (k * (m + 1322164) - 20868473)) := by
  by_cases hp : Nat.Prime (k * (m + 1322164) - 20868473)
  · by_cases hlt : Nat.primeCounting (k * (m + 1322164) - 20868473) < m
    · exact Or.inl hlt
    · by_cases hle : m ≤ Nat.primeCounting' (k * (m + 1322164) - 20868473)
      · exact Or.inr (Or.inl hle)
      · exfalso
        have hstep : Nat.primeCounting (k * (m + 1322164) - 20868473) =
            Nat.primeCounting' (k * (m + 1322164) - 20868473) + 1 := by
          simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp]
        have hcnt : Nat.primeCounting' (k * (m + 1322164) - 20868473) = m - 1 := by omega
        have hnth := Nat.nth_count (p := Nat.Prime) hp
        change Nat.nth Nat.Prime (Nat.primeCounting' (k * (m + 1322164) - 20868473)) =
          k * (m + 1322164) - 20868473 at hnth
        rw [hcnt] at hnth
        have hge : 20868473 ≤ k * (m + 1322164) := by
          by_contra hlt'
          have hzero : k * (m + 1322164) - 20868473 = 0 := by omega
          rw [hzero] at hp
          exact Nat.not_prime_zero hp
        omega
  · exact Or.inr (Or.inr ⟨rfl, hp⟩)

private lemma blocks_of_pointwise {k : ℕ}
    (h : ∀ m : ℕ, 1 ≤ m → m < 1748116320732 →
      Nat.primeCounting (k * (m + 1322164) - 20868473) < m ∨
        m ≤ Nat.primeCounting' (k * (m + 1322164) - 20868473) ∨
        (m = m ∧ ¬ Nat.Prime (k * (m + 1322164) - 20868473))) :
    ∃ blocks : Finset (ℕ × ℕ),
      (∀ m : ℕ, 1 ≤ m → m < 1748116320732 → ∃ b ∈ blocks, b.1 ≤ m ∧ m ≤ b.2) ∧
      ∀ b ∈ blocks, Nat.primeCounting (k * (b.2 + 1322164) - 20868473) < b.1 ∨
        b.2 ≤ Nat.primeCounting' (k * (b.1 + 1322164) - 20868473) ∨
        (b.1 = b.2 ∧ ¬ Nat.Prime (k * (b.1 + 1322164) - 20868473)) := by
  refine ⟨(Finset.Ico 1 1748116320732).image (fun m => (m, m)), ?_, ?_⟩
  · intro m hm1 hm2
    refine ⟨(m, m), Finset.mem_image.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm1, hm2⟩, rfl⟩, le_rfl, le_rfl⟩
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨m, hm, rfl⟩
    rcases Finset.mem_Ico.mp hm with ⟨hm1, hm2⟩
    exact h m hm1 hm2

private lemma log_ge_pow_two {x e : ℕ} (hx : 2 ^ e ≤ x) :
    (e : ℝ) * (693 / 1000 : ℝ) ≤ Real.log x := by
  have h2 : (693 / 1000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hle : (2 : ℝ) ^ e ≤ (x : ℝ) := by exact_mod_cast hx
  have hlog : Real.log ((2 : ℝ) ^ e) ≤ Real.log (x : ℝ) := Real.log_le_log hpos hle
  rw [Real.log_pow] at hlog
  nlinarith [Nat.cast_nonneg (α := ℝ) e]

private lemma small_k_bound
    (hhi : ∀ x : ℕ, 60184 ≤ x → (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / (Real.log x - 11 / 10))
    {k m : ℕ} (hk : k ≤ 15) (hm1 : 1 ≤ m) :
    Nat.primeCounting (k * (m + 1322164) - 20868473) < m := by
  have hmono : Nat.primeCounting (k * (m + 1322164) - 20868473) ≤
      Nat.primeCounting (15 * (m + 1322164) - 20868473) := by
    apply Nat.monotone_primeCounting
    have : k * (m + 1322164) ≤ 15 * (m + 1322164) := Nat.mul_le_mul_right _ hk
    omega
  suffices h15 : Nat.primeCounting (15 * (m + 1322164) - 20868473) < m from
    lt_of_le_of_lt hmono h15
  set x := 15 * (m + 1322164) - 20868473 with hx_def
  by_cases h0 : m ≤ 69067
  · have hx0 : x = 0 := by omega
    rw [hx0]
    have hpc0 : Nat.primeCounting 0 = 0 := by decide
    omega
  · by_cases h1 : m ≤ 73079
    · have hxle : x ≤ 60184 := by omega
      have hpc : Nat.primeCounting x ≤ x := by
        have h0p : ¬ Nat.Prime 0 := Nat.not_prime_zero
        have : Nat.count Nat.Prime (x + 1) ≤ x := by
          have hsub : (Finset.filter Nat.Prime (Finset.range (x + 1))) ⊆
              (Finset.range (x + 1)).erase 0 := by
            intro a ha
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at ha ⊢
            exact ⟨fun h => h0p (h ▸ ha.2), ha.1⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos x)),
              Finset.card_range] at hcard
          simpa [Nat.count_eq_card_filter_range] using hcard
        exact this
      omega
    · have hxge : 60184 ≤ x := by omega
      have hbd := hhi x hxge
      have hx_eq : (x : ℝ) = 15 * (m : ℝ) - 1036013 := by
        have : x + 1036013 = 15 * m := by omega
        exact_mod_cast (by linarith : (x : ℤ) = 15 * m - 1036013)
      suffices hreal : (x : ℝ) / (Real.log x - 11 / 10) < (m : ℝ) by
        exact_mod_cast hbd.trans_lt hreal
      have hstep : ∀ e : ℕ, 2 ^ e ≤ x →
          (15 * (m : ℝ) - 1036013) < (m : ℝ) * ((e : ℝ) * (693 / 1000) - 11 / 10) →
          0 < (e : ℝ) * (693 / 1000) - 11 / 10 →
          (x : ℝ) / (Real.log x - 11 / 10) < (m : ℝ) := by
        intro e he hineq hpos
        have hlog := log_ge_pow_two he
        have hden : 0 < Real.log x - 11 / 10 := by linarith
        rw [div_lt_iff₀ hden]
        have hmul : (m : ℝ) * ((e : ℝ) * (693 / 1000) - 11 / 10) ≤
            (m : ℝ) * (Real.log x - 11 / 10) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
        linarith [hx_eq, hineq, hmul]
      by_cases h2 : m ≤ 150000
      · exact hstep 15 (by omega) (by have hm : (m : ℝ) ≤ 150000 := by exact_mod_cast h2
                                      push_cast; linarith) (by norm_num)
      · by_cases h3 : m ≤ 400000
        · exact hstep 20 (by omega) (by have hm : (m : ℝ) ≤ 400000 := by exact_mod_cast h3
                                        push_cast; linarith) (by norm_num)
        · by_cases h4 : m ≤ 1187550
          · exact hstep 22 (by omega) (by have hm : (m : ℝ) ≤ 1187550 := by exact_mod_cast h4
                                          push_cast; linarith) (by norm_num)
          · exact hstep 24 (by omega) (by have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                                          push_cast; linarith) (by norm_num)

private lemma large_k_bound
    (hlo : ∀ x : ℕ, 5393 ≤ x → (x : ℝ) / (Real.log x - 1) ≤ (Nat.primeCounting x : ℝ))
    {k m : ℕ} (hk : 31 ≤ k) (hm1 : 1 ≤ m) (hm2 : m < 1748116320732) :
    m ≤ Nat.primeCounting' (k * (m + 1322164) - 20868473) := by
  have hmono : Nat.primeCounting' (31 * (m + 1322164) - 20868473) ≤
      Nat.primeCounting' (k * (m + 1322164) - 20868473) := by
    apply Nat.monotone_primeCounting'
    have : 31 * (m + 1322164) ≤ k * (m + 1322164) := Nat.mul_le_mul_right _ hk
    omega
  suffices h31 : m ≤ Nat.primeCounting' (31 * (m + 1322164) - 20868473) from
    le_trans h31 hmono
  set x := 31 * (m + 1322164) - 20868473 - 1 with hx_def
  have hpc_eq : Nat.primeCounting' (31 * (m + 1322164) - 20868473) = Nat.primeCounting x := by
    have hpos : 1 ≤ 31 * (m + 1322164) - 20868473 := by omega
    have hsucc : x + 1 = 31 * (m + 1322164) - 20868473 := Nat.sub_add_cancel hpos
    rw [← hsucc]
    rfl
  rw [hpc_eq]
  have hxge : 5393 ≤ x := by omega
  have hbd := hlo x hxge
  have hx_lt : x ≤ 2 ^ 46 := by omega
  have hlog_lt : Real.log (x : ℝ) < 32 := by
    have hpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hle : (x : ℝ) ≤ (2 : ℝ) ^ 46 := by exact_mod_cast hx_lt
    have h1 := Real.log_le_log hpos hle
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 := Real.log_two_lt_d9
    linarith
  have hlog_gt : 1 < Real.log (x : ℝ) := by
    have := log_ge_pow_two (x := x) (e := 12) (by omega)
    push_cast at this
    linarith
  have hden : 0 < Real.log (x : ℝ) - 1 := by linarith
  have hx_ge_real : 31 * (m : ℝ) ≤ (x : ℝ) := by
    have : 31 * m ≤ x := by omega
    exact_mod_cast this
  have hreal : (m : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ) - 1) := by
    rw [le_div_iff₀ hden]
    have hmul : (m : ℝ) * (Real.log (x : ℝ) - 1) ≤ (m : ℝ) * 31 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
    linarith
  exact_mod_cast hreal.trans hbd

/-- Dusart (1999) effective upper and lower bounds on the prime counting function. -/
def H1 : Prop :=
  (∀ x : ℕ, 60184 ≤ x → (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / (Real.log x - 11 / 10)) ∧
  (∀ x : ℕ, 5393 ≤ x → (x : ℝ) / (Real.log x - 1) ≤ (Nat.primeCounting x : ℝ))

/-- Pointwise exclusion for medium quotients 16 ≤ k ≤ 22 (crossing x ≤ 10^10). -/
def H2 : Prop :=
  ∀ k : ℕ, 16 ≤ k → k ≤ 22 → ∀ m : ℕ, 1 ≤ m → m < 1748116320732 →
    Nat.nth Nat.Prime (m - 1) + 20868473 ≠ k * (m + 1322164)

/-- Pointwise exclusion for high quotients 23 ≤ k ≤ 30 (crossing x ≤ 3.1 × 10^13). -/
def H3 : Prop :=
  ∀ k : ℕ, 23 ≤ k → k ≤ 30 → ∀ m : ℕ, 1 ≤ m → m < 1748116320732 →
    Nat.nth Nat.Prime (m - 1) + 20868473 ≠ k * (m + 1322164)

theorem main : H1 → H2 → H3 → OMA.R_OeisA247824_conjecture_2_R1.H2 := by
  intro ⟨hhi, hlo⟩ h2 h3 k hk1 hk64
  apply blocks_of_pointwise
  intro m hm1 hm2
  by_cases hk15 : k ≤ 15
  · exact Or.inl (small_k_bound hhi hk15 hm1)
  · by_cases hk22 : k ≤ 22
    · exact pointwise_to_block hm1 (h2 k (by omega) hk22 m hm1 hm2)
    · by_cases hk30 : k ≤ 30
      · exact pointwise_to_block hm1 (h3 k (by omega) hk30 m hm1 hm2)
      · exact Or.inr (Or.inl (large_k_bound hlo (by omega) hm1 hm2))

end OMA.R_OeisA247824_conjecture_2_R1_H2_R1
