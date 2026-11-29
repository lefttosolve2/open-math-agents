import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R2.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R2.H2
-- Credit: @drdedge

/-!
# Ternary block subadditive reduction for k-AP-free subsets of ZMod p (k >= 5)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R1

open Real Finset

private lemma zmod_apk_free_lift_range {k p : ℕ} [NeZero p] (_hp : p.Prime) (hk : 2 ≤ k)
    (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ E.image ZMod.val := by
  rintro ⟨a, d, hdpos, hap⟩
  have had_mem : a + d ∈ E.image ZMod.val := by simpa using hap 1 (by omega)
  obtain ⟨u1, _, hu1⟩ := Finset.mem_image.mp had_mem
  have had_lt : a + d < p := hu1 ▸ ZMod.val_lt u1
  have hd_lt : d < p := by omega
  have hd_ne : (d : ZMod p) ≠ 0 := by
    intro h0
    have hdp : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
    have := Nat.le_of_dvd hdpos hdp
    omega
  refine hfree ⟨(a : ZMod p), (d : ZMod p), hd_ne, fun i hi => ?_⟩
  obtain ⟨u, huE, huval⟩ := Finset.mem_image.mp (hap i hi)
  have hcast : ((a + i * d : ℕ) : ZMod p) = u := by
    rw [← huval, ZMod.natCast_zmod_val]
  have heq : (a : ZMod p) + (i : ZMod p) * (d : ZMod p) = u := by
    simpa [Nat.cast_add, Nat.cast_mul] using hcast
  rwa [heq]

private lemma shift_apk_free {k b M : ℕ} {A : Finset ℕ}
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k →
      a + i * d ∈ (Finset.range M).filter (fun r => b * M + r ∈ A) := by
  rintro ⟨a, d, hd, hap⟩
  refine hfree ⟨b * M + a, d, hd, fun i hi => ?_⟩
  have hm := (Finset.mem_filter.mp (hap i hi)).2
  have heq : b * M + a + i * d = b * M + (a + i * d) := by ring
  rwa [heq]

def H1 : Prop :=
  ∀ k N m : ℕ, 2 ≤ k → 1 ≤ m → ∀ A : Finset ℕ, A ⊆ Finset.range N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A) →
    ∃ B : Finset ℕ, B ⊆ Finset.range (3 ^ m) ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ B) ∧
      A.card ≤ ((N + 3 ^ m - 1) / 3 ^ m) * B.card

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 1 ≤ m → ∀ B : Finset ℕ, B ⊆ Finset.range (3 ^ m) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ B) →
      (B.card : ℝ) ≤ C * (3 : ℝ) ^ m / Real.exp (c * (m : ℝ) ^ ε)

theorem prove_H1 : H1 := by
  intro k N m _ _ A hA hfree
  by_cases hA0 : A.card = 0
  · refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · rintro ⟨a, d, _, hap⟩
      simpa using hap 0 (by omega)
    · simp [hA0]
  have hApos : 0 < A.card := Nat.pos_of_ne_zero hA0
  have hAN : A.card ≤ N := (Finset.card_le_card hA).trans (by simp)
  have hNpos : 0 < N := lt_of_lt_of_le hApos hAN
  let M : ℕ := 3 ^ m
  have hMpos : 0 < M := by dsimp [M]; positivity
  let q : ℕ := (N + M - 1) / M
  have hqpos : 0 < q := by
    dsimp [q]
    exact Nat.div_pos (by omega) hMpos
  have hNq : N ≤ q * M := by
    have hlt : N < (q + 1) * M := by
      have := Nat.lt_mul_div_succ (N + M - 1) hMpos
      dsimp [q]
      rw [Nat.mul_comm] at this
      omega
    have hmod := Nat.div_add_mod (N + M - 1) M
    change M * q + (N + M - 1) % M = N + M - 1 at hmod
    rw [Nat.mul_comm] at hmod
    have hmlt : (N + M - 1) % M < M := Nat.mod_lt _ hMpos
    omega
  let block : ℕ → Finset ℕ := fun b => (Finset.range M).filter (fun r => b * M + r ∈ A)
  have hcov : A ⊆ (Finset.range q).biUnion (fun b => (block b).image (fun r => b * M + r)) := by
    intro x hx
    have hxN : x < N := Finset.mem_range.mp (hA hx)
    have hxM : x < q * M := hxN.trans_le hNq
    have hdiv_lt : x / M < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hxM)
    refine Finset.mem_biUnion.mpr ⟨x / M, Finset.mem_range.mpr hdiv_lt, ?_⟩
    refine Finset.mem_image.mpr ⟨x % M, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hMpos), ?_⟩
      rwa [show x / M * M + x % M = x by rw [mul_comm]; exact Nat.div_add_mod x M]
    · rw [mul_comm]
      exact Nat.div_add_mod x M
  have hsum_le : A.card ≤ ∑ b ∈ Finset.range q, (block b).card := by
    calc A.card ≤ ((Finset.range q).biUnion (fun b => (block b).image (fun r => b * M + r))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ b ∈ Finset.range q, ((block b).image (fun r => b * M + r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ b ∈ Finset.range q, (block b).card := by
          refine Finset.sum_le_sum fun b _ => Finset.card_image_le
  obtain ⟨bmax, _, hbmax⟩ :=
    Finset.exists_max_image (Finset.range q) (fun b => (block b).card)
      (Finset.nonempty_range_iff.mpr hqpos.ne')
  have hAqb : A.card ≤ q * (block bmax).card := by
    calc A.card ≤ ∑ b ∈ Finset.range q, (block b).card := hsum_le
      _ ≤ ∑ _b ∈ Finset.range q, (block bmax).card := Finset.sum_le_sum hbmax
      _ = q * (block bmax).card := by simp
  refine ⟨block bmax, Finset.filter_subset _ _, shift_apk_free (b := bmax) (M := M) hfree, hAqb⟩

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2.H2 := by
  intro hsub htern k hk
  obtain ⟨C, c, ε, hC, hc, hε, hbd⟩ := htern k hk
  have hlog3pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  let c' : ℝ := c / (2 * Real.log 3) ^ ε
  have hc' : 0 < c' := by dsimp [c']; positivity
  let C' : ℝ := max (3 * C) (2 * Real.exp (c' * Real.log 2 ^ ε))
  have hC'pos : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C', c', ε, hC'pos, hc', hε, ?_⟩
  intro p hp E hEfree
  have : NeZero p := ⟨hp.ne_zero⟩
  have hexp_pos : 0 < Real.exp (c' * Real.log (p : ℝ) ^ ε) := Real.exp_pos _
  rw [le_div_iff₀ hexp_pos]
  by_cases hp3 : 3 ≤ p
  · let A : Finset ℕ := E.image ZMod.val
    have hAsub : A ⊆ Finset.range p := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (ZMod.val_lt u)
    have hAcard : A.card = E.card := Finset.card_image_of_injective E (ZMod.val_injective p)
    have hAfree := zmod_apk_free_lift_range hp (by omega) E hEfree
    let m : ℕ := Nat.log 3 p
    have hmpos : 1 ≤ m := Nat.le_log_of_pow_le (by omega) (by simpa using hp3)
    have hpow_le : 3 ^ m ≤ p := Nat.pow_log_le_self 3 hp.ne_zero
    have hlt_succ : p < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) p
    have hq3 : (p + 3 ^ m - 1) / 3 ^ m ≤ 3 := by
      have hMpos : 0 < 3 ^ m := by positivity
      have hlt4 : p + 3 ^ m - 1 < 4 * 3 ^ m := by
        rw [pow_succ'] at hlt_succ
        omega
      have hlt_div : (p + 3 ^ m - 1) / 3 ^ m < 4 := by
        apply Nat.div_lt_of_lt_mul
        linarith
      omega
    obtain ⟨B, hBsub, hBfree, hAB⟩ := hsub k p m (by omega) hmpos A hAsub hAfree
    have hBbd := hbd m hmpos B hBsub hBfree
    have hexpm_pos : 0 < Real.exp (c * (m : ℝ) ^ ε) := Real.exp_pos _
    have hBmul : (B.card : ℝ) * Real.exp (c * (m : ℝ) ^ ε) ≤ C * (3 : ℝ) ^ m :=
      (le_div_iff₀ hexpm_pos).mp hBbd
    have hlog_le : Real.log (p : ℝ) ≤ 2 * Real.log 3 * (m : ℝ) := by
      have hp_le_pow : (p : ℝ) ≤ (3 : ℝ) ^ (2 * m) := by
        have hnat : p ≤ 3 ^ (2 * m) := by
          have h1 : m + 1 ≤ 2 * m := by omega
          exact hlt_succ.le.trans (Nat.pow_le_pow_right (by omega) h1)
        exact_mod_cast hnat
      have hl1 : Real.log (p : ℝ) ≤ Real.log ((3 : ℝ) ^ (2 * m)) :=
        Real.log_le_log (by exact_mod_cast hp.pos) hp_le_pow
      rw [Real.log_pow] at hl1
      push_cast at hl1
      linarith
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hpow_eps : Real.log (p : ℝ) ^ ε ≤ (2 * Real.log 3 * (m : ℝ)) ^ ε :=
      Real.rpow_le_rpow (Real.log_nonneg hp1) hlog_le hε.le
    have hmul_eps : c' * Real.log (p : ℝ) ^ ε ≤ c * (m : ℝ) ^ ε := by
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg m)] at hpow_eps
      have hcancel : c' * ((2 * Real.log 3) ^ ε * (m : ℝ) ^ ε) = c * (m : ℝ) ^ ε := by
        dsimp [c']
        have hnz : (2 * Real.log 3) ^ ε ≠ 0 := (Real.rpow_pos_of_pos (by positivity) ε).ne'
        field_simp
      calc c' * Real.log (p : ℝ) ^ ε
          ≤ c' * ((2 * Real.log 3) ^ ε * (m : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left hpow_eps hc'.le
        _ = c * (m : ℝ) ^ ε := hcancel
    have hexp_le : Real.exp (c' * Real.log (p : ℝ) ^ ε) ≤ Real.exp (c * (m : ℝ) ^ ε) :=
      Real.exp_le_exp.mpr hmul_eps
    have hEcardR : (E.card : ℝ) ≤ 3 * (B.card : ℝ) := by
      have h1 : E.card ≤ 3 * B.card := by
        rw [← hAcard]
        exact hAB.trans (Nat.mul_le_mul_right B.card hq3)
      exact_mod_cast h1
    have h3mp : (3 : ℝ) ^ m ≤ (p : ℝ) := by exact_mod_cast hpow_le
    have h3C : 3 * C ≤ C' := le_max_left _ _
    calc (E.card : ℝ) * Real.exp (c' * Real.log (p : ℝ) ^ ε)
        ≤ (3 * (B.card : ℝ)) * Real.exp (c * (m : ℝ) ^ ε) :=
          mul_le_mul hEcardR hexp_le hexp_pos.le (by positivity)
      _ = 3 * ((B.card : ℝ) * Real.exp (c * (m : ℝ) ^ ε)) := by ring
      _ ≤ 3 * (C * (3 : ℝ) ^ m) := mul_le_mul_of_nonneg_left hBmul (by positivity)
      _ = (3 * C) * (3 : ℝ) ^ m := by ring
      _ ≤ C' * (p : ℝ) := mul_le_mul h3C h3mp (by positivity) (le_of_lt hC'pos)
  · have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2
    have hEp : (E.card : ℝ) ≤ 2 := by
      exact_mod_cast (E.card_le_univ.trans_eq (ZMod.card 2))
    have hC2 : 2 * Real.exp (c' * Real.log 2 ^ ε) ≤ C' := le_max_right _ _
    calc (E.card : ℝ) * Real.exp (c' * Real.log ((2 : ℕ) : ℝ) ^ ε)
        ≤ 2 * Real.exp (c' * Real.log 2 ^ ε) := by
          simpa using mul_le_mul_of_nonneg_right hEp hexp_pos.le
      _ ≤ C' := hC2
      _ ≤ C' * ((2 : ℕ) : ℝ) := by
          have h12 : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) := by norm_num
          simpa using mul_le_mul_of_nonneg_left h12 hC'pos.le

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R1
