import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R1
import Mathlib

open Finset

private lemma div_mod_pow_eq {q r j m : ℕ} (hq : 0 < q) (hj : j < r) :
    (m % q ^ r) / q ^ j % q = m / q ^ j % q := by
  have hqr : q ^ r = q ^ j * (q ^ (r - j - 1) * q) := by
    have hsum : j + ((r - j - 1) + 1) = r := by omega
    conv_lhs => rw [← hsum, pow_add, pow_succ]
  have hdiv : m / q ^ j = (m / q ^ r) * (q ^ (r - j - 1) * q) + (m % q ^ r) / q ^ j := by
    have hmod := Nat.div_add_mod m (q ^ r)
    calc
      m / q ^ j = (q ^ r * (m / q ^ r) + m % q ^ r) / q ^ j := by rw [hmod]
      _ = (q ^ j * ((m / q ^ r) * (q ^ (r - j - 1) * q)) + m % q ^ r) / q ^ j := by
        rw [hqr]; ring_nf
      _ = (m / q ^ r) * (q ^ (r - j - 1) * q) + (m % q ^ r) / q ^ j :=
        Nat.mul_add_div (pow_pos hq j) _ _
  rw [hdiv, ← mul_assoc, Nat.mul_add_mod_self_right]

private lemma card_avoid_base (q : ℕ) (hq : 2 ≤ q) :
    ∀ r : ℕ,
      ((Finset.range (q ^ r)).filter (fun m => ∀ j < r, m / q ^ j % q ≠ q - 1)).card =
        (q - 1) ^ r
  | 0 => by simp
  | r + 1 => by
    have hq0 : 0 < q := by omega
    let S_next := (Finset.range (q ^ (r + 1))).filter (fun m => ∀ j < r + 1, m / q ^ j % q ≠ q - 1)
    let S_prev := (Finset.range (q ^ r)).filter (fun m => ∀ j < r, m / q ^ j % q ≠ q - 1)
    have hcard : S_next.card = (S_prev ×ˢ Finset.range (q - 1)).card := by
      refine Finset.card_bij (fun m _ => (m / q, m % q)) ?_ ?_ ?_
      · intro m hm
        simp only [S_next, S_prev, mem_product, mem_filter, mem_range] at hm ⊢
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hm.1)
        · intro j hj
          have hstep := hm.2 (j + 1) (Nat.succ_lt_succ hj)
          rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hstep
        · have h0 := hm.2 0 (Nat.zero_lt_succ r)
          simp only [pow_zero, Nat.div_one] at h0
          have hlt := Nat.mod_lt m hq0
          omega
      · intro m₁ _ m₂ _ heq
        have h1 : m₁ / q = m₂ / q := congrArg Prod.fst heq
        have h2 : m₁ % q = m₂ % q := congrArg Prod.snd heq
        rw [← Nat.div_add_mod m₁ q, ← Nat.div_add_mod m₂ q, h1, h2]
      · intro p hp
        simp only [S_next, S_prev, mem_product, mem_filter, mem_range] at hp ⊢
        refine ⟨q * p.1 + p.2, ⟨?_, ?_⟩, ?_⟩
        · rw [pow_succ']
          have : q * p.1 + p.2 < q * p.1 + q := by omega
          have : q * p.1 + q ≤ q * q ^ r := by
            have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hp.1.1)
            simpa [Nat.mul_succ] using this
          omega
        · intro j hj
          cases j with
          | zero =>
            simp only [pow_zero, Nat.div_one]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            omega
          | succ j =>
            have hp2lt : p.2 < q := by omega
            have hdiv : (q * p.1 + p.2) / q = p.1 := by
              rw [Nat.mul_add_div hq0, Nat.div_eq_of_lt hp2lt, add_zero]
            rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
            exact hp.1.2 j (Nat.lt_of_succ_lt_succ hj)
        · ext
          · simp [Nat.mul_add_div hq0, Nat.div_eq_of_lt (by omega : p.2 < q)]
          · simp [Nat.mod_eq_of_lt (by omega : p.2 < q)]
    rw [hcard, Finset.card_product, Finset.card_range, card_avoid_base q hq r, pow_succ]

private lemma card_avoid_range (q r N : ℕ) (hq : 2 ≤ q) :
    ((Finset.range N).filter (fun m => ∀ j < r, m / q ^ j % q ≠ q - 1)).card ≤
      (N / q ^ r + 1) * (q - 1) ^ r := by
  have hq0 : 0 < q := by omega
  have hqr0 : 0 < q ^ r := pow_pos hq0 r
  let S_r := (Finset.range (q ^ r)).filter (fun m => ∀ j < r, m / q ^ j % q ≠ q - 1)
  have hle : ((Finset.range N).filter (fun m => ∀ j < r, m / q ^ j % q ≠ q - 1)).card ≤
      (Finset.range (N / q ^ r + 1) ×ˢ S_r).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m / q ^ r, m % q ^ r)) ?_ ?_
    · intro m hm
      simp only [S_r, mem_coe, mem_product, mem_filter, mem_range] at hm ⊢
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.le), Nat.mod_lt m hqr0, ?_⟩
      intro j hj
      rw [div_mod_pow_eq hq0 hj]
      exact hm.2 j hj
    · intro m₁ _ m₂ _ heq
      have h1 : m₁ / q ^ r = m₂ / q ^ r := congrArg Prod.fst heq
      have h2 : m₁ % q ^ r = m₂ % q ^ r := congrArg Prod.snd heq
      rw [← Nat.div_add_mod m₁ (q ^ r), ← Nat.div_add_mod m₂ (q ^ r), h1, h2]
  simpa [Finset.card_product, Finset.card_range, S_r, card_avoid_base q hq r] using hle

private lemma exists_pow_bound (Q D : ℕ) (hQ : 2 ≤ Q) (hD : 0 < D) :
    ∃ r : ℕ, 2 * D * Q * (Q - 1) ^ r ≤ Q ^ r := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hlt1 : ((Q - 1 : ℕ) : ℝ) / (Q : ℝ) < 1 := by
    rw [div_lt_one hQpos]
    exact_mod_cast (by omega : Q - 1 < Q)
  have hpos : (0 : ℝ) < 1 / (2 * (D : ℝ) * (Q : ℝ)) := by positivity
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hpos hlt1
  refine ⟨r, ?_⟩
  rw [div_pow] at hr
  have hQrpos : (0 : ℝ) < (Q : ℝ) ^ r := pow_pos hQpos r
  have h2DQpos : (0 : ℝ) < 2 * (D : ℝ) * (Q : ℝ) := by positivity
  have hreal : ((2 * D * Q * (Q - 1) ^ r : ℕ) : ℝ) < ((Q ^ r : ℕ) : ℝ) := by
    have h := (div_lt_div_iff₀ hQrpos h2DQpos).mp hr
    push_cast
    linarith
  exact (Nat.cast_lt (α := ℝ)).mp hreal |>.le

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1.H2 := by
  intro Q D
  by_cases hQ : Q < 2
  · refine ⟨0, fun N _ => ⟨∅, by simp, fun _ _ _ q hq2 hqQ => by omega⟩⟩
  · by_cases hD : D = 0
    · refine ⟨0, fun N _ => ⟨Finset.range N, by simp [hD], fun m hm hmE =>
        absurd (Finset.mem_range.mpr hm) hmE⟩⟩
    · have hQ2 : 2 ≤ Q := by omega
      have hDpos : 0 < D := Nat.pos_of_ne_zero hD
      obtain ⟨r, hr⟩ := exists_pow_bound Q D hQ2 hDpos
      refine ⟨2 * D * Q * (Q - 1) ^ r, fun N hN => ?_⟩
      let E : Finset ℕ :=
        (Finset.Icc 2 Q).biUnion fun q =>
          (Finset.range N).filter fun m => ∀ j < r, m / q ^ j % q ≠ q - 1
      refine ⟨E, ?_, ?_⟩
      · have hcard : E.card ≤ ∑ q ∈ Finset.Icc 2 Q, (N / q ^ r + 1) * (q - 1) ^ r := by
          calc
            E.card ≤ ∑ q ∈ Finset.Icc 2 Q,
                ((Finset.range N).filter fun m => ∀ j < r, m / q ^ j % q ≠ q - 1).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ q ∈ Finset.Icc 2 Q, (N / q ^ r + 1) * (q - 1) ^ r := by
              refine Finset.sum_le_sum fun q hq => ?_
              exact card_avoid_range q r N (Finset.mem_Icc.mp hq).1
        have hterm1 : ∀ q ∈ Finset.Icc 2 Q, 2 * D * Q * (N / q ^ r * (q - 1) ^ r) ≤ N := by
          intro q hq
          obtain ⟨hq2, hqQ⟩ := Finset.mem_Icc.mp hq
          have hcross : (q - 1) * Q ≤ (Q - 1) * q := by
            zify [show 1 ≤ q by omega, show 1 ≤ Q by omega]
            nlinarith
          have hpow : (q - 1) ^ r * Q ^ r ≤ (Q - 1) ^ r * q ^ r := by
            rw [← mul_pow, ← mul_pow]
            exact Nat.pow_le_pow_left hcross r
          have h2DQ : 2 * D * Q * (q - 1) ^ r ≤ q ^ r := by
            have hmul : (2 * D * Q * (q - 1) ^ r) * Q ^ r ≤ q ^ r * Q ^ r := by
              calc
                (2 * D * Q * (q - 1) ^ r) * Q ^ r
                    = 2 * D * Q * ((q - 1) ^ r * Q ^ r) := by ring
                _ ≤ 2 * D * Q * ((Q - 1) ^ r * q ^ r) := Nat.mul_le_mul_left _ hpow
                _ = (2 * D * Q * (Q - 1) ^ r) * q ^ r := by ring
                _ ≤ Q ^ r * q ^ r := Nat.mul_le_mul_right _ hr
                _ = q ^ r * Q ^ r := mul_comm _ _
            exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega : 0 < Q) r)
          calc
            2 * D * Q * (N / q ^ r * (q - 1) ^ r)
                = (N / q ^ r) * (2 * D * Q * (q - 1) ^ r) := by ring
            _ ≤ (N / q ^ r) * q ^ r := Nat.mul_le_mul_left _ h2DQ
            _ ≤ N := Nat.div_mul_le_self N (q ^ r)
        have hIcc_card : (Finset.Icc 2 Q).card ≤ Q := by
          rw [Nat.card_Icc]
          omega
        have hsum1 : 2 * D * ∑ q ∈ Finset.Icc 2 Q, N / q ^ r * (q - 1) ^ r ≤ N := by
          have hmulQ :
              Q * (2 * D * ∑ q ∈ Finset.Icc 2 Q, N / q ^ r * (q - 1) ^ r) ≤ Q * N := by
            calc
              Q * (2 * D * ∑ q ∈ Finset.Icc 2 Q, N / q ^ r * (q - 1) ^ r)
                  = ∑ q ∈ Finset.Icc 2 Q, 2 * D * Q * (N / q ^ r * (q - 1) ^ r) := by
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun q _ => by ring
              _ ≤ ∑ _q ∈ Finset.Icc 2 Q, N := Finset.sum_le_sum hterm1
              _ = (Finset.Icc 2 Q).card * N := by simp
              _ ≤ Q * N := Nat.mul_le_mul_right N hIcc_card
          exact Nat.le_of_mul_le_mul_left hmulQ (by omega : 0 < Q)
        have hsum2 : 2 * D * ∑ q ∈ Finset.Icc 2 Q, (q - 1) ^ r ≤ N := by
          calc
            2 * D * ∑ q ∈ Finset.Icc 2 Q, (q - 1) ^ r
                ≤ 2 * D * ∑ _q ∈ Finset.Icc 2 Q, (Q - 1) ^ r := by
                  refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun q hq => ?_)
                  exact Nat.pow_le_pow_left (Nat.sub_le_sub_right (Finset.mem_Icc.mp hq).2 1) r
            _ = 2 * D * ((Finset.Icc 2 Q).card * (Q - 1) ^ r) := by simp
            _ ≤ 2 * D * (Q * (Q - 1) ^ r) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hIcc_card)
            _ = 2 * D * Q * (Q - 1) ^ r := by ring
            _ ≤ N := hN
        have h2 : 2 * (D * E.card) ≤ 2 * N := by
          calc
            2 * (D * E.card) = 2 * D * E.card := by ring
            _ ≤ 2 * D * ∑ q ∈ Finset.Icc 2 Q, (N / q ^ r + 1) * (q - 1) ^ r :=
                Nat.mul_le_mul_left _ hcard
            _ = 2 * D * ∑ q ∈ Finset.Icc 2 Q, N / q ^ r * (q - 1) ^ r +
                  2 * D * ∑ q ∈ Finset.Icc 2 Q, (q - 1) ^ r := by
                simp_rw [add_mul, one_mul, Finset.sum_add_distrib, mul_add]
            _ ≤ N + N := Nat.add_le_add hsum1 hsum2
            _ = 2 * N := by ring
        omega
      · intro m hm hmE q hq2 hqQ
        by_contra hno
        apply hmE
        refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq2, hqQ⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, fun j _ hEq => hno ⟨j, hEq⟩⟩⟩
