import OMAReductions.R_oeis_a071824_R1
import Mathlib

namespace OeisA071824R1H1

private def gpfFast : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 0
  | fuel + 1, m =>
    let p := m.minFac
    max p (gpfFast fuel (m / p))

private lemma gpfFast_eq : ∀ fuel m, m < 2 ^ fuel → gpfFast fuel m = OMA.S_oeis_a071824.gpf m
  | 0, m, hm => by
    have : m = 0 := by omega
    subst this; simp [gpfFast, OMA.S_oeis_a071824.gpf]
  | _ + 1, 0, _ => by simp [gpfFast, OMA.S_oeis_a071824.gpf]
  | _ + 1, 1, _ => by simp [gpfFast, OMA.S_oeis_a071824.gpf]
  | fuel + 1, m + 2, hm => by
    simp only [gpfFast]
    set n := m + 2
    set p := n.minFac
    set q := n / p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n := Nat.minFac_dvd n
    have hpq : p * q = n := Nat.mul_div_cancel' hpd
    have hqpos : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hpq; omega
    have hqlt : q < 2 ^ fuel := by
      have hp2 : 2 ≤ p := hp.two_le
      have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
      have h2p : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    rw [gpfFast_eq fuel q hqlt]
    unfold OMA.S_oeis_a071824.gpf
    have hpf : n.primeFactors = insert p q.primeFactors := by
      rw [← hpq, Nat.primeFactors_mul hp.ne_zero hqpos, hp.primeFactors]
      ext x; simp [or_comm]
    rw [hpf, Finset.sup_insert]
    rfl

private def okAB (n a b : ℕ) : Bool :=
  if n ≤ 1000 then true
  else
    decide (2 * a < n) && decide (4 * n < (n - 2 * a) ^ 2) &&
    decide (n < 2 * b) && decide (4 * n < (2 * b - n) ^ 2)

private def walk : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | _, 0, a, b => some (a, b)
  | m, len + 1, a, b =>
    let n := m + 1
    let g := gpfFast 14 n
    let a' := if g % 4 == 1 then a + 1 else a
    let b' := if g % 4 == 3 then b + 1 else b
    if okAB n a' b' then walk n len a' b' else none

private lemma aSeq_succ (m : ℕ) :
    OMA.S_oeis_a071824.aSeq (m + 1) =
      OMA.S_oeis_a071824.aSeq m + if OMA.S_oeis_a071824.gpf (m + 1) % 4 = 1 then 1 else 0 := by
  unfold OMA.S_oeis_a071824.aSeq
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hnotmem])]
  · omega

private lemma bSeq_succ (m : ℕ) :
    OMA.S_oeis_a071824.bSeq (m + 1) =
      OMA.S_oeis_a071824.bSeq m + if OMA.S_oeis_a071824.gpf (m + 1) % 4 = 3 then 1 else 0 := by
  unfold OMA.S_oeis_a071824.bSeq
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hnotmem])]
  · omega

private lemma walk_spec : ∀ len m a b aF bF,
    m + len ≤ 10000 →
    a = OMA.S_oeis_a071824.aSeq m → b = OMA.S_oeis_a071824.bSeq m →
    walk m len a b = some (aF, bF) →
    (aF = OMA.S_oeis_a071824.aSeq (m + len) ∧ bF = OMA.S_oeis_a071824.bSeq (m + len)) ∧
    (∀ k, m < k → k ≤ m + len → okAB k (OMA.S_oeis_a071824.aSeq k) (OMA.S_oeis_a071824.bSeq k) = true)
  | 0, m, a, b, aF, bF, _, ha, hb, hw => by
    simp only [walk, Option.some.injEq, Prod.mk.injEq] at hw
    exact ⟨⟨by rw [← hw.1, ha]; simp, by rw [← hw.2, hb]; simp⟩, fun k h1 h2 => by omega⟩
  | len + 1, m, a, b, aF, bF, hle, ha, hb, hw => by
    unfold walk at hw
    dsimp only at hw
    have hg : gpfFast 14 (m + 1) = OMA.S_oeis_a071824.gpf (m + 1) := gpfFast_eq 14 (m + 1) (by omega)
    rw [hg] at hw
    have ha' : (if OMA.S_oeis_a071824.gpf (m + 1) % 4 == 1 then a + 1 else a) = OMA.S_oeis_a071824.aSeq (m + 1) := by
      rw [ha, aSeq_succ]; split_ifs <;> simp_all
    have hb' : (if OMA.S_oeis_a071824.gpf (m + 1) % 4 == 3 then b + 1 else b) = OMA.S_oeis_a071824.bSeq (m + 1) := by
      rw [hb, bSeq_succ]; split_ifs <;> simp_all
    rw [ha', hb'] at hw
    split_ifs at hw with hok
    have ih := walk_spec len (m + 1) _ _ aF bF (by omega) rfl rfl hw
    refine ⟨⟨by simpa [show m + 1 + len = m + (len + 1) by omega] using ih.1.1,
             by simpa [show m + 1 + len = m + (len + 1) by omega] using ih.1.2⟩, ?_⟩
    intro k hk1 hk2
    by_cases hkm : k = m + 1
    · subst hkm; exact hok
    · exact ih.2 k (by omega) (by omega)

private lemma c0 : walk 0 2000 0 0 = some (923, 1066) := by decide +kernel
private lemma c1 : walk 2000 2000 923 1066 = some (1877, 2111) := by decide +kernel
private lemma c2 : walk 4000 2000 1877 2111 = some (2839, 3148) := by decide +kernel
private lemma c3 : walk 6000 2000 2839 3148 = some (3800, 4187) := by decide +kernel
private lemma c4 : walk 8000 2000 3800 4187 = some (4772, 5214) := by decide +kernel

private lemma aSeq_zero : OMA.S_oeis_a071824.aSeq 0 = 0 := by simp [OMA.S_oeis_a071824.aSeq]
private lemma bSeq_zero : OMA.S_oeis_a071824.bSeq 0 = 0 := by simp [OMA.S_oeis_a071824.bSeq]

end OeisA071824R1H1

open OeisA071824R1H1 in
theorem OMA.solution : OMA.R_oeis_a071824_R1.H1 := by
  have w0 := walk_spec 2000 0 _ _ _ _ (by omega) aSeq_zero.symm bSeq_zero.symm c0
  have w1 := walk_spec 2000 2000 _ _ _ _ (by omega) w0.1.1 w0.1.2 c1
  have w2 := walk_spec 2000 4000 _ _ _ _ (by omega) w1.1.1 w1.1.2 c2
  have w3 := walk_spec 2000 6000 _ _ _ _ (by omega) w2.1.1 w2.1.2 c3
  have w4 := walk_spec 2000 8000 _ _ _ _ (by omega) w3.1.1 w3.1.2 c4
  intro n h1 h2
  have hok : okAB n (OMA.S_oeis_a071824.aSeq n) (OMA.S_oeis_a071824.bSeq n) = true := by
    by_cases hA : n ≤ 2000
    · exact w0.2 n (by omega) hA
    · by_cases hB : n ≤ 4000
      · exact w1.2 n (by omega) hB
      · by_cases hC : n ≤ 6000
        · exact w2.2 n (by omega) hC
        · by_cases hD : n ≤ 8000
          · exact w3.2 n (by omega) hD
          · exact w4.2 n (by omega) h2
  unfold okAB at hok
  have hc : ¬ (n ≤ 1000) := by omega
  simp only [hc, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩
  set a := OMA.S_oeis_a071824.aSeq n
  set b := OMA.S_oeis_a071824.bSeq n
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  constructor
  · have haR : (4 : ℝ) * (n : ℝ) < ((n : ℝ) - 2 * (a : ℝ)) ^ 2 := by
      have hsub : ((n - 2 * a : ℕ) : ℝ) = (n : ℝ) - 2 * (a : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hR : (4 : ℝ) * (n : ℝ) < ((n - 2 * a : ℕ) : ℝ) ^ 2 := by exact_mod_cast ha2
      rwa [hsub] at hR
    have hlt : (2 : ℝ) * Real.sqrt (n : ℝ) < (n : ℝ) - 2 * (a : ℝ) := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) - 2 * (a : ℝ) := by
        have : (2 : ℝ) * (a : ℝ) < (n : ℝ) := by exact_mod_cast ha1
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hnn (by rw [mul_pow, hsq]; linarith)
    linarith
  · have hbR : (4 : ℝ) * (n : ℝ) < (2 * (b : ℝ) - (n : ℝ)) ^ 2 := by
      have hsub : ((2 * b - n : ℕ) : ℝ) = 2 * (b : ℝ) - (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hR : (4 : ℝ) * (n : ℝ) < ((2 * b - n : ℕ) : ℝ) ^ 2 := by exact_mod_cast hb2
      rwa [hsub] at hR
    have hlt : (2 : ℝ) * Real.sqrt (n : ℝ) < 2 * (b : ℝ) - (n : ℝ) := by
      have hnn : (0 : ℝ) ≤ 2 * (b : ℝ) - (n : ℝ) := by
        have : (n : ℝ) < (2 : ℝ) * (b : ℝ) := by exact_mod_cast hb1
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hnn (by rw [mul_pow, hsq]; linarith)
    linarith
