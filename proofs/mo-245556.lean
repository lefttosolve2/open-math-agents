import OMAStatements.S_mo_245556
import Mathlib

/-!
# Proof of MO 245556: Generalized Lehmer-Euler finite range (a = 1, 2, 3; n ≤ 300)

Verifies trial-division primality (`fastPrime`) and recursive Euler totient (`fastPhi`) against
`Nat.Prime` and `Nat.totient`, then evaluates the three filters over `Finset.Icc 2 300` by `decide`.
-/

private def fastPhiAux : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | _, _, 1 => 1
  | 0, _, n => n - 1
  | fuel + 1, d, n =>
    if d * d > n then n - 1
    else if d ∣ n then
      let m := n / d
      if d ∣ m then d * fastPhiAux fuel d m else (d - 1) * fastPhiAux fuel (d + 1) m
    else fastPhiAux fuel (d + 1) n

private def fastPhi (n : ℕ) : ℕ := fastPhiAux (2 * n + 2) 2 n

private def fastPrimeAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, d, n =>
    if d * d > n then true
    else if d ∣ n then false
    else fastPrimeAux fuel (d + 1) n

private def fastPrime (n : ℕ) : Bool :=
  if n < 2 then false else fastPrimeAux (n + 1) 2 n

private lemma totient_prime_mul_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hdvd : p ∣ m) :
    Nat.totient (p * m) = p * Nat.totient m := by
  let k := m.factorization p
  have hpk : p ^ k ∣ m := Nat.ordProj_dvd m p
  let r := m / p ^ k
  have hkpos : 0 < k := hp.factorization_pos_of_dvd hm hdvd
  have hmul : p ^ k * r = m := Nat.mul_div_cancel' hpk
  have hnot : ¬ p ∣ r := by
    rintro ⟨q, hq⟩
    have h1 : p ^ (k + 1) ∣ m := ⟨q, by rw [← hmul, hq, pow_succ']; ring⟩
    have h2 : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization hm).mp h1
    omega
  have hcop1 : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hnot
  have hcopk : Nat.Coprime (p ^ k) r := hcop1.pow_left k
  have hcopk1 : Nat.Coprime (p ^ (k + 1)) r := hcop1.pow_left (k + 1)
  have hpm : p * m = p ^ (k + 1) * r := by
    rw [← hmul, pow_succ', mul_assoc]
  rw [hpm, Nat.totient_mul hcopk1, Nat.totient_prime_pow hp (by omega : 0 < k + 1)]
  conv_rhs => rw [← hmul, Nat.totient_mul hcopk, Nat.totient_prime_pow hp hkpos]
  rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
  ring

private lemma fastPrimeAux_eq_prime {fuel d n : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hno : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) (hfuel : n + 1 ≤ fuel + d) :
    fastPrimeAux fuel d n = true ↔ n.Prime := by
  induction fuel generalizing d with
  | zero =>
    simp only [fastPrimeAux, true_iff]
    rw [Nat.prime_def_lt']
    exact ⟨hn, fun k hk2 hklt => hno k hk2 (by omega)⟩
  | succ fuel ih =>
    simp only [fastPrimeAux]
    split_ifs with h1 h2
    · constructor
      · intro _
        rw [Nat.prime_def_lt']
        refine ⟨hn, fun k hk2 hklt => ?_⟩
        by_cases hkd : k < d
        · exact hno k hk2 hkd
        · intro hdvd
          obtain ⟨q, hq⟩ := hdvd
          have hq2 : 2 ≤ q := by
            by_contra hqlt
            have hq1 : q = 0 ∨ q = 1 := by omega
            rcases hq1 with rfl | rfl <;> omega
          have hqlt : q < d := by nlinarith
          exact hno q hq2 hqlt ⟨k, by linarith⟩
      · intro _; rfl
    · constructor
      · intro h; simp at h
      · intro hp
        exfalso
        have hdt : d = 1 ∨ d = n := hp.eq_one_or_self_of_dvd d h2
        rcases hdt with rfl | rfl
        · omega
        · nlinarith
    · refine ih (by omega) (fun k hk2 hklt => ?_) (by omega)
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hklt) with hlt | rfl
      · exact hno k hk2 hlt
      · exact h2

private lemma fastPrime_eq_decide {n : ℕ} : fastPrime n = decide n.Prime := by
  simp only [fastPrime]
  split_ifs with hn
  · have : ¬ n.Prime := fun hp => by have := hp.two_le; omega
    simp [this]
  · refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_iff]
    exact fastPrimeAux_eq_prime (by omega) (by omega) (fun _ _ _ => by omega) (by omega)

private lemma fastPhiAux_eq_totient : ∀ fuel d n : ℕ,
    2 ≤ d → (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) → n + n ≤ fuel + d →
    fastPhiAux fuel d n = Nat.totient n
  | _, _, 0, _, _, _ => by simp [fastPhiAux]
  | _, _, 1, _, _, _ => by simp [fastPhiAux]
  | 0, d, n + 2, hd, hno, hfuel => by
    have hp : (n + 2).Prime := by
      rw [Nat.prime_def_lt']
      exact ⟨by omega, fun k hk2 hklt => hno k hk2 (by omega)⟩
    simpa [fastPhiAux] using (Nat.totient_prime hp).symm
  | fuel + 1, d, n + 2, hd, hno, hfuel => by
    simp only [fastPhiAux]
    split_ifs with h1 h2 h3
    · have hp : (n + 2).Prime := by
        rw [Nat.prime_def_lt']
        refine ⟨by omega, fun k hk2 hklt => ?_⟩
        by_cases hkd : k < d
        · exact hno k hk2 hkd
        · intro hdvd
          obtain ⟨q, hq⟩ := hdvd
          have hq2 : 2 ≤ q := by
            by_contra hqlt
            have hq1 : q = 0 ∨ q = 1 := by omega
            rcases hq1 with rfl | rfl <;> omega
          have hqlt : q < d := by nlinarith
          exact hno q hq2 hqlt ⟨k, by linarith⟩
      exact (Nat.totient_prime hp).symm
    · have hdp : d.Prime := by
        rw [Nat.prime_def_lt']
        exact ⟨hd, fun k hk2 hklt hk => hno k hk2 hklt (dvd_trans hk h2)⟩
      set m := (n + 2) / d
      have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) h2) (by omega)
      have hdm : d * m = n + 2 := Nat.mul_div_cancel' h2
      have hmlt : m < n + 2 := by
        have : 2 * m ≤ d * m := Nat.mul_le_mul_right m hd
        omega
      have hnom : ∀ k, 2 ≤ k → k < d → ¬ k ∣ m :=
        fun k hk2 hklt hk => hno k hk2 hklt (dvd_trans hk ⟨d, by rw [← hdm, mul_comm]⟩)
      rw [fastPhiAux_eq_totient fuel d m hd hnom (by omega)]
      rw [← hdm, totient_prime_mul_dvd hdp hmpos.ne' h3]
    · have hdp : d.Prime := by
        rw [Nat.prime_def_lt']
        exact ⟨hd, fun k hk2 hklt hk => hno k hk2 hklt (dvd_trans hk h2)⟩
      set m := (n + 2) / d
      have hdm : d * m = n + 2 := Nat.mul_div_cancel' h2
      have hmlt : m < n + 2 := by
        have : 2 * m ≤ d * m := Nat.mul_le_mul_right m hd
        omega
      have hnom : ∀ k, 2 ≤ k → k < d → ¬ k ∣ m :=
        fun k hk2 hklt hk => hno k hk2 hklt (dvd_trans hk ⟨d, by rw [← hdm, mul_comm]⟩)
      have hnom' : ∀ k, 2 ≤ k → k < d + 1 → ¬ k ∣ m := by
        intro k hk2 hklt
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hklt) with hlt | rfl
        · exact hnom k hk2 hlt
        · exact h3
      rw [fastPhiAux_eq_totient fuel (d + 1) m (by omega) hnom' (by omega)]
      have hcop : Nat.Coprime d m := hdp.coprime_iff_not_dvd.mpr h3
      rw [← hdm, Nat.totient_mul hcop, Nat.totient_prime hdp]
    · have hno' : ∀ k, 2 ≤ k → k < d + 1 → ¬ k ∣ (n + 2) := by
        intro k hk2 hklt
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hklt) with hlt | rfl
        · exact hno k hk2 hlt
        · exact h2
      exact fastPhiAux_eq_totient fuel (d + 1) (n + 2) (by omega) hno' (by omega)

private lemma fastPhi_eq_totient (n : ℕ) : fastPhi n = Nat.totient n :=
  fastPhiAux_eq_totient (2 * n + 2) 2 n (le_refl 2) (fun _ h1 h2 => by omega) (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_245556.main := by
  have h1 : ∀ n, (¬ n.Prime ∧ Nat.totient n ∣ 1 * (n - 1)) ↔
      (fastPrime n = false ∧ fastPhi n ∣ 1 * (n - 1)) := by
    intro n
    rw [fastPhi_eq_totient, fastPrime_eq_decide]
    simp
  have h2 : ∀ n, (¬ n.Prime ∧ Nat.totient n ∣ 2 * (n - 1)) ↔
      (fastPrime n = false ∧ fastPhi n ∣ 2 * (n - 1)) := by
    intro n
    rw [fastPhi_eq_totient, fastPrime_eq_decide]
    simp
  have h3 : ∀ n, (¬ n.Prime ∧ Nat.totient n ∣ 3 * (n - 1)) ↔
      (fastPrime n = false ∧ fastPhi n ∣ 3 * (n - 1)) := by
    intro n
    rw [fastPhi_eq_totient, fastPrime_eq_decide]
    simp
  simp only [h1, h2, h3]
  refine ⟨by decide, by decide, by decide⟩
