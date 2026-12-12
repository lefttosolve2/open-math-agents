import OMAStatements.S_oeis_a397578
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

open OMA.S_oeis_a397578

private lemma sigma_prime_pow {P q e : ℕ} (hq : q.Prime) (hPq : P < q) :
    P * sigma (q ^ e) ≤ (P + 1) * q ^ e := by
  rw [sigma, Nat.divisors_prime_pow hq, Finset.sum_map]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    simp only [Function.Embedding.coeFn_mk] at ih ⊢
    rw [pow_succ']
    have := Nat.mul_le_mul_right (q ^ e) (by omega : P + 1 ≤ q)
    linarith

private lemma sigma_smooth {P : ℕ} :
    ∀ m, 1 ≤ m → (∀ q, q.Prime → q ∣ m → P < q) →
      ∃ ω, P ^ ω ≤ m ∧ P ^ ω * sigma m ≤ (P + 1) ^ ω * m := fun m => by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hp
    by_cases h1 : m = 1
    · exact ⟨0, by simp [h1, sigma]⟩
    · set q := m.minFac
      have hq := Nat.minFac_prime h1
      have hqm := Nat.minFac_dvd m
      have hPq := hp q hq hqm
      set e := m.factorization q
      have he : 1 ≤ e := hq.factorization_pos_of_dvd (by omega) hqm
      set m' := m / q ^ e
      have hme : m = q ^ e * m' := (Nat.mul_div_cancel' (Nat.ordProj_dvd m q)).symm
      have hqe1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
      have hcop : Nat.Coprime (q ^ e) m' :=
        (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by omega))).pow_left e
      obtain ⟨ω, h1, h2⟩ := ih m' (by nlinarith) (by nlinarith) fun r hr hrm =>
        hp r hr (hrm.trans (hme ▸ dvd_mul_left _ _))
      have hsig : sigma m = sigma (q ^ e) * sigma m' := by
        simpa [hme, sigma, ArithmeticFunction.sigma_apply] using
          (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
      refine ⟨ω + 1, ?_, ?_⟩
      · rw [pow_succ', hme]
        exact Nat.mul_le_mul ((le_of_lt hPq).trans (Nat.le_self_pow (by omega) q)) h1
      · calc P ^ (ω + 1) * sigma m
            = (P * sigma (q ^ e)) * (P ^ ω * sigma m') := by rw [pow_succ', hsig]; ring
          _ ≤ ((P + 1) * q ^ e) * ((P + 1) ^ ω * m') := Nat.mul_le_mul (sigma_prime_pow hq hPq) h2
          _ = (P + 1) ^ (ω + 1) * m := by rw [pow_succ', hme]; ring

private lemma pow_succ_le_four_mul (s : ℕ) (hs : 1 ≤ s) :
    (2 * s + 1) ^ (2 * s) ≤ 4 * (2 * s) ^ (2 * s) := by
  have h : ∀ k ≤ 2 * s, (2 * s + 1) ^ k * (2 * s - k) ≤ (2 * s) ^ (k + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hstep : (2 * s + 1) * (2 * s - (k + 1)) ≤ (2 * s - k) * (2 * s) := by
        zify [show k ≤ 2 * s by omega, show k + 1 ≤ 2 * s by omega]; nlinarith
      calc (2 * s + 1) ^ (k + 1) * (2 * s - (k + 1))
          = (2 * s + 1) ^ k * ((2 * s + 1) * (2 * s - (k + 1))) := by rw [pow_succ]; ring
        _ ≤ (2 * s + 1) ^ k * ((2 * s - k) * (2 * s)) := Nat.mul_le_mul_left _ hstep
        _ = (2 * s + 1) ^ k * (2 * s - k) * (2 * s) := by ring
        _ ≤ (2 * s) ^ (k + 1) * (2 * s) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = (2 * s) ^ (k + 2) := by ring
  have hs' : (2 * s + 1) ^ s ≤ 2 * (2 * s) ^ s := by
    have := h s (by omega)
    rw [show 2 * s - s = s by omega, pow_succ] at this
    nlinarith
  calc (2 * s + 1) ^ (2 * s) = ((2 * s + 1) ^ s) ^ 2 := by rw [← pow_mul, mul_comm]
    _ ≤ (2 * (2 * s) ^ s) ^ 2 := Nat.pow_le_pow_left hs' 2
    _ = 4 * (2 * s) ^ (2 * s) := by rw [mul_pow, ← pow_mul, mul_comm s 2]; norm_num

private lemma sigma_le_four_mul {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hm_le : m ≤ (2 * s) ^ (2 * s)) (hp : ∀ q, q.Prime → q ∣ m → 2 * s < q) :
    sigma m ≤ 4 * m := by
  set P := 2 * s
  obtain ⟨ω, hpow, hsig⟩ := sigma_smooth (P := P) m hm hp
  have hω : ω ≤ P := by
    by_contra hgt
    have : P ^ (P + 1) ≤ m := (Nat.pow_le_pow_right (by omega) (by omega)).trans hpow
    have : P ^ P < P ^ (P + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hmul : P ^ P * sigma m ≤ P ^ P * (4 * m) := calc
    P ^ P * sigma m = P ^ (P - ω) * (P ^ ω * sigma m) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hω]
    _ ≤ (P + 1) ^ (P - ω) * ((P + 1) ^ ω * m) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hsig
    _ = (P + 1) ^ P * m := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hω]
    _ ≤ (4 * P ^ P) * m := Nat.mul_le_mul_right m (pow_succ_le_four_mul s hs)
    _ = P ^ P * (4 * m) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma harmonic_nat (t k : ℕ) (hd : ∀ d, 1 ≤ d → d ≤ 2 ^ t → d ∣ k) :
    (t + 2) * k ≤ 2 * ∑ d ∈ Finset.range (2 ^ t), k / (d + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have hih := ih fun d h1 h2 => hd d h1 (h2.trans (by rw [pow_succ]; omega))
    have htail : 2 ^ t * k ≤ 2 ^ t * (2 * ∑ i ∈ Finset.range (2 ^ t), k / (2 ^ t + i + 1)) := calc
      2 ^ t * k = ∑ _ ∈ Finset.range (2 ^ t), k := by simp
      _ ≤ ∑ i ∈ Finset.range (2 ^ t), 2 ^ (t + 1) * (k / (2 ^ t + i + 1)) :=
        Finset.sum_le_sum fun i hi => by
          rw [Finset.mem_range] at hi
          have hle : 2 ^ t + i + 1 ≤ 2 ^ (t + 1) := by rw [pow_succ]; omega
          calc k = (2 ^ t + i + 1) * (k / (2 ^ t + i + 1)) :=
                (Nat.mul_div_cancel' (hd _ (by omega) hle)).symm
            _ ≤ _ := Nat.mul_le_mul_right _ hle
      _ = 2 ^ t * (2 * ∑ i ∈ Finset.range (2 ^ t), k / (2 ^ t + i + 1)) := by
        rw [← Finset.mul_sum, pow_succ, mul_assoc]
    have := Nat.le_of_mul_le_mul_left htail (by positivity)
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a397578.main := by
  intro n hn
  set t := 10 * n + 2
  set s := 2 ^ (t - 1)
  set P := 2 * s
  have hP : P = 2 ^ t := by rw [show t = t - 1 + 1 by omega, pow_succ']
  have hs1 : 1 ≤ s := Nat.one_le_pow _ _ (by decide)
  have hP4 : 4 ≤ P := by rw [hP]; exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  set k := P.factorial
  have hk4 : 4 ≤ k := le_trans (by decide : 4 ≤ Nat.factorial 4) (Nat.factorial_le hP4)
  have hfac : ∀ r ≥ 2, r.factorial + 1 < r ^ r := fun r hr => by
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ r _ ih =>
      have := Nat.pow_le_pow_left (by omega : r ≤ r + 1) r
      rw [Nat.factorial_succ, pow_succ']; nlinarith
  have hk_le : k + 1 ≤ (2 * s) ^ (2 * s) := le_of_lt (hfac P (by omega))
  have hno : ∀ m, (m = k - 1 ∨ m = k + 1) → ∀ q, q.Prime → q ∣ m → P < q := by
    intro m hm q hq hqm
    by_contra hle
    have hqk : q ∣ k := Nat.dvd_factorial hq.pos (by omega)
    rcases hm with rfl | rfl
    · exact hq.not_dvd_one (by simpa [show k - (k - 1) = 1 by omega] using Nat.dvd_sub hqk hqm)
    · exact hq.not_dvd_one (by simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub hqm hqk)
  have hsub : sigma (k - 1) ≤ 4 * k :=
    (sigma_le_four_mul hs1 (by omega) (by omega) (hno _ (Or.inl rfl))).trans (by omega)
  have hadd : sigma (k + 1) ≤ 5 * k :=
    (sigma_le_four_mul hs1 (by omega) hk_le (hno _ (Or.inr rfl))).trans (by omega)
  have hdvd : ∀ d, 1 ≤ d → d ≤ 2 ^ t → d ∣ k := fun d h1 h2 =>
    Nat.dvd_factorial h1 (hP ▸ h2)
  have hle : ∑ d ∈ Finset.range (2 ^ t), k / (d + 1) ≤ sigma k := by
    have hk0 : k ≠ 0 := (Nat.factorial_pos P).ne'
    have hinj : Set.InjOn (fun d => k / (d + 1)) (Finset.range (2 ^ t)) := fun a ha b hb hab => by
      have ha' := hdvd (a + 1) (by omega) (by have := Finset.mem_range.mp ha; omega)
      have hb' := hdvd (b + 1) (by omega) (by have := Finset.mem_range.mp hb; omega)
      have := congrArg (k / ·) hab
      rw [Nat.div_div_self ha' hk0, Nat.div_div_self hb' hk0] at this; omega
    rw [← Finset.sum_image (f := fun x => x) hinj]
    exact Finset.sum_le_sum_of_subset fun e he => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hdvd _ (by omega) (by have := Finset.mem_range.mp hd; omega)), hk0⟩
  have hsig := (harmonic_nat t k hdvd).trans (Nat.mul_le_mul_left 2 hle)
  dsimp only [t] at hsig
  exact ⟨k, by omega, by nlinarith, by nlinarith⟩
