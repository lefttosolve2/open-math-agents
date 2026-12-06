import OMAReductions.R_oeis_a378550_R1
import Mathlib

open OMA.S_oeis_a378550 ArithmeticFunction

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a378550_R1.H1 := by
  intro n hn hN
  let small (m : ℕ) := (Finset.Icc 1 100).filter fun d => d ∣ m
  let compl (m : ℕ) := (small m).filter fun d => 100 < m / d
  let fastSigma (m : ℕ) := (∑ d ∈ small m, d) + ∑ d ∈ compl m, m / d
  have hs : sigma 1 n = fastSigma n := by
    have hn' : 0 < n := by omega
    have hn0 : n ≠ 0 := by omega
    have sm (d : ℕ) : d ∈ small n ↔ (1 ≤ d ∧ d ≤ 100) ∧ d ∣ n := by
      simp [small]
    have cm (d : ℕ) : d ∈ compl n ↔ d ∈ small n ∧ 100 < n / d := by
      exact Finset.mem_filter
    have hsplit : n.divisors = small n ∪ (compl n).image (fun d => n / d) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hd, _⟩
        by_cases h : d ≤ 100
        · exact Or.inl ((sm d).2 ⟨⟨Nat.pos_of_dvd_of_pos hd hn', h⟩, hd⟩)
        · have hd1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn' hd) (by omega)
          have hd2 : n / d ≤ 100 := by
            by_contra! hh
            have hm : 101 * 101 ≤ d * (n / d) := Nat.mul_le_mul (by omega) (by omega)
            rw [Nat.mul_div_cancel' hd] at hm
            omega
          refine Or.inr ⟨n / d, (cm _).2 ⟨(sm _).2 ⟨⟨hd1, hd2⟩, Nat.div_dvd_of_dvd hd⟩, ?_⟩,
            Nat.div_div_self hd hn0⟩
          rw [Nat.div_div_self hd hn0]
          omega
      · rintro (hd | ⟨e, he, rfl⟩)
        · exact ⟨((sm d).1 hd).2, hn0⟩
        · exact ⟨Nat.div_dvd_of_dvd ((sm e).1 ((cm e).1 he).1).2, hn0⟩
    have hdis : Disjoint (small n) ((compl n).image fun d => n / d) := by
      apply Finset.disjoint_left.2
      intro d hd hm
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hm
      exact (not_lt_of_ge ((sm _).1 hd).1.2) ((cm e).1 he).2
    have hinj : Set.InjOn (fun d => n / d) (compl n : Set ℕ) := by
      intro d hd e he h
      have hd' := ((sm d).1 ((cm d).1 hd).1).2
      have he' := ((sm e).1 ((cm e).1 he).1).2
      calc
        d = n / (n / d) := (Nat.div_div_self hd' hn0).symm
        _ = n / (n / e) := congrArg (n / ·) h
        _ = e := Nat.div_div_self he' hn0
    rw [ArithmeticFunction.sigma_one_apply, hsplit, Finset.sum_union hdis, Finset.sum_image hinj]
  have hcheck : ∀ b : Fin 101, ∀ j : Fin 100,
      let m := b.val * 100 + j.val
      let s := fastSigma m
      (if 2 * m ≤ s + 1 then (1 : ℕ) else 0) =
        (if ∃ k : Fin 14, m = 2 ^ k.val then 1 else 0) +
        (if 2 * m ≤ s then 1 else 0) := by
    dsimp only [fastSigma, compl, small]
    intro b
    fin_cases b <;> decide +kernel
  have hpow : (∃ k < n + 1, n = 2 ^ k) ↔ (∃ k : Fin 14, n = 2 ^ k.val) := by
    constructor
    · rintro ⟨k, _, hk⟩
      have h14 : k < 14 := by
        by_contra! h
        have hle : (2 : ℕ) ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
        change 16384 ≤ 2 ^ k at hle
        rw [← hk] at hle
        omega
      exact ⟨⟨k, h14⟩, hk⟩
    · rintro ⟨k, hk⟩
      have hlt : ∀ i : ℕ, i < (2 : ℕ) ^ i := by
        intro i
        induction i with
        | zero => decide
        | succ i ih => rw [pow_succ]; omega
      refine ⟨k.val, ?_, hk⟩
      rw [hk]
      exact Nat.lt_succ_of_lt (hlt k.val)
  have hc := hcheck ⟨n / 100, by omega⟩ ⟨n % 100, by omega⟩
  dsimp only at hc
  rw [show n / 100 * 100 + n % 100 = n by omega, ← hs] at hc
  unfold a pow2Ind nondefInd
  simpa only [hpow] using hc
