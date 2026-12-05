import OMAReductions.R_oeis_a195378_R1
import Mathlib

namespace OeisA195378R1H2

private def fibPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := fibPair ((n + 1) / 2)
    let a := p.1
    let b := p.2
    let c := a * (2 * b - a)
    let d := a * a + b * b
    if (n + 1) % 2 = 0 then (c, d) else (d, c + d)
termination_by n => n

private lemma fib_even_odd (k : ℕ) :
    Nat.fib (2 * k) = Nat.fib k * (2 * Nat.fib (k + 1) - Nat.fib k) ∧
    Nat.fib (2 * k + 1) = Nat.fib k * Nat.fib k + Nat.fib (k + 1) * Nat.fib (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    have hle : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
    have hf2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have h2k2 : Nat.fib (2 * (k + 1)) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.fib_add_two]
    have h2k3 : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * (k + 1)) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.fib_add_two, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    constructor
    · rw [h2k2, he, ho, hf2]
      zify [hle, show Nat.fib k ≤ 2 * Nat.fib (k + 1) by omega,
            show Nat.fib (k + 1) ≤ 2 * (Nat.fib k + Nat.fib (k + 1)) by omega]
      ring
    · rw [h2k3, h2k2, he, ho, hf2]
      zify [hle, show Nat.fib k ≤ 2 * Nat.fib (k + 1) by omega]
      ring

private lemma fibPair_spec (n : ℕ) : (fibPair n).1 = Nat.fib n ∧ (fibPair n).2 = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [fibPair]
    | n + 1 =>
      unfold fibPair
      have hsub := ih ((n + 1) / 2) (by omega)
      rcases hsub with ⟨ha, hb⟩
      have heo := fib_even_odd ((n + 1) / 2)
      split_ifs with hev
      · have hn : n + 1 = 2 * ((n + 1) / 2) := by omega
        constructor
        · simp only [ha, hb]; conv_rhs => rw [hn]
          exact heo.1.symm
        · simp only [ha, hb]; conv_rhs => rw [hn]
          exact heo.2.symm
      · have hn : n + 1 = 2 * ((n + 1) / 2) + 1 := by omega
        constructor
        · simp only [ha, hb]; conv_rhs => rw [hn]
          exact heo.2.symm
        · simp only [ha, hb]
          rw [show n + 1 + 1 = 2 * ((n + 1) / 2) + 2 by omega, Nat.fib_add_two, heo.1, heo.2]

private def scanMask : ℕ → ℕ → ℕ → ℕ
  | 0, _, mask => mask
  | fuel + 1, a, mask =>
    if mask == 1023 || a == 0 then mask
    else scanMask fuel (a / 10) (mask ||| (1 <<< (a % 10)))

private lemma scanMask_spec : ∀ fuel a mask,
    ∀ d < 10, Nat.testBit (scanMask fuel a mask) d = true →
      Nat.testBit mask d = true ∨ d ∈ Nat.digits 10 a
  | 0, _, _, _, _, h => Or.inl h
  | fuel + 1, a, mask, d, hd, h => by
    unfold scanMask at h
    split_ifs at h with hstop
    · exact Or.inl h
    · have ha0 : a ≠ 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hstop
        push_neg at hstop; exact hstop.2
      have ih := scanMask_spec fuel (a / 10) (mask ||| (1 <<< (a % 10))) d hd h
      rcases ih with hm | hdig
      · rw [Nat.testBit_lor, Bool.or_eq_true] at hm
        rcases hm with hm1 | hm2
        · exact Or.inl hm1
        · right
          have hdeq : d = a % 10 := by
            rw [Nat.testBit_shiftLeft] at hm2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm2
            have h1 : (1 : ℕ).testBit (d - a % 10) = true := hm2.2
            have h0 : d - a % 10 = 0 := by
              cases hsub : d - a % 10 with
              | zero => rfl
              | succ k => rw [hsub] at h1; simp [Nat.testBit_succ] at h1
            omega
          rw [Nat.digits_def' (by omega) (by omega), hdeq]
          exact List.mem_cons_self
      · right
        rw [Nat.digits_def' (by omega) (by omega)]
        exact List.mem_cons_of_mem _ hdig

private lemma pandigital_of_scan (fuel a : ℕ) (h : scanMask fuel a 0 = 1023) :
    OMA.S_oeis_a195378.IsPandigital a := by
  intro d hd
  have hbit : Nat.testBit (scanMask fuel a 0) d = true := by
    rw [h]
    interval_cases d <;> decide
  rcases scanMask_spec fuel a 0 d hd hbit with h0 | hmem
  · simp at h0
  · exact hmem

private def checkFibs : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | a, b, len + 1 => (scanMask 120 a 0 == 1023) && checkFibs b (a + b) len

private lemma checkFibs_spec : ∀ len n a b, a = Nat.fib n → b = Nat.fib (n + 1) →
    checkFibs a b len = true → ∀ m, n ≤ m → m < n + len → scanMask 120 (Nat.fib m) 0 = 1023
  | 0, _, _, _, _, _, _, _, h1, h2 => by omega
  | len + 1, n, a, b, ha, hb, h, m, h1, h2 => by
    simp only [checkFibs, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hm : m = n
    · subst hm; rw [← ha]; exact h.1
    · have hnext : a + b = Nat.fib (n + 1 + 1) := by rw [ha, hb, Nat.fib_add_two]
      exact checkFibs_spec len (n + 1) b (a + b) hb hnext h.2 m (by omega) (by omega)

private lemma c0 : checkFibs (fibPair 286).1 (fibPair 286).2 950 = true := by decide +kernel
private lemma c1 : checkFibs (fibPair 1236).1 (fibPair 1236).2 950 = true := by decide +kernel
private lemma c2 : checkFibs (fibPair 2186).1 (fibPair 2186).2 950 = true := by decide +kernel
private lemma c3 : checkFibs (fibPair 3136).1 (fibPair 3136).2 950 = true := by decide +kernel
private lemma c4 : checkFibs (fibPair 4086).1 (fibPair 4086).2 915 = true := by decide +kernel

end OeisA195378R1H2

open OeisA195378R1H2 in
theorem OMA.solution : OMA.R_oeis_a195378_R1.H2 := by
  intro n h1 h2
  by_cases h0 : n < 1236
  · have := checkFibs_spec 950 286 (fibPair 286).1 (fibPair 286).2 (fibPair_spec 286).1 (fibPair_spec 286).2 c0 n (by omega) (by omega)
    exact pandigital_of_scan 120 (Nat.fib n) this
  · by_cases h1 : n < 2186
    · have := checkFibs_spec 950 1236 (fibPair 1236).1 (fibPair 1236).2 (fibPair_spec 1236).1 (fibPair_spec 1236).2 c1 n (by omega) (by omega)
      exact pandigital_of_scan 120 (Nat.fib n) this
    · by_cases h2 : n < 3136
      · have := checkFibs_spec 950 2186 (fibPair 2186).1 (fibPair 2186).2 (fibPair_spec 2186).1 (fibPair_spec 2186).2 c2 n (by omega) (by omega)
        exact pandigital_of_scan 120 (Nat.fib n) this
      · by_cases h3 : n < 4086
        · have := checkFibs_spec 950 3136 (fibPair 3136).1 (fibPair 3136).2 (fibPair_spec 3136).1 (fibPair_spec 3136).2 c3 n (by omega) (by omega)
          exact pandigital_of_scan 120 (Nat.fib n) this
        · have := checkFibs_spec 915 4086 (fibPair 4086).1 (fibPair 4086).2 (fibPair_spec 4086).1 (fibPair_spec 4086).2 c4 n (by omega) (by omega)
          exact pandigital_of_scan 120 (Nat.fib n) this
