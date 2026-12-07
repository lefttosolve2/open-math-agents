import OMAReductions.R_OeisA135508_conjecture_R3_H1_R1

namespace PrimeDeadline

-- Up to 701², every composite has a proper divisor among the factorial's factors.
private def primeCheck (n : ℕ) : Bool :=
  (2 ≤ n) && (n < 701 * 701) && (n.gcd ((min (n - 1) 700).factorial) == 1)

private theorem primeCheck_sound {n : ℕ} (h : primeCheck n = true) : n.Prime := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h2, hmax⟩, hg⟩ := h
  have hs : n.sqrt ≤ min (n - 1) 700 := by
    have hsmall := Nat.sqrt_lt_self h2
    have hlarge := Nat.sqrt_lt.mpr hmax
    exact le_min (by omega) (by omega)
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm hms hd => ?_⟩
  have hdiv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (hms.trans hs))
  rw [hg, Nat.dvd_one] at hdiv
  omega

private theorem primeCheck_complete {n : ℕ} (hn : n ≤ 4096) (hp : n.Prime) :
    primeCheck n = true := by
  have hg : n.gcd ((min (n - 1) 700).factorial) = 1 :=
    hp.coprime_factorial_of_lt (lt_of_le_of_lt (min_le_left _ _) (by have := hp.two_le; omega))
  have hmax : n < 701 * 701 := by omega
  simp [primeCheck, hp.two_le, hmax, hg]

private def candidate (q i : ℕ) : ℕ := (6 * i + if q % 3 == 1 then 1 else 5) * q - 2

private def valid (q : ℕ) : Bool :=
  !primeCheck q || Nat.any 20 fun i _ =>
    let s := candidate q i
    primeCheck s && (5 < s) && (s % 3 == 2) && (s < q ^ 4) && (q ∣ s + 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked : (Nat.all 64 fun b _ => Nat.all 64 fun i _ => valid (64 * b + i + 5)) = true := by
  decide +kernel

private theorem all_at {n : ℕ} {f : (i : ℕ) → i < n → Bool} (h : Nat.all n f = true)
    (i : ℕ) (hi : i < n) : f i hi = true := by
  rw [Nat.all_eq_finRange_all, List.all_eq_true] at h
  exact h ⟨i, hi⟩ (List.mem_finRange _)

theorem bounded_witness (q : ℕ) (hq5 : 5 ≤ q) (hq4096 : q ≤ 4096) (hq : q.Prime) :
    ∃ s : ℕ, s.Prime ∧ 5 < s ∧ s % 3 = 2 ∧ s < q ^ 4 ∧ q ∣ s + 2 := by
  have hb : (q - 5) / 64 < 64 := by omega
  have hi : (q - 5) % 64 < 64 := Nat.mod_lt _ (by decide)
  have hq' : 64 * ((q - 5) / 64) + (q - 5) % 64 + 5 = q := by omega
  have h := all_at (all_at checked _ hb) _ hi
  rw [hq'] at h
  simp only [valid, primeCheck_complete hq4096 hq, Bool.not_true, Bool.false_or,
    Nat.any_eq_finRange_any, List.any_eq_true] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
  exact ⟨candidate q i, primeCheck_sound hi.1.1.1.1, hi.1.1.1.2, hi.1.1.2, hi.1.2, hi.2⟩

end PrimeDeadline

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R3_H1_R1.H1 := fun q hp h₁ h₂ => PrimeDeadline.bounded_witness q h₁ h₂ hp
