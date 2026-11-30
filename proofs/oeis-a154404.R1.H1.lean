import OMAReductions.R_oeis_a154404_R1
-- Step oeis-a154404.R1.H1: hypothesis H1 of reduction oeis-a154404.R1
-- Credit: @ehsanmok
-- For every 4 < n <= 200 an explicit triple (p, s, t) with p an odd prime and p + F s + C t = n, checked by
-- trial division and decide +kernel; it lies in the counted Finset, so a n > 0.

open OMA.S_oeis_a154404

namespace OMA.Aoeis_a154404H1


/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 20 (enough for every number below 20 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 20 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 20 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- Witness `(p, s, t)` for `n = i + 5` (index `i`). -/
def W : List (ℕ × ℕ × ℕ) := [(3, 2, 1), (3, 2, 2), (5, 2, 1), (5, 2, 2), (7, 2, 1), (7, 2, 2), (5, 2, 3), (5, 3, 3), (11, 2, 1), (11, 2, 2), (13, 2, 1), (13, 2, 2), (11, 2, 3), (3, 2, 4), (17, 2, 1), (17, 2, 2), (19, 2, 1), (19, 2, 2), (17, 2, 3), (17, 3, 3), (23, 2, 1), (23, 2, 2), (23, 3, 2), (13, 2, 4), (23, 2, 3), (23, 3, 3), (29, 2, 1), (29, 2, 2), (31, 2, 1), (31, 2, 2), (29, 2, 3), (29, 3, 3), (31, 2, 3), (23, 2, 4), (37, 2, 1), (37, 2, 2), (37, 3, 2), (37, 4, 2), (41, 2, 1), (41, 2, 2), (43, 2, 1), (43, 2, 2), (41, 2, 3), (5, 2, 5), (47, 2, 1), (47, 2, 2), (47, 3, 2), (37, 2, 4), (47, 2, 3), (11, 2, 5), (53, 2, 1), (53, 2, 2), (53, 3, 2), (43, 2, 4), (53, 2, 3), (17, 2, 5), (59, 2, 1), (59, 2, 2), (61, 2, 1), (61, 2, 2), (59, 2, 3), (23, 2, 5), (61, 2, 3), (53, 2, 4), (67, 2, 1), (67, 2, 2), (67, 3, 2), (29, 2, 5), (71, 2, 1), (71, 2, 2), (73, 2, 1), (73, 2, 2), (71, 2, 3), (71, 3, 3), (73, 2, 3), (37, 2, 5), (79, 2, 1), (79, 2, 2), (79, 3, 2), (41, 2, 5), (83, 2, 1), (83, 2, 2), (83, 3, 2), (73, 2, 4), (83, 2, 3), (47, 2, 5), (89, 2, 1), (89, 2, 2), (89, 3, 2), (79, 2, 4), (89, 2, 3), (53, 2, 5), (53, 3, 5), (83, 2, 4), (97, 2, 1), (97, 2, 2), (97, 3, 2), (59, 2, 5), (101, 2, 1), (101, 2, 2), (103, 2, 1), (103, 2, 2), (101, 2, 3), (101, 3, 3), (107, 2, 1), (107, 2, 2), (109, 2, 1), (109, 2, 2), (107, 2, 3), (71, 2, 5), (113, 2, 1), (113, 2, 2), (113, 3, 2), (103, 2, 4), (113, 2, 3), (113, 3, 3), (113, 4, 3), (107, 2, 4), (107, 3, 4), (109, 2, 4), (109, 3, 4), (83, 2, 5), (83, 3, 5), (113, 2, 4), (127, 2, 1), (127, 2, 2), (127, 3, 2), (89, 2, 5), (131, 2, 1), (131, 2, 2), (131, 3, 2), (3, 2, 6), (131, 2, 3), (5, 2, 6), (137, 2, 1), (137, 2, 2), (139, 2, 1), (139, 2, 2), (137, 2, 3), (101, 2, 5), (139, 2, 3), (131, 2, 4), (131, 3, 4), (131, 4, 4), (139, 5, 3), (107, 2, 5), (149, 2, 1), (149, 2, 2), (151, 2, 1), (151, 2, 2), (149, 2, 3), (113, 2, 5), (151, 2, 3), (151, 3, 3), (157, 2, 1), (157, 2, 2), (157, 3, 2), (29, 2, 6), (157, 2, 3), (149, 2, 4), (163, 2, 1), (163, 2, 2), (163, 3, 2), (163, 4, 2), (167, 2, 1), (167, 2, 2), (167, 3, 2), (157, 2, 4), (167, 2, 3), (131, 2, 5), (173, 2, 1), (173, 2, 2), (173, 3, 2), (163, 2, 4), (173, 2, 3), (137, 2, 5), (179, 2, 1), (179, 2, 2), (181, 2, 1), (181, 2, 2), (179, 2, 3), (53, 2, 6), (181, 2, 3), (173, 2, 4), (173, 3, 4), (173, 4, 4), (181, 5, 3), (149, 2, 5), (191, 2, 1), (191, 2, 2), (193, 2, 1), (193, 2, 2), (191, 2, 3), (191, 3, 3), (197, 2, 1), (197, 2, 2)]

def good (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  isPrimeB w.1 && w.1 % 2 == 1 && w.1 + Nat.fib w.2.1 + catalan w.2.2 == n &&
    Nat.ble w.1 n && Nat.ble 2 w.2.1 && Nat.ble w.2.1 (n + 1) && Nat.ble 1 w.2.2 && Nat.ble w.2.2 n

theorem check : (List.range 196).all (fun i => good (i + 5) (W.getD i (0, 0, 0))) = true := by
  decide +kernel

end OMA.Aoeis_a154404H1

open OMA.Aoeis_a154404H1

theorem OMA.solution : OMA.R_oeis_a154404_R1.H1 := by
  intro n h200 h4
  have h := List.all_eq_true.mp check (n - 5) (List.mem_range.mpr (by omega))
  rw [show n - 5 + 5 = n by omega] at h
  simp only [good, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, hodd⟩, heq⟩, h1⟩, h2⟩, h3⟩, h4'⟩, h5⟩ := h
  unfold a
  refine Finset.card_pos.mpr ⟨W.getD (n - 5) (0, 0, 0), Finset.mem_filter.mpr ⟨?_, isPrimeB_sound _ hp,
    Nat.odd_iff.mpr hodd, heq⟩⟩
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  omega
