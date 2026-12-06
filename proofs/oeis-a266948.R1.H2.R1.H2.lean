import OMAReductions.R_oeis_a266948_R1_H2_R1

namespace PairSieve
private def s (i : ℕ) : ℕ := (#[0,0,0,1,2,2,3,3,4,4,4,4,4,4,5,5,5,5,5,5,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,8,8,8,8,8,8,9,9,9,9,10,10,10,10,10,10,10,10,10,10,10,10,10,10,11,11,11,11,11,11,11,11,11,11,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,13,13,13,13,13,13,13,13,13,13,13,13,13,13,14,14,14,14,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,16,16,16,16,17,17,17,17,17,17,17,17,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20] : Array ℕ).getD i 0
private def l (i : ℕ) : ℕ := (#[0,0,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,4,4,4,4,4,4,5,5,5,5,5,5,5,5,6,6,6,6,7,7,8,8,8,8,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,10,10,11,11,11,11,11,11,11,11,12,12,12,12,13,13,13,13,13,13,14,14,14,14,14,14,14,14,15,15,15,15,15,15,16,16,16,16,17,17,17,17,17,17,18,18,18,18,18,18,18,18,19,19,19,19,19,19,20,20,20,20,21,21,21,21,21,21,21,21,22,22,22,22,22,22,22,22,22,22,23,23,23,23,23,23,23,23,23,23,23,23,23,23,24,24,24,24,25,25,26,26,26,26,27,27,27,27,27,27,27,27,28,28,28,28,28,28,29,29,29,29,30,30,30,30,30,30,31,31,31,31,31,31,31,31,31,31,31,31,32] : Array ℕ).getD i 0
private def d (i : ℕ) : ℕ := (#[0,0,0,0,2,0,2,0,2,3,2,7,2,0,2,3,2,7,2,0,2,3,2,17,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,23,2,0,2,3,2,0,2,7,2,3,2,7,2,5,2,3,2,7,2,0,2,3,2,5,2,7,2,3,2,0,2,7,2,3,2,7,2,17,2,3,2,71,2,5,2,3,2,0,2,7,2,3,2,5,2,23,2,3,2,7,2,0,2,3,2,0,2,7,2,3,2,17,2,5,2,3,2,7,2,11,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,7,2,0,2,3,2,11,2,5,2,3,2,79,2,7,2,3,2,5,2,7,2,3,2,7,2,31,2,3,2,79,2,13,2,3,2,0,2,5,2,3,2,7,2,17,2,3,2,5,2,11,2,3,2,0,2,7,2,3,2,151,2,7,2,3,2,7,2,5,2,3,2,11] : Array ℕ).getD i 0

private abbrev G (p : ℕ) := p.Prime ∧ (p*p-2).Prime
private abbrev K (p : ℕ) := p%2 ≠ 0 ∧ p%3 ≠ 0 ∧ p%5 ≠ 0 ∧ p%7 ≠ 0 ∧ p%7 ≠ 3 ∧ p%7 ≠ 4
private def large (n : ℕ) := n / 210 * 32 + l (n % 210)
private def budget (n : ℕ) := if n < 210 then s n else large n

private theorem smallCert : ∀ i : Fin 210,
    s i ≤ s (i.val+1) ∧ (s i + 1 ≤ s (i.val+1) ∨ i.val < 2 ∨
    (1 < d i ∧ d i < i.val ∧ i.val % d i = 0) ∨
    (1 < d i ∧ d i < i.val*i.val-2 ∧ (i.val*i.val-2) % d i = 0)) := by decide +kernel
private theorem largeCert : ∀ i : Fin 210,
    l i ≤ l (i.val+1) ∧ (K i → l i + 1 ≤ l (i.val+1)) ∧ 6*l i ≤ i.val+6 := by decide +kernel
private theorem initCert : ∀ i : Fin 210, 78 ≤ i.val → 6*s i < i.val := by decide +kernel

private theorem nondiv {p d : ℕ} (h : p.Prime) (hd : 1 < d) (hlt : d < p) : p%d ≠ 0 := by
  intro z
  have := h.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero z)
  omega

private theorem sieve {p : ℕ} (hp : 210 ≤ p) (h : G p) : K (p%210) := by
  have h2 := nondiv h.1 (d := 2) (by decide) (by omega)
  have h3 := nondiv h.1 (d := 3) (by decide) (by omega)
  have h5 := nondiv h.1 (d := 5) (by decide) (by omega)
  have h7 := nondiv h.1 (d := 7) (by decide) (by omega)
  have hsq : 10 ≤ p*p := by nlinarith
  have h7s := nondiv h.2 (d := 7) (by decide) (by omega)
  have h34 : ¬ (p%7 = 3 ∨ p%7 = 4) := by
    intro z
    have H : (p*p)%7 = 2 := by rw [Nat.mul_mod]; rcases z with z|z <;> rw [z]
    omega
  unfold K
  omega

private theorem lstep (n : ℕ) : large (n+1) = n/210*32 + l (n%210+1) := by
  unfold large
  by_cases h : n % 210 = 209
  · rw [show (n+1)%210 = 0 by omega, show (n+1)/210 = n/210+1 by omega, h]
    have h0 : l 0 = 0 := by decide +kernel
    have h1 : l (209+1) = 32 := by decide +kernel
    omega
  · rw [show (n+1)%210 = n%210 + 1 by omega, show (n+1)/210 = n/210 by omega]

set_option maxRecDepth 8192 in
private theorem step (n : ℕ) : budget n + (if G n then 1 else 0) ≤ budget (n+1) := by
  by_cases hn : n < 210
  · let i : Fin 210 := ⟨n,hn⟩
    have c := smallCert i
    change s n ≤ s (n+1) ∧ (s n + 1 ≤ s (n+1) ∨ n < 2 ∨ (1 < d n ∧ d n < n ∧ n % d n = 0) ∨ (1 < d n ∧ d n < n*n-2 ∧ (n*n-2) % d n = 0)) at c
    have he : s n + (if G n then 1 else 0) ≤ s (n+1) := by
      split_ifs with h
      · rcases c.2 with w|w|w|w
        · exact w
        · have := h.1.two_le; omega
        · exact False.elim (nondiv h.1 w.1 w.2.1 w.2.2)
        · exact False.elim (nondiv h.2 w.1 w.2.1 w.2.2)
      · simpa using c.1
    by_cases hn' : n+1 < 210
    · simpa [budget, hn, hn'] using he
    · have eq : n=209 := by omega
      subst n
      rw [budget, if_pos (by decide : 209 < 210)]
      exact he.trans (by decide +kernel : s (209+1) ≤ budget (209+1))
  · have hn' : ¬ n+1 < 210 := by omega
    simp only [budget, if_neg hn, if_neg hn', lstep]
    unfold large
    have c := largeCert ⟨n%210, Nat.mod_lt _ (by decide)⟩
    split_ifs with h
    · have := c.2.1 (sieve (by omega) h); dsimp only at this; omega
    · have := c.1; dsimp only at this; omega

private theorem countBound (n : ℕ) : Nat.count G n ≤ budget n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.count_succ]; exact (Nat.add_le_add_right ih _).trans (step n)

private theorem bound {n : ℕ} (hn : 78 ≤ n) : 6 * budget n < n := by
  unfold budget
  split_ifs with h
  · exact initCert ⟨n,h⟩ hn
  · have c := (largeCert ⟨n%210,Nat.mod_lt _ (by decide)⟩).2.2
    dsimp only at c
    unfold large
    omega
end PairSieve

theorem OMA.solution : OMA.R_oeis_a266948_R1_H2_R1.H2 := by
  intro x hx
  change ((Finset.range (x+1)).filter PairSieve.G).card ≤ x/6
  rw [← Nat.count_eq_card_filter_range]
  have := PairSieve.countBound (x+1)
  have := PairSieve.bound (n := x+1) (by omega)
  omega
