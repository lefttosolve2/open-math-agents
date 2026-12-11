import OMAReductions.R_oeis_a005117_R1_H2_R1

-- Lucas powering and soundness adapted from @ehsanmok (lines 7-49):
-- https://github.com/lefttosolve2/open-math-agents/blob/7045fceedf157e73934e95d1687cf2a3e0e6999d/proofs/OeisA231577.conjecture.R1.H1.R1.H1.lean
namespace SquarefreeBases
open OMA.S_oeis_a005117

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf (p.log2 + 1) a (p - 1) p == 1 &&
    L.all (fun qk => pmf (p.log2 + 1) a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

inductive Cert where
  | small
  | lucas (g : ℕ) (factors : List (ℕ × ℕ × Cert))

def factorList (fs : List (ℕ × ℕ × Cert)) := fs.map (fun f => (f.1, f.2.1))

def valid : ℕ → ℕ → Cert → Bool
  | 0, _, _ => false
  | _ + 1, p, .small => decide p.Prime
  | d + 1, p, .lucas g fs =>
    decide (1 < p) && chk p g (factorList fs) && fs.all (fun f => valid d f.1 f.2.2)

theorem valid_prime (d p : ℕ) (c : Cert) (h : valid d p c = true) : p.Prime := by
  induction d generalizing p c with
  | zero => simp [valid] at h
  | succ d ih =>
    cases c with
    | small => simpa [valid] using h
    | lucas g fs =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      apply pratt p g (factorList fs) h.1.2 h.1.1
      intro q hq
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
      exact ih f.1 f.2.2 (h.2 f hf)


private def tab (i : ℕ) : ℕ := [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21].getD i 0

private def positiveSquarefree (k : ℕ) : Prop := 0 < k ∧ Squarefree k

private instance : DecidablePred positiveSquarefree :=
  fun k => inferInstanceAs (Decidable (0 < k ∧ Squarefree k))

private theorem tab_check : ∀ j : Fin 14,
    positiveSquarefree (tab j) ∧ Nat.count positiveSquarefree (tab j) = j.val := by
  decide +kernel

private theorem coeff_tab (i : ℕ) (hi : i < 14) : coeff i = tab i := by
  obtain ⟨hp, hc⟩ := tab_check ⟨i, hi⟩
  change Nat.nth positiveSquarefree i = tab i
  exact (congrArg (Nat.nth positiveSquarefree) hc.symm).trans (Nat.nth_count hp)

private theorem witness {n b : ℕ} (hn : 0 < n) (hu : n ≤ 14)
    (hb : tab (n-1) < b) (hmax : b ≤ (n+3)*(n+4))
    (c : Cert) (hc : valid 32 (∑ i ∈ Finset.range n, tab i * b ^ i) c = true) :
    ∃ b ∈ primeBases n, b ≤ (n+3)*(n+4) := by
  refine ⟨b, ⟨?_, ?_⟩, hmax⟩
  · rw [coeff_tab _ (by omega)]
    exact hb
  · have hsum : (∑ i ∈ Finset.range n, coeff i * b ^ i) =
        ∑ i ∈ Finset.range n, tab i * b ^ i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [coeff_tab i (lt_of_lt_of_le (Finset.mem_range.mp hi) hu)]
    rw [hsum]
    exact valid_prime _ _ _ hc

theorem solution : OMA.R_oeis_a005117_R1_H2_R1.H1 := by
  intro n hl hu
  interval_cases n
  · exact witness (b := 84) (by decide) (by decide) (by decide +kernel) (by decide)
      (.lucas 13 [(2, 3, .small), (3, 1, .small), (7, 1, .small), (11, 1, .small), (29, 1, .small), (1154911, 1, (.lucas 6 [(2, 1, .small), (3, 1, .small), (5, 1, .small), (137, 1, .small), (281, 1, .small)])), (47622919, 1, (.lucas 12 [(2, 1, .small), (3, 1, .small), (7, 1, .small), (107, 1, .small), (10597, 1, (.lucas 5 [(2, 2, .small), (3, 1, .small), (883, 1, .small)]))]))]) (by decide +kernel)
  · exact witness (b := 18) (by decide) (by decide) (by decide +kernel) (by decide)
      (.lucas 5 [(2, 3, .small), (3, 2, .small), (13, 1, .small), (307, 1, .small), (1823, 1, (.lucas 5 [(2, 1, .small), (911, 1, .small)])), (107827, 1, (.lucas 5 [(2, 1, .small), (3, 1, .small), (17971, 1, (.lucas 3 [(2, 1, .small), (3, 1, .small), (5, 1, .small), (599, 1, .small)]))]))]) (by decide +kernel)
  · exact witness (b := 18) (by decide) (by decide) (by decide +kernel) (by decide)
      (.lucas 5 [(2, 3, .small), (3, 2, .small), (7, 1, .small), (61, 1, .small), (37374686369, 1, (.lucas 3 [(2, 5, .small), (541, 1, .small), (2158889, 1, (.lucas 3 [(2, 3, .small), (421, 1, .small), (641, 1, .small)]))]))]) (by decide +kernel)
  · exact witness (b := 107) (by decide) (by decide) (by decide +kernel) (by decide)
      (.lucas 2 [(2, 1, .small), (5, 1, .small), (11, 1, .small), (107, 1, .small), (87165813838819, 1, (.lucas 7 [(2, 1, .small), (3, 1, .small), (11, 1, .small), (13, 1, .small), (227, 1, .small), (307, 1, .small), (983, 1, .small), (1483, 1, .small)])), (42061303, 1, (.lucas 3 [(2, 1, .small), (3, 3, .small), (778913, 1, (.lucas 3 [(2, 5, .small), (101, 1, .small), (241, 1, .small)]))]))]) (by decide +kernel)
  · exact witness (b := 210) (by decide) (by decide) (by decide +kernel) (by decide)
      (.lucas 29 [(2, 3, .small), (3, 1, .small), (5, 1, .small), (7, 1, .small), (11, 1, .small), (307, 1, .small), (7855487, 1, (.lucas 5 [(2, 1, .small), (47, 1, .small), (193, 1, .small), (433, 1, .small)])), (62143, 1, (.lucas 3 [(2, 1, .small), (3, 1, .small), (10357, 1, (.lucas 2 [(2, 2, .small), (3, 1, .small), (863, 1, .small)]))])), (23527160337419, 1, (.lucas 2 [(2, 1, .small), (11763580168709, 1, (.lucas 2 [(2, 2, .small), (2940895042177, 1, (.lucas 10 [(2, 7, .small), (3, 1, .small), (7, 1, .small), (13, 1, .small), (1019, 1, .small), (82591, 1, (.lucas 6 [(2, 1, .small), (3, 1, .small), (5, 1, .small), (2753, 1, (.lucas 3 [(2, 6, .small), (43, 1, .small)]))]))]))]))]))]) (by decide +kernel)

end SquarefreeBases

theorem OMA.solution : OMA.R_oeis_a005117_R1_H2_R1.H1 := SquarefreeBases.solution
