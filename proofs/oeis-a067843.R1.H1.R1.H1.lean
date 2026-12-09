import OMAReductions.R_oeis_a067843_R1_H1_R1

/-!
# Step H1 of reduction oeis-a067843.R1.H1.R1

Suppose `N = 2 phi(N) + 3`, so `2 phi(N) < N`. Euler's product formula
`phi(N) * prod p = N * prod (p - 1)` (products over the prime factors of `N`) turns this into
`2 * prod (p - 1) < prod p`. Every prime factor `p` satisfies `p % 3 = 2` and `p ≠ 2`.

`L` lists the 32 smallest primes `q` with `q % 3 = 2` and `q ≠ 2` (from 5 to 293), and
`pA k`, `pB k` are the products of `q` and of `q - 1` over the first `k` entries of `L`.
A kernel computation (`ratio_check`) gives `pA k < 2 * pB k` for every `k ≤ 32`.

The main lemma `main_bound`: for a set `s` of at most 32 such primes,
`prod p * pB (card s) ≤ prod (p - 1) * pA (card s)`. It is proved by induction on `s`, removing
its largest element `a`. With `k = card s`, the element `a` is at least the entry `q` of `L` at
index `k`: otherwise all `k + 1` elements of `insert a s` are entries of `L` below `q`
(`mem_L`, from the kernel check `sieve_check`), and there are only `k` of those (`count_check`).
Then `a * (q - 1) ≤ (a - 1) * q` gives the induction step.
-/

namespace Q20A067843

/-- The 32 smallest primes `q` with `q % 3 = 2` and `q ≠ 2`. -/
def L : List ℕ :=
  [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179,
    191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293]

/-- Product of the first `k` entries of `L`. -/
def pA : ℕ → ℕ
  | 0 => 1
  | k + 1 => pA k * L.getD k 0

/-- Product of the first `k` entries of `L`, each decreased by one. -/
def pB : ℕ → ℕ
  | 0 => 1
  | k + 1 => pB k * (L.getD k 0 - 1)

theorem ratio_check : ∀ k, k < 33 → pA k < 2 * pB k := by
  decide +kernel

theorem L_le : ∀ k, k < 32 → L.getD k 0 ≤ 293 := by
  decide +kernel

theorem count_check : ∀ k, k < 32 → (L.filter (fun x => decide (x < L.getD k 0))).length ≤ k := by
  decide +kernel

theorem sieve_check : ∀ n, n < 293 → n % 3 = 2 → n ∈ L ∨ n = 2 ∨ (n % 2 = 0 ∧ 2 < n) ∨
    (n % 5 = 0 ∧ 5 < n) ∨ (n % 7 = 0 ∧ 7 < n) ∨ (n % 11 = 0 ∧ 11 < n) ∨
    (n % 13 = 0 ∧ 13 < n) := by
  decide +kernel

theorem not_prime_of_mod {n d : ℕ} (hn : n.Prime) (hd : 2 ≤ d) (hdn : n % d = 0) (hlt : d < n) :
    False := by
  have h := hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdn)
  omega

theorem mem_L {n : ℕ} (hn : n < 293) (hp : n.Prime) (h3 : n % 3 = 2) (h2 : n ≠ 2) : n ∈ L := by
  rcases sieve_check n hn h3 with h | h | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ |
    ⟨h1, h1'⟩
  · exact h
  · exact absurd h h2
  all_goals exact (not_prime_of_mod hp (by norm_num) h1 h1').elim

theorem key_ineq (a q : ℕ) (h : q ≤ a) : a * (q - 1) ≤ (a - 1) * q := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith

theorem step_arith {a P M x y q : ℕ} (ih : P * y ≤ M * x) (hq : q ≤ a) :
    a * P * (y * (q - 1)) ≤ (a - 1) * M * (x * q) := by
  have key := key_ineq a q hq
  calc a * P * (y * (q - 1)) = (P * y) * (a * (q - 1)) := by ring
    _ ≤ (M * x) * ((a - 1) * q) := Nat.mul_le_mul ih key
    _ = (a - 1) * M * (x * q) := by ring

theorem main_bound (s : Finset ℕ) : (∀ p ∈ s, p.Prime ∧ p % 3 = 2 ∧ p ≠ 2) → s.card ≤ 32 →
    (∏ p ∈ s, p) * pB s.card ≤ (∏ p ∈ s, (p - 1)) * pA s.card := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro _ _
    simp [pA, pB]
  | insert a s hlt ih =>
    intro hgood hcard
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem ha] at hcard ⊢
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hk : s.card < 32 := by omega
    have ih' := ih (fun p hp => hgood p (Finset.mem_insert_of_mem hp)) (by omega)
    have hqa : L.getD s.card 0 ≤ a := by
      by_contra hcon
      have hlt' : a < L.getD s.card 0 := by omega
      have hq293 : L.getD s.card 0 ≤ 293 := L_le s.card hk
      have hsub : insert a s ⊆ (L.filter (fun x => decide (x < L.getD s.card 0))).toFinset := by
        intro x hx
        have hxa : x ≤ a := by
          rcases Finset.mem_insert.mp hx with h | h
          · exact le_of_eq h
          · exact (hlt x h).le
        obtain ⟨hxp, hx3, hx2⟩ := hgood x hx
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨mem_L (by omega) hxp hx3 hx2, decide_eq_true (by omega)⟩
      have h1 := Finset.card_le_card hsub
      have h2 := List.toFinset_card_le (L.filter (fun x => decide (x < L.getD s.card 0)))
      have h3 := count_check s.card hk
      rw [Finset.card_insert_of_notMem ha] at h1
      omega
    rw [show pA (s.card + 1) = pA s.card * L.getD s.card 0 from rfl,
      show pB (s.card + 1) = pB s.card * (L.getD s.card 0 - 1) from rfl]
    exact step_arith ih' hqa

theorem final_arith {N t P M a b : ℕ} (htot : t * P = N * M) (hml : P * b ≤ M * a)
    (hf : a < 2 * b) (hN : N = 2 * t + 3) (hP : 0 < P) (hM : 0 < M) : False := by
  have e1 : 2 * M < P := by
    have h : N * (2 * M) < N * P := by
      have h1 : N * (2 * M) = (2 * t) * P := by
        calc N * (2 * M) = 2 * (N * M) := by ring
          _ = 2 * (t * P) := by rw [htot]
          _ = (2 * t) * P := by ring
      rw [h1]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hP
    exact Nat.lt_of_mul_lt_mul_left h
  have e2 : P < 2 * M := by
    have h : P * b < (2 * M) * b := by
      calc P * b ≤ M * a := hml
        _ < M * (2 * b) := Nat.mul_lt_mul_of_pos_left hf hM
        _ = (2 * M) * b := by ring
    exact Nat.lt_of_mul_lt_mul_right h
  omega

end Q20A067843

open Q20A067843 in
theorem OMA.solution : OMA.R_oeis_a067843_R1_H1_R1.H1 := by
  intro N _hsq hcop hmod hcard hN
  have hgood : ∀ p ∈ N.primeFactors, p.Prime ∧ p % 3 = 2 ∧ p ≠ 2 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, hmod p hp, ?_⟩
    rintro rfl
    have hg : Nat.gcd N 6 = 1 := hcop
    have h2N : 2 ∣ N := Nat.dvd_of_mem_primeFactors hp
    have h21 : 2 ∣ Nat.gcd N 6 := Nat.dvd_gcd h2N (by norm_num)
    rw [hg] at h21
    omega
  have hml := main_bound N.primeFactors hgood (by omega)
  have hf := ratio_check N.primeFactors.card (by omega)
  have htot := Nat.totient_mul_prod_primeFactors N
  have hP : 0 < ∏ p ∈ N.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hM : 0 < ∏ p ∈ N.primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  exact final_arith htot hml hf hN hP hM
