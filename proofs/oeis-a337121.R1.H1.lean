import OMAReductions.R_oeis_a337121_R1

-- Step oeis-a337121.R1.H1: hypothesis H1 of reduction oeis-a337121.R1
-- Credit: @vadimloginov
-- H1 := ∀ n : ℕ, 4 ≤ n → n ≤ 100 → 0 < a n

namespace OMA.P_oeis_a337121_R1_H1

open OMA.S_oeis_a337121

/-- The first 100 primes. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

theorem step : ∀ k < 99, nextPrime (L.getD k 0) = L.getD (k + 1) 0 := by
  decide +kernel

theorem prime0_eq : ∀ k, k < 100 → prime0 k = L.getD k 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    show nextPrime (prime0 k) = _
    rw [ih (by omega)]
    exact step k (by omega)

theorem M_pow (k : ℕ) (hk : 1 ≤ k) : M (2 ^ k) = 1 := by
  unfold M
  rw [Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
  simp

theorem M_pow_mul (k q : ℕ) (hk : 1 ≤ k) (hq : q.Prime) (hq2 : q ≠ 2) : M (2 ^ k * q) = q := by
  unfold M
  rw [Nat.primeFactors_mul (by positivity) hq.ne_zero,
    Nat.primeFactors_prime_pow (by omega) Nat.prime_two, hq.primeFactors]
  have h2 := hq.two_le
  have : (({2} ∪ {q} : Finset ℕ).filter (fun p => p ≠ 2)) = {q} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd h hx
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl, hq2⟩
  rw [this, Finset.sup_singleton]
  simp only [id]
  omega

theorem key (n p1 p2 m N : ℕ) (hN : pr n = N) (hM : M (p1 - p2) = m)
    (h1 : p1.Prime) (h2 : p2.Prime)
    (h : p1 ≠ 2 ∧ p2 ≠ 2 ∧ p2 < p1 ∧ p1 < N ∧ p2 < p1 + m ∧ p1 + p2 = N + m) : 0 < a n := by
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(p1, p2), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range, hN, hM]
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  exact ⟨⟨a4, by omega⟩, h1, h2, a1, a2, a3, a5, a6⟩

theorem keyQ (n p1 p2 k q N : ℕ) (hN : pr n = N) (hk : 1 ≤ k) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : p1 - p2 = 2 ^ k * q) (h1 : p1.Prime) (h2 : p2.Prime)
    (h : p1 ≠ 2 ∧ p2 ≠ 2 ∧ p2 < p1 ∧ p1 < N ∧ p2 < p1 + q ∧ p1 + p2 = N + q) : 0 < a n :=
  key n p1 p2 q N hN (by rw [hd]; exact M_pow_mul k q hk hq hq2) h1 h2 h

theorem key1 (n p1 p2 k N : ℕ) (hN : pr n = N) (hk : 1 ≤ k)
    (hd : p1 - p2 = 2 ^ k) (h1 : p1.Prime) (h2 : p2.Prime)
    (h : p1 ≠ 2 ∧ p2 ≠ 2 ∧ p2 < p1 ∧ p1 < N ∧ p2 < p1 + 1 ∧ p1 + p2 = N + 1) : 0 < a n :=
  key n p1 p2 1 N hN (by rw [hd]; exact M_pow k hk) h1 h2 h

theorem prv (n N : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 100) (h : L.getD (n - 1) 0 = N) : pr n = N := by
  unfold pr
  rw [prime0_eq _ (by omega), h]

end OMA.P_oeis_a337121_R1_H1

open OMA.P_oeis_a337121_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a337121_R1.H1 := by
  intro n h4 h100
  interval_cases n
  · exact key1 4 5 3 1 7 (prv 4 7 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 5 7 5 1 11 (prv 5 11 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 6 11 3 3 13 (prv 6 13 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 7 11 7 2 17 (prv 7 17 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 8 17 5 2 3 19 (prv 8 19 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 9 13 11 1 23 (prv 9 23 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 10 17 13 2 29 (prv 10 29 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 11 23 11 2 3 31 (prv 11 31 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 12 23 17 1 3 37 (prv 12 37 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 13 23 19 2 41 (prv 13 41 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 14 29 17 2 3 43 (prv 14 43 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 15 31 19 2 3 47 (prv 15 47 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 16 31 23 3 53 (prv 16 53 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 17 31 29 1 59 (prv 17 59 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 18 43 23 2 5 61 (prv 18 61 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 19 41 29 2 3 67 (prv 19 67 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 20 43 31 2 3 71 (prv 20 71 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 21 59 19 3 5 73 (prv 21 73 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 22 53 29 3 3 79 (prv 22 79 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 23 43 41 1 83 (prv 23 83 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 24 47 43 2 89 (prv 24 89 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 25 53 47 1 3 97 (prv 25 97 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 26 59 43 4 101 (prv 26 101 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 27 59 47 2 3 103 (prv 27 103 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 28 67 43 3 3 107 (prv 28 107 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 29 59 53 1 3 109 (prv 29 109 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 30 61 53 3 113 (prv 30 113 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 31 71 59 2 3 127 (prv 31 127 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 32 73 61 2 3 131 (prv 32 131 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 33 71 67 2 137 (prv 33 137 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 34 83 59 3 3 139 (prv 34 139 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 35 79 71 3 149 (prv 35 149 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 36 83 71 2 3 151 (prv 36 151 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 37 101 61 3 5 157 (prv 37 157 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 38 107 59 4 3 163 (prv 38 163 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 39 97 73 3 3 167 (prv 39 167 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 40 103 71 5 173 (prv 40 173 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 41 103 79 3 3 179 (prv 41 179 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 42 103 83 2 5 181 (prv 42 181 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 43 127 71 3 7 191 (prv 43 191 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 44 109 89 2 5 193 (prv 44 193 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 45 101 97 2 197 (prv 45 197 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 46 113 89 3 3 199 (prv 46 199 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 47 113 101 2 3 211 (prv 47 211 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 48 137 89 4 3 223 (prv 48 223 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 49 127 103 3 3 227 (prv 49 227 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 50 127 107 2 5 229 (prv 50 229 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 51 181 53 7 233 (prv 51 233 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 52 137 109 2 7 239 (prv 52 239 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 53 163 83 4 5 241 (prv 53 241 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 54 151 103 4 3 251 (prv 54 251 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 55 131 127 2 257 (prv 55 257 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 56 139 127 2 3 263 (prv 56 263 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 57 139 131 3 269 (prv 57 269 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 58 233 41 6 3 271 (prv 58 271 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 59 151 131 2 5 277 (prv 59 277 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 60 173 109 6 281 (prv 60 281 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 61 149 137 2 3 283 (prv 61 283 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 62 163 131 5 293 (prv 62 293 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 63 179 131 4 3 307 (prv 63 307 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 64 163 151 2 3 311 (prv 64 311 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 65 179 139 3 5 313 (prv 65 313 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 66 167 151 4 317 (prv 66 317 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 67 263 71 6 3 331 (prv 67 331 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 68 173 167 1 3 337 (prv 68 337 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 69 199 151 4 3 347 (prv 69 347 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 70 179 173 1 3 349 (prv 70 349 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 71 181 173 3 353 (prv 71 353 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 72 181 179 1 359 (prv 72 359 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 73 191 179 2 3 367 (prv 73 367 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 74 199 179 2 5 373 (prv 74 373 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 75 239 151 3 11 379 (prv 75 379 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 76 193 191 1 383 (prv 76 383 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 77 197 193 2 389 (prv 77 389 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 78 211 191 2 5 397 (prv 78 397 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 79 211 197 1 7 401 (prv 79 401 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 80 367 47 6 5 409 (prv 80 409 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 81 223 199 3 3 419 (prv 81 419 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 82 233 193 3 5 421 (prv 82 421 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 83 223 211 2 3 431 (prv 83 431 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 84 239 199 3 5 433 (prv 84 433 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 85 269 173 5 3 439 (prv 85 439 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 86 239 211 2 7 443 (prv 86 443 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 87 227 223 2 449 (prv 87 449 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 88 233 227 1 3 457 (prv 88 457 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 89 233 229 2 461 (prv 89 461 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 90 239 227 2 3 463 (prv 90 463 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 91 241 229 2 3 467 (prv 91 467 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 92 241 239 1 479 (prv 92 479 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 93 251 239 2 3 487 (prv 93 487 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 94 271 223 4 3 491 (prv 94 491 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 95 263 239 3 3 499 (prv 95 499 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 96 277 229 4 3 503 (prv 96 503 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 97 271 239 5 509 (prv 97 509 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key1 98 293 229 6 521 (prv 98 521 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 99 269 257 2 3 523 (prv 99 523 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyQ 100 283 263 2 5 541 (prv 100 541 (by norm_num) (by norm_num) rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
