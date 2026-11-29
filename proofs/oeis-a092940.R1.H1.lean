import OMAReductions.R_oeis_a092940_R1

open OMA.S_oeis_a092940 in
private lemma pr {n p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p + 1 = n) : prime n = p := by
  subst hc; simp [prime, Nat.nth_count hp]

open OMA.S_oeis_a092940 in
private lemma big {n : ℕ} (p q : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p + 1 = n)
    (hq : q.Prime) (hq2 : (2 * p - q).Prime) (h1 : p < q) (h2 : q < 2 * p) (h3 : 3 ≤ n) :
    a n = prime n ↔ n = 1 ∨ n = 2 := by
  have e := pr hp hc
  have hle : q ≤ a n := by
    unfold a; rw [e]
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hq, hq2⟩)
  constructor
  · intro h; omega
  · intro h; omega

open OMA.S_oeis_a092940 in

theorem OMA.solution : OMA.R_oeis_a092940_R1.H1 := by
  intro n h1 h100
  interval_cases n
  · have e : prime 1 = 2 := pr Nat.prime_two (by decide +kernel)
    have h : a 1 = 2 := by unfold a; rw [e]; decide +kernel
    rw [h, e]; simp
  · have e : prime 2 = 3 := pr Nat.prime_three (by decide +kernel)
    have h : a 2 = 3 := by unfold a; rw [e]; decide +kernel
    rw [h, e]; simp
  · exact big 5 7 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 7 11 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 11 17 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 13 19 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 17 23 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 19 31 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 23 29 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 29 41 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 31 43 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 37 43 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 41 53 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 43 67 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 47 53 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 53 59 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 59 71 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 61 79 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 67 73 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 71 83 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 73 79 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 79 97 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 83 107 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 89 107 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 97 127 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 101 113 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 103 109 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 107 113 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 109 139 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 113 137 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 127 151 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 131 149 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 137 167 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 139 151 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 149 167 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 151 163 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 157 163 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 163 199 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 167 197 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 173 179 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 179 191 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 181 199 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 191 233 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 193 223 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 197 227 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 199 241 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 211 223 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 223 283 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 227 257 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 229 277 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 233 239 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 239 251 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 241 271 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 251 263 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 257 263 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 263 269 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 269 281 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 271 313 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 277 283 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 281 293 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 283 337 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 293 317 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 307 331 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 311 353 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 313 349 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 317 353 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 331 349 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 337 367 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 347 383 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 349 367 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 353 359 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 359 401 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 367 397 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 373 379 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 379 409 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 383 419 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 389 419 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 397 421 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 401 419 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 409 421 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 419 449 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 421 433 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 431 443 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 433 457 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 439 457 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 443 467 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 449 467 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 457 541 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 461 479 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 463 487 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 467 491 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 479 491 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 487 541 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 491 503 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 499 541 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 503 557 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 509 557 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 521 563 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 523 547 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact big 541 619 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
