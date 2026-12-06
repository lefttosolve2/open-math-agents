import OMAReductions.R_OeisA238585_conjecture_3_R2

-- Step OeisA238585.conjecture_3.R2.H1
/-! For each `3 ≤ n ≤ 100`, `n ≠ 9`, an explicit prime `p < n` with `prime(n)² + (prime(p) - 1)²` prime.
The needed values `Nat.nth Nat.Prime k` come from `Nat.nth_count` with a kernel-evaluated prime
count; the final primality is checked by `norm_num`. -/
namespace OMA.P_OeisA238585_c3

theorem nth_eq (v k : ℕ) (hv : Nat.Prime v) (hc : Nat.count Nat.Prime v = k) :
    Nat.nth Nat.Prime k = v := by
  rw [← hc]
  exact Nat.nth_count hv

theorem t1 : Nat.nth Nat.Prime 1 = 3 := nth_eq 3 1 (by norm_num) (by decide +kernel)
theorem t2 : Nat.nth Nat.Prime 2 = 5 := nth_eq 5 2 (by norm_num) (by decide +kernel)
theorem t3 : Nat.nth Nat.Prime 3 = 7 := nth_eq 7 3 (by norm_num) (by decide +kernel)
theorem t4 : Nat.nth Nat.Prime 4 = 11 := nth_eq 11 4 (by norm_num) (by decide +kernel)
theorem t5 : Nat.nth Nat.Prime 5 = 13 := nth_eq 13 5 (by norm_num) (by decide +kernel)
theorem t6 : Nat.nth Nat.Prime 6 = 17 := nth_eq 17 6 (by norm_num) (by decide +kernel)
theorem t7 : Nat.nth Nat.Prime 7 = 19 := nth_eq 19 7 (by norm_num) (by decide +kernel)
theorem t9 : Nat.nth Nat.Prime 9 = 29 := nth_eq 29 9 (by norm_num) (by decide +kernel)
theorem t10 : Nat.nth Nat.Prime 10 = 31 := nth_eq 31 10 (by norm_num) (by decide +kernel)
theorem t11 : Nat.nth Nat.Prime 11 = 37 := nth_eq 37 11 (by norm_num) (by decide +kernel)
theorem t12 : Nat.nth Nat.Prime 12 = 41 := nth_eq 41 12 (by norm_num) (by decide +kernel)
theorem t13 : Nat.nth Nat.Prime 13 = 43 := nth_eq 43 13 (by norm_num) (by decide +kernel)
theorem t14 : Nat.nth Nat.Prime 14 = 47 := nth_eq 47 14 (by norm_num) (by decide +kernel)
theorem t15 : Nat.nth Nat.Prime 15 = 53 := nth_eq 53 15 (by norm_num) (by decide +kernel)
theorem t16 : Nat.nth Nat.Prime 16 = 59 := nth_eq 59 16 (by norm_num) (by decide +kernel)
theorem t17 : Nat.nth Nat.Prime 17 = 61 := nth_eq 61 17 (by norm_num) (by decide +kernel)
theorem t18 : Nat.nth Nat.Prime 18 = 67 := nth_eq 67 18 (by norm_num) (by decide +kernel)
theorem t19 : Nat.nth Nat.Prime 19 = 71 := nth_eq 71 19 (by norm_num) (by decide +kernel)
theorem t20 : Nat.nth Nat.Prime 20 = 73 := nth_eq 73 20 (by norm_num) (by decide +kernel)
theorem t21 : Nat.nth Nat.Prime 21 = 79 := nth_eq 79 21 (by norm_num) (by decide +kernel)
theorem t22 : Nat.nth Nat.Prime 22 = 83 := nth_eq 83 22 (by norm_num) (by decide +kernel)
theorem t23 : Nat.nth Nat.Prime 23 = 89 := nth_eq 89 23 (by norm_num) (by decide +kernel)
theorem t24 : Nat.nth Nat.Prime 24 = 97 := nth_eq 97 24 (by norm_num) (by decide +kernel)
theorem t25 : Nat.nth Nat.Prime 25 = 101 := nth_eq 101 25 (by norm_num) (by decide +kernel)
theorem t26 : Nat.nth Nat.Prime 26 = 103 := nth_eq 103 26 (by norm_num) (by decide +kernel)
theorem t27 : Nat.nth Nat.Prime 27 = 107 := nth_eq 107 27 (by norm_num) (by decide +kernel)
theorem t28 : Nat.nth Nat.Prime 28 = 109 := nth_eq 109 28 (by norm_num) (by decide +kernel)
theorem t29 : Nat.nth Nat.Prime 29 = 113 := nth_eq 113 29 (by norm_num) (by decide +kernel)
theorem t30 : Nat.nth Nat.Prime 30 = 127 := nth_eq 127 30 (by norm_num) (by decide +kernel)
theorem t31 : Nat.nth Nat.Prime 31 = 131 := nth_eq 131 31 (by norm_num) (by decide +kernel)
theorem t32 : Nat.nth Nat.Prime 32 = 137 := nth_eq 137 32 (by norm_num) (by decide +kernel)
theorem t33 : Nat.nth Nat.Prime 33 = 139 := nth_eq 139 33 (by norm_num) (by decide +kernel)
theorem t34 : Nat.nth Nat.Prime 34 = 149 := nth_eq 149 34 (by norm_num) (by decide +kernel)
theorem t35 : Nat.nth Nat.Prime 35 = 151 := nth_eq 151 35 (by norm_num) (by decide +kernel)
theorem t36 : Nat.nth Nat.Prime 36 = 157 := nth_eq 157 36 (by norm_num) (by decide +kernel)
theorem t37 : Nat.nth Nat.Prime 37 = 163 := nth_eq 163 37 (by norm_num) (by decide +kernel)
theorem t38 : Nat.nth Nat.Prime 38 = 167 := nth_eq 167 38 (by norm_num) (by decide +kernel)
theorem t39 : Nat.nth Nat.Prime 39 = 173 := nth_eq 173 39 (by norm_num) (by decide +kernel)
theorem t40 : Nat.nth Nat.Prime 40 = 179 := nth_eq 179 40 (by norm_num) (by decide +kernel)
theorem t41 : Nat.nth Nat.Prime 41 = 181 := nth_eq 181 41 (by norm_num) (by decide +kernel)
theorem t42 : Nat.nth Nat.Prime 42 = 191 := nth_eq 191 42 (by norm_num) (by decide +kernel)
theorem t43 : Nat.nth Nat.Prime 43 = 193 := nth_eq 193 43 (by norm_num) (by decide +kernel)
theorem t44 : Nat.nth Nat.Prime 44 = 197 := nth_eq 197 44 (by norm_num) (by decide +kernel)
theorem t45 : Nat.nth Nat.Prime 45 = 199 := nth_eq 199 45 (by norm_num) (by decide +kernel)
theorem t46 : Nat.nth Nat.Prime 46 = 211 := nth_eq 211 46 (by norm_num) (by decide +kernel)
theorem t47 : Nat.nth Nat.Prime 47 = 223 := nth_eq 223 47 (by norm_num) (by decide +kernel)
theorem t48 : Nat.nth Nat.Prime 48 = 227 := nth_eq 227 48 (by norm_num) (by decide +kernel)
theorem t49 : Nat.nth Nat.Prime 49 = 229 := nth_eq 229 49 (by norm_num) (by decide +kernel)
theorem t50 : Nat.nth Nat.Prime 50 = 233 := nth_eq 233 50 (by norm_num) (by decide +kernel)
theorem t51 : Nat.nth Nat.Prime 51 = 239 := nth_eq 239 51 (by norm_num) (by decide +kernel)
theorem t52 : Nat.nth Nat.Prime 52 = 241 := nth_eq 241 52 (by norm_num) (by decide +kernel)
theorem t53 : Nat.nth Nat.Prime 53 = 251 := nth_eq 251 53 (by norm_num) (by decide +kernel)
theorem t54 : Nat.nth Nat.Prime 54 = 257 := nth_eq 257 54 (by norm_num) (by decide +kernel)
theorem t55 : Nat.nth Nat.Prime 55 = 263 := nth_eq 263 55 (by norm_num) (by decide +kernel)
theorem t56 : Nat.nth Nat.Prime 56 = 269 := nth_eq 269 56 (by norm_num) (by decide +kernel)
theorem t57 : Nat.nth Nat.Prime 57 = 271 := nth_eq 271 57 (by norm_num) (by decide +kernel)
theorem t58 : Nat.nth Nat.Prime 58 = 277 := nth_eq 277 58 (by norm_num) (by decide +kernel)
theorem t59 : Nat.nth Nat.Prime 59 = 281 := nth_eq 281 59 (by norm_num) (by decide +kernel)
theorem t60 : Nat.nth Nat.Prime 60 = 283 := nth_eq 283 60 (by norm_num) (by decide +kernel)
theorem t61 : Nat.nth Nat.Prime 61 = 293 := nth_eq 293 61 (by norm_num) (by decide +kernel)
theorem t62 : Nat.nth Nat.Prime 62 = 307 := nth_eq 307 62 (by norm_num) (by decide +kernel)
theorem t63 : Nat.nth Nat.Prime 63 = 311 := nth_eq 311 63 (by norm_num) (by decide +kernel)
theorem t64 : Nat.nth Nat.Prime 64 = 313 := nth_eq 313 64 (by norm_num) (by decide +kernel)
theorem t65 : Nat.nth Nat.Prime 65 = 317 := nth_eq 317 65 (by norm_num) (by decide +kernel)
theorem t66 : Nat.nth Nat.Prime 66 = 331 := nth_eq 331 66 (by norm_num) (by decide +kernel)
theorem t67 : Nat.nth Nat.Prime 67 = 337 := nth_eq 337 67 (by norm_num) (by decide +kernel)
theorem t68 : Nat.nth Nat.Prime 68 = 347 := nth_eq 347 68 (by norm_num) (by decide +kernel)
theorem t69 : Nat.nth Nat.Prime 69 = 349 := nth_eq 349 69 (by norm_num) (by decide +kernel)
theorem t70 : Nat.nth Nat.Prime 70 = 353 := nth_eq 353 70 (by norm_num) (by decide +kernel)
theorem t71 : Nat.nth Nat.Prime 71 = 359 := nth_eq 359 71 (by norm_num) (by decide +kernel)
theorem t72 : Nat.nth Nat.Prime 72 = 367 := nth_eq 367 72 (by norm_num) (by decide +kernel)
theorem t73 : Nat.nth Nat.Prime 73 = 373 := nth_eq 373 73 (by norm_num) (by decide +kernel)
theorem t74 : Nat.nth Nat.Prime 74 = 379 := nth_eq 379 74 (by norm_num) (by decide +kernel)
theorem t75 : Nat.nth Nat.Prime 75 = 383 := nth_eq 383 75 (by norm_num) (by decide +kernel)
theorem t76 : Nat.nth Nat.Prime 76 = 389 := nth_eq 389 76 (by norm_num) (by decide +kernel)
theorem t77 : Nat.nth Nat.Prime 77 = 397 := nth_eq 397 77 (by norm_num) (by decide +kernel)
theorem t78 : Nat.nth Nat.Prime 78 = 401 := nth_eq 401 78 (by norm_num) (by decide +kernel)
theorem t79 : Nat.nth Nat.Prime 79 = 409 := nth_eq 409 79 (by norm_num) (by decide +kernel)
theorem t80 : Nat.nth Nat.Prime 80 = 419 := nth_eq 419 80 (by norm_num) (by decide +kernel)
theorem t81 : Nat.nth Nat.Prime 81 = 421 := nth_eq 421 81 (by norm_num) (by decide +kernel)
theorem t82 : Nat.nth Nat.Prime 82 = 431 := nth_eq 431 82 (by norm_num) (by decide +kernel)
theorem t83 : Nat.nth Nat.Prime 83 = 433 := nth_eq 433 83 (by norm_num) (by decide +kernel)
theorem t84 : Nat.nth Nat.Prime 84 = 439 := nth_eq 439 84 (by norm_num) (by decide +kernel)
theorem t85 : Nat.nth Nat.Prime 85 = 443 := nth_eq 443 85 (by norm_num) (by decide +kernel)
theorem t86 : Nat.nth Nat.Prime 86 = 449 := nth_eq 449 86 (by norm_num) (by decide +kernel)
theorem t87 : Nat.nth Nat.Prime 87 = 457 := nth_eq 457 87 (by norm_num) (by decide +kernel)
theorem t88 : Nat.nth Nat.Prime 88 = 461 := nth_eq 461 88 (by norm_num) (by decide +kernel)
theorem t89 : Nat.nth Nat.Prime 89 = 463 := nth_eq 463 89 (by norm_num) (by decide +kernel)
theorem t90 : Nat.nth Nat.Prime 90 = 467 := nth_eq 467 90 (by norm_num) (by decide +kernel)
theorem t91 : Nat.nth Nat.Prime 91 = 479 := nth_eq 479 91 (by norm_num) (by decide +kernel)
theorem t92 : Nat.nth Nat.Prime 92 = 487 := nth_eq 487 92 (by norm_num) (by decide +kernel)
theorem t93 : Nat.nth Nat.Prime 93 = 491 := nth_eq 491 93 (by norm_num) (by decide +kernel)
theorem t94 : Nat.nth Nat.Prime 94 = 499 := nth_eq 499 94 (by norm_num) (by decide +kernel)
theorem t95 : Nat.nth Nat.Prime 95 = 503 := nth_eq 503 95 (by norm_num) (by decide +kernel)
theorem t96 : Nat.nth Nat.Prime 96 = 509 := nth_eq 509 96 (by norm_num) (by decide +kernel)
theorem t97 : Nat.nth Nat.Prime 97 = 521 := nth_eq 521 97 (by norm_num) (by decide +kernel)
theorem t98 : Nat.nth Nat.Prime 98 = 523 := nth_eq 523 98 (by norm_num) (by decide +kernel)
theorem t99 : Nat.nth Nat.Prime 99 = 541 := nth_eq 541 99 (by norm_num) (by decide +kernel)

end OMA.P_OeisA238585_c3

theorem OMA.solution : OMA.R_OeisA238585_conjecture_3_R2.H1 := by
  intro n h3 h100 h9
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t2]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (4 : ℕ) - 1 = 3 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t3]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (5 : ℕ) - 1 = 4 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t4]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (6 : ℕ) - 1 = 5 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t5]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (7 : ℕ) - 1 = 6 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t6]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (8 : ℕ) - 1 = 7 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t7]; norm_num⟩
  · exact absurd rfl h9
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (10 : ℕ) - 1 = 9 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t9]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (11 : ℕ) - 1 = 10 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t10]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (12 : ℕ) - 1 = 11 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t11]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (13 : ℕ) - 1 = 12 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t12]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (14 : ℕ) - 1 = 13 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t13]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (15 : ℕ) - 1 = 14 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t14]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (16 : ℕ) - 1 = 15 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t15]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (17 : ℕ) - 1 = 16 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t16]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (18 : ℕ) - 1 = 17 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t17]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (19 : ℕ) - 1 = 18 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t18]; norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by simp only [show (7 : ℕ) - 1 = 6 from rfl, show (20 : ℕ) - 1 = 19 from rfl, OMA.P_OeisA238585_c3.t6, OMA.P_OeisA238585_c3.t19]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (21 : ℕ) - 1 = 20 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t20]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (22 : ℕ) - 1 = 21 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t21]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (23 : ℕ) - 1 = 22 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t22]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (24 : ℕ) - 1 = 23 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t23]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (25 : ℕ) - 1 = 24 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t24]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (26 : ℕ) - 1 = 25 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t25]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (27 : ℕ) - 1 = 26 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t26]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (28 : ℕ) - 1 = 27 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t27]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (29 : ℕ) - 1 = 28 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t28]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (30 : ℕ) - 1 = 29 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t29]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (31 : ℕ) - 1 = 30 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t30]; norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by simp only [show (7 : ℕ) - 1 = 6 from rfl, show (32 : ℕ) - 1 = 31 from rfl, OMA.P_OeisA238585_c3.t6, OMA.P_OeisA238585_c3.t31]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (33 : ℕ) - 1 = 32 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t32]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (34 : ℕ) - 1 = 33 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t33]; norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by simp only [show (13 : ℕ) - 1 = 12 from rfl, show (35 : ℕ) - 1 = 34 from rfl, OMA.P_OeisA238585_c3.t12, OMA.P_OeisA238585_c3.t34]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (36 : ℕ) - 1 = 35 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t35]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (37 : ℕ) - 1 = 36 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t36]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (38 : ℕ) - 1 = 37 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t37]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (39 : ℕ) - 1 = 38 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t38]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (40 : ℕ) - 1 = 39 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t39]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (41 : ℕ) - 1 = 40 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t40]; norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by simp only [show (13 : ℕ) - 1 = 12 from rfl, show (42 : ℕ) - 1 = 41 from rfl, OMA.P_OeisA238585_c3.t12, OMA.P_OeisA238585_c3.t41]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (43 : ℕ) - 1 = 42 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t42]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (44 : ℕ) - 1 = 43 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t43]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (45 : ℕ) - 1 = 44 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t44]; norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by simp only [show (7 : ℕ) - 1 = 6 from rfl, show (46 : ℕ) - 1 = 45 from rfl, OMA.P_OeisA238585_c3.t6, OMA.P_OeisA238585_c3.t45]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (47 : ℕ) - 1 = 46 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t46]; norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by simp only [show (13 : ℕ) - 1 = 12 from rfl, show (48 : ℕ) - 1 = 47 from rfl, OMA.P_OeisA238585_c3.t12, OMA.P_OeisA238585_c3.t47]; norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by simp only [show (13 : ℕ) - 1 = 12 from rfl, show (49 : ℕ) - 1 = 48 from rfl, OMA.P_OeisA238585_c3.t12, OMA.P_OeisA238585_c3.t48]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (50 : ℕ) - 1 = 49 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t49]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (51 : ℕ) - 1 = 50 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t50]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (52 : ℕ) - 1 = 51 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t51]; norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by simp only [show (7 : ℕ) - 1 = 6 from rfl, show (53 : ℕ) - 1 = 52 from rfl, OMA.P_OeisA238585_c3.t6, OMA.P_OeisA238585_c3.t52]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (54 : ℕ) - 1 = 53 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t53]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (55 : ℕ) - 1 = 54 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t54]; norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by simp only [show (13 : ℕ) - 1 = 12 from rfl, show (56 : ℕ) - 1 = 55 from rfl, OMA.P_OeisA238585_c3.t12, OMA.P_OeisA238585_c3.t55]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (57 : ℕ) - 1 = 56 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t56]; norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by simp only [show (13 : ℕ) - 1 = 12 from rfl, show (58 : ℕ) - 1 = 57 from rfl, OMA.P_OeisA238585_c3.t12, OMA.P_OeisA238585_c3.t57]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (59 : ℕ) - 1 = 58 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t58]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (60 : ℕ) - 1 = 59 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t59]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (61 : ℕ) - 1 = 60 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t60]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (62 : ℕ) - 1 = 61 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t61]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (63 : ℕ) - 1 = 62 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t62]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (64 : ℕ) - 1 = 63 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t63]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (65 : ℕ) - 1 = 64 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t64]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (66 : ℕ) - 1 = 65 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t65]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (67 : ℕ) - 1 = 66 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t66]; norm_num⟩
  · exact ⟨17, by norm_num, by norm_num, by simp only [show (17 : ℕ) - 1 = 16 from rfl, show (68 : ℕ) - 1 = 67 from rfl, OMA.P_OeisA238585_c3.t16, OMA.P_OeisA238585_c3.t67]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (69 : ℕ) - 1 = 68 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t68]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (70 : ℕ) - 1 = 69 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t69]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (71 : ℕ) - 1 = 70 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t70]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (72 : ℕ) - 1 = 71 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t71]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (73 : ℕ) - 1 = 72 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t72]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (74 : ℕ) - 1 = 73 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t73]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (75 : ℕ) - 1 = 74 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t74]; norm_num⟩
  · exact ⟨17, by norm_num, by norm_num, by simp only [show (17 : ℕ) - 1 = 16 from rfl, show (76 : ℕ) - 1 = 75 from rfl, OMA.P_OeisA238585_c3.t16, OMA.P_OeisA238585_c3.t75]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (77 : ℕ) - 1 = 76 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t76]; norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by simp only [show (13 : ℕ) - 1 = 12 from rfl, show (78 : ℕ) - 1 = 77 from rfl, OMA.P_OeisA238585_c3.t12, OMA.P_OeisA238585_c3.t77]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (79 : ℕ) - 1 = 78 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t78]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (80 : ℕ) - 1 = 79 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t79]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (81 : ℕ) - 1 = 80 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t80]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (82 : ℕ) - 1 = 81 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t81]; norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by simp only [show (13 : ℕ) - 1 = 12 from rfl, show (83 : ℕ) - 1 = 82 from rfl, OMA.P_OeisA238585_c3.t12, OMA.P_OeisA238585_c3.t82]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (84 : ℕ) - 1 = 83 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t83]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (85 : ℕ) - 1 = 84 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t84]; norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by simp only [show (23 : ℕ) - 1 = 22 from rfl, show (86 : ℕ) - 1 = 85 from rfl, OMA.P_OeisA238585_c3.t22, OMA.P_OeisA238585_c3.t85]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (87 : ℕ) - 1 = 86 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t86]; norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by simp only [show (23 : ℕ) - 1 = 22 from rfl, show (88 : ℕ) - 1 = 87 from rfl, OMA.P_OeisA238585_c3.t22, OMA.P_OeisA238585_c3.t87]; norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by simp only [show (7 : ℕ) - 1 = 6 from rfl, show (89 : ℕ) - 1 = 88 from rfl, OMA.P_OeisA238585_c3.t6, OMA.P_OeisA238585_c3.t88]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (90 : ℕ) - 1 = 89 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t89]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (91 : ℕ) - 1 = 90 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t90]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (92 : ℕ) - 1 = 91 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t91]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (93 : ℕ) - 1 = 92 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t92]; norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by simp only [show (7 : ℕ) - 1 = 6 from rfl, show (94 : ℕ) - 1 = 93 from rfl, OMA.P_OeisA238585_c3.t6, OMA.P_OeisA238585_c3.t93]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by simp only [show (3 : ℕ) - 1 = 2 from rfl, show (95 : ℕ) - 1 = 94 from rfl, OMA.P_OeisA238585_c3.t2, OMA.P_OeisA238585_c3.t94]; norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by simp only [show (2 : ℕ) - 1 = 1 from rfl, show (96 : ℕ) - 1 = 95 from rfl, OMA.P_OeisA238585_c3.t1, OMA.P_OeisA238585_c3.t95]; norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by simp only [show (19 : ℕ) - 1 = 18 from rfl, show (97 : ℕ) - 1 = 96 from rfl, OMA.P_OeisA238585_c3.t18, OMA.P_OeisA238585_c3.t96]; norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by simp only [show (11 : ℕ) - 1 = 10 from rfl, show (98 : ℕ) - 1 = 97 from rfl, OMA.P_OeisA238585_c3.t10, OMA.P_OeisA238585_c3.t97]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by simp only [show (5 : ℕ) - 1 = 4 from rfl, show (99 : ℕ) - 1 = 98 from rfl, OMA.P_OeisA238585_c3.t4, OMA.P_OeisA238585_c3.t98]; norm_num⟩
  · exact ⟨43, by norm_num, by norm_num, by simp only [show (43 : ℕ) - 1 = 42 from rfl, show (100 : ℕ) - 1 = 99 from rfl, OMA.P_OeisA238585_c3.t42, OMA.P_OeisA238585_c3.t99]; norm_num⟩
