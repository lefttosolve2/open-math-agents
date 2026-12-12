import OMAReductions.R_oeis_a242248_R1

/-!
For each possible base-two order d up to 128, factor 2^d-1 into
factors below d^5 and certified primes. The latter come with a joint
witness, also used to certify primality. All arithmetic is checked
by the kernel. Beyond the table, split the problem at the residue class
of the witness modulo the base-two order.
-/
namespace OMA.R_oeis_a242248_R1_H2_R1
open OMA.S_oeis_a242248

-- The accumulator adapts powModK to a local calculation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/OeisA117545.conjecture.R1.H1.lean#L116-L126 (via LTS Wiki)
-- For the Lucas list criterion compare:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H2.R2.lean#L122-L131 (via LTS Wiki)
private theorem certify (p g : ℕ) (L : List ℕ) (triple : Bool)
    (pr : ∀ q ∈ L, Nat.Prime q) :
    let aux : ℕ → ℕ → ℕ → ℕ → ℕ :=
      Nat.rec (fun _ _ _ => 0) (fun _ f a n c =>
        if n = 0 then c % p
        else f (a*a % p) (n/2) (if n%2 = 0 then c else a*c % p))
    let F (a n : ℕ) := aux (n+1) (a%p) n 1
    let test (a : ℕ) := (F a (p-1) == 1) &&
      L.all (fun r => F a ((p-1)/r) != 1)
    (1 < p ∧ L.prod = p-1 ∧ test g = true ∧
      (triple = true → 0 < g ∧ g < p ∧ test (2^g-1) = true ∧ test (g-1).factorial = true)) →
    p.Prime ∧ (triple = true → ∃ x : ℕ, 0 < x ∧ x < p ∧ IsPrimitiveRootMod x p ∧
      IsPrimitiveRootMod (2^x-1) p ∧ IsPrimitiveRootMod (x-1).factorial p) := by
  intro aux F test cert
  obtain ⟨hp,fac,hg,extra⟩ := cert
  have invariant (k a n c : ℕ) (hn : n < k) :
      aux k a n c = (a^n*c)%p := by
    induction k generalizing a n c with
    | zero => omega
    | succ k ih =>
      change (if n = 0 then c % p
        else aux k (a*a % p) (n/2) (if n%2 = 0 then c else a*c % p)) = _
      by_cases h : n = 0
      · simp [h]
      rw [if_neg h, ih _ _ _ (by omega)]
      by_cases he : n%2 = 0
      · rw [if_pos he, ← Nat.mod_mul_mod, ← Nat.pow_mod, Nat.mod_mul_mod, ← sq, ← pow_mul,
          show 2*(n/2) = n by omega]
      rw [if_neg he, ← Nat.mod_mul_mod, ← Nat.pow_mod, Nat.mod_mul_mod, Nat.mul_mod_mod, ← sq, ← pow_mul,
        ← mul_assoc, ← pow_succ, show 2*(n/2)+1 = n by omega]
  have iffF (a n : ℕ) : (a : ZMod p)^n = 1 ↔ F a n = 1 := by
    unfold F
    rw [invariant (n+1) (a%p) n 1 (by omega), mul_one, ← Nat.pow_mod, ← Nat.cast_pow,
      ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
    exact (show a^n % p = 1%p ↔ a^n % p = 1 by rw [Nat.mod_eq_of_lt hp])
  have sound (a : ℕ) (ha : test a = true) : p.Prime ∧ IsPrimitiveRootMod a p := by
    obtain ⟨full,all⟩ := Bool.and_eq_true_iff.mp ha
    have top := (iffF a (p-1)).mpr (eq_of_beq full)
    have part (q : ℕ) (hq : q.Prime) (hd : q ∣ p-1) : (a : ZMod p)^((p-1)/q) ≠ 1 := by
      rw [← fac] at hd
      obtain ⟨r,hr,d⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
      have eq := (Nat.prime_dvd_prime_iff_eq hq (pr r hr)).mp d
      have he := List.all_eq_true.mp all r hr
      rw [Ne,iffF,eq]
      simpa using he
    exact ⟨lucas_primality p _ top part,
      orderOf_eq_of_pow_and_pow_div_prime (by omega) top part⟩
  refine ⟨(sound g hg).1,fun e => ?_⟩
  obtain ⟨lo,hi,h1,h2⟩ := extra e
  exact ⟨g,lo,hi,(sound g hg).2,(sound _ h1).2,(sound _ h2).2⟩

private theorem nil : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp
private theorem cons {x : ℕ} {l : List ℕ} (a : x.Prime) (b : ∀ q ∈ l, Nat.Prime q) :
    ∀ q ∈ x::l, Nat.Prime q := by
  intro q h
  rcases List.mem_cons.mp h with rfl|e
  · exact a
  exact b q e
private theorem t2 : Nat.Prime 2 := by norm_num
private theorem t3 : Nat.Prime 3 := by norm_num
private theorem t5 : Nat.Prime 5 := by norm_num
private theorem t7 : Nat.Prime 7 := by norm_num
private theorem t11 : Nat.Prime 11 := by norm_num
private theorem t13 : Nat.Prime 13 := by norm_num
private theorem t17 : Nat.Prime 17 := by norm_num
private theorem t19 : Nat.Prime 19 := by norm_num
private theorem t23 : Nat.Prime 23 := by norm_num
private theorem t29 : Nat.Prime 29 := by norm_num
private theorem t31 : Nat.Prime 31 := by norm_num
private theorem t37 : Nat.Prime 37 := by norm_num
private theorem t41 : Nat.Prime 41 := by norm_num
private theorem t43 : Nat.Prime 43 := by norm_num
private theorem t47 : Nat.Prime 47 := by norm_num
private theorem t53 : Nat.Prime 53 := by norm_num
private theorem t59 : Nat.Prime 59 := by norm_num
private theorem t61 : Nat.Prime 61 := by norm_num
private theorem t67 : Nat.Prime 67 := by norm_num
private theorem t71 : Nat.Prime 71 := by norm_num
private theorem t73 : Nat.Prime 73 := by norm_num
private theorem t79 : Nat.Prime 79 := by norm_num
private theorem t83 : Nat.Prime 83 := by norm_num
private theorem t89 : Nat.Prime 89 := by norm_num
private theorem t97 : Nat.Prime 97 := by norm_num
private theorem t101 : Nat.Prime 101 := by norm_num
private theorem t103 : Nat.Prime 103 := by norm_num
private theorem t107 : Nat.Prime 107 := by norm_num
private theorem t109 : Nat.Prime 109 := by norm_num
private theorem t113 : Nat.Prime 113 := by norm_num
private theorem t127 : Nat.Prime 127 := by norm_num
private theorem t131 : Nat.Prime 131 := by norm_num
private theorem t139 : Nat.Prime 139 := by norm_num
private theorem t149 : Nat.Prime 149 := by norm_num
private theorem t151 : Nat.Prime 151 := by norm_num
private theorem t163 : Nat.Prime 163 := by norm_num
private theorem t167 : Nat.Prime 167 := by norm_num
private theorem t179 : Nat.Prime 179 := by norm_num
private theorem t181 : Nat.Prime 181 := by norm_num
private theorem t211 : Nat.Prime 211 := by norm_num
private theorem t223 : Nat.Prime 223 := by norm_num
private theorem t227 : Nat.Prime 227 := by norm_num
private theorem t233 : Nat.Prime 233 := by norm_num
private theorem t257 : Nat.Prime 257 := by norm_num
private theorem t263 : Nat.Prime 263 := by norm_num
private theorem t269 : Nat.Prime 269 := by norm_num
private theorem t271 : Nat.Prime 271 := by norm_num
private theorem t281 : Nat.Prime 281 := by norm_num
private theorem t283 : Nat.Prime 283 := by norm_num
private theorem t311 : Nat.Prime 311 := by norm_num
private theorem t331 : Nat.Prime 331 := by norm_num
private theorem t337 : Nat.Prime 337 := by norm_num
private theorem t347 : Nat.Prime 347 := by norm_num
private theorem t353 : Nat.Prime 353 := by norm_num
private theorem t373 : Nat.Prime 373 := by norm_num
private theorem t379 : Nat.Prime 379 := by norm_num
private theorem t383 : Nat.Prime 383 := by norm_num
private theorem t397 : Nat.Prime 397 := by norm_num
private theorem t421 : Nat.Prime 421 := by norm_num
private theorem t443 : Nat.Prime 443 := by norm_num
private theorem t509 : Nat.Prime 509 := by norm_num
private theorem t617 : Nat.Prime 617 := by norm_num
private theorem t659 : Nat.Prime 659 := by norm_num
private theorem t683 : Nat.Prime 683 := by norm_num
private theorem t709 : Nat.Prime 709 := by norm_num
private theorem t757 : Nat.Prime 757 := by norm_num
private theorem t821 : Nat.Prime 821 := by norm_num
private theorem t859 : Nat.Prime 859 := by norm_num
private theorem t953 : Nat.Prime 953 := by norm_num
private theorem t1013 : Nat.Prime 1013 := by norm_num
private theorem t1039 : Nat.Prime 1039 := by norm_num
private theorem t1097 : Nat.Prime 1097 := by norm_num
private theorem t1123 : Nat.Prime 1123 := by norm_num
private theorem t1223 : Nat.Prime 1223 := by norm_num
private theorem t1277 : Nat.Prime 1277 := by norm_num
private theorem t1289 : Nat.Prime 1289 := by norm_num
private theorem t1297 : Nat.Prime 1297 := by norm_num
private theorem t1321 : Nat.Prime 1321 := by norm_num
private theorem t1451 : Nat.Prime 1451 := by norm_num
private theorem t1579 : Nat.Prime 1579 := by norm_num
private theorem t1627 : Nat.Prime 1627 := by norm_num
private theorem t1747 : Nat.Prime 1747 := by norm_num
private theorem t1861 : Nat.Prime 1861 := by norm_num
private theorem t1913 : Nat.Prime 1913 := by norm_num
private theorem t2113 : Nat.Prime 2113 := by norm_num
private theorem t2437 : Nat.Prime 2437 := by norm_num
private theorem t2551 : Nat.Prime 2551 := by norm_num
private theorem t2887 : Nat.Prime 2887 := by norm_num
private theorem t4049 : Nat.Prime 4049 := by norm_num
private theorem t4217 : Nat.Prime 4217 := by norm_num
private theorem t4657 : Nat.Prime 4657 := by norm_num
private theorem t5419 : Nat.Prime 5419 := by norm_num
private theorem t6113 : Nat.Prime 6113 := by norm_num
private theorem t6247 : Nat.Prime 6247 := by norm_num
private theorem t6361 : Nat.Prime 6361 := by norm_num
private theorem t6451 : Nat.Prime 6451 := by norm_num
private theorem t6709 : Nat.Prime 6709 := by norm_num
private theorem t7451 : Nat.Prime 7451 := by norm_num
private theorem t8501 : Nat.Prime 8501 := by norm_num
private theorem t8539 : Nat.Prime 8539 := by norm_num
private theorem t8641 : Nat.Prime 8641 := by norm_num
private theorem t8707 : Nat.Prime 8707 := by norm_num
private theorem t8963 : Nat.Prime 8963 := by norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t10223 : Nat.Prime 10223 := by
  have ps : ∀ q ∈ [2, 19, 269], Nat.Prime q :=
    (cons t2 (cons t19 (cons t269 nil)))
  exact (certify 10223 5 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t11177 : Nat.Prime 11177 := by
  have ps : ∀ q ∈ [2, 2, 2, 11, 127], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t11 (cons t127 nil)))))
  exact (certify 11177 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t12959 : Nat.Prime 12959 := by
  have ps : ∀ q ∈ [2, 11, 19, 31], Nat.Prime q :=
    (cons t2 (cons t11 (cons t19 (cons t31 nil))))
  exact (certify 12959 7 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t13049 : Nat.Prime 13049 := by
  have ps : ∀ q ∈ [2, 2, 2, 7, 233], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t7 (cons t233 nil)))))
  exact (certify 13049 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t13367 : Nat.Prime 13367 := by
  have ps : ∀ q ∈ [2, 41, 163], Nat.Prime q :=
    (cons t2 (cons t41 (cons t163 nil)))
  exact (certify 13367 5 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t15271 : Nat.Prime 15271 := by
  have ps : ∀ q ∈ [2, 3, 5, 509], Nat.Prime q :=
    (cons t2 (cons t3 (cons t5 (cons t509 nil))))
  exact (certify 15271 11 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t16657 : Nat.Prime 16657 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 3, 347], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t347 nil))))))
  exact (certify 16657 5 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t18199 : Nat.Prime 18199 := by
  have ps : ∀ q ∈ [2, 3, 3, 3, 337], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t3 (cons t337 nil)))))
  exact (certify 18199 11 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t19457 : Nat.Prime 19457 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t19 nil)))))))))))
  exact (certify 19457 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t20261 : Nat.Prime 20261 := by
  have ps : ∀ q ∈ [2, 2, 5, 1013], Nat.Prime q :=
    (cons t2 (cons t2 (cons t5 (cons t1013 nil))))
  exact (certify 20261 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t26099 : Nat.Prime 26099 := by
  have ps : ∀ q ∈ [2, 13049], Nat.Prime q :=
    (cons t2 (cons t13049 nil))
  exact (certify 26099 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t27953 : Nat.Prime 27953 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 1747], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t1747 nil)))))
  exact (certify 27953 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t37991 : Nat.Prime 37991 := by
  have ps : ∀ q ∈ [2, 5, 29, 131], Nat.Prime q :=
    (cons t2 (cons t5 (cons t29 (cons t131 nil))))
  exact (certify 37991 7 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t44029 : Nat.Prime 44029 := by
  have ps : ∀ q ∈ [2, 2, 3, 3, 1223], Nat.Prime q :=
    (cons t2 (cons t2 (cons t3 (cons t3 (cons t1223 nil)))))
  exact (certify 44029 6 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t51871 : Nat.Prime 51871 := by
  have ps : ∀ q ∈ [2, 3, 5, 7, 13, 19], Nat.Prime q :=
    (cons t2 (cons t3 (cons t5 (cons t7 (cons t13 (cons t19 nil))))))
  exact (certify 51871 7 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t65537 : Nat.Prime 65537 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 nil))))))))))))))))
  exact (certify 65537 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t69431 : Nat.Prime 69431 := by
  have ps : ∀ q ∈ [2, 5, 53, 131], Nat.Prime q :=
    (cons t2 (cons t5 (cons t53 (cons t131 nil))))
  exact (certify 69431 13 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t71429 : Nat.Prime 71429 := by
  have ps : ∀ q ∈ [2, 2, 7, 2551], Nat.Prime q :=
    (cons t2 (cons t2 (cons t7 (cons t2551 nil))))
  exact (certify 71429 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t75983 : Nat.Prime 75983 := by
  have ps : ∀ q ∈ [2, 37991], Nat.Prime q :=
    (cons t2 (cons t37991 nil))
  exact (certify 75983 5 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t79241 : Nat.Prime 79241 := by
  have ps : ∀ q ∈ [2, 2, 2, 5, 7, 283], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t5 (cons t7 (cons t283 nil))))))
  exact (certify 79241 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t92737 : Nat.Prime 92737 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 2, 3, 3, 7, 23], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t3 (cons t7 (cons t23 nil))))))))))
  exact (certify 92737 5 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t108943 : Nat.Prime 108943 := by
  have ps : ∀ q ∈ [2, 3, 67, 271], Nat.Prime q :=
    (cons t2 (cons t3 (cons t67 (cons t271 nil))))
  exact (certify 108943 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t155539 : Nat.Prime 155539 := by
  have ps : ∀ q ∈ [2, 3, 3, 8641], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t8641 nil))))
  exact (certify 155539 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t166571 : Nat.Prime 166571 := by
  have ps : ∀ q ∈ [2, 5, 16657], Nat.Prime q :=
    (cons t2 (cons t5 (cons t16657 nil)))
  exact (certify 166571 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t174763 : Nat.Prime 174763 := by
  have ps : ∀ q ∈ [2, 3, 3, 7, 19, 73], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t7 (cons t19 (cons t73 nil))))))
  exact (certify 174763 17 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t184711 : Nat.Prime 184711 := by
  have ps : ∀ q ∈ [2, 3, 5, 47, 131], Nat.Prime q :=
    (cons t2 (cons t3 (cons t5 (cons t47 (cons t131 nil)))))
  exact (certify 184711 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t190699 : Nat.Prime 190699 := by
  have ps : ∀ q ∈ [2, 3, 37, 859], Nat.Prime q :=
    (cons t2 (cons t3 (cons t37 (cons t859 nil))))
  exact (certify 190699 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t195241 : Nat.Prime 195241 := by
  have ps : ∀ q ∈ [2, 2, 2, 3, 5, 1627], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t3 (cons t5 (cons t1627 nil))))))
  exact (certify 195241 11 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t220553 : Nat.Prime 220553 := by
  have ps : ∀ q ∈ [2, 2, 2, 19, 1451], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t19 (cons t1451 nil)))))
  exact (certify 220553 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t278557 : Nat.Prime 278557 := by
  have ps : ∀ q ∈ [2, 2, 3, 139, 167], Nat.Prime q :=
    (cons t2 (cons t2 (cons t3 (cons t139 (cons t167 nil)))))
  exact (certify 278557 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t521981 : Nat.Prime 521981 := by
  have ps : ∀ q ∈ [2, 2, 5, 26099], Nat.Prime q :=
    (cons t2 (cons t2 (cons t5 (cons t26099 nil))))
  exact (certify 521981 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t649657 : Nat.Prime 649657 := by
  have ps : ∀ q ∈ [2, 2, 2, 3, 3, 7, 1289], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t3 (cons t3 (cons t7 (cons t1289 nil)))))))
  exact (certify 649657 5 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t660071 : Nat.Prime 660071 := by
  have ps : ∀ q ∈ [2, 5, 149, 443], Nat.Prime q :=
    (cons t2 (cons t5 (cons t149 (cons t443 nil))))
  exact (certify 660071 11 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t699053 : Nat.Prime 699053 := by
  have ps : ∀ q ∈ [2, 2, 174763], Nat.Prime q :=
    (cons t2 (cons t2 (cons t174763 nil)))
  exact (certify 699053 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t838631 : Nat.Prime 838631 := by
  have ps : ∀ q ∈ [2, 5, 13, 6451], Nat.Prime q :=
    (cons t2 (cons t5 (cons t13 (cons t6451 nil))))
  exact (certify 838631 31 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t842887 : Nat.Prime 842887 := by
  have ps : ∀ q ∈ [2, 3, 3, 3, 3, 11, 11, 43], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t3 (cons t3 (cons t11 (cons t11 (cons t43 nil))))))))
  exact (certify 842887 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t1310329 : Nat.Prime 1310329 := by
  have ps : ∀ q ∈ [2, 2, 2, 3, 3, 18199], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t3 (cons t3 (cons t18199 nil))))))
  exact (certify 1310329 7 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t2216897 : Nat.Prime 2216897 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 2, 11, 47, 67], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t11 (cons t47 (cons t67 nil)))))))))
  exact (certify 2216897 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t2473813 : Nat.Prime 2473813 := by
  have ps : ∀ q ∈ [2, 2, 3, 3, 11, 6247], Nat.Prime q :=
    (cons t2 (cons t2 (cons t3 (cons t3 (cons t11 (cons t6247 nil))))))
  exact (certify 2473813 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t2991673 : Nat.Prime 2991673 := by
  have ps : ∀ q ∈ [2, 2, 2, 3, 3, 37, 1123], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t3 (cons t3 (cons t37 (cons t1123 nil)))))))
  exact (certify 2991673 7 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t2998279 : Nat.Prime 2998279 := by
  have ps : ∀ q ∈ [2, 3, 3, 166571], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t166571 nil))))
  exact (certify 2998279 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t3415403 : Nat.Prime 3415403 := by
  have ps : ∀ q ∈ [2, 17, 17, 19, 311], Nat.Prime q :=
    (cons t2 (cons t17 (cons t17 (cons t19 (cons t311 nil)))))
  exact (certify 3415403 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t5409427 : Nat.Prime 5409427 := by
  have ps : ∀ q ∈ [2, 3, 11, 11, 7451], Nat.Prime q :=
    (cons t2 (cons t3 (cons t11 (cons t11 (cons t7451 nil)))))
  exact (certify 5409427 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t8060489 : Nat.Prime 8060489 := by
  have ps : ∀ q ∈ [2, 2, 2, 23, 71, 617], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t23 (cons t71 (cons t617 nil))))))
  exact (certify 8060489 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t8583937 : Nat.Prime 8583937 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 2, 2, 2, 3, 11177], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t11177 nil))))))))))
  exact (certify 8583937 7 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t8620289 : Nat.Prime 8620289 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 2, 2, 2, 151, 223], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t151 (cons t223 nil))))))))))
  exact (certify 8620289 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t17735177 : Nat.Prime 17735177 := by
  have ps : ∀ q ∈ [2, 2, 2, 2216897], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2216897 nil))))
  exact (certify 17735177 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t19628971 : Nat.Prime 19628971 := by
  have ps : ∀ q ∈ [2, 3, 5, 73, 8963], Nat.Prime q :=
    (cons t2 (cons t3 (cons t5 (cons t73 (cons t8963 nil)))))
  exact (certify 19628971 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t20394401 : Nat.Prime 20394401 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 5, 5, 13, 37, 53], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t5 (cons t5 (cons t13 (cons t37 (cons t53 nil))))))))))
  exact (certify 20394401 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t32456563 : Nat.Prime 32456563 := by
  have ps : ∀ q ∈ [2, 3, 5409427], Nat.Prime q :=
    (cons t2 (cons t3 (cons t5409427 nil)))
  exact (certify 32456563 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t67254877 : Nat.Prime 67254877 := by
  have ps : ∀ q ∈ [2, 2, 3, 3, 13, 131, 1097], Nat.Prime q :=
    (cons t2 (cons t2 (cons t3 (cons t3 (cons t13 (cons t131 (cons t1097 nil)))))))
  exact (certify 67254877 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t88736771 : Nat.Prime 88736771 := by
  have ps : ∀ q ∈ [2, 5, 17, 521981], Nat.Prime q :=
    (cons t2 (cons t5 (cons t17 (cons t521981 nil))))
  exact (certify 88736771 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t105465631 : Nat.Prime 105465631 := by
  have ps : ∀ q ∈ [2, 3, 5, 263, 13367], Nat.Prime q :=
    (cons t2 (cons t3 (cons t5 (cons t263 (cons t13367 nil)))))
  exact (certify 105465631 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t122440127 : Nat.Prime 122440127 := by
  have ps : ∀ q ∈ [2, 73, 838631], Nat.Prime q :=
    (cons t2 (cons t73 (cons t838631 nil)))
  exact (certify 122440127 5 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t164511353 : Nat.Prime 164511353 ∧
    (∃ x : ℕ, 0 < x ∧ x < 164511353 ∧ IsPrimitiveRootMod x 164511353 ∧
       IsPrimitiveRootMod (2^x-1) 164511353 ∧ IsPrimitiveRootMod (x-1).factorial 164511353) := by
  have ps : ∀ q ∈ [2, 2, 2, 41, 59, 8501], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t41 (cons t59 (cons t8501 nil))))))
  have h := certify 164511353 7 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t224968241 : Nat.Prime 224968241 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 5, 7, 31, 12959], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t5 (cons t7 (cons t31 (cons t12959 nil))))))))
  exact (certify 224968241 6 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t242906129 : Nat.Prime 242906129 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 23, 660071], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t23 (cons t660071 nil))))))
  exact (certify 242906129 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t295985357 : Nat.Prime 295985357 := by
  have ps : ∀ q ∈ [2, 2, 379, 195241], Nat.Prime q :=
    (cons t2 (cons t2 (cons t379 (cons t195241 nil))))
  exact (certify 295985357 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t616318177 : Nat.Prime 616318177 ∧
    (∃ x : ℕ, 0 < x ∧ x < 616318177 ∧ IsPrimitiveRootMod x 616318177 ∧
       IsPrimitiveRootMod (2^x-1) 616318177 ∧ IsPrimitiveRootMod (x-1).factorial 616318177) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 3, 37, 167, 1039], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t37 (cons t167 (cons t1039 nil)))))))))
  have h := certify 616318177 33 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t1098372973 : Nat.Prime 1098372973 := by
  have ps : ∀ q ∈ [2, 2, 3, 37, 2473813], Nat.Prime q :=
    (cons t2 (cons t2 (cons t3 (cons t37 (cons t2473813 nil)))))
  exact (certify 1098372973 5 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t2147483647 : Nat.Prime 2147483647 ∧
    (∃ x : ℕ, 0 < x ∧ x < 2147483647 ∧ IsPrimitiveRootMod x 2147483647 ∧
       IsPrimitiveRootMod (2^x-1) 2147483647 ∧ IsPrimitiveRootMod (x-1).factorial 2147483647) := by
  have ps : ∀ q ∈ [2, 3, 3, 7, 11, 31, 151, 331], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t7 (cons t11 (cons t31 (cons t151 (cons t331 nil))))))))
  have h := certify 2147483647 85 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t2534364967 : Nat.Prime 2534364967 := by
  have ps : ∀ q ∈ [2, 3, 7, 7, 8620289], Nat.Prime q :=
    (cons t2 (cons t3 (cons t7 (cons t7 (cons t8620289 nil)))))
  exact (certify 2534364967 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t2598660833 : Nat.Prime 2598660833 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 47, 709, 2437], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t47 (cons t709 (cons t2437 nil))))))))
  exact (certify 2598660833 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t2931542417 : Nat.Prime 2931542417 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 11, 1913, 8707], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t11 (cons t1913 (cons t8707 nil)))))))
  exact (certify 2931542417 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t4278255361 : Nat.Prime 4278255361 ∧
    (∃ x : ℕ, 0 < x ∧ x < 4278255361 ∧ IsPrimitiveRootMod x 4278255361 ∧
       IsPrimitiveRootMod (2^x-1) 4278255361 ∧ IsPrimitiveRootMod (x-1).factorial 4278255361) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t5 (cons t17 (cons t65537 nil))))))))))))
  have h := certify 4278255361 749 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t6113571371 : Nat.Prime 6113571371 := by
  have ps : ∀ q ∈ [2, 5, 179, 3415403], Nat.Prime q :=
    (cons t2 (cons t5 (cons t179 (cons t3415403 nil))))
  exact (certify 6113571371 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t8831418697 : Nat.Prime 8831418697 ∧
    (∃ x : ℕ, 0 < x ∧ x < 8831418697 ∧ IsPrimitiveRootMod x 8831418697 ∧
       IsPrimitiveRootMod (2^x-1) 8831418697 ∧ IsPrimitiveRootMod (x-1).factorial 8831418697) := by
  have ps : ∀ q ∈ [2, 2, 2, 3, 3, 41, 2991673], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t3 (cons t3 (cons t41 (cons t2991673 nil)))))))
  have h := certify 8831418697 91 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t23140471537 : Nat.Prime 23140471537 ∧
    (∃ x : ℕ, 0 < x ∧ x < 23140471537 ∧ IsPrimitiveRootMod x 23140471537 ∧
       IsPrimitiveRootMod (2^x-1) 23140471537 ∧ IsPrimitiveRootMod (x-1).factorial 23140471537) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 3, 3, 7, 13, 17, 109, 953], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t3 (cons t7 (cons t13 (cons t17 (cons t109 (cons t953 nil)))))))))))
  have h := certify 23140471537 166 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t24721057583 : Nat.Prime 24721057583 := by
  have ps : ∀ q ∈ [2, 13, 6113, 155539], Nat.Prime q :=
    (cons t2 (cons t13 (cons t6113 (cons t155539 nil))))
  exact (certify 24721057583 5 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t30327152671 : Nat.Prime 30327152671 ∧
    (∃ x : ℕ, 0 < x ∧ x < 30327152671 ∧ IsPrimitiveRootMod x 30327152671 ∧
       IsPrimitiveRootMod (2^x-1) 30327152671 ∧ IsPrimitiveRootMod (x-1).factorial 30327152671) := by
  have ps : ∀ q ∈ [2, 3, 3, 5, 19, 17735177], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t5 (cons t19 (cons t17735177 nil))))))
  have h := certify 30327152671 23 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t33057806959 : Nat.Prime 33057806959 ∧
    (∃ x : ℕ, 0 < x ∧ x < 33057806959 ∧ IsPrimitiveRootMod x 33057806959 ∧
       IsPrimitiveRootMod (2^x-1) 33057806959 ∧ IsPrimitiveRootMod (x-1).factorial 33057806959) := by
  have ps : ∀ q ∈ [2, 3, 3, 11, 757, 220553], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t11 (cons t757 (cons t220553 nil))))))
  have h := certify 33057806959 86 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t54410972897 : Nat.Prime 54410972897 ∧
    (∃ x : ℕ, 0 < x ∧ x < 54410972897 ∧ IsPrimitiveRootMod x 54410972897 ∧
       IsPrimitiveRootMod (2^x-1) 54410972897 ∧ IsPrimitiveRootMod (x-1).factorial 54410972897) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 7, 242906129], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t7 (cons t242906129 nil)))))))
  have h := certify 54410972897 5 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t62983048367 : Nat.Prime 62983048367 ∧
    (∃ x : ℕ, 0 < x ∧ x < 62983048367 ∧ IsPrimitiveRootMod x 62983048367 ∧
       IsPrimitiveRootMod (2^x-1) 62983048367 ∧ IsPrimitiveRootMod (x-1).factorial 62983048367) := by
  have ps : ∀ q ∈ [2, 7, 7, 17, 29, 67, 19457], Nat.Prime q :=
    (cons t2 (cons t7 (cons t7 (cons t17 (cons t29 (cons t67 (cons t19457 nil)))))))
  have h := certify 62983048367 23 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t77158673929 : Nat.Prime 77158673929 ∧
    (∃ x : ℕ, 0 < x ∧ x < 77158673929 ∧ IsPrimitiveRootMod x 77158673929 ∧
       IsPrimitiveRootMod (2^x-1) 77158673929 ∧ IsPrimitiveRootMod (x-1).factorial 77158673929) := by
  have ps : ∀ q ∈ [2, 2, 2, 3, 3, 3, 7, 73, 699053], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t3 (cons t3 (cons t3 (cons t7 (cons t73 (cons t699053 nil)))))))))
  have h := certify 77158673929 154 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t131105292137 : Nat.Prime 131105292137 ∧
    (∃ x : ℕ, 0 < x ∧ x < 131105292137 ∧ IsPrimitiveRootMod x 131105292137 ∧
       IsPrimitiveRootMod (2^x-1) 131105292137 ∧ IsPrimitiveRootMod (x-1).factorial 131105292137) := by
  have ps : ∀ q ∈ [2, 2, 2, 7, 13, 17, 1579, 6709], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t7 (cons t13 (cons t17 (cons t1579 (cons t6709 nil))))))))
  have h := certify 131105292137 29 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t154826229713 : Nat.Prime 154826229713 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 7, 11, 659, 190699], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t7 (cons t11 (cons t659 (cons t190699 nil))))))))
  exact (certify 154826229713 5 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t165768537521 : Nat.Prime 165768537521 ∧
    (∃ x : ℕ, 0 < x ∧ x < 165768537521 ∧ IsPrimitiveRootMod x 165768537521 ∧
       IsPrimitiveRootMod (2^x-1) 165768537521 ∧ IsPrimitiveRootMod (x-1).factorial 165768537521) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 5, 47, 2887, 15271], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t5 (cons t47 (cons t2887 (cons t15271 nil))))))))
  have h := certify 165768537521 28 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t269089806001 : Nat.Prime 269089806001 ∧
    (∃ x : ℕ, 0 < x ∧ x < 269089806001 ∧ IsPrimitiveRootMod x 269089806001 ∧
       IsPrimitiveRootMod (2^x-1) 269089806001 ∧ IsPrimitiveRootMod (x-1).factorial 269089806001) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 3, 5, 5, 5, 41, 107, 10223], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t5 (cons t5 (cons t5 (cons t41 (cons t107 (cons t10223 nil)))))))))))
  have h := certify 269089806001 439 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t309652459427 : Nat.Prime 309652459427 := by
  have ps : ∀ q ∈ [2, 154826229713], Nat.Prime q :=
    (cons t2 (cons t154826229713 nil))
  exact (certify 309652459427 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t761838257287 : Nat.Prime 761838257287 ∧
    (∃ x : ℕ, 0 < x ∧ x < 761838257287 ∧ IsPrimitiveRootMod x 761838257287 ∧
       IsPrimitiveRootMod (2^x-1) 761838257287 ∧ IsPrimitiveRootMod (x-1).factorial 761838257287) := by
  have ps : ∀ q ∈ [2, 3, 3, 29, 67, 2551, 8539], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t29 (cons t67 (cons t2551 (cons t8539 nil)))))))
  have h := certify 761838257287 77 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t1113491139767 : Nat.Prime 1113491139767 ∧
    (∃ x : ℕ, 0 < x ∧ x < 1113491139767 ∧ IsPrimitiveRootMod x 1113491139767 ∧
       IsPrimitiveRootMod (2^x-1) 1113491139767 ∧ IsPrimitiveRootMod (x-1).factorial 1113491139767) := by
  have ps : ∀ q ∈ [2, 79, 821, 8583937], Nat.Prime q :=
    (cons t2 (cons t79 (cons t821 (cons t8583937 nil))))
  have h := certify 1113491139767 15 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t2812085643403 : Nat.Prime 2812085643403 := by
  have ps : ∀ q ∈ [2, 3, 3, 3, 7, 379, 19628971], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t3 (cons t7 (cons t379 (cons t19628971 nil)))))))
  exact (certify 2812085643403 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t2932031007403 : Nat.Prime 2932031007403 ∧
    (∃ x : ℕ, 0 < x ∧ x < 2932031007403 ∧ IsPrimitiveRootMod x 2932031007403 ∧
       IsPrimitiveRootMod (2^x-1) 2932031007403 ∧ IsPrimitiveRootMod (x-1).factorial 2932031007403) := by
  have ps : ∀ q ∈ [2, 3, 7, 7, 43, 127, 337, 5419], Nat.Prime q :=
    (cons t2 (cons t3 (cons t7 (cons t7 (cons t43 (cons t127 (cons t337 (cons t5419 nil))))))))
  have h := certify 2932031007403 42 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t3203431780337 : Nat.Prime 3203431780337 ∧
    (∃ x : ℕ, 0 < x ∧ x < 3203431780337 ∧ IsPrimitiveRootMod x 3203431780337 ∧
       IsPrimitiveRootMod (2^x-1) 3203431780337 ∧ IsPrimitiveRootMod (x-1).factorial 3203431780337) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 59, 421, 8060489], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t59 (cons t421 (cons t8060489 nil)))))))
  have h := certify 3203431780337 14 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t4363953127297 : Nat.Prime 4363953127297 ∧
    (∃ x : ℕ, 0 < x ∧ x < 4363953127297 ∧ IsPrimitiveRootMod x 4363953127297 ∧
       IsPrimitiveRootMod (2^x-1) 4363953127297 ∧ IsPrimitiveRootMod (x-1).factorial 4363953127297) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 127, 337, 5419], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t7 (cons t7 (cons t127 (cons t337 (cons t5419 nil)))))))))))))
  have h := certify 4363953127297 43 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t4432676798593 : Nat.Prime 4432676798593 ∧
    (∃ x : ℕ, 0 < x ∧ x < 4432676798593 ∧ IsPrimitiveRootMod x 4432676798593 ∧
       IsPrimitiveRootMod (2^x-1) 4432676798593 ∧ IsPrimitiveRootMod (x-1).factorial 4432676798593) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 43, 337, 5419], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t3 (cons t7 (cons t7 (cons t43 (cons t337 (cons t5419 nil))))))))))))))
  have h := certify 4432676798593 107 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t5895671065241 : Nat.Prime 5895671065241 := by
  have ps : ∀ q ∈ [2, 2, 2, 5, 11, 151, 88736771], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t5 (cons t11 (cons t151 (cons t88736771 nil)))))))
  exact (certify 5895671065241 6 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t7432339208719 : Nat.Prime 7432339208719 ∧
    (∃ x : ℕ, 0 < x ∧ x < 7432339208719 ∧ IsPrimitiveRootMod x 7432339208719 ∧
       IsPrimitiveRootMod (2^x-1) 7432339208719 ∧ IsPrimitiveRootMod (x-1).factorial 7432339208719) := by
  have ps : ∀ q ∈ [2, 3, 101, 44029, 278557], Nat.Prime q :=
    (cons t2 (cons t3 (cons t101 (cons t44029 (cons t278557 nil)))))
  have h := certify 7432339208719 84 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t9361973132609 : Nat.Prime 9361973132609 ∧
    (∃ x : ℕ, 0 < x ∧ x < 9361973132609 ∧ IsPrimitiveRootMod x 9361973132609 ∧
       IsPrimitiveRootMod (2^x-1) 9361973132609 ∧ IsPrimitiveRootMod (x-1).factorial 9361973132609) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 2, 19, 73, 105465631], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t19 (cons t73 (cons t105465631 nil)))))))))
  have h := certify 9361973132609 6 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t9857737155463 : Nat.Prime 9857737155463 ∧
    (∃ x : ℕ, 0 < x ∧ x < 9857737155463 ∧ IsPrimitiveRootMod x 9857737155463 ∧
       IsPrimitiveRootMod (2^x-1) 9857737155463 ∧ IsPrimitiveRootMod (x-1).factorial 9857737155463) := by
  have ps : ∀ q ∈ [2, 3, 7, 29, 37, 4217, 51871], Nat.Prime q :=
    (cons t2 (cons t3 (cons t7 (cons t29 (cons t37 (cons t4217 (cons t51871 nil)))))))
  have h := certify 9857737155463 63 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t10052678938039 : Nat.Prime 10052678938039 ∧
    (∃ x : ℕ, 0 < x ∧ x < 10052678938039 ∧ IsPrimitiveRootMod x 10052678938039 ∧
       IsPrimitiveRootMod (2^x-1) 10052678938039 ∧ IsPrimitiveRootMod (x-1).factorial 10052678938039) := by
  have ps : ∀ q ∈ [2, 3, 11, 23, 89, 683, 108943], Nat.Prime q :=
    (cons t2 (cons t3 (cons t11 (cons t23 (cons t89 (cons t683 (cons t108943 nil)))))))
  have h := certify 10052678938039 59 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t11248342573613 : Nat.Prime 11248342573613 := by
  have ps : ∀ q ∈ [2, 2, 2812085643403], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2812085643403 nil)))
  exact (certify 11248342573613 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t11791342130483 : Nat.Prime 11791342130483 := by
  have ps : ∀ q ∈ [2, 5895671065241], Nat.Prime q :=
    (cons t2 (cons t5895671065241 nil))
  exact (certify 11791342130483 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t13528921548413 : Nat.Prime 13528921548413 := by
  have ps : ∀ q ∈ [2, 2, 19, 73, 1861, 1310329], Nat.Prime q :=
    (cons t2 (cons t2 (cons t19 (cons t73 (cons t1861 (cons t1310329 nil))))))
  exact (certify 13528921548413 2 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t28059810762433 : Nat.Prime 28059810762433 ∧
    (∃ x : ℕ, 0 < x ∧ x < 28059810762433 ∧ IsPrimitiveRootMod x 28059810762433 ∧
       IsPrimitiveRootMod (2^x-1) 28059810762433 ∧ IsPrimitiveRootMod (x-1).factorial 28059810762433) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 2, 3, 41, 53, 67254877], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t41 (cons t53 (cons t67254877 nil))))))))))
  have h := certify 28059810762433 26 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t67280421310721 : Nat.Prime 67280421310721 ∧
    (∃ x : ℕ, 0 < x ∧ x < 67280421310721 ∧ IsPrimitiveRootMod x 67280421310721 ∧
       IsPrimitiveRootMod (2^x-1) 67280421310721 ∧ IsPrimitiveRootMod (x-1).factorial 67280421310721) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 2, 2, 2, 2, 5, 47, 373, 2998279], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t2 (cons t5 (cons t47 (cons t373 (cons t2998279 nil))))))))))))
  have h := certify 67280421310721 6 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t145295143558111 : Nat.Prime 145295143558111 ∧
    (∃ x : ℕ, 0 < x ∧ x < 145295143558111 ∧ IsPrimitiveRootMod x 145295143558111 ∧
       IsPrimitiveRootMod (2^x-1) 145295143558111 ∧ IsPrimitiveRootMod (x-1).factorial 145295143558111) := by
  have ps : ∀ q ∈ [2, 3, 3, 5, 7, 7, 13, 2534364967], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t5 (cons t7 (cons t7 (cons t13 (cons t2534364967 nil))))))))
  have h := certify 145295143558111 77 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t1066818132868207 : Nat.Prime 1066818132868207 ∧
    (∃ x : ℕ, 0 < x ∧ x < 1066818132868207 ∧ IsPrimitiveRootMod x 1066818132868207 ∧
       IsPrimitiveRootMod (2^x-1) 1066818132868207 ∧ IsPrimitiveRootMod (x-1).factorial 1066818132868207) := by
  have ps : ∀ q ∈ [2, 3, 71, 113, 181, 122440127], Nat.Prime q :=
    (cons t2 (cons t3 (cons t71 (cons t113 (cons t181 (cons t122440127 nil))))))
  have h := certify 1066818132868207 19 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t2646507710984041 : Nat.Prime 2646507710984041 ∧
    (∃ x : ℕ, 0 < x ∧ x < 2646507710984041 ∧ IsPrimitiveRootMod x 2646507710984041 ∧
       IsPrimitiveRootMod (2^x-1) 2646507710984041 ∧ IsPrimitiveRootMod (x-1).factorial 2646507710984041) := by
  have ps : ∀ q ∈ [2, 2, 2, 3, 3, 3, 5, 23, 97, 1098372973], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t3 (cons t3 (cons t3 (cons t5 (cons t23 (cons t97 (cons t1098372973 nil))))))))))
  have h := certify 2646507710984041 17 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t177722253954175633 : Nat.Prime 177722253954175633 ∧
    (∃ x : ℕ, 0 < x ∧ x < 177722253954175633 ∧ IsPrimitiveRootMod x 177722253954175633 ∧
       IsPrimitiveRootMod (2^x-1) 177722253954175633 ∧ IsPrimitiveRootMod (x-1).factorial 177722253954175633) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 3, 13, 41, 281, 24721057583], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t13 (cons t41 (cons t281 (cons t24721057583 nil)))))))))
  have h := certify 177722253954175633 33 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t341117531003194129 : Nat.Prime 341117531003194129 ∧
    (∃ x : ℕ, 0 < x ∧ x < 341117531003194129 ∧ IsPrimitiveRootMod x 341117531003194129 ∧
       IsPrimitiveRootMod (2^x-1) 341117531003194129 ∧ IsPrimitiveRootMod (x-1).factorial 341117531003194129) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 3, 3, 101, 79241, 295985357], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t3 (cons t101 (cons t79241 (cons t295985357 nil)))))))))
  have h := certify 341117531003194129 39 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t581283643249112959 : Nat.Prime 581283643249112959 ∧
    (∃ x : ℕ, 0 < x ∧ x < 581283643249112959 ∧ IsPrimitiveRootMod x 581283643249112959 ∧
       IsPrimitiveRootMod (2^x-1) 581283643249112959 ∧ IsPrimitiveRootMod (x-1).factorial 581283643249112959) := by
  have ps : ∀ q ∈ [2, 3, 3, 7, 11, 31, 13528921548413], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t7 (cons t11 (cons t31 (cons t13528921548413 nil)))))))
  have h := certify 581283643249112959 126 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t658812288653553079 : Nat.Prime 658812288653553079 ∧
    (∃ x : ℕ, 0 < x ∧ x < 658812288653553079 ∧ IsPrimitiveRootMod x 658812288653553079 ∧
       IsPrimitiveRootMod (2^x-1) 658812288653553079 ∧ IsPrimitiveRootMod (x-1).factorial 658812288653553079) := by
  have ps : ∀ q ∈ [2, 3, 3, 11, 31, 83, 151, 331, 1277, 20261], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t11 (cons t31 (cons t83 (cons t151 (cons t331 (cons t1277 (cons t20261 nil))))))))))
  have h := certify 658812288653553079 102 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t768614336404564651 : Nat.Prime 768614336404564651 ∧
    (∃ x : ℕ, 0 < x ∧ x < 768614336404564651 ∧ IsPrimitiveRootMod x 768614336404564651 ∧
       IsPrimitiveRootMod (2^x-1) 768614336404564651 ∧ IsPrimitiveRootMod (x-1).factorial 768614336404564651) := by
  have ps : ∀ q ∈ [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321], Nat.Prime q :=
    (cons t2 (cons t3 (cons t5 (cons t5 (cons t7 (cons t11 (cons t13 (cons t31 (cons t41 (cons t61 (cons t151 (cons t331 (cons t1321 nil)))))))))))))
  have h := certify 768614336404564651 85 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t2305843009213693951 : Nat.Prime 2305843009213693951 ∧
    (∃ x : ℕ, 0 < x ∧ x < 2305843009213693951 ∧ IsPrimitiveRootMod x 2305843009213693951 ∧
       IsPrimitiveRootMod (2^x-1) 2305843009213693951 ∧ IsPrimitiveRootMod (x-1).factorial 2305843009213693951) := by
  have ps : ∀ q ∈ [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t5 (cons t5 (cons t7 (cons t11 (cons t13 (cons t31 (cons t41 (cons t61 (cons t151 (cons t331 (cons t1321 nil))))))))))))))
  have h := certify 2305843009213693951 133 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t4710883168879506001 : Nat.Prime 4710883168879506001 ∧
    (∃ x : ℕ, 0 < x ∧ x < 4710883168879506001 ∧ IsPrimitiveRootMod x 4710883168879506001 ∧
       IsPrimitiveRootMod (2^x-1) 4710883168879506001 ∧ IsPrimitiveRootMod (x-1).factorial 4710883168879506001) := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 3, 3, 5, 5, 5, 41, 41, 184711, 842887], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t3 (cons t5 (cons t5 (cons t5 (cons t41 (cons t41 (cons t184711 (cons t842887 nil)))))))))))))
  have h := certify 4710883168879506001 19 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t9520972806333758431 : Nat.Prime 9520972806333758431 ∧
    (∃ x : ℕ, 0 < x ∧ x < 9520972806333758431 ∧ IsPrimitiveRootMod x 9520972806333758431 ∧
       IsPrimitiveRootMod (2^x-1) 9520972806333758431 ∧ IsPrimitiveRootMod (x-1).factorial 9520972806333758431) := by
  have ps : ∀ q ∈ [2, 3, 5, 17, 257, 27953, 2598660833], Nat.Prime q :=
    (cons t2 (cons t3 (cons t5 (cons t17 (cons t257 (cons t27953 (cons t2598660833 nil)))))))
  have h := certify 9520972806333758431 30 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t13753593975618284111 : Nat.Prime 13753593975618284111 := by
  have ps : ∀ q ∈ [2, 5, 224968241, 6113571371], Nat.Prime q :=
    (cons t2 (cons t5 (cons t224968241 (cons t6113571371 nil))))
  exact (certify 13753593975618284111 11 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t16910977804748891839 : Nat.Prime 16910977804748891839 := by
  have ps : ∀ q ∈ [2, 3, 3, 3, 3, 3, 13, 227, 11791342130483], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t3 (cons t3 (cons t3 (cons t13 (cons t227 (cons t11791342130483 nil)))))))))
  exact (certify 16910977804748891839 3 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t3976656429941438590393 : Nat.Prime 3976656429941438590393 ∧
    (∃ x : ℕ, 0 < x ∧ x < 3976656429941438590393 ∧ IsPrimitiveRootMod x 3976656429941438590393 ∧
       IsPrimitiveRootMod (2^x-1) 3976656429941438590393 ∧ IsPrimitiveRootMod (x-1).factorial 3976656429941438590393) := by
  have ps : ∀ q ∈ [2, 2, 2, 3, 103, 149, 4657, 71429, 32456563], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t3 (cons t103 (cons t149 (cons t4657 (cons t71429 (cons t32456563 nil)))))))))
  have h := certify 3976656429941438590393 10 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t57912614113275649087721 : Nat.Prime 57912614113275649087721 ∧
    (∃ x : ℕ, 0 < x ∧ x < 57912614113275649087721 ∧ IsPrimitiveRootMod x 57912614113275649087721 ∧
       IsPrimitiveRootMod (2^x-1) 57912614113275649087721 ∧ IsPrimitiveRootMod (x-1).factorial 57912614113275649087721) := by
  have ps : ∀ q ∈ [2, 2, 2, 5, 83, 383, 4049, 11248342573613], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t5 (cons t83 (cons t383 (cons t4049 (cons t11248342573613 nil))))))))
  have h := certify 57912614113275649087721 48 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t870035986098720987332873 : Nat.Prime 870035986098720987332873 ∧
    (∃ x : ℕ, 0 < x ∧ x < 870035986098720987332873 ∧ IsPrimitiveRootMod x 870035986098720987332873 ∧
       IsPrimitiveRootMod (2^x-1) 870035986098720987332873 ∧ IsPrimitiveRootMod (x-1).factorial 870035986098720987332873) := by
  have ps : ∀ q ∈ [2, 2, 2, 59, 109, 16910977804748891839], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t59 (cons t109 (cons t16910977804748891839 nil))))))
  have h := certify 870035986098720987332873 5 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t13842607235828485645766393 : Nat.Prime 13842607235828485645766393 ∧
    (∃ x : ℕ, 0 < x ∧ x < 13842607235828485645766393 ∧ IsPrimitiveRootMod x 13842607235828485645766393 ∧
       IsPrimitiveRootMod (2^x-1) 13842607235828485645766393 ∧ IsPrimitiveRootMod (x-1).factorial 13842607235828485645766393) := by
  have ps : ∀ q ∈ [2, 2, 2, 97, 1297, 13753593975618284111], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t97 (cons t1297 (cons t13753593975618284111 nil))))))
  have h := certify 13842607235828485645766393 5 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t273399736511044418098908817 : Nat.Prime 273399736511044418098908817 := by
  have ps : ∀ q ∈ [2, 2, 2, 2, 3, 3, 47, 79, 103, 211, 75983, 309652459427], Nat.Prime q :=
    (cons t2 (cons t2 (cons t2 (cons t2 (cons t3 (cons t3 (cons t47 (cons t79 (cons t103 (cons t211 (cons t75983 (cons t309652459427 nil))))))))))))
  exact (certify 273399736511044418098908817 10 _ false ps (by decide +kernel)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t618970019642690137449562111 : Nat.Prime 618970019642690137449562111 ∧
    (∃ x : ℕ, 0 < x ∧ x < 618970019642690137449562111 ∧ IsPrimitiveRootMod x 618970019642690137449562111 ∧
       IsPrimitiveRootMod (2^x-1) 618970019642690137449562111 ∧ IsPrimitiveRootMod (x-1).factorial 618970019642690137449562111) := by
  have ps : ∀ q ∈ [2, 3, 5, 17, 23, 89, 353, 397, 683, 2113, 2931542417], Nat.Prime q :=
    (cons t2 (cons t3 (cons t5 (cons t17 (cons t23 (cons t89 (cons t353 (cons t397 (cons t683 (cons t2113 (cons t2931542417 nil)))))))))))
  have h := certify 618970019642690137449562111 65 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t1786393878363164227858270210279 : Nat.Prime 1786393878363164227858270210279 ∧
    (∃ x : ℕ, 0 < x ∧ x < 1786393878363164227858270210279 ∧ IsPrimitiveRootMod x 1786393878363164227858270210279 ∧
       IsPrimitiveRootMod (2^x-1) 1786393878363164227858270210279 ∧ IsPrimitiveRootMod (x-1).factorial 1786393878363164227858270210279) := by
  have ps : ∀ q ∈ [2, 3, 3, 3, 11, 11, 273399736511044418098908817], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t3 (cons t11 (cons t11 (cons t273399736511044418098908817 nil)))))))
  have h := certify 1786393878363164227858270210279 6 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t162259276829213363391578010288127 : Nat.Prime 162259276829213363391578010288127 ∧
    (∃ x : ℕ, 0 < x ∧ x < 162259276829213363391578010288127 ∧ IsPrimitiveRootMod x 162259276829213363391578010288127 ∧
       IsPrimitiveRootMod (2^x-1) 162259276829213363391578010288127 ∧ IsPrimitiveRootMod (x-1).factorial 162259276829213363391578010288127) := by
  have ps : ∀ q ∈ [2, 3, 107, 6361, 69431, 20394401, 28059810762433], Nat.Prime q :=
    (cons t2 (cons t3 (cons t107 (cons t6361 (cons t69431 (cons t20394401 (cons t28059810762433.1 nil)))))))
  have h := certify 162259276829213363391578010288127 24 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem t170141183460469231731687303715884105727 : Nat.Prime 170141183460469231731687303715884105727 ∧
    (∃ x : ℕ, 0 < x ∧ x < 170141183460469231731687303715884105727 ∧ IsPrimitiveRootMod x 170141183460469231731687303715884105727 ∧
       IsPrimitiveRootMod (2^x-1) 170141183460469231731687303715884105727 ∧ IsPrimitiveRootMod (x-1).factorial 170141183460469231731687303715884105727) := by
  have ps : ∀ q ∈ [2, 3, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929], Nat.Prime q :=
    (cons t2 (cons t3 (cons t3 (cons t3 (cons t7 (cons t7 (cons t19 (cons t43 (cons t73 (cons t127 (cons t337 (cons t5419 (cons t92737 (cons t649657 (cons t77158673929.1 nil)))))))))))))))
  have h := certify 170141183460469231731687303715884105727 43 _ true ps (by decide +kernel)
  exact ⟨h.1,h.2 rfl⟩

private theorem attach {P : ℕ → Prop} {x : ℕ} {l : List ℕ}
    (a : P x) (b : ∀ q ∈ l, P q) : ∀ q ∈ x::l, P q := by
  intro q h
  rcases List.mem_cons.mp h with rfl|e
  · exact a
  exact b q e

private theorem cover (K : ℕ) (rows : List (List ℕ)) (C : List ℕ)
    (ok : (List.range K).all (fun i =>
      let d := i+1
      let l := rows[i]?.getD []
      (l.prod == 2^d-1) && l.all (fun a =>
        decide (0 < a ∧ a < d^5) || C.contains a)) = true)
    (known : ∀ q ∈ C, Nat.Prime q ∧
      ∃ g : ℕ, 0 < g ∧ g < q ∧ IsPrimitiveRootMod g q ∧
        IsPrimitiveRootMod (2^g-1) q ∧ IsPrimitiveRootMod (g-1).factorial q)
    (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (small : orderOf (2 : ZMod p)^5 ≤ p) (cut : orderOf (2 : ZMod p) ≤ K) :
    ∃ g : ℕ, 0 < g ∧ g < p ∧ IsPrimitiveRootMod g p ∧
      IsPrimitiveRootMod (2^g-1) p ∧ IsPrimitiveRootMod (g-1).factorial p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let d := orderOf (2 : ZMod p)
  have hn : (2 : ZMod p) ≠ 0 := by
    have nd : ¬ p ∣ 2 := fun h => (Nat.le_of_dvd (by decide : 0 < 2) h).not_gt (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  have pos : 0 < d :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn))
      (by omega)
  have dv : p ∣ 2^d-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^d from Nat.one_le_pow _ _ (by decide)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
    exact pow_orderOf_eq_one _
  change d^5 ≤ p at small
  change d ≤ K at cut
  have row := List.all_eq_true.mp ok (d-1) (List.mem_range.mpr (by omega))
  dsimp only at row
  rw [Nat.sub_add_cancel pos] at row
  obtain ⟨prod,checked⟩ := Bool.and_eq_true_iff.mp row
  rw [← eq_of_beq prod] at dv
  obtain ⟨q,hq,dq⟩ := (Prime.dvd_prod_iff hp.prime).mp dv
  have hq' := List.all_eq_true.mp checked q hq
  have disj : (0 < q ∧ q < d^5) ∨ q ∈ C := by simpa using hq'
  rcases disj with ⟨lo,hi⟩ | mem
  · exact ((Nat.le_of_dvd lo dq).not_gt (hi.trans_le small)).elim
  obtain ⟨prime,yes⟩ := known q mem
  exact (Nat.prime_dvd_prime_iff_eq hp prime).mp dq ▸ yes

/- Complete small-order portion, without any extra assumptions on p-1. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem small_order (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (small : orderOf (2 : ZMod p)^5 ≤ p) (cut : orderOf (2 : ZMod p) ≤ 128) :
    ∃ g : ℕ, 0 < g ∧ g < p ∧ IsPrimitiveRootMod g p ∧
      IsPrimitiveRootMod (2^g-1) p ∧ IsPrimitiveRootMod (g-1).factorial p := by
  refine cover 128
    [[],
     [3],
     [7],
     [3, 5],
     [31],
     [3, 3, 7],
     [127],
     [3, 5, 17],
     [7, 73],
     [3, 31, 11],
     [23, 89],
     [3, 3, 7, 5, 13],
     [8191],
     [3, 127, 43],
     [7, 31, 151],
     [3, 5, 17, 257],
     [131071],
     [3, 3, 3, 7, 73, 19],
     [524287],
     [3, 5, 5, 31, 11, 41],
     [7, 7, 127, 337],
     [3, 89, 23, 683],
     [47, 178481],
     [3, 3, 7, 5, 17, 13, 241],
     [31, 601, 1801],
     [3, 8191, 2731],
     [7, 73, 262657],
     [3, 5, 127, 43, 29, 113],
     [233, 1103, 2089],
     [3, 3, 7, 31, 11, 151, 331],
     [2147483647],
     [3, 5, 17, 257, 65537],
     [7, 89, 23, 599479],
     [3, 131071, 43691],
     [31, 127, 71, 122921],
     [3, 3, 3, 7, 5, 73, 13, 19, 37, 109],
     [223, 616318177],
     [3, 524287, 174763],
     [7, 8191, 79, 121369],
     [3, 5, 5, 31, 17, 11, 41, 61681],
     [13367, 164511353],
     [3, 3, 7, 7, 127, 43, 337, 5419],
     [431, 9719, 2099863],
     [3, 5, 89, 23, 683, 397, 2113],
     [7, 31, 73, 151, 631, 23311],
     [3, 178481, 47, 2796203],
     [2351, 4513, 13264529],
     [3, 3, 7, 5, 17, 13, 257, 241, 97, 673],
     [127, 4432676798593],
     [3, 31, 11, 601, 1801, 251, 4051],
     [7, 131071, 103, 2143, 11119],
     [3, 5, 8191, 2731, 53, 157, 1613],
     [6361, 69431, 20394401],
     [3, 3, 3, 3, 7, 73, 19, 262657, 87211],
     [31, 89, 23, 881, 3191, 201961],
     [3, 5, 127, 17, 43, 113, 29, 15790321],
     [7, 524287, 32377, 1212847],
     [3, 233, 2089, 1103, 59, 3033169],
     [179951, 3203431780337],
     [3, 3, 7, 5, 5, 31, 11, 13, 151, 41, 331, 61, 1321],
     [2305843009213693951],
     [3, 2147483647, 715827883],
     [7, 7, 127, 73, 337, 92737, 649657],
     [3, 5, 17, 257, 65537, 641, 6700417],
     [31, 8191, 145295143558111],
     [3, 3, 7, 89, 23, 683, 599479, 67, 20857],
     [193707721, 761838257287],
     [3, 5, 131071, 43691, 137, 953, 26317],
     [7, 178481, 47, 10052678938039],
     [3, 31, 127, 11, 43, 122921, 71, 281, 86171],
     [228479, 48544121, 212885833],
     [3, 3, 3, 7, 5, 17, 73, 13, 19, 241, 37, 109, 433, 38737],
     [439, 2298041, 9361973132609],
     [3, 616318177, 223, 1777, 25781083],
     [7, 31, 151, 601, 1801, 100801, 10567201],
     [3, 5, 524287, 174763, 229, 457, 525313],
     [127, 89, 23, 581283643249112959],
     [3, 3, 7, 8191, 2731, 121369, 79, 22366891],
     [2687, 202029703, 1113491139767],
     [3, 5, 5, 31, 17, 11, 257, 41, 61681, 4278255361],
     [7, 73, 262657, 2593, 71119, 97685839],
     [3, 164511353, 13367, 83, 8831418697],
     [167, 57912614113275649087721],
     [3, 3, 7, 7, 5, 127, 13, 43, 337, 113, 29, 5419, 1429, 14449],
     [31, 131071, 9520972806333758431],
     [3, 2099863, 9719, 431, 2932031007403],
     [7, 233, 2089, 1103, 4177, 9857737155463],
     [3, 5, 17, 89, 23, 683, 2113, 397, 353, 2931542417],
     [618970019642690137449562111],
     [3, 3, 3, 7, 31, 73, 11, 151, 19, 331, 631, 23311, 18837001],
     [127, 8191, 911, 112901153, 23140471537],
     [3, 5, 178481, 47, 2796203, 277, 1013, 1657, 30269],
     [7, 2147483647, 658812288653553079],
     [3, 4513, 13264529, 2351, 283, 165768537521],
     [31, 524287, 191, 420778751, 30327152671],
     [3, 3, 7, 5, 17, 13, 257, 241, 65537, 97, 673, 193, 22253377],
     [11447, 13842607235828485645766393],
     [3, 127, 43, 4432676798593, 4363953127297],
     [7, 73, 89, 23, 599479, 199, 153649, 33057806959],
     [3, 5, 5, 5, 31, 11, 41, 601, 1801, 4051, 251, 101, 8101, 268501],
     [7432339208719, 341117531003194129],
     [3, 3, 7, 131071, 43691, 103, 11119, 2143, 307, 2857, 6529],
     [2550183799, 3976656429941438590393],
     [3, 5, 17, 8191, 2731, 1613, 53, 157, 858001, 308761441],
     [7, 7, 31, 127, 151, 337, 122921, 71, 29191, 106681, 152041],
     [3, 6361, 20394401, 69431, 107, 28059810762433],
     [162259276829213363391578010288127],
     [3, 3, 3, 3, 7, 5, 73, 13, 19, 262657, 37, 109, 87211, 246241, 279073],
     [745988807, 870035986098720987332873],
     [3, 31, 11, 11, 89, 23, 683, 201961, 881, 3191, 2971, 48912491],
     [7, 616318177, 223, 321679, 26295457, 319020217],
     [3, 5, 127, 17, 43, 257, 113, 29, 15790321, 5153, 54410972897],
     [3391, 23279, 65993, 1868569, 1066818132868207],
     [3, 3, 7, 524287, 174763, 32377, 1212847, 571, 160465489],
     [31, 178481, 47, 14951, 4036961, 2646507710984041],
     [3, 5, 233, 2089, 1103, 3033169, 59, 107367629, 536903681],
     [7, 73, 8191, 121369, 79, 937, 6553, 86113, 7830118297],
     [3, 3203431780337, 179951, 2833, 37171, 1824726041],
     [127, 131071, 239, 20231, 62983048367, 131105292137],
     [3, 3, 7, 5, 5, 31, 17, 11, 13, 151, 41, 241, 331, 61681, 1321, 61, 4562284561],
     [89, 23, 727, 1786393878363164227858270210279],
     [3, 2305843009213693951, 768614336404564651],
     [7, 164511353, 13367, 3887047, 177722253954175633],
     [3, 5, 2147483647, 715827883, 5581, 8681, 49477, 384773],
     [31, 601, 1801, 269089806001, 4710883168879506001],
     [3, 3, 3, 7, 7, 127, 73, 43, 19, 337, 5419, 92737, 649657, 77158673929],
     [170141183460469231731687303715884105727],
     [3, 5, 17, 257, 65537, 641, 6700417, 274177, 67280421310721]]
    [164511353,
     616318177,
     2147483647,
     4278255361,
     8831418697,
     23140471537,
     30327152671,
     33057806959,
     54410972897,
     62983048367,
     77158673929,
     131105292137,
     165768537521,
     269089806001,
     761838257287,
     1113491139767,
     2932031007403,
     3203431780337,
     4363953127297,
     4432676798593,
     7432339208719,
     9361973132609,
     9857737155463,
     10052678938039,
     28059810762433,
     67280421310721,
     145295143558111,
     1066818132868207,
     2646507710984041,
     177722253954175633,
     341117531003194129,
     581283643249112959,
     658812288653553079,
     768614336404564651,
     2305843009213693951,
     4710883168879506001,
     9520972806333758431,
     3976656429941438590393,
     57912614113275649087721,
     870035986098720987332873,
     13842607235828485645766393,
     618970019642690137449562111,
     1786393878363164227858270210279,
     162259276829213363391578010288127,
     170141183460469231731687303715884105727]
    (by decide +kernel) ?_ p hp hp3 small cut
  refine attach t164511353 ?_
  refine attach t616318177 ?_
  refine attach t2147483647 ?_
  refine attach t4278255361 ?_
  refine attach t8831418697 ?_
  refine attach t23140471537 ?_
  refine attach t30327152671 ?_
  refine attach t33057806959 ?_
  refine attach t54410972897 ?_
  refine attach t62983048367 ?_
  refine attach t77158673929 ?_
  refine attach t131105292137 ?_
  refine attach t165768537521 ?_
  refine attach t269089806001 ?_
  refine attach t761838257287 ?_
  refine attach t1113491139767 ?_
  refine attach t2932031007403 ?_
  refine attach t3203431780337 ?_
  refine attach t4363953127297 ?_
  refine attach t4432676798593 ?_
  refine attach t7432339208719 ?_
  refine attach t9361973132609 ?_
  refine attach t9857737155463 ?_
  refine attach t10052678938039 ?_
  refine attach t28059810762433 ?_
  refine attach t67280421310721 ?_
  refine attach t145295143558111 ?_
  refine attach t1066818132868207 ?_
  refine attach t2646507710984041 ?_
  refine attach t177722253954175633 ?_
  refine attach t341117531003194129 ?_
  refine attach t581283643249112959 ?_
  refine attach t658812288653553079 ?_
  refine attach t768614336404564651 ?_
  refine attach t2305843009213693951 ?_
  refine attach t4710883168879506001 ?_
  refine attach t9520972806333758431 ?_
  refine attach t3976656429941438590393 ?_
  refine attach t57912614113275649087721 ?_
  refine attach t870035986098720987332873 ?_
  refine attach t13842607235828485645766393 ?_
  refine attach t618970019642690137449562111 ?_
  refine attach t1786393878363164227858270210279 ?_
  refine attach t162259276829213363391578010288127 ?_
  refine attach t170141183460469231731687303715884105727 ?_
  simp

private lemma cast_mersenne (p g : ℕ) :
    ((2 ^ g - 1 : ℕ) : ZMod p) = (2 : ZMod p) ^ g - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- The order-d subgroup has a translate by minus one containing a generator.
This step involves no factorial and no choice of a lift to an integer. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 35723051649 ≤ p →
    (∀ e : ℕ, p - 1 ≠ 2 ^ e) → ¬ ((p - 1) / 2).Prime →
    ¬ (p % 4 = 1 ∧ ((p - 1) / 4).Prime) →
    let d := orderOf (2 : ZMod p)
    128 < d → d ^ 5 ≤ p →
    ∃ t : ZMod p, t ^ d = 1 ∧ orderOf (t - 1) = p - 1

/-- Coverage of nontrivial residue classes by simultaneous primitive roots
g and (g-1)!. This stronger sufficient condition has no Mersenne test. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 35723051649 ≤ p →
    (∀ e : ℕ, p - 1 ≠ 2 ^ e) → ¬ ((p - 1) / 2).Prime →
    ¬ (p % 4 = 1 ∧ ((p - 1) / 4).Prime) →
    let d := orderOf (2 : ZMod p)
    128 < d → d ^ 5 ≤ p →
    ∀ r : ℕ, 1 < r → r < d →
      ∃ g : ℕ, 0 < g ∧ g < p ∧ g % d = r ∧
        IsPrimitiveRootMod g p ∧ IsPrimitiveRootMod (g-1).factorial p

/-- The subgroup condition is necessary even if coverage is weakened. -/
theorem necessary (h : OMA.R_oeis_a242248_R1.H2) : H1 := by
  intro p hp big e c f d _ small
  obtain ⟨g,_,_,_,good,_⟩ := h p hp (by omega) e c f small
  refine ⟨(2 : ZMod p)^g,?_,?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, show (2 : ZMod p)^d = 1 from pow_orderOf_eq_one _, one_pow]
  · unfold IsPrimitiveRootMod at good
    rwa [cast_mersenne] at good

theorem main : H1 → H2 → OMA.R_oeis_a242248_R1.H2 := by
  intro hit lift p hp hp3 e c f small
  by_cases cut : orderOf (2 : ZMod p) ≤ 128
  · exact small_order p hp hp3 small cut
  let d := orderOf (2 : ZMod p)
  have large : 128 < d := lt_of_not_ge cut
  have big : 35723051649 ≤ p :=
    (Nat.pow_le_pow_left (show 129 ≤ d from large) 5).trans small
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨t,ht,gen⟩ := hit p hp big e c f large small
  have root : IsPrimitiveRoot (2 : ZMod p) d := IsPrimitiveRoot.orderOf _
  obtain ⟨r,hr,rfl⟩ := root.eq_pow_of_pow_eq_one ht
  have hr1 : 1 < r := by
    by_contra! h
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · simp [orderOf_zero] at gen
      omega
    · rw [pow_one, show (2:ZMod p) - 1 = 1 by ring, orderOf_one] at gen
      omega
  obtain ⟨g,hg,gp,eq,g1,g2⟩ := lift p hp big e c f large small r hr1 hr
  refine ⟨g,hg,gp,g1,?_,g2⟩
  unfold IsPrimitiveRootMod
  rw [cast_mersenne, ← pow_mod_orderOf (2 : ZMod p) g, eq, gen]

end OMA.R_oeis_a242248_R1_H2_R1
