import OMAReductions.R_mo_181683_R2

-- Finite defect range, proved with kernel-checked factorization certificates.
-- Credit: @Atlas-did

namespace DefectCertificate

def value : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: fs => p ^ e * value fs

def valid (fs : List (ℕ × ℕ)) : Prop := ∀ pe ∈ fs, Nat.Prime pe.1

def divisors : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e) :: fs => (List.range (e+1)).flatMap fun i =>
      (divisors fs).map fun a => p^i*a

theorem complete {fs : List (ℕ × ℕ)} (hv : valid fs) {a : ℕ}
    (ha : a ∣ value fs) : a ∈ divisors fs := by
  induction fs generalizing a with
  | nil =>
    have : a = 1 := Nat.dvd_one.mp ha
    simp [divisors, this]
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    obtain ⟨b,c,hb,hc,rfl⟩ := dvd_mul.mp ha
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (hv (p,e) (by simp))).mp hb
    have hvc : valid fs := fun q hq => hv q (by simp [hq])
    simp only [divisors, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i, by omega, c, ih hvc hc, rfl⟩

def test (h a : ℕ) : Bool :=
  if h+4 ≤ a ∧ (a-h)%2 = 0 then
    let d := (a-h)/2
    decide (¬ ((3*(d:ℤ)+h ∣ (h:ℤ)^4-81) ∧
      4*(3*(d:ℤ)+h)^2*(2*(d:ℤ)+h) ∣ (d:ℤ)^4-1))
  else true

def Check (h : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  value fs = ((h:ℤ)^4-16).natAbs ∧ valid fs ∧
    (divisors fs).all (test h) = true

theorem sound {h : ℕ} {fs : List (ℕ × ℕ)} (hc : Check h fs)
    (d : ℤ) (hd : 2 ≤ d) (hb : 2*d+h ∣ (h:ℤ)^4-16)
    (ha : 3*d+h ∣ (h:ℤ)^4-81) :
    ¬ (4*(3*d+h)^2*(2*d+h) ∣ d^4-1) := by
  intro bad
  have hd0 : 0 ≤ d := by omega
  lift d to ℕ using hd0 with d hdEq
  have hn : 2*d+h ∣ ((h:ℤ)^4-16).natAbs := by
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr hb
  rw [← hc.1] at hn
  have hm := complete hc.2.1 hn
  have ht := List.all_eq_true.mp hc.2.2 (2*d+h) hm
  have he : (2*d+h-h)/2 = d := by omega
  simp only [test, show h+4 ≤ 2*d+h by omega, show (2*d+h-h)%2=0 by omega,
    and_self, ↓reduceIte, he, decide_eq_true_eq] at ht
  exact ht ⟨ha,bad⟩

end DefectCertificate

open DefectCertificate
set_option maxRecDepth 100000 in
theorem c1 : Check 1 [(3,1), (5,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c3 : Check 3 [(5,1), (13,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c4 : Check 4 [(2,4), (3,1), (5,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c5 : Check 5 [(3,1), (7,1), (29,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c6 : Check 6 [(2,8), (5,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c7 : Check 7 [(3,2), (5,1), (53,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c8 : Check 8 [(2,4), (3,1), (5,1), (17,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c9 : Check 9 [(5,1), (7,1), (11,1), (17,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c10 : Check 10 [(2,8), (3,1), (13,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c11 : Check 11 [(3,2), (5,3), (13,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c12 : Check 12 [(2,4), (5,1), (7,1), (37,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c13 : Check 13 [(3,1), (5,1), (11,1), (173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c14 : Check 14 [(2,9), (3,1), (5,2)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c15 : Check 15 [(13,1), (17,1), (229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c16 : Check 16 [(2,4), (3,2), (5,1), (7,1), (13,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c17 : Check 17 [(3,1), (5,1), (19,1), (293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c18 : Check 18 [(2,9), (5,1), (41,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c19 : Check 19 [(3,1), (5,1), (7,1), (17,1), (73,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c20 : Check 20 [(2,4), (3,2), (11,1), (101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c21 : Check 21 [(5,1), (19,1), (23,1), (89,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c22 : Check 22 [(2,8), (3,1), (5,1), (61,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c23 : Check 23 [(3,1), (5,2), (7,1), (13,1), (41,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c24 : Check 24 [(2,4), (5,1), (11,1), (13,1), (29,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c25 : Check 25 [(3,3), (17,1), (23,1), (37,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c26 : Check 26 [(2,8), (3,1), (5,1), (7,1), (17,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c27 : Check 27 [(5,2), (29,1), (733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c28 : Check 28 [(2,4), (3,1), (5,1), (13,1), (197,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c29 : Check 29 [(3,3), (5,1), (13,2), (31,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c30 : Check 30 [(2,10), (7,1), (113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c31 : Check 31 [(3,1), (5,1), (11,1), (29,1), (193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c32 : Check 32 [(2,4), (3,1), (5,1), (17,1), (257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c33 : Check 33 [(5,1), (7,1), (31,1), (1093,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c34 : Check 34 [(2,10), (3,2), (5,1), (29,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c35 : Check 35 [(3,1), (11,1), (37,1), (1229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c36 : Check 36 [(2,4), (5,2), (13,1), (17,1), (19,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c37 : Check 37 [(3,1), (5,1), (7,1), (13,1), (1373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c38 : Check 38 [(2,8), (3,2), (5,1), (181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c39 : Check 39 [(5,2), (37,1), (41,1), (61,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c40 : Check 40 [(2,4), (3,1), (7,1), (19,1), (401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c41 : Check 41 [(3,1), (5,1), (13,1), (43,1), (337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c42 : Check 42 [(2,8), (5,1), (11,1), (13,1), (17,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c43 : Check 43 [(3,2), (5,1), (17,1), (41,1), (109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c44 : Check 44 [(2,4), (3,1), (5,1), (7,1), (23,1), (97,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c45 : Check 45 [(43,1), (47,1), (2029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c46 : Check 46 [(2,9), (3,1), (5,1), (11,1), (53,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c47 : Check 47 [(3,2), (5,1), (7,2), (2213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c48 : Check 48 [(2,4), (5,2), (23,1), (577,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c49 : Check 49 [(3,1), (5,1), (13,1), (17,1), (37,1), (47,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c50 : Check 50 [(2,9), (3,1), (13,1), (313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c51 : Check 51 [(5,1), (7,2), (53,1), (521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c52 : Check 52 [(2,4), (3,3), (5,2), (677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c53 : Check 53 [(3,1), (5,1), (11,1), (17,1), (29,1), (97,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c54 : Check 54 [(2,8), (5,1), (7,1), (13,1), (73,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c55 : Check 55 [(3,1), (13,1), (19,1), (53,1), (233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c56 : Check 56 [(2,4), (3,3), (5,1), (29,1), (157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c57 : Check 57 [(5,1), (11,1), (59,1), (3253,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c58 : Check 58 [(2,8), (3,1), (5,1), (7,1), (421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c59 : Check 59 [(3,1), (5,1), (17,1), (19,1), (41,1), (61,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c60 : Check 60 [(2,4), (17,1), (29,1), (31,1), (53,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c61 : Check 61 [(3,2), (5,2), (7,1), (59,1), (149,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c62 : Check 62 [(2,11), (3,1), (5,1), (13,1), (37,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c63 : Check 63 [(5,1), (13,1), (29,1), (61,1), (137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c64 : Check 64 [(2,4), (3,1), (5,2), (11,1), (31,1), (41,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c65 : Check 65 [(3,2), (7,1), (67,1), (4229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c66 : Check 66 [(2,11), (5,1), (17,1), (109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c67 : Check 67 [(3,1), (5,1), (13,1), (23,1), (4493,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c68 : Check 68 [(2,4), (3,1), (5,1), (7,1), (11,1), (13,1), (89,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c69 : Check 69 [(5,1), (67,1), (71,1), (953,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c70 : Check 70 [(2,8), (3,2), (17,1), (613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c71 : Check 71 [(3,1), (5,1), (23,1), (73,1), (1009,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c72 : Check 72 [(2,4), (5,1), (7,1), (37,1), (1297,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c73 : Check 73 [(3,1), (5,2), (71,1), (5333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c74 : Check 74 [(2,8), (3,2), (5,1), (19,1), (137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c75 : Check 75 [(7,1), (11,1), (13,1), (73,1), (433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c76 : Check 76 [(2,4), (3,1), (5,1), (13,1), (17,2), (37,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c77 : Check 77 [(3,1), (5,2), (17,1), (79,1), (349,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c78 : Check 78 [(2,9), (5,1), (19,1), (761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c79 : Check 79 [(3,4), (5,1), (7,1), (11,1), (1249,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c80 : Check 80 [(2,4), (3,1), (13,1), (41,1), (1601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c81 : Check 81 [(5,1), (13,1), (79,1), (83,1), (101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c82 : Check 82 [(2,9), (3,1), (5,1), (7,1), (29,2)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c83 : Check 83 [(3,4), (5,1), (17,1), (61,1), (113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c84 : Check 84 [(2,4), (5,1), (41,1), (43,1), (353,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c85 : Check 85 [(3,1), (29,1), (83,1), (7229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c86 : Check 86 [(2,8), (3,1), (5,2), (7,1), (11,1), (37,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c87 : Check 87 [(5,1), (17,1), (89,1), (7573,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c88 : Check 88 [(2,4), (3,2), (5,1), (13,1), (43,1), (149,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c89 : Check 89 [(3,1), (5,2), (7,1), (13,1), (29,1), (317,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c90 : Check 90 [(2,8), (11,1), (23,1), (1013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c91 : Check 91 [(3,1), (5,1), (31,1), (89,1), (1657,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c92 : Check 92 [(2,4), (3,2), (5,1), (29,1), (47,1), (73,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c93 : Check 93 [(5,1), (7,1), (13,1), (17,1), (19,1), (509,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c94 : Check 94 [(2,10), (3,1), (5,1), (13,1), (17,1), (23,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c95 : Check 95 [(3,1), (31,1), (97,1), (9029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c96 : Check 96 [(2,4), (5,1), (7,2), (47,1), (461,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c97 : Check 97 [(3,2), (5,1), (11,1), (19,1), (9413,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c98 : Check 98 [(2,10), (3,1), (5,2), (1201,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c99 : Check 99 [(5,1), (37,1), (53,1), (97,1), (101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c100 : Check 100 [(2,4), (3,1), (7,2), (17,1), (41,1), (61,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c101 : Check 101 [(3,2), (5,1), (11,1), (13,1), (103,1), (157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c102 : Check 102 [(2,8), (5,2), (13,1), (1301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c103 : Check 103 [(3,1), (5,1), (7,1), (101,1), (10613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c104 : Check 104 [(2,4), (3,1), (5,1), (17,1), (53,1), (541,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c105 : Check 105 [(41,1), (103,1), (107,1), (269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c106 : Check 106 [(2,8), (3,3), (5,1), (13,1), (281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c107 : Check 107 [(3,1), (5,1), (7,1), (13,1), (109,1), (881,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c108 : Check 108 [(2,4), (5,1), (11,1), (53,1), (2917,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c109 : Check 109 [(3,1), (5,1), (37,1), (107,1), (2377,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c110 : Check 110 [(2,9), (3,3), (7,1), (17,1), (89,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c111 : Check 111 [(5,2), (17,1), (29,1), (109,1), (113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c112 : Check 112 [(2,4), (3,1), (5,1), (11,1), (19,1), (3137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c113 : Check 113 [(3,1), (5,1), (23,1), (37,1), (53,1), (241,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c114 : Check 114 [(2,9), (5,3), (7,1), (13,1), (29,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c115 : Check 115 [(3,2), (13,1), (113,1), (13229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c116 : Check 116 [(2,4), (3,1), (5,1), (19,1), (59,1), (673,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c117 : Check 117 [(5,1), (7,1), (17,1), (23,1), (13693,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c118 : Check 118 [(2,8), (3,1), (5,1), (29,1), (1741,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c119 : Check 119 [(3,2), (5,1), (11,2), (13,1), (2833,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c120 : Check 120 [(2,4), (13,1), (59,1), (61,1), (277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c121 : Check 121 [(3,1), (5,1), (7,1), (17,1), (29,1), (41,1), (101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c122 : Check 122 [(2,8), (3,1), (5,1), (31,1), (1861,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c123 : Check 123 [(5,3), (11,2), (37,1), (409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c124 : Check 124 [(2,4), (3,2), (5,1), (7,1), (61,1), (769,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c125 : Check 125 [(3,1), (41,1), (127,1), (15629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c126 : Check 126 [(2,12), (5,1), (31,1), (397,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c127 : Check 127 [(3,1), (5,3), (13,1), (17,1), (43,1), (73,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c128 : Check 128 [(2,4), (3,2), (5,1), (7,1), (13,1), (17,1), (241,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c129 : Check 129 [(5,1), (127,1), (131,1), (3329,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c130 : Check 130 [(2,12), (3,1), (11,1), (2113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c131 : Check 131 [(3,1), (5,1), (7,1), (19,1), (43,1), (3433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c132 : Check 132 [(2,4), (5,1), (13,1), (67,1), (4357,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c133 : Check 133 [(3,3), (5,1), (13,1), (131,1), (1361,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c134 : Check 134 [(2,8), (3,1), (5,1), (11,1), (17,1), (449,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c135 : Check 135 [(7,1), (19,1), (137,1), (18229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c136 : Check 136 [(2,4), (3,1), (5,3), (23,1), (37,1), (67,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c137 : Check 137 [(3,3), (5,1), (139,1), (18773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c138 : Check 138 [(2,8), (5,1), (7,1), (17,1), (2381,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c139 : Check 139 [(3,1), (5,2), (47,1), (137,1), (773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c140 : Check 140 [(2,4), (3,1), (13,2), (23,1), (29,1), (71,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c141 : Check 141 [(5,1), (11,1), (13,1), (41,1), (97,1), (139,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c142 : Check 142 [(2,9), (3,2), (5,1), (7,1), (2521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c143 : Check 143 [(3,1), (5,1), (29,1), (47,1), (113,1), (181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c144 : Check 144 [(2,4), (5,1), (17,1), (61,1), (71,1), (73,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c145 : Check 145 [(3,1), (7,2), (11,1), (13,1), (17,1), (1237,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c146 : Check 146 [(2,9), (3,2), (5,1), (13,1), (37,1), (41,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c147 : Check 147 [(5,1), (29,1), (149,1), (21613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c148 : Check 148 [(2,4), (3,1), (5,2), (73,1), (5477,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c149 : Check 149 [(3,1), (5,1), (7,2), (151,1), (4441,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c150 : Check 150 [(2,8), (19,1), (29,1), (37,1), (97,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c151 : Check 151 [(3,2), (5,1), (17,1), (149,1), (4561,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c152 : Check 152 [(2,4), (3,1), (5,2), (7,1), (11,1), (53,1), (109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c153 : Check 153 [(5,1), (13,1), (31,1), (151,1), (1801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c154 : Check 154 [(2,8), (3,1), (5,1), (13,1), (19,1), (593,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c155 : Check 155 [(3,2), (17,1), (157,1), (24029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c156 : Check 156 [(2,4), (5,1), (7,1), (11,1), (79,1), (1217,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c157 : Check 157 [(3,1), (5,1), (31,1), (53,1), (89,1), (277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c158 : Check 158 [(2,10), (3,1), (5,1), (13,1), (3121,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c159 : Check 159 [(5,1), (7,1), (13,1), (23,1), (157,1), (389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c160 : Check 160 [(2,4), (3,4), (37,1), (79,1), (173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c161 : Check 161 [(3,1), (5,2), (17,1), (53,1), (61,1), (163,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c162 : Check 162 [(2,10), (5,1), (17,1), (41,1), (193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c163 : Check 163 [(3,1), (5,1), (7,1), (11,1), (23,1), (26573,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c164 : Check 164 [(2,4), (3,4), (5,2), (83,1), (269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c165 : Check 165 [(73,1), (163,1), (167,1), (373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c166 : Check 166 [(2,8), (3,1), (5,1), (7,1), (13,1), (41,1), (53,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c167 : Check 167 [(3,1), (5,1), (11,1), (13,2), (27893,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c168 : Check 168 [(2,4), (5,1), (17,1), (83,1), (7057,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c169 : Check 169 [(3,2), (5,1), (19,1), (29,1), (167,1), (197,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c170 : Check 170 [(2,8), (3,1), (7,1), (43,1), (3613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c171 : Check 171 [(5,1), (13,2), (173,1), (5849,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c172 : Check 172 [(2,4), (3,1), (5,1), (13,1), (17,1), (29,1), (569,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c173 : Check 173 [(3,2), (5,2), (7,1), (19,1), (37,1), (809,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c174 : Check 174 [(2,9), (5,1), (11,1), (43,1), (757,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c175 : Check 175 [(3,1), (59,1), (109,1), (173,1), (281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c176 : Check 176 [(2,4), (3,1), (5,1), (29,1), (89,1), (1549,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c177 : Check 177 [(5,2), (7,1), (179,1), (31333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c178 : Check 178 [(2,9), (3,2), (5,1), (11,1), (17,1), (233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c179 : Check 179 [(3,1), (5,1), (13,1), (17,1), (29,1), (59,1), (181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c180 : Check 180 [(2,4), (7,1), (13,1), (89,1), (8101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c181 : Check 181 [(3,1), (5,1), (61,1), (179,1), (6553,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c182 : Check 182 [(2,8), (3,2), (5,1), (23,1), (41,1), (101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c183 : Check 183 [(5,1), (37,1), (181,1), (33493,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c184 : Check 184 [(2,4), (3,1), (5,1), (7,1), (13,1), (31,1), (1693,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c185 : Check 185 [(3,1), (11,1), (13,1), (17,1), (61,1), (2633,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c186 : Check 186 [(2,8), (5,2), (23,1), (47,1), (173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c187 : Check 187 [(3,3), (5,1), (7,1), (37,1), (41,1), (853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c188 : Check 188 [(2,4), (3,1), (5,1), (19,1), (31,1), (8837,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c189 : Check 189 [(5,2), (11,1), (17,1), (191,1), (1429,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c190 : Check 190 [(2,11), (3,1), (47,1), (4513,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c191 : Check 191 [(3,3), (5,1), (7,1), (193,1), (7297,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c192 : Check 192 [(2,4), (5,1), (13,1), (19,1), (97,1), (709,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c193 : Check 193 [(3,1), (5,1), (13,1), (191,1), (37253,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c194 : Check 194 [(2,11), (3,1), (5,1), (7,2), (941,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c195 : Check 195 [(17,1), (193,1), (197,1), (2237,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c196 : Check 196 [(2,4), (3,2), (5,1), (11,1), (17,1), (97,1), (113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c197 : Check 197 [(3,1), (5,1), (13,1), (37,1), (199,1), (1049,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c198 : Check 198 [(2,8), (5,2), (7,2), (13,2), (29,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c199 : Check 199 [(3,1), (5,1), (67,1), (89,2), (197,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c200 : Check 200 [(2,4), (3,2), (11,1), (73,1), (101,1), (137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c201 : Check 201 [(5,1), (7,1), (29,1), (199,1), (8081,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c202 : Check 202 [(2,8), (3,1), (5,2), (17,1), (5101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c203 : Check 203 [(3,1), (5,1), (41,1), (67,1), (41213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c204 : Check 204 [(2,4), (5,1), (101,1), (103,1), (2081,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c205 : Check 205 [(3,2), (7,1), (13,1), (23,1), (29,1), (53,1), (61,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c206 : Check 206 [(2,9), (3,1), (5,1), (13,1), (17,1), (1061,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c207 : Check 207 [(5,1), (11,1), (19,1), (41,1), (42853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c208 : Check 208 [(2,4), (3,1), (5,1), (7,1), (29,1), (103,1), (373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c209 : Check 209 [(3,2), (5,1), (23,1), (211,1), (8737,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c210 : Check 210 [(2,9), (13,1), (37,1), (53,1), (149,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c211 : Check 211 [(3,1), (5,2), (11,1), (13,1), (19,1), (71,1), (137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c212 : Check 212 [(2,4), (3,1), (5,1), (7,1), (17,1), (107,1), (661,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c213 : Check 213 [(5,1), (17,2), (43,1), (157,1), (211,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c214 : Check 214 [(2,8), (3,3), (5,2), (53,1), (229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c215 : Check 215 [(3,1), (7,1), (31,1), (71,1), (46229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c216 : Check 216 [(2,4), (5,1), (107,1), (109,1), (2333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c217 : Check 217 [(3,1), (5,1), (43,1), (73,1), (47093,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c218 : Check 218 [(2,8), (3,3), (5,1), (11,1), (13,1), (457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c219 : Check 219 [(5,1), (7,1), (13,1), (17,1), (31,1), (53,1), (181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c220 : Check 220 [(2,4), (3,1), (37,1), (109,1), (12101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c221 : Check 221 [(3,1), (5,1), (73,1), (223,1), (9769,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c222 : Check 222 [(2,10), (5,1), (7,1), (11,1), (61,1), (101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c223 : Check 223 [(3,2), (5,2), (13,1), (17,1), (41,1), (1213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c224 : Check 224 [(2,4), (3,1), (5,1), (13,1), (37,1), (113,1), (193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c225 : Check 225 [(197,1), (223,1), (227,1), (257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c226 : Check 226 [(2,10), (3,1), (5,1), (7,1), (19,1), (1277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c227 : Check 227 [(3,2), (5,2), (29,1), (229,1), (1777,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c228 : Check 228 [(2,4), (5,1), (23,1), (41,1), (113,1), (317,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c229 : Check 229 [(3,1), (5,1), (7,1), (11,1), (17,1), (227,1), (617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c230 : Check 230 [(2,8), (3,1), (17,1), (19,1), (29,1), (389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c231 : Check 231 [(5,1), (13,1), (229,1), (233,1), (821,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c232 : Check 232 [(2,4), (3,2), (5,1), (13,1), (23,1), (13457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c233 : Check 233 [(3,1), (5,1), (7,1), (11,1), (47,1), (54293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c234 : Check 234 [(2,8), (5,1), (29,1), (37,2), (59,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c235 : Check 235 [(3,1), (79,1), (233,1), (55229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c236 : Check 236 [(2,4), (3,2), (5,2), (7,1), (13,1), (17,1), (557,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c237 : Check 237 [(5,1), (13,1), (29,1), (47,1), (149,1), (239,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c238 : Check 238 [(2,9), (3,1), (5,1), (59,1), (73,1), (97,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c239 : Check 239 [(3,1), (5,3), (79,1), (241,1), (457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c240 : Check 240 [(2,4), (7,1), (11,2), (17,1), (14401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c241 : Check 241 [(3,5), (5,1), (239,1), (11617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c242 : Check 242 [(2,9), (3,1), (5,1), (61,1), (7321,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c243 : Check 243 [(5,1), (7,2), (241,1), (59053,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c244 : Check 244 [(2,4), (3,1), (5,1), (11,2), (13,1), (41,1), (229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c245 : Check 245 [(3,5), (13,1), (19,1), (60029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c246 : Check 246 [(2,8), (5,1), (17,1), (31,1), (61,1), (89,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c247 : Check 247 [(3,1), (5,1), (7,2), (17,1), (37,1), (83,1), (97,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c248 : Check 248 [(2,4), (3,1), (5,3), (41,1), (15377,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c249 : Check 249 [(5,1), (13,1), (19,1), (251,1), (12401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c250 : Check 250 [(2,8), (3,2), (7,1), (13,1), (31,1), (601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c251 : Check 251 [(3,1), (5,1), (11,1), (23,1), (83,1), (12601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c252 : Check 252 [(2,4), (5,3), (127,1), (15877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c253 : Check 253 [(3,1), (5,1), (17,1), (251,1), (64013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c254 : Check 254 [(2,13), (3,2), (5,1), (7,1), (1613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c255 : Check 255 [(11,1), (23,1), (257,1), (65029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c256 : Check 256 [(2,4), (3,1), (5,1), (29,1), (43,1), (113,1), (127,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c257 : Check 257 [(3,1), (5,1), (7,1), (13,1), (17,1), (37,1), (5081,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c258 : Check 258 [(2,13), (5,1), (13,1), (53,1), (157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c259 : Check 259 [(3,2), (5,1), (29,1), (257,1), (13417,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c260 : Check 260 [(2,4), (3,1), (43,1), (131,1), (16901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c261 : Check 261 [(5,4), (7,1), (37,1), (109,1), (263,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c262 : Check 262 [(2,8), (3,1), (5,1), (11,1), (13,1), (8581,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c263 : Check 263 [(3,2), (5,1), (13,1), (17,1), (29,1), (53,1), (313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c264 : Check 264 [(2,4), (5,2), (7,1), (17,1), (19,1), (41,1), (131,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c265 : Check 265 [(3,1), (89,1), (263,1), (70229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c266 : Check 266 [(2,8), (3,1), (5,1), (11,1), (29,1), (61,1), (67,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c267 : Check 267 [(5,1), (53,1), (269,1), (71293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c268 : Check 268 [(2,4), (3,3), (5,1), (7,1), (19,1), (17957,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c269 : Check 269 [(3,1), (5,1), (41,1), (89,1), (271,1), (353,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c270 : Check 270 [(2,9), (13,1), (17,1), (67,1), (701,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c271 : Check 271 [(3,1), (5,1), (7,1), (13,1), (37,1), (269,1), (397,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c272 : Check 272 [(2,4), (3,3), (5,1), (53,1), (137,1), (349,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c273 : Check 273 [(5,2), (11,1), (73,1), (271,1), (1021,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c274 : Check 274 [(2,9), (3,1), (5,1), (17,1), (23,1), (1877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c275 : Check 275 [(3,1), (7,1), (13,1), (277,1), (75629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c276 : Check 276 [(2,4), (5,1), (13,1), (137,1), (139,1), (293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c277 : Check 277 [(3,2), (5,2), (11,1), (31,1), (76733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c278 : Check 278 [(2,8), (3,1), (5,1), (7,1), (23,1), (9661,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c279 : Check 279 [(5,1), (277,1), (281,1), (15569,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c280 : Check 280 [(2,4), (3,1), (17,1), (47,1), (139,1), (1153,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c281 : Check 281 [(3,2), (5,1), (17,1), (31,1), (283,1), (929,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c282 : Check 282 [(2,8), (5,1), (7,1), (71,1), (9941,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c283 : Check 283 [(3,1), (5,1), (13,1), (19,1), (61,1), (101,1), (281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c284 : Check 284 [(2,4), (3,1), (5,1), (11,1), (13,1), (37,1), (47,1), (109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c285 : Check 285 [(7,1), (29,1), (41,1), (283,1), (2801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c286 : Check 286 [(2,10), (3,2), (5,2), (71,1), (409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c287 : Check 287 [(3,1), (5,1), (17,2), (19,1), (82373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c288 : Check 288 [(2,4), (5,1), (11,1), (13,1), (29,1), (89,1), (233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c289 : Check 289 [(3,1), (5,2), (7,1), (13,1), (41,1), (97,1), (257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c290 : Check 290 [(2,10), (3,2), (73,1), (10513,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c291 : Check 291 [(5,1), (17,2), (293,1), (16937,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c292 : Check 292 [(2,4), (3,1), (5,1), (7,2), (29,1), (21317,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c293 : Check 293 [(3,1), (5,1), (59,1), (97,1), (85853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c294 : Check 294 [(2,8), (5,1), (37,1), (73,1), (2161,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c295 : Check 295 [(3,3), (11,1), (29,1), (293,1), (3001,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c296 : Check 296 [(2,4), (3,1), (5,1), (7,2), (13,1), (149,1), (337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c297 : Check 297 [(5,1), (13,1), (17,1), (23,1), (59,1), (5189,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c298 : Check 298 [(2,8), (3,1), (5,2), (17,1), (37,1), (653,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c299 : Check 299 [(3,3), (5,1), (7,1), (11,1), (43,1), (17881,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c300 : Check 300 [(2,4), (149,1), (151,1), (22501,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c301 : Check 301 [(3,1), (5,1), (13,1), (23,1), (101,1), (18121,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c302 : Check 302 [(2,9), (3,1), (5,2), (13,1), (19,1), (877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c303 : Check 303 [(5,1), (7,1), (43,1), (61,1), (91813,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c304 : Check 304 [(2,4), (3,2), (5,1), (17,1), (151,1), (4621,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c305 : Check 305 [(3,1), (41,1), (101,1), (307,1), (2269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c306 : Check 306 [(2,9), (5,1), (7,1), (11,1), (19,1), (2341,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c307 : Check 307 [(3,1), (5,1), (61,1), (103,1), (94253,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c308 : Check 308 [(2,4), (3,2), (5,1), (17,1), (31,1), (37,1), (641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c309 : Check 309 [(5,1), (13,2), (113,1), (307,1), (311,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c310 : Check 310 [(2,8), (3,1), (7,1), (11,1), (13,1), (41,1), (293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c311 : Check 311 [(3,1), (5,2), (53,1), (73,1), (103,1), (313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c312 : Check 312 [(2,4), (5,1), (31,1), (157,1), (24337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c313 : Check 313 [(3,2), (5,1), (7,1), (311,1), (97973,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c314 : Check 314 [(2,8), (3,1), (5,2), (13,1), (17,1), (29,1), (79,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c315 : Check 315 [(13,1), (17,1), (313,1), (317,1), (449,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c316 : Check 316 [(2,4), (3,1), (5,1), (53,1), (157,1), (4993,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c317 : Check 317 [(3,2), (5,1), (7,1), (11,1), (29,1), (100493,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c318 : Check 318 [(2,11), (5,1), (79,1), (12641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c319 : Check 319 [(3,1), (5,1), (107,1), (317,1), (20353,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c320 : Check 320 [(2,4), (3,1), (7,1), (23,1), (53,1), (25601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c321 : Check 321 [(5,1), (11,1), (17,1), (19,1), (29,1), (37,1), (557,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c322 : Check 322 [(2,11), (3,4), (5,1), (13,1), (997,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c323 : Check 323 [(3,1), (5,2), (13,1), (101,1), (107,1), (1033,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c324 : Check 324 [(2,4), (5,1), (7,1), (23,1), (29,1), (163,1), (181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c325 : Check 325 [(3,1), (17,1), (19,1), (53,1), (109,1), (1993,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c326 : Check 326 [(2,8), (3,4), (5,1), (41,1), (2657,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c327 : Check 327 [(5,2), (7,1), (13,1), (47,1), (61,1), (1753,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c328 : Check 328 [(2,4), (3,1), (5,1), (11,1), (13,1), (163,1), (2069,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c329 : Check 329 [(3,1), (5,1), (109,1), (331,1), (21649,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c330 : Check 330 [(2,8), (41,1), (83,1), (13613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c331 : Check 331 [(3,2), (5,1), (7,1), (17,1), (37,1), (47,1), (1289,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c332 : Check 332 [(2,4), (3,1), (5,1), (11,1), (17,1), (167,1), (1621,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c333 : Check 333 [(5,1), (67,1), (173,1), (331,1), (641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c334 : Check 334 [(2,9), (3,1), (5,1), (7,1), (83,1), (2789,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c335 : Check 335 [(3,2), (13,1), (37,1), (89,1), (97,1), (337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c336 : Check 336 [(2,4), (5,2), (13,2), (167,1), (1129,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c337 : Check 337 [(3,1), (5,1), (67,1), (113,1), (137,1), (829,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c338 : Check 338 [(2,9), (3,1), (5,1), (7,1), (17,1), (14281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c339 : Check 339 [(5,2), (11,1), (31,1), (337,1), (4597,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c340 : Check 340 [(2,4), (3,2), (13,2), (19,1), (28901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c341 : Check 341 [(3,1), (5,1), (7,3), (13,1), (113,1), (1789,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c342 : Check 342 [(2,8), (5,1), (17,1), (43,1), (14621,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c343 : Check 343 [(3,1), (5,1), (11,1), (23,1), (29,1), (31,1), (4057,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c344 : Check 344 [(2,4), (3,2), (5,1), (19,1), (61,1), (97,1), (173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c345 : Check 345 [(7,3), (37,1), (347,1), (3217,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c346 : Check 346 [(2,8), (3,1), (5,1), (29,1), (41,1), (43,1), (73,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c347 : Check 347 [(3,1), (5,1), (23,1), (349,1), (120413,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c348 : Check 348 [(2,4), (5,2), (7,1), (13,1), (17,1), (137,1), (173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c349 : Check 349 [(3,3), (5,1), (13,1), (17,1), (347,1), (1433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c350 : Check 350 [(2,10), (3,1), (11,1), (29,1), (15313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c351 : Check 351 [(5,1), (41,1), (349,1), (353,1), (601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c352 : Check 352 [(2,4), (3,1), (5,2), (7,1), (59,1), (30977,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c353 : Check 353 [(3,3), (5,1), (13,1), (29,1), (71,1), (4297,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c354 : Check 354 [(2,10), (5,1), (11,1), (13,1), (89,1), (241,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c355 : Check 355 [(3,1), (7,1), (17,1), (193,1), (353,1), (653,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c356 : Check 356 [(2,4), (3,1), (5,1), (59,1), (179,1), (6337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c357 : Check 357 [(5,1), (71,1), (359,1), (127453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c358 : Check 358 [(2,8), (3,2), (5,1), (37,1), (89,1), (433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c359 : Check 359 [(3,1), (5,1), (7,1), (17,1), (19,2), (149,1), (173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c360 : Check 360 [(2,4), (179,1), (181,1), (32401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c361 : Check 361 [(3,1), (5,2), (11,2), (13,1), (359,1), (401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c362 : Check 362 [(2,8), (3,2), (5,1), (7,1), (13,1), (16381,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c363 : Check 363 [(5,1), (19,2), (73,1), (313,1), (421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c364 : Check 364 [(2,4), (3,1), (5,4), (53,1), (61,1), (181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c365 : Check 365 [(3,1), (11,2), (17,2), (367,1), (461,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c366 : Check 366 [(2,9), (5,1), (7,1), (13,1), (17,1), (23,1), (197,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c367 : Check 367 [(3,2), (5,1), (13,2), (41,1), (73,1), (797,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c368 : Check 368 [(2,4), (3,1), (5,1), (37,1), (61,1), (33857,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c369 : Check 369 [(5,1), (7,1), (53,1), (113,1), (241,1), (367,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c370 : Check 370 [(2,9), (3,1), (23,1), (31,1), (109,1), (157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c371 : Check 371 [(3,2), (5,1), (41,1), (373,1), (27529,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c372 : Check 372 [(2,4), (5,1), (11,1), (17,1), (29,1), (37,1), (1193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c373 : Check 373 [(3,1), (5,3), (7,1), (53,1), (139133,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c374 : Check 374 [(2,8), (3,1), (5,1), (13,1), (31,1), (47,1), (269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c375 : Check 375 [(13,1), (29,1), (373,1), (140629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c376 : Check 376 [(2,4), (3,3), (5,1), (7,1), (11,1), (17,1), (7069,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c377 : Check 377 [(3,1), (5,3), (89,1), (379,1), (1597,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c378 : Check 378 [(2,8), (5,1), (19,1), (47,1), (53,1), (337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c379 : Check 379 [(3,1), (5,1), (13,1), (29,1), (127,1), (28729,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c380 : Check 380 [(2,4), (3,3), (7,1), (13,1), (191,1), (2777,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c381 : Check 381 [(5,1), (379,1), (383,1), (29033,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c382 : Check 382 [(2,12), (3,1), (5,1), (17,1), (19,1), (29,1), (37,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c383 : Check 383 [(3,1), (5,1), (7,1), (11,1), (17,1), (127,1), (8629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c384 : Check 384 [(2,4), (5,1), (73,1), (101,1), (191,1), (193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c385 : Check 385 [(3,2), (43,1), (383,1), (148229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c386 : Check 386 [(2,12), (3,1), (5,3), (97,1), (149,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c387 : Check 387 [(5,1), (7,1), (11,1), (13,1), (41,1), (281,1), (389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c388 : Check 388 [(2,4), (3,1), (5,1), (13,1), (61,1), (193,1), (617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c389 : Check 389 [(3,2), (5,2), (17,1), (23,1), (43,1), (6053,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c390 : Check 390 [(2,8), (7,2), (97,1), (19013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c391 : Check 391 [(3,1), (5,1), (131,1), (389,1), (30577,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c392 : Check 392 [(2,4), (3,1), (5,1), (13,1), (41,1), (197,1), (937,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c393 : Check 393 [(5,1), (13,1), (17,1), (23,1), (79,1), (109,2)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c394 : Check 394 [(2,8), (3,2), (5,1), (7,2), (11,1), (3881,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c395 : Check 395 [(3,1), (37,1), (131,1), (397,1), (4217,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c396 : Check 396 [(2,4), (5,1), (197,1), (199,1), (7841,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c397 : Check 397 [(3,1), (5,1), (7,1), (19,1), (79,1), (277,1), (569,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c398 : Check 398 [(2,9), (3,2), (5,2), (11,1), (19801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c399 : Check 399 [(5,1), (17,1), (397,1), (401,1), (1873,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c400 : Check 400 [(2,4), (3,1), (13,1), (17,1), (67,1), (181,1), (199,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c401 : Check 401 [(3,1), (5,1), (7,1), (13,1), (19,1), (29,1), (31,1), (1109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c402 : Check 402 [(2,9), (5,2), (101,1), (20201,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c403 : Check 403 [(3,4), (5,1), (401,1), (162413,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c404 : Check 404 [(2,4), (3,1), (5,1), (7,1), (29,1), (67,1), (8161,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c405 : Check 405 [(11,1), (13,1), (31,1), (37,1), (61,1), (2689,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c406 : Check 406 [(2,8), (3,1), (5,1), (13,1), (17,1), (101,1), (317,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c407 : Check 407 [(3,4), (5,1), (409,1), (165653,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c408 : Check 408 [(2,4), (5,1), (7,1), (29,1), (41,1), (41617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c409 : Check 409 [(3,1), (5,1), (11,1), (37,1), (137,1), (33457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c410 : Check 410 [(2,8), (3,1), (17,1), (103,1), (21013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c411 : Check 411 [(5,2), (7,1), (29,1), (59,1), (233,1), (409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c412 : Check 412 [(2,4), (3,2), (5,1), (23,1), (41,1), (42437,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c413 : Check 413 [(3,1), (5,1), (13,1), (83,1), (137,1), (13121,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c414 : Check 414 [(2,10), (5,2), (13,1), (103,1), (857,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c415 : Check 415 [(3,1), (7,1), (59,1), (139,1), (157,1), (1097,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c416 : Check 416 [(2,4), (3,2), (5,1), (11,1), (17,1), (19,1), (23,1), (509,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c417 : Check 417 [(5,1), (17,1), (53,1), (83,1), (193,1), (419,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c418 : Check 418 [(2,10), (3,1), (5,1), (7,1), (13,1), (21841,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c419 : Check 419 [(3,1), (5,1), (13,1), (37,1), (73,1), (139,1), (421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c420 : Check 420 [(2,4), (11,1), (19,1), (211,1), (44101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c421 : Check 421 [(3,2), (5,1), (47,1), (419,1), (35449,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c422 : Check 422 [(2,8), (3,1), (5,1), (7,1), (53,1), (113,1), (197,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c423 : Check 423 [(5,2), (17,1), (421,1), (178933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c424 : Check 424 [(2,4), (3,1), (5,1), (71,1), (89,1), (101,1), (211,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c425 : Check 425 [(3,2), (7,1), (47,1), (61,1), (180629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c426 : Check 426 [(2,8), (5,1), (13,1), (53,1), (107,1), (349,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c427 : Check 427 [(3,1), (5,2), (11,1), (13,1), (17,1), (182333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c428 : Check 428 [(2,4), (3,1), (5,1), (41,1), (43,1), (71,1), (1117,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c429 : Check 429 [(5,1), (7,1), (61,1), (431,1), (36809,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c430 : Check 430 [(2,9), (3,3), (29,1), (107,1), (797,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c431 : Check 431 [(3,1), (5,1), (11,1), (13,1), (53,1), (433,1), (701,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c432 : Check 432 [(2,4), (5,1), (7,1), (13,1), (31,1), (37,1), (43,1), (97,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c433 : Check 433 [(3,1), (5,1), (17,1), (29,1), (41,1), (269,1), (431,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c434 : Check 434 [(2,9), (3,3), (5,1), (17,1), (109,1), (277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c435 : Check 435 [(19,1), (23,1), (433,1), (189229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c436 : Check 436 [(2,4), (3,1), (5,2), (7,1), (31,1), (73,1), (1901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c437 : Check 437 [(3,1), (5,1), (29,1), (353,1), (439,1), (541,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c438 : Check 438 [(2,8), (5,1), (11,1), (109,1), (23981,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c439 : Check 439 [(3,2), (5,2), (7,2), (13,1), (19,1), (23,1), (593,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c440 : Check 440 [(2,4), (3,1), (13,1), (17,1), (29,1), (73,1), (1669,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c441 : Check 441 [(5,1), (97,1), (401,1), (439,1), (443,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c442 : Check 442 [(2,8), (3,1), (5,1), (11,1), (37,1), (24421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c443 : Check 443 [(3,2), (5,1), (7,2), (89,1), (229,1), (857,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c444 : Check 444 [(2,4), (5,1), (13,1), (17,1), (223,1), (9857,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c445 : Check 445 [(3,1), (13,1), (149,1), (443,1), (15233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c446 : Check 446 [(2,11), (3,1), (5,1), (7,1), (37,1), (4973,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c447 : Check 447 [(5,1), (89,1), (449,1), (199813,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c448 : Check 448 [(2,4), (3,2), (5,2), (223,1), (50177,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c449 : Check 449 [(3,1), (5,1), (11,1), (41,1), (61,1), (149,1), (661,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c450 : Check 450 [(2,11), (7,1), (17,1), (113,1), (1489,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c451 : Check 451 [(3,1), (5,1), (17,1), (151,1), (449,1), (2393,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c452 : Check 452 [(2,4), (3,2), (5,2), (13,1), (227,1), (3929,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c453 : Check 453 [(5,1), (7,1), (11,1), (13,1), (41,1), (205213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c454 : Check 454 [(2,8), (3,1), (5,1), (19,1), (113,1), (5153,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c455 : Check 455 [(3,1), (151,1), (457,1), (207029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c456 : Check 456 [(2,4), (5,1), (37,1), (227,1), (229,1), (281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c457 : Check 457 [(3,3), (5,1), (7,1), (13,1), (17,1), (73,1), (2861,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c458 : Check 458 [(2,8), (3,1), (5,1), (13,1), (19,1), (23,1), (2017,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c459 : Check 459 [(5,1), (29,1), (457,1), (461,1), (1453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c460 : Check 460 [(2,4), (3,1), (7,1), (11,1), (229,1), (52901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c461 : Check 461 [(3,3), (5,2), (17,1), (463,1), (8501,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c462 : Check 462 [(2,9), (5,1), (23,1), (29,1), (26681,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c463 : Check 463 [(3,1), (5,1), (31,1), (461,1), (214373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c464 : Check 464 [(2,4), (3,1), (5,2), (7,1), (11,1), (233,1), (2153,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c465 : Check 465 [(13,1), (463,1), (467,1), (16633,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c466 : Check 466 [(2,9), (3,2), (5,1), (13,1), (29,1), (61,1), (89,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c467 : Check 467 [(3,1), (5,1), (7,1), (17,1), (31,1), (67,1), (12829,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c468 : Check 468 [(2,4), (5,1), (17,1), (47,1), (233,1), (3221,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c469 : Check 469 [(3,1), (5,1), (29,1), (37,1), (41,1), (157,1), (467,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c470 : Check 470 [(2,8), (3,2), (13,1), (53,1), (59,1), (521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c471 : Check 471 [(5,1), (7,1), (11,1), (13,1), (43,1), (67,1), (3413,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c472 : Check 472 [(2,4), (3,1), (5,1), (47,1), (79,1), (55697,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c473 : Check 473 [(3,1), (5,2), (19,1), (157,1), (229,1), (977,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c474 : Check 474 [(2,8), (5,1), (7,1), (17,1), (41,1), (59,1), (137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c475 : Check 475 [(3,2), (11,1), (43,1), (53,1), (225629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c476 : Check 476 [(2,4), (3,1), (5,1), (79,1), (239,1), (11329,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c477 : Check 477 [(5,2), (19,1), (479,1), (227533,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c478 : Check 478 [(2,10), (3,1), (5,1), (7,1), (13,4), (17,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c479 : Check 479 [(3,2), (5,1), (13,1), (37,1), (53,1), (109,1), (421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c480 : Check 480 [(2,4), (239,1), (241,1), (57601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c481 : Check 481 [(3,1), (5,1), (7,1), (23,1), (479,1), (46273,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c482 : Check 482 [(2,10), (3,1), (5,1), (11,2), (113,1), (257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c483 : Check 483 [(5,1), (13,1), (37,1), (97,1), (233293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c484 : Check 484 [(2,4), (3,5), (5,1), (13,1), (17,1), (53,1), (241,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c485 : Check 485 [(3,1), (7,1), (17,1), (23,1), (101,1), (137,1), (487,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c486 : Check 486 [(2,8), (5,2), (11,2), (61,1), (1181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c487 : Check 487 [(3,1), (5,1), (97,1), (163,1), (237173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c488 : Check 488 [(2,4), (3,5), (5,1), (7,2), (29,1), (2053,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c489 : Check 489 [(5,3), (487,1), (491,1), (1913,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c490 : Check 490 [(2,8), (3,1), (41,1), (61,1), (30013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c491 : Check 491 [(3,1), (5,1), (13,1), (17,1), (29,1), (163,1), (3709,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c492 : Check 492 [(2,4), (5,1), (7,2), (13,1), (19,1), (73,1), (829,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c493 : Check 493 [(3,2), (5,1), (11,1), (37,1), (491,1), (6569,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c494 : Check 494 [(2,9), (3,1), (5,1), (31,1), (41,1), (6101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c495 : Check 495 [(7,1), (17,1), (29,1), (71,1), (245029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c496 : Check 496 [(2,4), (3,1), (5,1), (13,1), (19,1), (83,1), (12301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c497 : Check 497 [(3,2), (5,1), (11,1), (13,1), (499,1), (19001,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c498 : Check 498 [(2,9), (5,3), (29,1), (31,1), (1069,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c499 : Check 499 [(3,1), (5,1), (7,1), (71,1), (167,1), (49801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c500 : Check 500 [(2,4), (3,1), (83,1), (251,1), (62501,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c501 : Check 501 [(5,1), (17,1), (499,1), (503,1), (2953,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c502 : Check 502 [(2,8), (3,2), (5,3), (7,1), (17,2), (109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c503 : Check 503 [(3,1), (5,1), (101,1), (167,1), (253013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c504 : Check 504 [(2,4), (5,1), (11,1), (13,1), (23,1), (251,1), (977,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c505 : Check 505 [(3,1), (13,2), (181,1), (503,1), (1409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c506 : Check 506 [(2,8), (3,2), (5,1), (7,1), (37,1), (127,1), (173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c507 : Check 507 [(5,1), (101,1), (509,1), (257053,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c508 : Check 508 [(2,4), (3,1), (5,1), (11,1), (17,1), (23,1), (149,1), (433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c509 : Check 509 [(3,1), (5,1), (7,1), (13,2), (73,1), (51817,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c510 : Check 510 [(2,14), (13,1), (41,1), (61,1), (127,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c511 : Check 511 [(3,3), (5,3), (19,1), (509,1), (2089,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c512 : Check 512 [(2,4), (3,1), (5,1), (17,1), (257,1), (65537,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c513 : Check 513 [(5,1), (7,1), (73,1), (89,1), (103,1), (2957,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c514 : Check 514 [(2,14), (3,1), (5,2), (43,1), (1321,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c515 : Check 515 [(3,3), (11,1), (19,1), (41,1), (47,1), (6469,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c516 : Check 516 [(2,4), (5,1), (7,1), (37,1), (257,1), (13313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c517 : Check 517 [(3,1), (5,1), (13,1), (29,1), (103,1), (173,1), (709,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c518 : Check 518 [(2,8), (3,1), (5,1), (13,1), (17,1), (43,1), (1973,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c519 : Check 519 [(5,1), (11,1), (17,1), (47,1), (521,1), (3169,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c520 : Check 520 [(2,4), (3,2), (7,1), (29,1), (37,1), (67601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c521 : Check 521 [(3,1), (5,1), (173,1), (233,2), (523,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c522 : Check 522 [(2,8), (5,1), (13,1), (131,1), (34061,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c523 : Check 523 [(3,1), (5,2), (7,1), (13,1), (53,1), (397,1), (521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c524 : Check 524 [(2,4), (3,2), (5,1), (29,1), (263,1), (13729,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c525 : Check 525 [(17,1), (31,1), (101,1), (523,1), (2729,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c526 : Check 526 [(2,9), (3,1), (5,1), (11,1), (131,1), (6917,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c527 : Check 527 [(3,1), (5,2), (7,1), (23,2), (29,1), (61,1), (157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c528 : Check 528 [(2,4), (5,1), (53,1), (263,1), (69697,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c529 : Check 529 [(3,2), (5,1), (17,1), (31,1), (59,1), (97,1), (577,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c530 : Check 530 [(2,9), (3,1), (7,1), (11,1), (13,1), (19,1), (37,1), (73,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c531 : Check 531 [(5,1), (13,1), (23,2), (41,1), (56393,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c532 : Check 532 [(2,4), (3,1), (5,1), (53,1), (89,1), (173,1), (409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c533 : Check 533 [(3,2), (5,1), (59,1), (107,1), (284093,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c534 : Check 534 [(2,8), (5,1), (7,1), (19,1), (67,1), (7129,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c535 : Check 535 [(3,1), (13,1), (17,1), (41,1), (113,1), (149,1), (179,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c536 : Check 536 [(2,4), (3,1), (5,2), (13,2), (17,1), (89,1), (269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c537 : Check 537 [(5,1), (7,2), (11,1), (53,1), (107,1), (5441,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c538 : Check 538 [(2,8), (3,3), (5,1), (67,1), (97,1), (373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c539 : Check 539 [(3,1), (5,2), (179,1), (541,1), (11621,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c540 : Check 540 [(2,4), (269,1), (271,1), (72901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c541 : Check 541 [(3,1), (5,1), (7,2), (11,1), (181,1), (58537,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c542 : Check 542 [(2,10), (3,3), (5,1), (17,1), (36721,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c543 : Check 543 [(5,1), (13,1), (37,1), (109,1), (541,1), (613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c544 : Check 544 [(2,4), (3,1), (5,1), (7,1), (13,1), (271,1), (14797,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c545 : Check 545 [(3,1), (181,1), (317,1), (547,1), (937,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c546 : Check 546 [(2,10), (5,1), (17,1), (29,1), (137,1), (257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c547 : Check 547 [(3,2), (5,1), (61,1), (109,1), (299213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c548 : Check 548 [(2,4), (3,1), (5,2), (7,1), (11,1), (13,1), (193,1), (389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c549 : Check 549 [(5,1), (13,1), (19,1), (29,1), (547,1), (4637,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c550 : Check 550 [(2,8), (3,1), (23,1), (137,1), (37813,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c551 : Check 551 [(3,2), (5,1), (7,1), (41,1), (61,1), (79,1), (1481,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c552 : Check 552 [(2,4), (5,2), (11,1), (17,1), (277,1), (4481,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c553 : Check 553 [(3,1), (5,1), (17,1), (19,1), (29,1), (37,1), (17989,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c554 : Check 554 [(2,8), (3,1), (5,1), (23,1), (139,1), (7673,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c555 : Check 555 [(7,1), (79,1), (89,1), (557,1), (3461,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c556 : Check 556 [(2,4), (3,2), (5,1), (13,1), (29,1), (31,1), (41,1), (277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c557 : Check 557 [(3,1), (5,1), (13,1), (37,1), (43,1), (461,1), (673,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c558 : Check 558 [(2,9), (5,1), (7,1), (139,1), (38921,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c559 : Check 559 [(3,1), (5,1), (11,1), (17,1), (557,1), (62497,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c560 : Check 560 [(2,4), (3,2), (31,1), (281,1), (78401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c561 : Check 561 [(5,2), (13,1), (43,1), (563,1), (12589,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c562 : Check 562 [(2,9), (3,1), (5,1), (7,1), (13,1), (47,1), (3037,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c563 : Check 563 [(3,1), (5,1), (11,1), (17,1), (113,1), (197,1), (1609,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c564 : Check 564 [(2,4), (5,2), (281,1), (283,1), (3181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c565 : Check 565 [(3,4), (7,1), (73,1), (563,1), (4373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c566 : Check 566 [(2,8), (3,1), (5,1), (47,1), (71,1), (8009,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c567 : Check 567 [(5,1), (37,1), (113,1), (569,1), (8689,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c568 : Check 568 [(2,4), (3,1), (5,1), (19,1), (283,1), (80657,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c569 : Check 569 [(3,4), (5,1), (7,1), (13,1), (17,1), (293,1), (571,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c570 : Check 570 [(2,8), (11,1), (13,1), (17,1), (71,1), (2389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c571 : Check 571 [(3,1), (5,1), (61,1), (191,1), (569,1), (1069,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c572 : Check 572 [(2,4), (3,1), (5,1), (7,1), (19,1), (41,1), (157,1), (521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c573 : Check 573 [(5,2), (23,1), (571,1), (328333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c574 : Check 574 [(2,11), (3,2), (5,1), (11,1), (13,1), (8237,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c575 : Check 575 [(3,1), (13,1), (29,1), (191,1), (577,1), (877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c576 : Check 576 [(2,4), (5,1), (7,1), (17,2), (41,1), (53,1), (313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c577 : Check 577 [(3,1), (5,2), (23,1), (193,1), (332933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c578 : Check 578 [(2,11), (3,2), (5,1), (29,1), (41761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c579 : Check 579 [(5,1), (7,1), (83,1), (577,1), (67049,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c580 : Check 580 [(2,4), (3,1), (17,2), (37,1), (97,1), (2273,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c581 : Check 581 [(3,1), (5,1), (11,1), (53,1), (181,1), (193,1), (373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c582 : Check 582 [(2,8), (5,1), (13,1), (29,1), (73,1), (3257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c583 : Check 583 [(3,2), (5,1), (7,1), (13,1), (83,1), (449,1), (757,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c584 : Check 584 [(2,4), (3,1), (5,1), (97,1), (293,1), (17053,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c585 : Check 585 [(11,1), (29,1), (53,1), (587,1), (11801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c586 : Check 586 [(2,8), (3,1), (5,2), (7,2), (17,1), (73,1), (101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c587 : Check 587 [(3,2), (5,1), (13,1), (17,1), (19,1), (31,1), (20269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c588 : Check 588 [(2,4), (5,1), (13,1), (59,1), (61,1), (109,1), (293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c589 : Check 589 [(3,1), (5,2), (197,1), (587,1), (13877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c590 : Check 590 [(2,9), (3,1), (7,2), (37,1), (53,1), (821,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c591 : Check 591 [(5,1), (19,1), (31,1), (593,1), (69857,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c592 : Check 592 [(2,4), (3,3), (5,1), (11,1), (41,1), (59,1), (2137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c593 : Check 593 [(3,1), (5,1), (7,1), (17,1), (197,1), (351653,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c594 : Check 594 [(2,9), (5,1), (37,1), (149,1), (8821,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c595 : Check 595 [(3,1), (13,1), (113,1), (199,1), (241,1), (593,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c596 : Check 596 [(2,4), (3,3), (5,1), (11,1), (13,1), (23,1), (17761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c597 : Check 597 [(5,1), (7,1), (17,1), (41,1), (599,1), (8693,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c598 : Check 598 [(2,8), (3,1), (5,2), (149,1), (44701,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c599 : Check 599 [(3,1), (5,1), (199,1), (601,1), (71761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c600 : Check 600 [(2,4), (7,1), (13,1), (23,1), (43,1), (90001,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c601 : Check 601 [(3,2), (5,1), (13,1), (67,1), (599,1), (5557,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c602 : Check 602 [(2,8), (3,1), (5,2), (89,1), (151,1), (509,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c603 : Check 603 [(5,1), (11,2), (17,1), (73,1), (293,1), (601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c604 : Check 604 [(2,4), (3,1), (5,1), (7,1), (17,1), (29,1), (37,1), (43,1), (101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c605 : Check 605 [(3,2), (67,1), (607,1), (366029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c606 : Check 606 [(2,10), (5,1), (19,1), (151,1), (9181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c607 : Check 607 [(3,1), (5,1), (7,1), (11,2), (29,1), (368453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c608 : Check 608 [(2,4), (3,1), (5,1), (13,1), (61,1), (101,1), (7109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c609 : Check 609 [(5,1), (13,1), (47,1), (607,1), (74177,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c610 : Check 610 [(2,10), (3,2), (17,1), (19,1), (193,1), (241,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c611 : Check 611 [(3,1), (5,2), (7,1), (29,1), (109,1), (137,1), (613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c612 : Check 612 [(2,4), (5,1), (61,1), (307,1), (93637,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c613 : Check 613 [(3,1), (5,1), (13,1), (41,1), (47,1), (375773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c614 : Check 614 [(2,8), (3,2), (5,3), (7,1), (11,1), (13,1), (17,1), (29,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c615 : Check 615 [(613,1), (617,1), (378229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c616 : Check 616 [(2,4), (3,1), (5,1), (103,1), (307,1), (18973,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c617 : Check 617 [(3,1), (5,1), (37,1), (41,1), (619,1), (10289,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c618 : Check 618 [(2,8), (5,1), (7,1), (11,1), (31,1), (47741,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c619 : Check 619 [(3,3), (5,1), (23,1), (197,1), (389,1), (617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c620 : Check 620 [(2,4), (3,1), (17,1), (103,1), (311,1), (5653,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c621 : Check 621 [(5,1), (7,1), (13,1), (17,1), (89,1), (349,1), (619,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c622 : Check 622 [(2,9), (3,1), (5,1), (13,1), (31,1), (137,1), (353,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c623 : Check 623 [(3,3), (5,4), (23,1), (388133,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c624 : Check 624 [(2,4), (5,1), (311,1), (313,1), (19469,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c625 : Check 625 [(3,1), (7,1), (11,1), (19,1), (89,1), (577,1), (677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c626 : Check 626 [(2,9), (3,1), (5,1), (13,1), (97,1), (101,1), (157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c627 : Check 627 [(5,4), (13,1), (17,1), (37,1), (30241,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c628 : Check 628 [(2,4), (3,2), (5,1), (7,1), (313,1), (98597,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c629 : Check 629 [(3,1), (5,1), (11,1), (19,1), (53,1), (631,1), (1493,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c630 : Check 630 [(2,8), (79,1), (157,1), (49613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c631 : Check 631 [(3,1), (5,1), (17,1), (37,1), (211,1), (79633,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c632 : Check 632 [(2,4), (3,2), (5,1), (7,1), (61,1), (317,1), (1637,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c633 : Check 633 [(5,1), (29,1), (41,1), (127,1), (337,1), (631,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c634 : Check 634 [(2,8), (3,1), (5,1), (13,1), (53,1), (79,1), (773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c635 : Check 635 [(3,1), (7,2), (13,1), (97,1), (211,1), (4157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c636 : Check 636 [(2,4), (5,3), (11,1), (29,1), (317,1), (809,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c637 : Check 637 [(3,2), (5,1), (17,1), (71,1), (127,1), (23869,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c638 : Check 638 [(2,12), (3,1), (5,1), (17,1), (41,1), (53,1), (73,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c639 : Check 639 [(5,2), (7,2), (13,1), (641,1), (16333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c640 : Check 640 [(2,4), (3,1), (11,1), (13,1), (29,1), (107,1), (7877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c641 : Check 641 [(3,2), (5,1), (37,1), (71,1), (643,1), (2221,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c642 : Check 642 [(2,12), (5,1), (7,1), (23,1), (51521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c643 : Check 643 [(3,1), (5,1), (29,1), (43,1), (53,1), (269,1), (641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c644 : Check 644 [(2,4), (3,1), (5,1), (17,1), (19,1), (89,1), (107,1), (233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c645 : Check 645 [(541,1), (643,1), (647,1), (769,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c646 : Check 646 [(2,8), (3,4), (5,1), (7,1), (23,1), (10433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c647 : Check 647 [(3,1), (5,1), (11,1), (13,2), (43,1), (59,1), (2477,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c648 : Check 648 [(2,4), (5,2), (13,1), (17,1), (19,1), (113,1), (929,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c649 : Check 649 [(3,1), (5,1), (7,1), (31,1), (61,1), (647,1), (1381,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c650 : Check 650 [(2,8), (3,4), (163,1), (52813,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c651 : Check 651 [(5,1), (11,1), (59,1), (653,1), (84761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c652 : Check 652 [(2,4), (3,1), (5,2), (13,1), (109,1), (106277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c653 : Check 653 [(3,1), (5,1), (7,1), (13,1), (31,1), (131,1), (32801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c654 : Check 654 [(2,9), (5,1), (17,2), (37,1), (41,1), (163,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c655 : Check 655 [(3,2), (17,1), (73,1), (653,1), (25237,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c656 : Check 656 [(2,4), (3,1), (5,1), (7,1), (47,1), (109,1), (21517,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c657 : Check 657 [(5,1), (131,1), (149,1), (659,1), (2897,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c658 : Check 658 [(2,9), (3,1), (5,1), (11,1), (41,1), (54121,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c659 : Check 659 [(3,2), (5,1), (73,1), (661,1), (86857,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c660 : Check 660 [(2,4), (7,1), (13,1), (47,1), (331,1), (8377,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c661 : Check 661 [(3,1), (5,2), (13,1), (17,1), (659,1), (17477,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c662 : Check 662 [(2,8), (3,1), (5,1), (11,1), (29,1), (83,1), (1889,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c663 : Check 663 [(5,1), (7,1), (19,1), (661,1), (439573,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c664 : Check 664 [(2,4), (3,2), (5,2), (37,1), (331,1), (4409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c665 : Check 665 [(3,1), (13,1), (17,1), (23,1), (29,1), (442229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c666 : Check 666 [(2,8), (5,1), (13,1), (83,1), (167,1), (853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c667 : Check 667 [(3,1), (5,1), (7,1), (19,1), (223,1), (444893,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c668 : Check 668 [(2,4), (3,2), (5,1), (37,1), (67,1), (281,1), (397,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c669 : Check 669 [(5,1), (11,1), (23,1), (29,1), (61,1), (89513,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c670 : Check 670 [(2,10), (3,1), (7,1), (167,1), (56113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c671 : Check 671 [(3,1), (5,1), (17,1), (223,1), (673,1), (5297,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c672 : Check 672 [(2,4), (5,1), (17,1), (29,1), (67,1), (229,1), (337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c673 : Check 673 [(3,3), (5,2), (11,1), (13,1), (61,1), (34841,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c674 : Check 674 [(2,10), (3,1), (5,1), (7,1), (13,2), (41,1), (277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c675 : Check 675 [(457,1), (673,1), (677,1), (997,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c676 : Check 676 [(2,4), (3,1), (5,1), (73,1), (113,1), (313,1), (337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c677 : Check 677 [(3,3), (5,2), (7,1), (97,1), (458333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c678 : Check 678 [(2,8), (5,1), (13,2), (17,1), (37,1), (1553,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c679 : Check 679 [(3,1), (5,1), (13,1), (41,1), (173,1), (227,1), (677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c680 : Check 680 [(2,4), (3,1), (11,1), (31,1), (113,1), (115601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c681 : Check 681 [(5,1), (7,1), (97,1), (683,1), (92753,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c682 : Check 682 [(2,8), (3,2), (5,1), (17,1), (19,1), (53,1), (1097,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c683 : Check 683 [(3,1), (5,1), (137,1), (227,1), (613,1), (761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c684 : Check 684 [(2,4), (5,1), (7,3), (11,1), (31,1), (149,1), (157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c685 : Check 685 [(3,1), (229,1), (683,1), (469229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c686 : Check 686 [(2,9), (3,2), (5,2), (13,1), (19,1), (43,1), (181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c687 : Check 687 [(5,1), (13,1), (53,1), (101,1), (137,1), (4673,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c688 : Check 688 [(2,4), (3,1), (5,1), (7,3), (17,1), (23,1), (6961,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c689 : Check 689 [(3,1), (5,2), (17,1), (229,1), (691,1), (1117,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c690 : Check 690 [(2,9), (43,1), (173,1), (59513,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c691 : Check 691 [(3,2), (5,1), (7,1), (11,1), (13,1), (29,1), (37,1), (53,1), (89,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c692 : Check 692 [(2,4), (3,1), (5,1), (13,1), (23,1), (347,1), (9209,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c693 : Check 693 [(5,1), (61,1), (139,1), (691,1), (7873,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c694 : Check 694 [(2,8), (3,1), (5,1), (29,1), (173,1), (12041,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c695 : Check 695 [(3,2), (7,1), (11,1), (17,1), (41,1), (409,1), (1181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c696 : Check 696 [(2,4), (5,1), (53,1), (347,1), (349,1), (457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c697 : Check 697 [(3,1), (5,1), (109,1), (139,1), (233,1), (4457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c698 : Check 698 [(2,8), (3,1), (5,2), (7,1), (29,1), (60901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c699 : Check 699 [(5,1), (13,1), (17,1), (41,1), (701,1), (7517,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c700 : Check 700 [(2,4), (3,3), (13,1), (349,1), (122501,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c701 : Check 701 [(3,1), (5,1), (19,1), (29,1), (37,1), (233,1), (3389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c702 : Check 702 [(2,11), (5,2), (7,1), (11,1), (229,1), (269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c703 : Check 703 [(3,1), (5,1), (47,1), (701,1), (494213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c704 : Check 704 [(2,4), (3,3), (5,1), (13,1), (353,1), (24781,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c705 : Check 705 [(7,1), (13,2), (17,1), (19,1), (37,1), (101,1), (173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c706 : Check 706 [(2,11), (3,1), (5,1), (11,1), (17,1), (59,1), (733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c707 : Check 707 [(3,1), (5,1), (47,1), (709,1), (499853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c708 : Check 708 [(2,4), (5,1), (71,1), (113,1), (353,1), (1109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c709 : Check 709 [(3,2), (5,1), (7,1), (79,1), (101,1), (100537,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c710 : Check 710 [(2,8), (3,1), (59,1), (61,1), (89,1), (1033,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c711 : Check 711 [(5,2), (23,1), (31,1), (73,1), (277,1), (709,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c712 : Check 712 [(2,4), (3,1), (5,1), (7,1), (13,1), (17,1), (71,1), (9749,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c713 : Check 713 [(3,2), (5,1), (11,1), (13,1), (79,1), (508373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c714 : Check 714 [(2,8), (5,2), (89,1), (179,1), (2549,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c715 : Check 715 [(3,1), (23,1), (31,1), (37,1), (41,1), (239,1), (337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c716 : Check 716 [(2,4), (3,1), (5,1), (7,1), (17,1), (359,1), (25633,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c717 : Check 717 [(5,1), (11,1), (13,1), (719,1), (514093,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c718 : Check 718 [(2,9), (3,2), (5,1), (13,1), (179,1), (4957,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c719 : Check 719 [(3,1), (5,1), (7,1), (103,1), (239,1), (103393,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c720 : Check 720 [(2,4), (19,2), (29,1), (41,1), (109,1), (359,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c721 : Check 721 [(3,1), (5,1), (241,1), (719,1), (103969,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c722 : Check 722 [(2,9), (3,2), (5,1), (17,1), (181,1), (3833,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c723 : Check 723 [(5,2), (7,1), (17,1), (29,1), (97,1), (103,1), (317,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c724 : Check 724 [(2,4), (3,1), (5,1), (11,2), (19,2), (26209,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c725 : Check 725 [(3,1), (13,1), (241,1), (727,1), (40433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c726 : Check 726 [(2,8), (5,1), (7,1), (13,1), (181,1), (13177,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c727 : Check 727 [(3,6), (5,2), (29,1), (101,1), (5233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c728 : Check 728 [(2,4), (3,1), (5,1), (11,2), (37,1), (73,1), (3581,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c729 : Check 729 [(5,1), (17,1), (43,1), (157,1), (677,1), (727,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c730 : Check 730 [(2,8), (3,1), (7,1), (13,1), (29,1), (61,1), (2297,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c731 : Check 731 [(3,6), (5,1), (13,1), (733,1), (8221,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c732 : Check 732 [(2,4), (5,1), (73,1), (97,1), (367,1), (1381,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c733 : Check 733 [(3,1), (5,1), (7,2), (17,1), (43,1), (89,1), (6037,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c734 : Check 734 [(2,10), (3,1), (5,1), (23,1), (61,1), (13469,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c735 : Check 735 [(11,1), (53,1), (67,1), (733,1), (10193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c736 : Check 736 [(2,4), (3,2), (5,2), (41,1), (367,1), (5417,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c737 : Check 737 [(3,1), (5,1), (7,2), (281,1), (739,1), (1933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c738 : Check 738 [(2,10), (5,1), (13,1), (23,1), (37,1), (5237,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c739 : Check 739 [(3,1), (5,3), (11,1), (13,1), (17,1), (19,1), (67,1), (257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c740 : Check 740 [(2,4), (3,2), (7,1), (17,1), (41,1), (53,1), (8053,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c741 : Check 741 [(5,1), (193,1), (569,1), (739,1), (743,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c742 : Check 742 [(2,8), (3,1), (5,1), (31,1), (37,1), (68821,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c743 : Check 743 [(3,1), (5,1), (13,1), (19,1), (149,1), (552053,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c744 : Check 744 [(2,4), (5,1), (7,1), (13,1), (53,1), (373,1), (2129,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c745 : Check 745 [(3,2), (83,1), (743,1), (555029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c746 : Check 746 [(2,8), (3,1), (5,1), (11,1), (17,1), (31,1), (13913,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c747 : Check 747 [(5,1), (7,1), (107,1), (149,1), (593,1), (941,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c748 : Check 748 [(2,4), (3,1), (5,3), (137,1), (373,1), (1021,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c749 : Check 749 [(3,2), (5,1), (29,1), (53,1), (73,1), (83,1), (751,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c750 : Check 750 [(2,9), (11,1), (17,1), (47,1), (70313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c751 : Check 751 [(3,1), (5,1), (7,1), (13,1), (107,1), (251,1), (8677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c752 : Check 752 [(2,4), (3,1), (5,3), (13,1), (29,1), (37,1), (3821,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c753 : Check 753 [(5,1), (151,1), (751,1), (567013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c754 : Check 754 [(2,9), (3,3), (5,1), (7,1), (47,1), (61,1), (233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c755 : Check 755 [(3,1), (251,1), (757,1), (570029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c756 : Check 756 [(2,4), (5,1), (13,1), (17,1), (29,1), (41,2), (379,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c757 : Check 757 [(3,1), (5,1), (11,1), (13,1), (17,1), (23,1), (151,1), (2593,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c758 : Check 758 [(2,8), (3,3), (5,1), (7,1), (19,1), (71821,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c759 : Check 759 [(5,1), (29,2), (137,1), (757,1), (761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c760 : Check 760 [(2,4), (3,1), (127,1), (197,1), (379,1), (733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c761 : Check 761 [(3,1), (5,3), (7,1), (11,1), (23,1), (41,1), (109,1), (113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c762 : Check 762 [(2,8), (5,1), (19,1), (181,1), (191,1), (401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c763 : Check 763 [(3,2), (5,1), (17,1), (761,1), (582173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c764 : Check 764 [(2,4), (3,1), (5,2), (13,1), (127,1), (383,1), (449,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c765 : Check 765 [(7,1), (13,1), (37,1), (59,1), (109,1), (15817,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c766 : Check 766 [(2,13), (3,1), (5,1), (191,1), (14669,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c767 : Check 767 [(3,2), (5,1), (17,1), (769,1), (588293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c768 : Check 768 [(2,4), (5,1), (7,1), (11,1), (383,1), (147457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c769 : Check 769 [(3,1), (5,1), (13,1), (59,1), (257,1), (118273,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c770 : Check 770 [(2,13), (3,1), (13,1), (193,1), (5701,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c771 : Check 771 [(5,1), (61,1), (769,1), (773,1), (1949,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c772 : Check 772 [(2,4), (3,2), (5,1), (7,1), (11,1), (43,1), (148997,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c773 : Check 773 [(3,1), (5,2), (17,1), (31,1), (257,1), (35149,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c774 : Check 774 [(2,8), (5,1), (17,1), (97,1), (193,1), (881,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c775 : Check 775 [(3,1), (7,1), (37,1), (349,1), (773,1), (1721,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c776 : Check 776 [(2,4), (3,2), (5,1), (43,1), (389,1), (30109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c777 : Check 777 [(5,2), (13,1), (19,1), (31,1), (41,1), (46441,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c778 : Check 778 [(2,8), (3,1), (5,1), (13,1), (29,1), (97,1), (2609,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c779 : Check 779 [(3,1), (5,1), (7,1), (11,1), (37,1), (71,1), (121369,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c780 : Check 780 [(2,4), (17,1), (23,1), (89,1), (389,1), (1709,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c781 : Check 781 [(3,3), (5,1), (19,1), (29,1), (41,1), (121993,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c782 : Check 782 [(2,9), (3,1), (5,1), (7,2), (13,1), (76441,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c783 : Check 783 [(5,1), (11,1), (13,1), (71,1), (157,1), (47161,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c784 : Check 784 [(2,4), (3,1), (5,1), (17,1), (23,1), (73,1), (131,1), (421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c785 : Check 785 [(3,3), (29,1), (787,1), (616229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c786 : Check 786 [(2,9), (5,2), (7,2), (197,1), (3089,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c787 : Check 787 [(3,1), (5,1), (157,1), (263,1), (619373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c788 : Check 788 [(2,4), (3,1), (5,1), (29,1), (53,1), (79,1), (101,1), (131,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c789 : Check 789 [(5,2), (7,1), (37,1), (113,1), (673,1), (787,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c790 : Check 790 [(2,8), (3,2), (11,1), (13,1), (17,1), (197,1), (353,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c791 : Check 791 [(3,1), (5,1), (13,1), (17,2), (61,1), (263,1), (433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c792 : Check 792 [(2,4), (5,1), (79,1), (397,1), (156817,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c793 : Check 793 [(3,1), (5,1), (7,1), (53,1), (113,1), (557,1), (1129,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c794 : Check 794 [(2,8), (3,2), (5,1), (11,1), (199,1), (15761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c795 : Check 795 [(13,1), (61,1), (797,1), (632029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c796 : Check 796 [(2,4), (3,1), (5,1), (7,1), (13,1), (19,1), (397,1), (2437,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c797 : Check 797 [(3,1), (5,1), (17,1), (41,1), (47,1), (53,1), (15493,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c798 : Check 798 [(2,10), (5,2), (199,1), (79601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c799 : Check 799 [(3,2), (5,1), (89,1), (797,1), (127681,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c800 : Check 800 [(2,4), (3,1), (7,1), (19,1), (401,1), (160001,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c801 : Check 801 [(5,1), (11,1), (17,1), (47,1), (73,1), (128321,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c802 : Check 802 [(2,10), (3,1), (5,2), (37,1), (41,1), (53,1), (67,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c803 : Check 803 [(3,2), (5,1), (7,1), (13,1), (23,1), (89,1), (193,1), (257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c804 : Check 804 [(2,4), (5,1), (13,1), (31,1), (401,1), (32321,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c805 : Check 805 [(3,1), (11,1), (73,1), (269,1), (648029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c806 : Check 806 [(2,8), (3,1), (5,1), (67,1), (101,1), (109,1), (149,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c807 : Check 807 [(5,1), (7,1), (17,1), (23,1), (29,1), (809,1), (1321,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c808 : Check 808 [(2,4), (3,4), (5,1), (13,1), (17,1), (31,1), (9601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c809 : Check 809 [(3,1), (5,1), (13,1), (269,1), (811,1), (10069,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c810 : Check 810 [(2,8), (7,1), (29,1), (101,1), (82013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c811 : Check 811 [(3,1), (5,2), (271,1), (809,1), (26309,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c812 : Check 812 [(2,4), (3,4), (5,1), (11,1), (37,1), (164837,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c813 : Check 813 [(5,1), (163,1), (811,1), (660973,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c814 : Check 814 [(2,9), (3,1), (5,2), (7,1), (17,1), (29,1), (3313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c815 : Check 815 [(3,1), (19,1), (43,1), (61,1), (271,1), (10889,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c816 : Check 816 [(2,4), (5,1), (11,1), (13,2), (37,1), (197,1), (409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c817 : Check 817 [(3,2), (5,1), (7,1), (13,1), (29,1), (163,1), (23017,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c818 : Check 818 [(2,9), (3,1), (5,1), (17,1), (41,1), (83641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c819 : Check 819 [(5,1), (19,1), (43,1), (821,1), (134153,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c820 : Check 820 [(2,4), (3,1), (97,1), (137,1), (409,1), (1733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c821 : Check 821 [(3,2), (5,1), (7,1), (13,1), (113,1), (823,1), (1193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c822 : Check 822 [(2,8), (5,1), (13,1), (41,1), (73,1), (89,1), (103,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c823 : Check 823 [(3,1), (5,2), (11,1), (821,1), (677333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c824 : Check 824 [(2,4), (3,1), (5,1), (7,1), (17,1), (59,1), (137,1), (1997,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c825 : Check 825 [(17,1), (823,1), (827,1), (40037,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c826 : Check 826 [(2,8), (3,2), (5,1), (23,1), (37,1), (103,1), (461,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c827 : Check 827 [(3,1), (5,2), (11,1), (829,1), (683933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c828 : Check 828 [(2,4), (5,1), (7,1), (59,1), (83,1), (101,1), (1697,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c829 : Check 829 [(3,1), (5,1), (13,1), (97,1), (109,1), (277,1), (827,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c830 : Check 830 [(2,11), (3,2), (13,1), (23,1), (86113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c831 : Check 831 [(5,1), (7,2), (17,1), (829,1), (138113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c832 : Check 832 [(2,4), (3,1), (5,1), (61,1), (83,1), (139,1), (2837,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c833 : Check 833 [(3,1), (5,1), (149,1), (167,1), (277,1), (4657,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c834 : Check 834 [(2,11), (5,1), (11,1), (13,1), (19,1), (17389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c835 : Check 835 [(3,3), (7,2), (13,1), (17,1), (31,1), (53633,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c836 : Check 836 [(2,4), (3,1), (5,2), (29,1), (139,1), (241,1), (419,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c837 : Check 837 [(5,1), (167,1), (839,1), (700573,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c838 : Check 838 [(2,8), (3,1), (5,1), (7,1), (11,1), (19,1), (41,1), (2141,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c839 : Check 839 [(3,3), (5,2), (29,2), (31,1), (37,1), (761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c840 : Check 840 [(2,4), (419,1), (421,1), (176401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c841 : Check 841 [(3,1), (5,1), (17,1), (53,1), (157,1), (281,1), (839,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c842 : Check 842 [(2,8), (3,1), (5,1), (7,1), (13,1), (17,1), (211,1), (401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c843 : Check 843 [(5,1), (13,2), (29,2), (41,1), (17333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c844 : Check 844 [(2,4), (3,2), (5,1), (47,1), (421,1), (35617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c845 : Check 845 [(3,1), (7,1), (11,2), (281,1), (714029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c846 : Check 846 [(2,9), (5,1), (29,1), (53,1), (211,1), (617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c847 : Check 847 [(3,1), (5,1), (13,2), (283,1), (717413,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c848 : Check 848 [(2,4), (3,2), (5,2), (13,1), (17,1), (47,1), (13829,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c849 : Check 849 [(5,1), (7,1), (11,2), (23,1), (37,1), (144161,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c850 : Check 850 [(2,9), (3,1), (53,1), (71,1), (90313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c851 : Check 851 [(3,1), (5,1), (241,1), (283,1), (601,1), (853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c852 : Check 852 [(2,4), (5,2), (7,1), (17,1), (61,1), (173,1), (1049,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c853 : Check 853 [(3,2), (5,1), (19,1), (23,1), (37,1), (727613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c854 : Check 854 [(2,8), (3,1), (5,1), (71,1), (107,1), (18233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c855 : Check 855 [(13,1), (53,1), (853,1), (857,1), (1061,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c856 : Check 856 [(2,4), (3,1), (5,1), (7,1), (11,1), (13,1), (61,1), (36637,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c857 : Check 857 [(3,2), (5,1), (19,1), (73,1), (859,1), (10061,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c858 : Check 858 [(2,8), (5,1), (17,1), (43,1), (107,1), (5413,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c859 : Check 859 [(3,1), (5,1), (7,1), (17,1), (41,1), (857,1), (8681,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c860 : Check 860 [(2,4), (3,1), (11,1), (13,1), (431,1), (184901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c861 : Check 861 [(5,2), (13,1), (859,1), (863,1), (2281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c862 : Check 862 [(2,10), (3,3), (5,1), (43,1), (293,1), (317,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c863 : Check 863 [(3,1), (5,1), (7,1), (37,1), (41,1), (173,1), (20129,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c864 : Check 864 [(2,4), (5,3), (431,1), (433,1), (1493,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c865 : Check 865 [(3,1), (17,2), (29,1), (863,1), (25801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c866 : Check 866 [(2,10), (3,3), (5,1), (7,1), (31,1), (18749,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c867 : Check 867 [(5,1), (11,1), (79,1), (173,1), (181,1), (4153,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c868 : Check 868 [(2,4), (3,1), (5,1), (13,1), (29,1), (433,1), (14489,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c869 : Check 869 [(3,1), (5,1), (13,1), (17,2), (67,1), (89,1), (1697,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c870 : Check 870 [(2,8), (7,1), (31,1), (109,1), (94613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c871 : Check 871 [(3,2), (5,1), (11,1), (79,1), (97,1), (151729,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c872 : Check 872 [(2,4), (3,1), (5,1), (19,1), (23,1), (29,1), (190097,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c873 : Check 873 [(5,3), (7,1), (13,1), (67,1), (661,1), (1153,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c874 : Check 874 [(2,8), (3,1), (5,1), (13,2), (73,1), (109,1), (113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c875 : Check 875 [(3,2), (17,1), (29,1), (97,1), (877,1), (1553,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c876 : Check 876 [(2,4), (5,1), (17,1), (19,1), (23,1), (37,1), (61,1), (439,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c877 : Check 877 [(3,1), (5,3), (7,1), (233,1), (293,1), (3301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c878 : Check 878 [(2,9), (3,1), (5,1), (11,1), (73,1), (173,1), (557,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c879 : Check 879 [(5,1), (41,1), (877,1), (881,1), (3769,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c880 : Check 880 [(2,4), (3,2), (7,2), (439,1), (193601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c881 : Check 881 [(3,1), (5,1), (13,1), (293,1), (883,1), (11941,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c882 : Check 882 [(2,9), (5,1), (11,1), (13,1), (17,1), (97241,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c883 : Check 883 [(3,1), (5,1), (59,1), (881,1), (779693,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c884 : Check 884 [(2,4), (3,2), (5,1), (7,2), (41,1), (443,1), (953,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c885 : Check 885 [(137,1), (883,1), (887,1), (5717,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c886 : Check 886 [(2,8), (3,1), (5,4), (13,1), (17,1), (37,1), (157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c887 : Check 887 [(3,1), (5,1), (7,1), (13,1), (59,1), (127,1), (60521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c888 : Check 888 [(2,4), (5,1), (89,1), (443,1), (197137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c889 : Check 889 [(3,4), (5,2), (11,1), (101,1), (313,1), (887,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c890 : Check 890 [(2,8), (3,1), (37,1), (223,1), (99013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c891 : Check 891 [(5,1), (7,1), (19,1), (47,1), (127,1), (158777,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c892 : Check 892 [(2,4), (3,1), (5,1), (17,1), (89,1), (149,1), (11701,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c893 : Check 893 [(3,4), (5,1), (11,1), (17,1), (61,1), (179,1), (769,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c894 : Check 894 [(2,12), (5,1), (7,1), (13,1), (29,1), (53,1), (223,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c895 : Check 895 [(3,1), (13,1), (19,1), (23,1), (47,1), (73,1), (10973,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c896 : Check 896 [(2,4), (3,1), (5,1), (137,1), (149,1), (293,1), (449,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c897 : Check 897 [(5,1), (29,1), (31,1), (179,1), (804613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c898 : Check 898 [(2,12), (3,2), (5,2), (7,1), (100801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c899 : Check 899 [(3,1), (5,1), (13,1), (17,1), (23,1), (53,1), (161641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c900 : Check 900 [(2,4), (11,1), (13,1), (37,1), (41,1), (421,1), (449,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c901 : Check 901 [(3,1), (5,1), (7,1), (29,1), (31,1), (43,1), (229,1), (709,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c902 : Check 902 [(2,8), (3,2), (5,2), (113,1), (101701,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c903 : Check 903 [(5,1), (17,1), (53,1), (181,1), (815413,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c904 : Check 904 [(2,4), (3,1), (5,1), (11,1), (29,1), (41,1), (151,1), (1409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c905 : Check 905 [(3,1), (7,1), (43,1), (907,1), (819029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c906 : Check 906 [(2,8), (5,1), (113,1), (227,1), (20521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c907 : Check 907 [(3,2), (5,1), (13,1), (101,1), (181,1), (63281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c908 : Check 908 [(2,4), (3,1), (5,1), (7,1), (13,1), (53,1), (151,1), (3889,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c909 : Check 909 [(5,1), (17,1), (907,1), (911,1), (9721,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c910 : Check 910 [(2,9), (3,1), (17,1), (19,1), (227,1), (6089,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c911 : Check 911 [(3,2), (5,2), (11,1), (83,1), (89,1), (101,1), (373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c912 : Check 912 [(2,4), (5,1), (7,1), (13,1), (269,1), (457,1), (773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c913 : Check 913 [(3,1), (5,1), (13,1), (37,1), (61,1), (911,1), (1733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c914 : Check 914 [(2,9), (3,1), (5,2), (19,1), (229,1), (4177,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c915 : Check 915 [(7,1), (11,1), (83,1), (109,1), (131,1), (7681,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c916 : Check 916 [(2,4), (3,3), (5,1), (17,1), (457,1), (41953,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c917 : Check 917 [(3,1), (5,1), (61,1), (97,1), (919,1), (8669,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c918 : Check 918 [(2,8), (5,1), (23,1), (229,1), (105341,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c919 : Check 919 [(3,1), (5,1), (7,1), (131,1), (307,1), (168913,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c920 : Check 920 [(2,4), (3,3), (13,1), (17,1), (41,1), (397,1), (461,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c921 : Check 921 [(5,1), (13,1), (71,1), (919,1), (169649,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c922 : Check 922 [(2,8), (3,1), (5,1), (7,1), (11,1), (23,1), (106261,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c923 : Check 923 [(3,1), (5,2), (29,2), (37,1), (307,1), (1013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c924 : Check 924 [(2,4), (5,1), (461,1), (463,1), (42689,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c925 : Check 925 [(3,2), (13,1), (41,2), (71,1), (103,1), (509,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c926 : Check 926 [(2,10), (3,1), (5,1), (7,1), (11,1), (13,1), (17,1), (29,1), (97,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c927 : Check 927 [(5,2), (17,1), (37,1), (929,1), (50549,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c928 : Check 928 [(2,4), (3,1), (5,1), (31,1), (463,1), (215297,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c929 : Check 929 [(3,2), (5,1), (7,2), (19,1), (101,1), (103,1), (1709,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c930 : Check 930 [(2,10), (29,1), (73,1), (233,1), (1481,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c931 : Check 931 [(3,1), (5,1), (229,1), (311,1), (757,1), (929,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c932 : Check 932 [(2,4), (3,1), (5,1), (31,1), (467,1), (217157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c933 : Check 933 [(5,1), (7,2), (11,1), (13,1), (17,1), (19,1), (29,1), (2309,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c934 : Check 934 [(2,8), (3,2), (5,1), (13,1), (113,1), (193,1), (233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c935 : Check 935 [(3,1), (311,1), (937,1), (874229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c936 : Check 936 [(2,4), (5,2), (7,1), (67,1), (467,1), (8761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c937 : Check 937 [(3,1), (5,1), (11,1), (17,1), (37,1), (61,1), (313,1), (389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c938 : Check 938 [(2,8), (3,2), (5,1), (13,1), (47,1), (109,1), (1009,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c939 : Check 939 [(5,2), (13,1), (937,1), (941,1), (2713,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c940 : Check 940 [(2,4), (3,1), (7,1), (67,1), (157,1), (220901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c941 : Check 941 [(3,1), (5,1), (23,1), (41,1), (313,1), (409,1), (433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c942 : Check 942 [(2,9), (5,1), (47,1), (59,1), (110921,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c943 : Check 943 [(3,3), (5,1), (7,1), (17,3), (181,1), (941,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c944 : Check 944 [(2,4), (3,1), (5,1), (11,1), (17,1), (43,1), (157,1), (2621,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c945 : Check 945 [(23,1), (41,1), (947,1), (893029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c946 : Check 946 [(2,9), (3,1), (5,1), (13,1), (59,1), (79,1), (1721,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c947 : Check 947 [(3,3), (5,1), (7,1), (13,1), (53,1), (73,1), (16921,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c948 : Check 948 [(2,4), (5,2), (11,1), (19,1), (43,1), (224677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c949 : Check 949 [(3,1), (5,1), (281,1), (317,1), (641,1), (947,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c950 : Check 950 [(2,8), (3,1), (7,1), (17,1), (37,1), (79,1), (3049,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c951 : Check 951 [(5,1), (13,1), (73,1), (277,1), (653,1), (953,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c952 : Check 952 [(2,4), (3,2), (5,2), (13,1), (19,1), (29,1), (53,1), (601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c953 : Check 953 [(3,1), (5,1), (191,1), (317,1), (908213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c954 : Check 954 [(2,8), (5,1), (7,1), (17,1), (61,1), (239,1), (373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c955 : Check 955 [(3,1), (11,1), (29,1), (149,1), (953,1), (6121,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c956 : Check 956 [(2,4), (3,2), (5,1), (53,1), (479,1), (45697,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c957 : Check 957 [(5,1), (7,1), (137,1), (191,1), (197,1), (4649,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c958 : Check 958 [(2,11), (3,1), (5,1), (89,1), (239,1), (1289,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c959 : Check 959 [(3,1), (5,1), (11,1), (13,1), (29,1), (31,2), (14149,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c960 : Check 960 [(2,4), (13,1), (17,1), (37,1), (479,1), (13553,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c961 : Check 961 [(3,2), (5,2), (7,1), (17,1), (41,1), (53,1), (107,1), (137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c962 : Check 962 [(2,11), (3,1), (5,1), (29,1), (241,1), (3989,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c963 : Check 963 [(5,1), (31,2), (193,1), (927373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c964 : Check 964 [(2,4), (3,1), (5,2), (7,1), (13,1), (23,1), (37,1), (9293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c965 : Check 965 [(3,2), (13,1), (107,1), (967,1), (71633,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c966 : Check 966 [(2,8), (5,1), (11,2), (41,1), (241,1), (569,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c967 : Check 967 [(3,1), (5,1), (17,1), (19,1), (193,1), (935093,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c968 : Check 968 [(2,4), (3,1), (5,1), (7,1), (23,1), (73,1), (97,1), (3209,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c969 : Check 969 [(5,1), (967,1), (971,1), (187793,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c970 : Check 970 [(2,8), (3,5), (11,2), (337,1), (349,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c971 : Check 971 [(3,1), (5,1), (7,1), (17,1), (19,1), (139,1), (269,1), (701,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c972 : Check 972 [(2,4), (5,1), (13,1), (97,1), (487,1), (18169,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c973 : Check 973 [(3,1), (5,2), (13,1), (971,1), (946733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c974 : Check 974 [(2,9), (3,5), (5,1), (37,1), (61,1), (641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c975 : Check 975 [(7,1), (139,1), (353,1), (977,1), (2693,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c976 : Check 976 [(2,4), (3,1), (5,1), (163,1), (487,1), (47629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c977 : Check 977 [(3,1), (5,2), (11,1), (13,1), (17,1), (89,1), (56149,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c978 : Check 978 [(2,9), (5,1), (7,2), (13,1), (17,1), (61,1), (541,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c979 : Check 979 [(3,2), (5,1), (109,1), (977,1), (191689,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c980 : Check 980 [(2,4), (3,1), (163,1), (491,1), (240101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c981 : Check 981 [(5,1), (11,1), (29,1), (89,1), (983,1), (6637,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c982 : Check 982 [(2,8), (3,1), (5,1), (7,2), (41,1), (149,1), (809,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c983 : Check 983 [(3,2), (5,1), (109,1), (197,1), (966293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c984 : Check 984 [(2,4), (5,1), (17,1), (29,1), (491,1), (48413,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c985 : Check 985 [(3,1), (7,1), (13,2), (47,1), (983,1), (5741,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c986 : Check 986 [(2,8), (3,1), (5,2), (13,1), (19,1), (41,1), (4861,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c987 : Check 987 [(5,1), (23,1), (37,1), (43,1), (113,1), (197,1), (233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c988 : Check 988 [(2,4), (3,2), (5,1), (11,1), (17,1), (29,1), (277,1), (881,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c989 : Check 989 [(3,1), (5,5), (7,1), (47,1), (313,1), (991,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c990 : Check 990 [(2,10), (13,1), (19,1), (31,1), (101,1), (1213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c991 : Check 991 [(3,1), (5,1), (13,1), (23,1), (29,1), (43,1), (331,1), (521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c992 : Check 992 [(2,4), (3,2), (5,1), (7,1), (11,1), (71,1), (246017,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c993 : Check 993 [(5,1), (199,1), (991,1), (986053,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c994 : Check 994 [(2,10), (3,1), (5,1), (17,1), (31,1), (83,1), (1453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c995 : Check 995 [(3,1), (17,1), (331,1), (997,1), (58237,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c996 : Check 996 [(2,4), (5,1), (7,1), (71,1), (193,1), (257,1), (499,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c997 : Check 997 [(3,3), (5,1), (37,1), (199,1), (994013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c998 : Check 998 [(2,8), (3,1), (5,3), (13,1), (61,1), (83,1), (157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c999 : Check 999 [(5,1), (7,1), (11,1), (13,1), (997,1), (199601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1000 : Check 1000 [(2,4), (3,1), (53,2), (89,1), (167,1), (499,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1001 : Check 1001 [(3,3), (5,1), (17,1), (37,1), (59,1), (200401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1002 : Check 1002 [(2,8), (5,3), (41,1), (251,1), (3061,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1003 : Check 1003 [(3,1), (5,1), (7,1), (11,1), (13,1), (67,1), (73,1), (13781,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1004 : Check 1004 [(2,4), (3,1), (5,1), (13,1), (167,1), (503,1), (3877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1005 : Check 1005 [(17,1), (19,1), (53,1), (59,1), (617,1), (1637,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1006 : Check 1006 [(2,9), (3,2), (5,1), (7,1), (251,1), (25301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1007 : Check 1007 [(3,1), (5,1), (41,1), (67,1), (1009,1), (24733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1008 : Check 1008 [(2,4), (5,1), (101,1), (389,1), (503,1), (653,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1009 : Check 1009 [(3,1), (5,1), (19,1), (53,1), (337,1), (203617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1010 : Check 1010 [(2,9), (3,2), (7,1), (11,1), (23,1), (29,1), (4397,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1011 : Check 1011 [(5,3), (13,1), (17,1), (37,1), (1009,1), (1013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1012 : Check 1012 [(2,4), (3,1), (5,1), (13,2), (17,1), (101,1), (15061,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1013 : Check 1013 [(3,1), (5,1), (7,1), (29,1), (197,1), (337,1), (5209,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1014 : Check 1014 [(2,8), (5,2), (11,1), (23,1), (53,1), (97,1), (127,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1015 : Check 1015 [(3,2), (61,1), (113,1), (1013,1), (16889,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1016 : Check 1016 [(2,4), (3,1), (5,1), (13,2), (509,1), (51613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1017 : Check 1017 [(5,1), (7,1), (13,1), (29,1), (1019,1), (79561,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1018 : Check 1018 [(2,8), (3,1), (5,1), (17,1), (127,1), (281,1), (461,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1019 : Check 1019 [(3,2), (5,1), (113,1), (1021,1), (207673,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1020 : Check 1020 [(2,4), (7,1), (29,1), (73,1), (509,1), (8969,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1021 : Check 1021 [(3,1), (5,1), (11,1), (31,1), (1019,1), (208489,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1022 : Check 1022 [(2,15), (3,1), (5,1), (17,1), (137,1), (953,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1023 : Check 1023 [(5,2), (41,1), (97,1), (1021,1), (10789,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1024 : Check 1024 [(2,4), (3,3), (5,1), (7,1), (13,1), (19,1), (37,1), (73,1), (109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1025 : Check 1025 [(3,1), (11,1), (13,1), (31,1), (79,1), (173,1), (6073,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1026 : Check 1026 [(2,15), (5,1), (257,1), (26317,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1027 : Check 1027 [(3,1), (5,2), (7,3), (41,1), (1054733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1028 : Check 1028 [(2,4), (3,3), (5,1), (17,1), (19,1), (103,1), (15541,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1029 : Check 1029 [(5,1), (13,1), (17,1), (79,1), (1031,1), (12457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1030 : Check 1030 [(2,8), (3,1), (13,1), (43,1), (101,2), (257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1031 : Check 1031 [(3,1), (5,1), (7,3), (1033,1), (212593,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1032 : Check 1032 [(2,4), (5,1), (11,1), (47,1), (103,1), (449,1), (593,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1033 : Check 1033 [(3,2), (5,1), (23,1), (137,1), (1031,1), (7789,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1034 : Check 1034 [(2,8), (3,1), (5,1), (7,1), (37,1), (43,1), (26729,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1035 : Check 1035 [(17,1), (61,1), (1033,1), (1071229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1036 : Check 1036 [(2,4), (3,1), (5,2), (11,1), (47,1), (173,1), (10733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1037 : Check 1037 [(3,2), (5,1), (13,1), (23,1), (1039,1), (82721,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1038 : Check 1038 [(2,9), (5,1), (7,1), (13,1), (37,1), (134681,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1039 : Check 1039 [(3,1), (5,2), (17,1), (29,1), (61,1), (347,1), (1489,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1040 : Check 1040 [(2,4), (3,1), (173,1), (317,1), (521,1), (853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1041 : Check 1041 [(5,1), (7,1), (73,1), (149,1), (1039,1), (2969,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1042 : Check 1042 [(2,9), (3,2), (5,1), (13,1), (29,1), (135721,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1043 : Check 1043 [(3,1), (5,1), (11,1), (13,2), (19,1), (41,1), (157,1), (347,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1044 : Check 1044 [(2,4), (5,1), (521,1), (523,1), (54497,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1045 : Check 1045 [(3,1), (7,1), (17,1), (149,1), (349,1), (64237,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1046 : Check 1046 [(2,8), (3,2), (5,1), (17,1), (29,1), (131,1), (1609,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1047 : Check 1047 [(5,1), (11,1), (19,1), (89,1), (109,1), (113,1), (1049,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1048 : Check 1048 [(2,4), (3,1), (5,2), (7,1), (37,1), (41,1), (181,1), (523,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1049 : Check 1049 [(3,1), (5,1), (29,1), (349,1), (1051,1), (7589,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1050 : Check 1050 [(2,8), (13,1), (131,1), (263,1), (10601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1051 : Check 1051 [(3,4), (5,1), (13,1), (173,1), (1049,1), (1277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1052 : Check 1052 [(2,4), (3,1), (5,2), (7,1), (17,1), (31,1), (337,1), (821,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1053 : Check 1053 [(5,1), (53,1), (211,1), (1051,1), (20921,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1054 : Check 1054 [(2,10), (3,1), (5,1), (11,1), (263,1), (27773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1055 : Check 1055 [(3,4), (7,1), (13,1), (151,1), (1113029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1056 : Check 1056 [(2,4), (5,1), (13,1), (17,1), (23,2), (31,1), (4289,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1057 : Check 1057 [(3,1), (5,1), (211,1), (353,1), (1117253,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1058 : Check 1058 [(2,10), (3,1), (5,1), (11,1), (53,1), (139921,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1059 : Check 1059 [(5,1), (7,1), (61,1), (151,1), (1061,1), (3677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1060 : Check 1060 [(2,4), (3,2), (23,2), (59,1), (257,1), (1093,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1061 : Check 1061 [(3,1), (5,2), (37,1), (353,1), (1063,1), (1217,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1062 : Check 1062 [(2,8), (5,1), (7,1), (17,1), (19,1), (53,1), (8293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1063 : Check 1063 [(3,1), (5,1), (13,1), (17,1), (71,1), (1061,1), (5113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1064 : Check 1064 [(2,4), (3,2), (5,2), (13,1), (41,1), (59,1), (11321,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1065 : Check 1065 [(11,1), (97,1), (397,1), (1063,1), (2857,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1066 : Check 1066 [(2,8), (3,1), (5,1), (7,1), (19,1), (89,1), (28409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1067 : Check 1067 [(3,1), (5,1), (53,1), (71,1), (1069,1), (21481,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1068 : Check 1068 [(2,4), (5,1), (13,1), (29,1), (41,1), (107,1), (9833,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1069 : Check 1069 [(3,2), (5,1), (7,1), (11,1), (13,1), (17,1), (97,1), (17581,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1070 : Check 1070 [(2,9), (3,1), (67,1), (89,1), (143113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1071 : Check 1071 [(5,1), (29,1), (37,1), (1069,1), (229409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1072 : Check 1072 [(2,4), (3,1), (5,1), (107,1), (179,1), (287297,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1073 : Check 1073 [(3,2), (5,2), (7,1), (17,1), (43,1), (1151333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1074 : Check 1074 [(2,9), (5,1), (67,1), (269,1), (28837,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1075 : Check 1075 [(3,1), (29,1), (37,1), (359,1), (1155629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1076 : Check 1076 [(2,4), (3,1), (5,1), (7,2), (11,1), (13,1), (61,1), (73,1), (179,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1077 : Check 1077 [(5,2), (13,1), (43,1), (83,1), (241,1), (4813,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1078 : Check 1078 [(2,8), (3,3), (5,1), (29,1), (269,1), (5009,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1079 : Check 1079 [(3,1), (5,1), (17,1), (23,1), (47,1), (359,1), (13697,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1080 : Check 1080 [(2,4), (7,2), (11,1), (17,2), (541,1), (1009,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1081 : Check 1081 [(3,1), (5,1), (13,1), (19,2), (83,1), (233713,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1082 : Check 1082 [(2,8), (3,3), (5,1), (13,1), (271,1), (11257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1083 : Check 1083 [(5,1), (7,1), (23,1), (31,1), (47,1), (1172893,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1084 : Check 1084 [(2,4), (3,1), (5,1), (41,1), (181,1), (541,1), (1433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1085 : Check 1085 [(3,1), (19,2), (37,1), (1087,1), (31817,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1086 : Check 1086 [(2,11), (5,2), (17,1), (271,1), (5897,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1087 : Check 1087 [(3,2), (5,1), (7,1), (11,2), (31,1), (1181573,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1088 : Check 1088 [(2,4), (3,1), (5,1), (109,1), (181,1), (295937,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1089 : Check 1089 [(5,2), (13,1), (41,1), (89,1), (1087,1), (1091,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1090 : Check 1090 [(2,11), (3,1), (7,1), (13,1), (17,1), (148513,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1091 : Check 1091 [(3,2), (5,1), (11,2), (101,1), (1093,1), (2357,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1092 : Check 1092 [(2,4), (5,1), (109,1), (241,1), (547,1), (1237,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1093 : Check 1093 [(3,1), (5,1), (73,1), (521,1), (1091,1), (2293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1094 : Check 1094 [(2,8), (3,1), (5,1), (7,1), (13,1), (137,1), (29921,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1095 : Check 1095 [(13,1), (1093,1), (1097,1), (92233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1096 : Check 1096 [(2,4), (3,2), (5,1), (17,1), (61,1), (547,1), (3533,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1097 : Check 1097 [(3,1), (5,1), (7,1), (17,1), (29,1), (73,1), (157,1), (2441,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1098 : Check 1098 [(2,8), (5,2), (11,1), (37,1), (137,1), (4073,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1099 : Check 1099 [(3,1), (5,1), (367,1), (1097,1), (241561,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1100 : Check 1100 [(2,4), (3,2), (19,1), (29,1), (61,1), (113,1), (2677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1101 : Check 1101 [(5,1), (7,1), (157,1), (1103,1), (242441,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1102 : Check 1102 [(2,9), (3,1), (5,2), (11,1), (13,1), (23,1), (11677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1103 : Check 1103 [(3,1), (5,1), (13,1), (17,1), (367,1), (1013,1), (1201,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1104 : Check 1104 [(2,4), (5,1), (7,1), (19,1), (29,1), (79,1), (149,1), (409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1105 : Check 1105 [(3,3), (41,1), (1103,1), (1221029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1106 : Check 1106 [(2,9), (3,1), (5,1), (23,1), (53,1), (277,1), (577,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1107 : Check 1107 [(5,1), (13,1), (17,1), (29,1), (1109,1), (42257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1108 : Check 1108 [(2,4), (3,1), (5,1), (7,1), (13,1), (37,1), (79,1), (23609,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1109 : Check 1109 [(3,3), (5,1), (11,1), (41,1), (101,1), (245977,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1110 : Check 1110 [(2,8), (139,1), (233,1), (277,1), (661,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1111 : Check 1111 [(3,1), (5,2), (7,1), (53,1), (97,1), (509,1), (1109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1112 : Check 1112 [(2,4), (3,1), (5,1), (37,1), (557,1), (309137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1113 : Check 1113 [(5,1), (11,1), (17,1), (101,1), (223,1), (72869,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1114 : Check 1114 [(2,8), (3,2), (5,3), (17,1), (31,1), (73,1), (139,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1115 : Check 1115 [(3,1), (7,1), (13,1), (53,1), (1117,1), (95633,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1116 : Check 1116 [(2,4), (5,1), (13,1), (43,1), (557,1), (62273,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1117 : Check 1117 [(3,1), (5,1), (223,1), (373,1), (1247693,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1118 : Check 1118 [(2,10), (3,2), (5,1), (7,1), (31,1), (156241,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1119 : Check 1119 [(5,1), (19,1), (59,1), (1117,1), (250433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1120 : Check 1120 [(2,4), (3,1), (11,1), (13,1), (17,1), (43,1), (53,1), (61,1), (97,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1121 : Check 1121 [(3,1), (5,1), (13,1), (373,1), (1123,1), (19333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1122 : Check 1122 [(2,10), (5,1), (7,1), (37,1), (281,1), (4253,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1123 : Check 1123 [(3,2), (5,3), (19,1), (59,1), (1261133,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1124 : Check 1124 [(2,4), (3,1), (5,1), (11,1), (17,1), (181,1), (349,1), (563,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1125 : Check 1125 [(7,2), (23,1), (41,1), (1123,1), (30869,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1126 : Check 1126 [(2,8), (3,1), (5,1), (29,1), (47,1), (281,1), (1093,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1127 : Check 1127 [(3,2), (5,3), (193,1), (1129,1), (6581,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1128 : Check 1128 [(2,4), (5,1), (13,1), (113,1), (563,1), (24469,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1129 : Check 1129 [(3,1), (5,1), (7,2), (13,1), (23,1), (29,1), (254929,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1130 : Check 1130 [(2,8), (3,1), (17,1), (41,1), (47,1), (229,1), (283,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1131 : Check 1131 [(5,1), (11,1), (17,1), (101,1), (103,1), (149,1), (1129,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1132 : Check 1132 [(2,4), (3,4), (5,1), (7,1), (113,1), (457,1), (701,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1133 : Check 1133 [(3,1), (5,1), (13,1), (29,1), (109,1), (227,1), (11777,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1134 : Check 1134 [(2,9), (5,1), (13,1), (71,1), (283,1), (2473,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1135 : Check 1135 [(3,1), (11,1), (37,2), (103,1), (379,1), (941,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1136 : Check 1136 [(2,4), (3,4), (5,3), (7,1), (29,1), (89,1), (569,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1137 : Check 1137 [(5,1), (17,1), (61,1), (67,1), (227,1), (21193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1138 : Check 1138 [(2,9), (3,1), (5,1), (19,1), (71,1), (161881,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1139 : Check 1139 [(3,1), (5,2), (7,1), (163,1), (379,1), (51893,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1140 : Check 1140 [(2,4), (569,1), (571,1), (324901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1141 : Check 1141 [(3,2), (5,1), (13,1), (17,1), (67,1), (127,1), (20029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1142 : Check 1142 [(2,8), (3,1), (5,1), (11,1), (13,1), (19,1), (163021,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1143 : Check 1143 [(5,1), (7,1), (163,1), (229,1), (353,1), (3701,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1144 : Check 1144 [(2,4), (3,1), (5,1), (191,1), (571,1), (65437,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1145 : Check 1145 [(3,2), (31,1), (37,1), (127,1), (1311029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1146 : Check 1146 [(2,8), (5,1), (7,1), (11,1), (13,1), (41,1), (32833,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1147 : Check 1147 [(3,1), (5,1), (13,1), (17,1), (229,1), (383,1), (5953,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1148 : Check 1148 [(2,4), (3,1), (5,2), (17,1), (23,1), (191,1), (19381,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1149 : Check 1149 [(5,1), (31,1), (37,1), (73,1), (1151,1), (3617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1150 : Check 1150 [(2,12), (3,2), (7,1), (41,1), (165313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1151 : Check 1151 [(3,1), (5,1), (383,1), (1153,1), (264961,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1152 : Check 1152 [(2,4), (5,2), (23,1), (577,1), (331777,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1153 : Check 1153 [(3,1), (5,1), (7,1), (11,1), (457,1), (1151,1), (2909,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1154 : Check 1154 [(2,12), (3,2), (5,1), (13,2), (17,2), (197,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1155 : Check 1155 [(13,1), (29,1), (89,1), (157,1), (293,1), (1153,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1156 : Check 1156 [(2,4), (3,1), (5,1), (109,1), (193,1), (577,1), (613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1157 : Check 1157 [(3,1), (5,1), (7,1), (11,1), (19,1), (61,1), (1338653,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1158 : Check 1158 [(2,8), (5,1), (17,2), (29,1), (167621,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1159 : Check 1159 [(3,3), (5,1), (13,1), (37,1), (43,1), (53,1), (89,1), (137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1160 : Check 1160 [(2,4), (3,1), (7,1), (13,1), (83,1), (113,1), (193,1), (229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1161 : Check 1161 [(5,2), (19,1), (61,1), (1163,1), (53917,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1162 : Check 1162 [(2,8), (3,1), (5,1), (29,1), (97,1), (168781,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1163 : Check 1163 [(3,3), (5,1), (43,1), (233,1), (401,1), (3373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1164 : Check 1164 [(2,4), (5,2), (7,1), (11,1), (17,1), (53,1), (83,1), (797,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1165 : Check 1165 [(3,1), (17,1), (29,1), (389,1), (1163,1), (2753,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1166 : Check 1166 [(2,9), (3,1), (5,1), (41,1), (73,1), (97,1), (829,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1167 : Check 1167 [(5,1), (7,1), (13,1), (167,1), (233,1), (104761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1168 : Check 1168 [(2,4), (3,2), (5,1), (11,1), (13,1), (53,1), (341057,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1169 : Check 1169 [(3,1), (5,1), (389,1), (1171,1), (273313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1170 : Check 1170 [(2,9), (73,1), (137,1), (293,1), (1249,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1171 : Check 1171 [(3,1), (5,1), (7,1), (17,1), (23,1), (41,1), (167,1), (6689,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1172 : Check 1172 [(2,4), (3,2), (5,1), (13,1), (37,1), (587,1), (9281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1173 : Check 1173 [(5,2), (13,1), (47,1), (53,1), (1171,1), (1997,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1174 : Check 1174 [(2,8), (3,1), (5,1), (7,2), (293,1), (34457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1175 : Check 1175 [(3,1), (11,1), (17,1), (23,1), (107,1), (1380629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1176 : Check 1176 [(2,4), (5,1), (19,1), (31,1), (587,1), (69149,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1177 : Check 1177 [(3,2), (5,2), (47,1), (131,1), (1385333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1178 : Check 1178 [(2,8), (3,1), (5,1), (7,2), (59,1), (89,1), (1949,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1179 : Check 1179 [(5,1), (11,1), (107,1), (317,1), (877,1), (1181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1180 : Check 1180 [(2,4), (3,1), (13,1), (19,1), (31,1), (197,1), (26777,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1181 : Check 1181 [(3,2), (5,1), (7,1), (13,2), (17,1), (61,1), (131,1), (269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1182 : Check 1182 [(2,10), (5,1), (17,1), (37,1), (59,1), (10273,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1183 : Check 1183 [(3,1), (5,1), (79,1), (1181,1), (1399493,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1184 : Check 1184 [(2,4), (3,1), (5,1), (29,1), (197,1), (593,1), (2417,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1185 : Check 1185 [(7,1), (13,2), (1187,1), (1404229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1186 : Check 1186 [(2,10), (3,3), (5,2), (11,1), (13,1), (37,1), (541,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1187 : Check 1187 [(3,1), (5,1), (29,1), (41,1), (73,1), (79,1), (19301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1188 : Check 1188 [(2,4), (5,1), (7,1), (17,1), (593,1), (352837,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1189 : Check 1189 [(3,1), (5,2), (193,1), (293,1), (397,1), (1187,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1190 : Check 1190 [(2,8), (3,3), (11,1), (149,1), (177013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1191 : Check 1191 [(5,1), (29,1), (41,1), (1193,1), (283697,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1192 : Check 1192 [(2,4), (3,1), (5,1), (7,1), (17,1), (101,1), (199,1), (3517,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1193 : Check 1193 [(3,1), (5,1), (13,1), (239,1), (397,1), (109481,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1194 : Check 1194 [(2,8), (5,1), (13,1), (23,1), (29,1), (149,1), (1229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1195 : Check 1195 [(3,2), (7,1), (19,1), (1193,1), (1428029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1196 : Check 1196 [(2,4), (3,1), (5,1), (37,1), (199,1), (599,1), (1933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1197 : Check 1197 [(5,1), (11,1), (109,1), (239,1), (1432813,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1198 : Check 1198 [(2,9), (3,1), (5,2), (13,1), (17,1), (23,1), (61,1), (173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1199 : Check 1199 [(3,2), (5,1), (7,1), (13,1), (17,1), (19,1), (1201,1), (1301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1200 : Check 1200 [(2,4), (157,1), (599,1), (601,1), (2293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1201 : Check 1201 [(3,1), (5,1), (11,1), (109,1), (401,1), (288481,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1202 : Check 1202 [(2,9), (3,1), (5,2), (7,1), (43,1), (313,1), (577,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1203 : Check 1203 [(5,1), (241,1), (1201,1), (1447213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1204 : Check 1204 [(2,4), (3,2), (5,1), (67,1), (601,1), (72481,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1205 : Check 1205 [(3,1), (17,1), (71,1), (401,1), (421,1), (3449,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1206 : Check 1206 [(2,8), (5,1), (7,1), (13,1), (43,1), (151,1), (2797,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1207 : Check 1207 [(3,1), (5,1), (13,1), (31,1), (41,1), (241,1), (35533,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1208 : Check 1208 [(2,4), (3,2), (5,1), (11,2), (67,1), (97,1), (3761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1209 : Check 1209 [(5,1), (7,1), (17,1), (37,1), (71,1), (173,1), (7901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1210 : Check 1210 [(2,8), (3,1), (101,1), (151,1), (197,1), (929,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1211 : Check 1211 [(3,1), (5,2), (13,1), (31,1), (1213,1), (58661,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1212 : Check 1212 [(2,4), (5,1), (11,2), (13,2), (41,1), (53,1), (607,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1213 : Check 1213 [(3,5), (5,1), (7,1), (29,1), (113,1), (173,1), (449,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1214 : Check 1214 [(2,11), (3,1), (5,2), (19,1), (101,1), (7369,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1215 : Check 1215 [(17,1), (1213,1), (1217,1), (86837,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1216 : Check 1216 [(2,4), (3,1), (5,1), (7,1), (17,1), (29,1), (607,1), (4349,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1217 : Check 1217 [(3,5), (5,1), (23,1), (53,1), (97,1), (15269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1218 : Check 1218 [(2,11), (5,1), (19,1), (61,1), (185441,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1219 : Check 1219 [(3,1), (5,1), (11,1), (13,1), (37,1), (1217,1), (22861,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1220 : Check 1220 [(2,4), (3,1), (7,1), (13,1), (29,1), (47,1), (233,1), (1597,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1221 : Check 1221 [(5,1), (23,1), (53,1), (1223,1), (298169,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1222 : Check 1222 [(2,8), (3,2), (5,1), (17,1), (61,1), (73,1), (2557,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1223 : Check 1223 [(3,1), (5,2), (7,2), (11,1), (29,1), (37,1), (51577,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1224 : Check 1224 [(2,4), (5,1), (13,1), (47,1), (173,1), (433,1), (613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1225 : Check 1225 [(3,1), (13,1), (89,1), (409,1), (1223,1), (1297,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1226 : Check 1226 [(2,8), (3,2), (5,1), (17,1), (53,1), (307,1), (709,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1227 : Check 1227 [(5,2), (7,2), (797,1), (1229,1), (1889,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1228 : Check 1228 [(2,4), (3,1), (5,1), (41,1), (277,1), (613,1), (1361,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1229 : Check 1229 [(3,1), (5,1), (181,1), (409,1), (1231,1), (1669,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1230 : Check 1230 [(2,9), (7,1), (11,1), (281,1), (307,1), (673,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1231 : Check 1231 [(3,2), (5,1), (137,1), (1229,1), (303073,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1232 : Check 1232 [(2,4), (3,1), (5,1), (13,1), (17,2), (41,1), (101,1), (617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1233 : Check 1233 [(5,1), (13,1), (17,1), (19,1), (37,1), (1231,1), (2417,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1234 : Check 1234 [(2,9), (3,1), (5,1), (7,1), (11,1), (103,1), (38069,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1235 : Check 1235 [(3,2), (137,1), (1237,1), (1525229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1236 : Check 1236 [(2,4), (5,2), (617,1), (619,1), (15277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1237 : Check 1237 [(3,1), (5,1), (7,1), (13,1), (19,1), (59,1), (1530173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1238 : Check 1238 [(2,8), (3,1), (5,1), (13,1), (31,1), (103,1), (14737,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1239 : Check 1239 [(5,3), (17,1), (73,1), (1237,1), (12281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1240 : Check 1240 [(2,4), (3,3), (23,1), (269,1), (619,1), (1429,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1241 : Check 1241 [(3,1), (5,1), (7,1), (11,1), (59,1), (113,1), (308017,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1242 : Check 1242 [(2,8), (5,1), (29,1), (31,1), (61,1), (109,1), (311,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1243 : Check 1243 [(3,1), (5,1), (17,1), (73,1), (83,1), (401,1), (3853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1244 : Check 1244 [(2,4), (3,3), (5,1), (7,1), (23,1), (89,1), (77377,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1245 : Check 1245 [(11,1), (13,1), (29,1), (43,1), (113,1), (119233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1246 : Check 1246 [(2,10), (3,1), (5,1), (13,1), (37,1), (311,1), (1049,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1247 : Check 1247 [(3,1), (5,1), (83,1), (1249,1), (1555013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1248 : Check 1248 [(2,4), (5,4), (7,1), (41,1), (89,1), (9497,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1249 : Check 1249 [(3,2), (5,1), (17,1), (29,1), (43,1), (139,1), (18353,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1250 : Check 1250 [(2,10), (3,1), (13,1), (17,1), (313,1), (11489,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1251 : Check 1251 [(5,1), (7,1), (13,1), (179,1), (1249,1), (24077,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1252 : Check 1252 [(2,4), (3,1), (5,4), (11,1), (19,1), (29,1), (13513,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1253 : Check 1253 [(3,2), (5,1), (41,1), (139,1), (149,1), (251,1), (257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1254 : Check 1254 [(2,8), (5,1), (157,1), (313,1), (39313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1255 : Check 1255 [(3,1), (7,1), (179,1), (419,1), (1575029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1256 : Check 1256 [(2,4), (3,1), (5,1), (11,1), (17,1), (19,1), (37,1), (78877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1257 : Check 1257 [(5,1), (251,1), (1259,1), (1580053,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1258 : Check 1258 [(2,8), (3,2), (5,1), (7,1), (13,1), (157,1), (15217,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1259 : Check 1259 [(3,1), (5,1), (13,1), (61,1), (97,1), (419,1), (5197,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1260 : Check 1260 [(2,4), (17,1), (37,1), (73,1), (631,1), (5437,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1261 : Check 1261 [(3,1), (5,3), (421,1), (1259,1), (12721,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1262 : Check 1262 [(2,9), (3,2), (5,1), (7,1), (79,1), (199081,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1263 : Check 1263 [(5,1), (11,1), (13,1), (23,1), (97,1), (1595173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1264 : Check 1264 [(2,4), (3,1), (5,2), (13,1), (211,1), (631,1), (1229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1265 : Check 1265 [(3,1), (7,1), (53,1), (109,1), (181,1), (277,1), (421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1266 : Check 1266 [(2,9), (5,1), (17,1), (79,1), (317,1), (2357,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1267 : Check 1267 [(3,3), (5,1), (11,1), (17,1), (23,1), (47,1), (89,1), (1061,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1268 : Check 1268 [(2,4), (3,1), (5,1), (127,1), (211,1), (401957,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1269 : Check 1269 [(5,1), (7,1), (31,1), (41,1), (181,1), (322073,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1270 : Check 1270 [(2,8), (3,1), (37,1), (53,1), (317,1), (5449,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1271 : Check 1271 [(3,3), (5,1), (13,1), (19,1), (29,1), (47,1), (67,1), (857,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1272 : Check 1272 [(2,4), (5,1), (7,2), (13,1), (127,1), (404497,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1273 : Check 1273 [(3,1), (5,2), (17,1), (31,1), (41,1), (113,1), (14341,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1274 : Check 1274 [(2,8), (3,1), (5,1), (11,1), (29,1), (53,1), (40577,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1275 : Check 1275 [(19,1), (67,1), (1277,1), (1625629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1276 : Check 1276 [(2,4), (3,2), (5,1), (7,2), (13,1), (71,1), (81409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1277 : Check 1277 [(3,1), (5,2), (13,1), (17,1), (1279,1), (125441,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1278 : Check 1278 [(2,13), (5,1), (11,1), (29,1), (204161,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1279 : Check 1279 [(3,1), (5,1), (7,1), (53,1), (61,1), (1277,1), (6173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1280 : Check 1280 [(2,4), (3,2), (71,1), (149,1), (641,1), (2749,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1281 : Check 1281 [(5,1), (29,1), (1279,1), (1283,1), (11317,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1282 : Check 1282 [(2,13), (3,1), (5,1), (107,1), (205441,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1283 : Check 1283 [(3,1), (5,1), (7,1), (17,1), (37,1), (61,1), (257,1), (2617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1284 : Check 1284 [(2,4), (5,1), (13,1), (17,1), (373,1), (641,1), (643,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1285 : Check 1285 [(3,2), (11,1), (13,1), (1283,1), (1651229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1286 : Check 1286 [(2,8), (3,1), (5,2), (7,1), (23,1), (107,1), (8269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1287 : Check 1287 [(5,1), (257,1), (461,1), (1289,1), (3593,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1288 : Check 1288 [(2,4), (3,1), (5,1), (43,1), (643,1), (414737,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1289 : Check 1289 [(3,2), (5,2), (11,1), (13,1), (41,1), (1291,1), (1621,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1290 : Check 1290 [(2,8), (7,1), (13,1), (17,1), (19,1), (23,1), (16001,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1291 : Check 1291 [(3,1), (5,1), (431,1), (1289,1), (333337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1292 : Check 1292 [(2,4), (3,1), (5,1), (43,1), (647,1), (417317,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1293 : Check 1293 [(5,1), (7,1), (37,1), (101,1), (1291,1), (16553,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1294 : Check 1294 [(2,9), (3,4), (5,1), (17,1), (19,1), (41,1), (1021,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1295 : Check 1295 [(3,1), (73,1), (431,1), (1297,1), (22973,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1296 : Check 1296 [(2,4), (5,1), (11,1), (59,1), (137,1), (613,1), (647,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1297 : Check 1297 [(3,1), (5,1), (7,1), (13,1), (37,1), (433,1), (129401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1298 : Check 1298 [(2,9), (3,4), (5,2), (13,1), (210601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1299 : Check 1299 [(5,1), (281,1), (1201,1), (1297,1), (1301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1300 : Check 1300 [(2,4), (3,1), (7,1), (11,1), (17,1), (29,1), (31,1), (59,1), (857,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1301 : Check 1301 [(3,1), (5,1), (17,1), (433,1), (1303,1), (19913,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1302 : Check 1302 [(2,8), (5,2), (13,1), (163,1), (313,1), (677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1303 : Check 1303 [(3,2), (5,1), (13,1), (29,1), (61,1), (1301,1), (2141,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1304 : Check 1304 [(2,4), (3,1), (5,1), (7,1), (31,1), (653,1), (85021,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1305 : Check 1305 [(97,2), (181,1), (1303,1), (1307,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1306 : Check 1306 [(2,8), (3,1), (5,1), (109,1), (163,1), (42641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1307 : Check 1307 [(3,2), (5,1), (7,1), (11,1), (17,1), (29,1), (37,1), (137,1), (337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1308 : Check 1308 [(2,4), (5,1), (131,1), (653,1), (427717,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1309 : Check 1309 [(3,1), (5,1), (19,1), (23,1), (1307,1), (342697,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1310 : Check 1310 [(2,10), (3,1), (13,1), (29,1), (41,1), (109,1), (569,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1311 : Check 1311 [(5,2), (7,1), (11,1), (13,1), (17,1), (101,1), (68749,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1312 : Check 1312 [(2,4), (3,2), (5,1), (73,1), (131,1), (157,1), (2741,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1313 : Check 1313 [(3,1), (5,1), (19,1), (23,1), (263,1), (1723973,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1314 : Check 1314 [(2,10), (5,2), (7,1), (41,1), (47,1), (89,1), (97,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1315 : Check 1315 [(3,1), (13,1), (101,1), (439,1), (1729229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1316 : Check 1316 [(2,4), (3,2), (5,1), (13,1), (73,1), (659,1), (6661,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1317 : Check 1317 [(5,1), (17,1), (257,1), (263,1), (397,1), (1319,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1318 : Check 1318 [(2,8), (3,1), (5,1), (7,1), (11,1), (17,1), (47,1), (53,1), (241,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1319 : Check 1319 [(3,1), (5,1), (349,1), (439,1), (997,1), (1321,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1320 : Check 1320 [(2,4), (37,1), (61,1), (193,1), (659,1), (661,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1321 : Check 1321 [(3,3), (5,1), (7,2), (421,1), (829,1), (1319,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1322 : Check 1322 [(2,8), (3,1), (5,1), (11,1), (331,1), (218461,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1323 : Check 1323 [(5,2), (13,2), (53,1), (1321,1), (10357,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1324 : Check 1324 [(2,4), (3,1), (5,1), (13,1), (17,1), (661,1), (87649,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1325 : Check 1325 [(3,3), (7,2), (1327,1), (1755629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1326 : Check 1326 [(2,9), (5,1), (83,1), (113,1), (331,1), (389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1327 : Check 1327 [(3,1), (5,2), (53,1), (373,1), (443,1), (4721,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1328 : Check 1328 [(2,4), (3,1), (5,1), (7,1), (13,1), (17,1), (19,1), (353,1), (1249,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1329 : Check 1329 [(5,1), (11,3), (13,1), (29,1), (937,1), (1327,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1330 : Check 1330 [(2,9), (3,2), (37,1), (41,1), (83,1), (5393,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1331 : Check 1331 [(3,1), (5,1), (31,1), (43,1), (443,1), (354313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1332 : Check 1332 [(2,4), (5,1), (7,1), (19,1), (23,1), (29,1), (53,1), (8369,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1333 : Check 1333 [(3,1), (5,1), (11,3), (73,1), (89,1), (101,1), (241,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1334 : Check 1334 [(2,8), (3,2), (5,1), (17,1), (37,1), (167,1), (2617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1335 : Check 1335 [(7,1), (17,1), (31,1), (41,1), (43,1), (191,1), (2557,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1336 : Check 1336 [(2,4), (3,1), (5,2), (13,1), (23,1), (29,1), (223,1), (1373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1337 : Check 1337 [(3,1), (5,1), (13,1), (89,1), (103,1), (1787573,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1338 : Check 1338 [(2,8), (5,1), (67,1), (167,1), (223781,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1339 : Check 1339 [(3,2), (5,2), (7,1), (29,1), (149,1), (191,1), (2473,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1340 : Check 1340 [(2,4), (3,1), (11,1), (61,1), (223,1), (593,1), (757,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1341 : Check 1341 [(5,1), (13,1), (17,1), (79,1), (103,1), (359657,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1342 : Check 1342 [(2,11), (3,1), (5,1), (7,1), (13,1), (67,1), (17317,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1343 : Check 1343 [(3,2), (5,1), (149,1), (233,1), (269,1), (7741,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1344 : Check 1344 [(2,4), (5,1), (11,1), (37,1), (61,1), (673,1), (2441,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1345 : Check 1345 [(3,1), (17,1), (79,1), (449,1), (1809029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1346 : Check 1346 [(2,11), (3,1), (5,1), (7,1), (337,1), (45293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1347 : Check 1347 [(5,1), (19,1), (71,1), (269,1), (1814413,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1348 : Check 1348 [(2,4), (3,3), (5,2), (673,1), (454277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1349 : Check 1349 [(3,1), (5,1), (7,1), (13,1), (193,1), (449,1), (27997,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1350 : Check 1350 [(2,8), (13,2), (337,1), (409,1), (557,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1351 : Check 1351 [(3,1), (5,1), (11,1), (17,1), (19,1), (41,1), (71,1), (109,1), (197,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1352 : Check 1352 [(2,4), (3,3), (5,2), (17,1), (677,1), (26881,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1353 : Check 1353 [(5,1), (7,1), (193,1), (271,1), (1830613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1354 : Check 1354 [(2,8), (3,1), (5,1), (13,2), (113,1), (45833,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1355 : Check 1355 [(3,1), (11,1), (13,1), (23,1), (41,1), (59,1), (141233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1356 : Check 1356 [(2,4), (5,1), (7,1), (89,1), (97,1), (677,1), (1033,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1357 : Check 1357 [(3,2), (5,1), (37,1), (151,1), (157,1), (271,1), (317,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1358 : Check 1358 [(2,9), (3,1), (5,1), (17,1), (29,1), (113,1), (7949,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1359 : Check 1359 [(5,1), (23,1), (59,1), (229,1), (1361,1), (1613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1360 : Check 1360 [(2,4), (3,1), (7,1), (97,1), (227,1), (462401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1361 : Check 1361 [(3,2), (5,2), (29,1), (47,1), (151,1), (74093,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1362 : Check 1362 [(2,9), (5,1), (11,1), (13,1), (17,1), (31,1), (17837,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1363 : Check 1363 [(3,1), (5,1), (7,1), (13,1), (1361,1), (1857773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1364 : Check 1364 [(2,4), (3,1), (5,3), (61,2), (227,1), (683,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1365 : Check 1365 [(29,1), (47,1), (1367,1), (1863229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1366 : Check 1366 [(2,8), (3,2), (5,1), (11,1), (19,1), (31,1), (46649,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1367 : Check 1367 [(3,1), (5,1), (7,1), (13,1), (37,2), (1868693,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1368 : Check 1368 [(2,4), (5,1), (13,1), (17,1), (29,1), (73,1), (137,1), (683,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1369 : Check 1369 [(3,1), (5,1), (17,2), (457,1), (1297,1), (1367,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1370 : Check 1370 [(2,8), (3,2), (7,3), (19,1), (234613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1371 : Check 1371 [(5,1), (37,2), (41,1), (53,1), (173,1), (1373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1372 : Check 1372 [(2,4), (3,1), (5,1), (137,1), (229,1), (470597,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1373 : Check 1373 [(3,1), (5,3), (11,1), (457,1), (1217,1), (1549,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1374 : Check 1374 [(2,10), (5,1), (7,3), (43,1), (109,1), (433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1375 : Check 1375 [(3,4), (13,1), (17,1), (1373,1), (145433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1376 : Check 1376 [(2,4), (3,1), (5,1), (13,1), (41,1), (53,1), (229,1), (2309,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1377 : Check 1377 [(5,3), (7,1), (11,1), (197,1), (1896133,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1378 : Check 1378 [(2,10), (3,1), (5,1), (23,1), (43,1), (237361,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1379 : Check 1379 [(3,4), (5,1), (17,1), (1381,1), (380329,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1380 : Check 1380 [(2,4), (13,1), (53,1), (691,1), (476101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1381 : Check 1381 [(3,1), (5,1), (7,1), (13,2), (37,1), (61,1), (197,1), (461,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1382 : Check 1382 [(2,8), (3,1), (5,1), (23,1), (173,1), (193,1), (1237,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1383 : Check 1383 [(5,1), (277,1), (1381,1), (1912693,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1384 : Check 1384 [(2,4), (3,2), (5,1), (7,1), (11,1), (691,1), (95773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1385 : Check 1385 [(3,1), (17,1), (19,1), (53,1), (73,1), (461,1), (2129,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1386 : Check 1386 [(2,8), (5,3), (17,1), (113,1), (173,1), (347,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1387 : Check 1387 [(3,1), (5,1), (29,1), (277,1), (463,1), (66337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1388 : Check 1388 [(2,4), (3,2), (5,1), (7,1), (11,1), (13,1), (139,1), (37049,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1389 : Check 1389 [(5,2), (13,1), (19,1), (73,1), (107,1), (229,1), (337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1390 : Check 1390 [(2,9), (3,1), (29,1), (347,1), (241513,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1391 : Check 1391 [(3,1), (5,1), (7,1), (199,1), (463,1), (386977,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1392 : Check 1392 [(2,4), (5,1), (17,1), (41,1), (139,1), (484417,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1393 : Check 1393 [(3,2), (5,1), (13,1), (31,1), (107,1), (1940453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1394 : Check 1394 [(2,9), (3,1), (5,1), (13,1), (29,1), (37,1), (101,1), (349,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1395 : Check 1395 [(7,1), (11,1), (127,1), (199,1), (1946029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1396 : Check 1396 [(2,4), (3,1), (5,1), (17,1), (41,1), (233,1), (97441,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1397 : Check 1397 [(3,2), (5,1), (29,1), (31,1), (173,1), (389,1), (1399,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1398 : Check 1398 [(2,8), (5,2), (7,1), (349,1), (244301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1399 : Check 1399 [(3,1), (5,1), (11,1), (127,1), (467,1), (391441,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1400 : Check 1400 [(2,4), (3,1), (233,1), (701,1), (490001,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1401 : Check 1401 [(5,1), (13,1), (23,1), (61,1), (1399,1), (30197,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1402 : Check 1402 [(2,8), (3,3), (5,2), (7,1), (13,1), (17,1), (97,1), (149,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1403 : Check 1403 [(3,1), (5,1), (17,1), (89,1), (281,1), (467,1), (1301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1404 : Check 1404 [(2,4), (5,1), (19,1), (37,1), (701,1), (98561,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1405 : Check 1405 [(3,1), (7,1), (23,1), (61,1), (67,1), (1974029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1406 : Check 1406 [(2,12), (3,3), (5,1), (11,1), (13,1), (73,1), (677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1407 : Check 1407 [(5,1), (13,1), (197,1), (281,1), (773,1), (1409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1408 : Check 1408 [(2,4), (3,1), (5,1), (19,1), (37,1), (47,1), (495617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1409 : Check 1409 [(3,1), (5,1), (7,1), (17,1), (67,1), (83,1), (397057,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1410 : Check 1410 [(2,12), (11,1), (181,1), (353,1), (1373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1411 : Check 1411 [(3,2), (5,2), (97,1), (157,1), (821,1), (1409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1412 : Check 1412 [(2,4), (3,1), (5,1), (7,1), (41,1), (47,1), (101,1), (12157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1413 : Check 1413 [(5,1), (17,1), (83,1), (283,1), (1996573,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1414 : Check 1414 [(2,8), (3,1), (5,2), (13,1), (59,1), (353,1), (769,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1415 : Check 1415 [(3,2), (13,1), (109,1), (157,1), (2002229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1416 : Check 1416 [(2,4), (5,1), (7,1), (29,1), (101,1), (709,1), (3457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1417 : Check 1417 [(3,1), (5,1), (11,1), (41,1), (43,1), (283,1), (48973,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1418 : Check 1418 [(2,8), (3,1), (5,1), (37,1), (59,1), (71,1), (6793,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1419 : Check 1419 [(5,1), (7,2), (13,1), (17,1), (29,1), (109,1), (23689,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1420 : Check 1420 [(2,4), (3,2), (13,1), (17,1), (79,1), (709,1), (2281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1421 : Check 1421 [(3,1), (5,1), (11,1), (43,1), (1423,1), (403849,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1422 : Check 1422 [(2,9), (5,1), (71,1), (89,1), (252761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1423 : Check 1423 [(3,1), (5,2), (7,2), (19,1), (29,1), (2024933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1424 : Check 1424 [(2,4), (3,2), (5,1), (23,1), (31,1), (53,1), (79,1), (1913,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1425 : Check 1425 [(61,1), (1423,1), (1427,1), (33289,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1426 : Check 1426 [(2,9), (3,1), (5,1), (7,1), (17,1), (29,1), (89,1), (1753,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1427 : Check 1427 [(3,1), (5,2), (13,1), (19,1), (1429,1), (156641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1428 : Check 1428 [(2,4), (5,1), (11,1), (13,1), (23,1), (31,1), (509797,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1429 : Check 1429 [(3,3), (5,1), (53,1), (149,1), (1427,1), (2741,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1430 : Check 1430 [(2,8), (3,1), (7,1), (17,1), (179,1), (255613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1431 : Check 1431 [(5,1), (37,1), (1429,1), (1433,1), (11069,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1432 : Check 1432 [(2,4), (3,1), (5,1), (11,1), (13,1), (239,1), (512657,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1433 : Check 1433 [(3,3), (5,1), (7,1), (13,1), (41,1), (53,1), (137,1), (1153,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1434 : Check 1434 [(2,8), (5,1), (101,1), (179,1), (359,1), (509,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1435 : Check 1435 [(3,1), (479,1), (557,1), (1433,1), (3697,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1436 : Check 1436 [(2,4), (3,1), (5,2), (17,1), (239,1), (719,1), (1213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1437 : Check 1437 [(5,1), (7,1), (17,1), (41,1), (1439,1), (121469,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1438 : Check 1438 [(2,10), (3,2), (5,1), (53,1), (359,1), (4877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1439 : Check 1439 [(3,1), (5,2), (11,1), (113,1), (131,1), (479,1), (733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1440 : Check 1440 [(2,4), (7,1), (13,1), (103,1), (719,1), (39877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1441 : Check 1441 [(3,1), (5,1), (13,1), (37,1), (73,1), (1439,1), (5689,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1442 : Check 1442 [(2,10), (3,2), (5,1), (19,2), (61,1), (4261,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1443 : Check 1443 [(5,1), (11,1), (17,2), (131,1), (2082253,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1444 : Check 1444 [(2,4), (3,1), (5,1), (7,1), (103,1), (137,1), (241,1), (761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1445 : Check 1445 [(3,1), (13,1), (29,1), (37,1), (89,1), (809,1), (1447,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1446 : Check 1446 [(2,8), (5,1), (13,1), (19,2), (181,1), (4021,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1447 : Check 1447 [(3,2), (5,1), (7,1), (17,2), (23,1), (2093813,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1448 : Check 1448 [(2,4), (3,1), (5,2), (29,1), (241,1), (293,1), (1789,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1449 : Check 1449 [(5,1), (1447,1), (1451,1), (419921,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1450 : Check 1450 [(2,8), (3,1), (11,2), (181,1), (269,1), (977,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1451 : Check 1451 [(3,2), (5,1), (7,1), (23,1), (1453,1), (421081,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1452 : Check 1452 [(2,4), (5,2), (29,1), (601,1), (727,1), (877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1453 : Check 1453 [(3,1), (5,1), (13,1), (17,1), (41,1), (97,1), (233,1), (1451,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1454 : Check 1454 [(2,9), (3,1), (5,1), (7,1), (11,2), (13,1), (17,1), (3109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1455 : Check 1455 [(29,1), (31,1), (37,1), (47,1), (1453,1), (1973,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1456 : Check 1456 [(2,4), (3,6), (5,1), (727,1), (105997,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1457 : Check 1457 [(3,1), (5,1), (97,1), (1459,1), (2122853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1458 : Check 1458 [(2,9), (5,1), (7,1), (13,1), (41,1), (73,1), (6481,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1459 : Check 1459 [(3,1), (5,1), (13,1), (31,1), (47,1), (487,1), (32749,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1460 : Check 1460 [(2,4), (3,6), (17,1), (43,1), (109,1), (4889,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1461 : Check 1461 [(5,2), (7,1), (11,1), (19,1), (1459,1), (85381,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1462 : Check 1462 [(2,8), (3,1), (5,1), (61,1), (73,1), (397,1), (673,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1463 : Check 1463 [(3,1), (5,1), (293,1), (487,1), (617,1), (3469,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1464 : Check 1464 [(2,4), (5,2), (17,1), (43,1), (733,1), (21433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1465 : Check 1465 [(3,2), (7,1), (11,1), (19,1), (163,1), (1129,1), (1901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1466 : Check 1466 [(2,8), (3,1), (5,1), (13,1), (61,1), (367,1), (4133,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1467 : Check 1467 [(5,1), (13,1), (113,1), (293,1), (2152093,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1468 : Check 1468 [(2,4), (3,1), (5,1), (7,2), (37,1), (733,1), (14561,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1469 : Check 1469 [(3,2), (5,1), (157,1), (163,1), (1471,1), (2749,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1470 : Check 1470 [(2,11), (17,1), (23,1), (367,1), (15889,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1471 : Check 1471 [(3,1), (5,1), (13,1), (17,1), (113,1), (491,1), (25457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1472 : Check 1472 [(2,4), (3,1), (5,1), (7,2), (11,1), (13,1), (67,1), (41669,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1473 : Check 1473 [(5,2), (59,1), (349,1), (1471,1), (6217,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1474 : Check 1474 [(2,11), (3,2), (5,1), (23,1), (29,1), (41,1), (1873,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1475 : Check 1475 [(3,1), (7,1), (211,1), (491,1), (2175629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1476 : Check 1476 [(2,4), (5,1), (11,1), (67,1), (739,1), (108929,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1477 : Check 1477 [(3,1), (5,2), (17,1), (29,1), (53,1), (59,1), (41161,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1478 : Check 1478 [(2,8), (3,2), (5,1), (37,1), (41,1), (273061,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1479 : Check 1479 [(5,1), (7,1), (13,1), (73,1), (211,1), (461,1), (1481,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1480 : Check 1480 [(2,4), (3,1), (13,1), (19,1), (739,1), (547601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1481 : Check 1481 [(3,1), (5,1), (17,1), (29,1), (449,1), (977,1), (1483,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1482 : Check 1482 [(2,8), (5,1), (7,1), (37,1), (53,1), (293,1), (937,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1483 : Check 1483 [(3,3), (5,1), (11,1), (109,1), (1481,1), (20177,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1484 : Check 1484 [(2,4), (3,1), (5,1), (13,1), (19,1), (29,1), (743,1), (3797,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1485 : Check 1485 [(13,1), (1483,1), (1487,1), (169633,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1486 : Check 1486 [(2,9), (3,1), (5,2), (7,1), (31,1), (53,1), (61,1), (181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1487 : Check 1487 [(3,3), (5,1), (11,1), (17,1), (1489,1), (130069,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1488 : Check 1488 [(2,4), (5,1), (17,1), (149,1), (743,1), (32561,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1489 : Check 1489 [(3,1), (5,3), (7,1), (71,1), (1487,1), (17737,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1490 : Check 1490 [(2,9), (3,1), (31,1), (373,1), (277513,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1491 : Check 1491 [(5,1), (53,1), (1489,1), (1493,1), (8389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1492 : Check 1492 [(2,4), (3,2), (5,1), (13,2), (37,1), (83,1), (89,1), (149,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1493 : Check 1493 [(3,1), (5,1), (7,1), (13,1), (23,1), (71,1), (733,1), (3041,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1494 : Check 1494 [(2,8), (5,1), (11,1), (17,1), (41,1), (373,1), (1361,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1495 : Check 1495 [(3,1), (101,1), (499,1), (1493,1), (22129,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1496 : Check 1496 [(2,4), (3,2), (5,1), (7,1), (83,1), (107,1), (317,1), (353,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1497 : Check 1497 [(5,1), (13,1), (23,1), (1499,1), (2241013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1498 : Check 1498 [(2,8), (3,1), (5,3), (11,1), (13,1), (17,1), (21577,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1499 : Check 1499 [(3,1), (5,1), (19,1), (41,1), (79,1), (97,1), (113,1), (499,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1500 : Check 1500 [(2,4), (7,1), (107,1), (751,1), (562501,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1501 : Check 1501 [(3,2), (5,1), (167,1), (1499,1), (450601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1502 : Check 1502 [(2,10), (3,1), (5,3), (47,1), (282001,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1503 : Check 1503 [(5,1), (7,1), (19,1), (29,1), (43,1), (61,1), (79,1), (1277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1504 : Check 1504 [(2,4), (3,1), (5,1), (17,1), (251,1), (751,1), (6653,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1505 : Check 1505 [(3,2), (11,1), (13,1), (17,1), (37,1), (137,1), (167,1), (277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1506 : Check 1506 [(2,10), (5,1), (13,1), (29,1), (47,1), (56701,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1507 : Check 1507 [(3,1), (5,1), (7,1), (43,1), (503,1), (2271053,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1508 : Check 1508 [(2,4), (3,1), (5,1), (97,1), (151,1), (251,1), (5861,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1509 : Check 1509 [(5,1), (11,1), (137,1), (269,1), (1511,1), (1693,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1510 : Check 1510 [(2,8), (3,3), (7,1), (13,1), (29,1), (257,1), (1109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1511 : Check 1511 [(3,1), (5,4), (13,1), (17,1), (89,1), (281,1), (503,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1512 : Check 1512 [(2,4), (5,1), (151,1), (521,1), (757,1), (1097,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1513 : Check 1513 [(3,1), (5,1), (29,1), (101,1), (193,1), (409,1), (1511,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1514 : Check 1514 [(2,8), (3,3), (5,2), (7,1), (73,1), (157,1), (379,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1515 : Check 1515 [(17,1), (37,1), (41,1), (89,1), (313,1), (7333,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1516 : Check 1516 [(2,4), (3,1), (5,1), (11,1), (23,1), (757,1), (114913,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1517 : Check 1517 [(3,1), (5,1), (7,2), (31,1), (101,1), (2301293,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1518 : Check 1518 [(2,9), (5,1), (13,1), (19,1), (379,1), (22157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1519 : Check 1519 [(3,2), (5,1), (13,2), (37,1), (41,1), (541,1), (853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1520 : Check 1520 [(2,4), (3,1), (11,1), (23,1), (761,1), (577601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1521 : Check 1521 [(5,1), (7,2), (17,2), (31,1), (1523,1), (1601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1522 : Check 1522 [(2,9), (3,1), (5,1), (17,1), (19,1), (127,1), (17033,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1523 : Check 1523 [(3,2), (5,2), (13,2), (61,1), (2319533,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1524 : Check 1524 [(2,4), (5,1), (7,1), (13,1), (109,1), (761,1), (8933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1525 : Check 1525 [(3,1), (509,1), (1523,1), (2325629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1526 : Check 1526 [(2,8), (3,1), (5,1), (127,1), (191,1), (58217,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1527 : Check 1527 [(5,2), (11,1), (61,1), (139,1), (2331733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1528 : Check 1528 [(2,4), (3,2), (5,1), (7,1), (17,1), (109,1), (583697,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1529 : Check 1529 [(3,1), (5,1), (37,1), (509,1), (1531,1), (12637,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1530 : Check 1530 [(2,8), (53,1), (191,1), (383,1), (5521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1531 : Check 1531 [(3,1), (5,1), (7,1), (11,1), (13,1), (73,1), (139,1), (36061,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1532 : Check 1532 [(2,4), (3,2), (5,1), (13,1), (17,1), (29,1), (59,1), (20233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1533 : Check 1533 [(5,1), (307,1), (1531,1), (2350093,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1534 : Check 1534 [(2,14), (3,1), (5,1), (89,1), (383,1), (661,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1535 : Check 1535 [(3,1), (7,1), (29,1), (41,1), (53,1), (73,1), (101,1), (569,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1536 : Check 1536 [(2,4), (5,2), (13,1), (59,1), (769,1), (23593,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1537 : Check 1537 [(3,4), (5,1), (13,1), (19,1), (307,1), (181721,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1538 : Check 1538 [(2,14), (3,1), (5,1), (7,1), (11,1), (17,1), (17393,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1539 : Check 1539 [(5,2), (17,1), (23,1), (29,1), (53,1), (67,1), (5573,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1540 : Check 1540 [(2,4), (3,1), (41,1), (257,1), (769,1), (14461,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1541 : Check 1541 [(3,4), (5,1), (19,1), (1543,1), (474937,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1542 : Check 1542 [(2,8), (5,1), (7,1), (11,1), (29,1), (37,1), (193,1), (277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1543 : Check 1543 [(3,1), (5,1), (23,1), (67,1), (103,1), (2380853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1544 : Check 1544 [(2,4), (3,1), (5,1), (13,1), (53,1), (173,1), (257,1), (773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1545 : Check 1545 [(7,1), (13,1), (17,1), (1117,1), (1543,1), (2137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1546 : Check 1546 [(2,8), (3,2), (5,1), (43,1), (193,1), (59753,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1547 : Check 1547 [(3,1), (5,1), (61,1), (103,1), (1549,1), (39233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1548 : Check 1548 [(2,4), (5,2), (31,1), (197,1), (773,1), (3041,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1549 : Check 1549 [(3,1), (5,1), (7,1), (11,1), (13,1), (17,1), (47,1), (479881,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1550 : Check 1550 [(2,9), (3,2), (13,2), (43,1), (97,1), (1777,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1551 : Check 1551 [(5,1), (149,1), (1549,1), (1553,1), (3229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1552 : Check 1552 [(2,4), (3,1), (5,2), (7,1), (31,1), (37,1), (73,2), (113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1553 : Check 1553 [(3,1), (5,1), (11,1), (47,1), (311,1), (601,1), (4013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1554 : Check 1554 [(2,9), (5,1), (97,1), (389,1), (60373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1555 : Check 1555 [(3,2), (17,1), (173,1), (1553,1), (142237,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1556 : Check 1556 [(2,4), (3,1), (5,1), (7,1), (17,1), (19,1), (37,1), (41,1), (7121,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1557 : Check 1557 [(5,1), (13,1), (311,1), (1559,1), (186481,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1558 : Check 1558 [(2,8), (3,1), (5,1), (13,1), (389,1), (303421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1559 : Check 1559 [(3,2), (5,1), (7,1), (173,1), (223,1), (241,1), (2017,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1560 : Check 1560 [(2,4), (11,1), (19,1), (41,1), (71,1), (608401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1561 : Check 1561 [(3,1), (5,2), (29,1), (521,1), (1559,1), (3361,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1562 : Check 1562 [(2,8), (3,1), (5,1), (13,1), (17,1), (23,1), (304981,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1563 : Check 1563 [(5,1), (7,1), (13,1), (223,1), (313,1), (187921,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1564 : Check 1564 [(2,4), (3,3), (5,2), (11,1), (29,1), (61,1), (71,1), (401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1565 : Check 1565 [(3,1), (521,1), (1193,1), (1567,1), (2053,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1566 : Check 1566 [(2,10), (5,1), (7,2), (17,1), (23,1), (37,1), (1657,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1567 : Check 1567 [(3,1), (5,1), (313,1), (523,1), (1069,1), (2297,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1568 : Check 1568 [(2,4), (3,3), (5,1), (29,1), (157,1), (614657,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1569 : Check 1569 [(5,1), (109,1), (1567,1), (1571,1), (4517,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1570 : Check 1570 [(2,10), (3,1), (7,2), (13,1), (131,1), (137,1), (173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1571 : Check 1571 [(3,1), (5,1), (11,2), (13,1), (29,1), (523,1), (17021,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1572 : Check 1572 [(2,4), (5,1), (17,1), (157,1), (787,1), (36341,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1573 : Check 1573 [(3,2), (5,2), (7,1), (17,1), (1571,1), (145549,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1574 : Check 1574 [(2,8), (3,1), (5,1), (131,1), (197,1), (241,1), (257,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1575 : Check 1575 [(11,2), (13,1), (19,1), (83,1), (193,1), (12853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1576 : Check 1576 [(2,4), (3,1), (5,1), (13,1), (41,1), (233,1), (263,1), (787,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1577 : Check 1577 [(3,2), (5,2), (7,1), (929,1), (1579,1), (2677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1578 : Check 1578 [(2,8), (5,1), (79,1), (149,1), (197,1), (2089,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1579 : Check 1579 [(3,1), (5,1), (17,1), (19,1), (31,1), (37,1), (83,1), (13477,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1580 : Check 1580 [(2,4), (3,1), (7,1), (113,1), (263,1), (281,1), (2221,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1581 : Check 1581 [(5,1), (41,1), (89,1), (137,1), (1579,1), (1583,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1582 : Check 1582 [(2,9), (3,2), (5,1), (11,1), (79,1), (312841,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1583 : Check 1583 [(3,1), (5,1), (13,1), (17,1), (31,1), (53,1), (317,1), (3637,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1584 : Check 1584 [(2,4), (5,1), (7,1), (13,1), (61,1), (113,1), (125453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1585 : Check 1585 [(3,1), (23,2), (1583,1), (2512229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1586 : Check 1586 [(2,9), (3,2), (5,2), (11,1), (397,1), (12577,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1587 : Check 1587 [(5,1), (7,1), (73,1), (227,1), (317,1), (34501,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1588 : Check 1588 [(2,4), (3,1), (5,1), (13,1), (53,1), (61,1), (229,1), (2753,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1589 : Check 1589 [(3,1), (5,2), (13,1), (17,1), (23,2), (37,1), (43,1), (457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1590 : Check 1590 [(2,8), (17,1), (29,1), (199,1), (397,1), (641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1591 : Check 1591 [(3,3), (5,1), (7,1), (59,1), (181,1), (227,1), (2797,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1592 : Check 1592 [(2,4), (3,1), (5,1), (53,1), (109,1), (797,1), (5813,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1593 : Check 1593 [(5,1), (11,1), (29,1), (37,1), (43,1), (2537653,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1594 : Check 1594 [(2,8), (3,1), (5,1), (7,1), (19,1), (199,1), (63521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1595 : Check 1595 [(3,3), (59,1), (1597,1), (2544029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1596 : Check 1596 [(2,4), (5,1), (13,1), (17,1), (47,1), (97,1), (101,1), (797,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1597 : Check 1597 [(3,1), (5,1), (11,1), (13,1), (29,1), (41,1), (53,1), (48121,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1598 : Check 1598 [(2,11), (3,1), (5,2), (7,1), (19,1), (319201,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1599 : Check 1599 [(5,1), (1597,1), (1601,1), (511361,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1600 : Check 1600 [(2,4), (3,2), (17,1), (29,2), (47,1), (89,1), (761,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1601 : Check 1601 [(3,1), (5,1), (7,1), (13,1), (41,1), (229,1), (512641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1602 : Check 1602 [(2,11), (5,2), (13,1), (401,1), (24677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1603 : Check 1603 [(3,1), (5,1), (37,2), (107,1), (1601,1), (1877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1604 : Check 1604 [(2,4), (3,2), (5,1), (11,1), (73,1), (89,1), (197,1), (653,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1605 : Check 1605 [(7,1), (97,1), (229,1), (1607,1), (26557,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1606 : Check 1606 [(2,8), (3,1), (5,1), (17,1), (67,1), (401,1), (3793,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1607 : Check 1607 [(3,1), (5,1), (17,1), (107,1), (1609,1), (151909,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1608 : Check 1608 [(2,4), (5,1), (7,1), (11,1), (23,1), (61,1), (73,1), (10597,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1609 : Check 1609 [(3,2), (5,1), (13,1), (179,1), (1607,1), (39829,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1610 : Check 1610 [(2,8), (3,1), (13,1), (31,1), (67,1), (457,1), (709,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1611 : Check 1611 [(5,2), (1609,1), (1613,1), (103813,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1612 : Check 1612 [(2,4), (3,1), (5,1), (7,1), (23,1), (113,1), (269,1), (5749,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1613 : Check 1613 [(3,2), (5,1), (17,1), (19,1), (179,1), (2601773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1614 : Check 1614 [(2,9), (5,4), (13,1), (31,1), (101,1), (521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1615 : Check 1615 [(3,1), (7,2), (11,1), (13,1), (313,1), (641,1), (1613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1616 : Check 1616 [(2,4), (3,1), (5,1), (37,1), (269,1), (809,1), (3529,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1617 : Check 1617 [(5,1), (17,1), (19,1), (41,1), (1619,1), (63773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1618 : Check 1618 [(2,9), (3,4), (5,1), (101,1), (229,1), (1429,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1619 : Check 1619 [(3,1), (5,1), (7,2), (11,1), (29,1), (1621,1), (18077,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1620 : Check 1620 [(2,4), (509,1), (809,1), (811,1), (1289,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1621 : Check 1621 [(3,1), (5,1), (541,1), (1619,1), (525529,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1622 : Check 1622 [(2,8), (3,4), (5,1), (7,1), (13,1), (29,1), (41,1), (617,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1623 : Check 1623 [(5,3), (13,1), (17,1), (89,1), (1621,1), (1741,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1624 : Check 1624 [(2,4), (3,1), (5,1), (17,1), (271,1), (811,1), (7757,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1625 : Check 1625 [(3,1), (61,1), (73,1), (541,1), (593,1), (1627,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1626 : Check 1626 [(2,8), (5,1), (7,1), (11,1), (29,1), (37,1), (157,1), (421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1627 : Check 1627 [(3,2), (5,3), (13,1), (181,1), (2647133,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1628 : Check 1628 [(2,4), (3,1), (5,1), (13,1), (163,1), (271,1), (50969,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1629 : Check 1629 [(5,1), (7,1), (29,1), (233,1), (1627,1), (18301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1630 : Check 1630 [(2,10), (3,1), (11,1), (17,1), (37,1), (332113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1631 : Check 1631 [(3,2), (5,1), (23,1), (71,1), (181,1), (532033,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1632 : Check 1632 [(2,4), (5,1), (19,1), (43,1), (163,1), (665857,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1633 : Check 1633 [(3,1), (5,1), (7,1), (109,1), (233,1), (2666693,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1634 : Check 1634 [(2,10), (3,1), (5,1), (17,1), (409,1), (66749,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1635 : Check 1635 [(13,1), (23,1), (71,1), (1637,1), (205633,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1636 : Check 1636 [(2,4), (3,2), (5,3), (7,1), (13,1), (19,1), (43,1), (53,1), (101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1637 : Check 1637 [(3,1), (5,1), (11,1), (109,1), (149,1), (2679773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1638 : Check 1638 [(2,8), (5,1), (41,1), (409,1), (335381,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1639 : Check 1639 [(3,1), (5,2), (547,1), (1637,1), (107453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1640 : Check 1640 [(2,4), (3,2), (7,1), (13,1), (17,1), (37,1), (821,1), (1069,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1641 : Check 1641 [(5,1), (11,1), (13,1), (17,1), (31,1), (53,1), (149,1), (2437,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1642 : Check 1642 [(2,8), (3,1), (5,1), (41,1), (137,1), (337021,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1643 : Check 1643 [(3,1), (5,1), (7,1), (47,1), (547,1), (2699453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1644 : Check 1644 [(2,4), (5,1), (337,1), (401,1), (821,1), (823,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1645 : Check 1645 [(3,3), (31,1), (53,1), (61,1), (2706029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1646 : Check 1646 [(2,9), (3,1), (5,1), (103,1), (137,1), (67733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1647 : Check 1647 [(5,1), (7,1), (17,1), (47,1), (97,1), (2712613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1648 : Check 1648 [(2,4), (3,1), (5,2), (11,1), (13,1), (29,1), (823,1), (1801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1649 : Check 1649 [(3,3), (5,1), (13,1), (61,1), (127,1), (543841,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1650 : Check 1650 [(2,9), (7,1), (53,1), (59,1), (103,1), (6421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1651 : Check 1651 [(3,1), (5,1), (17,1), (19,1), (29,1), (97,1), (545161,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1652 : Check 1652 [(2,4), (3,1), (5,2), (11,1), (827,1), (682277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1653 : Check 1653 [(5,1), (13,1), (37,1), (127,1), (331,1), (73849,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1654 : Check 1654 [(2,8), (3,2), (5,1), (7,1), (13,1), (23,1), (59,1), (5261,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1655 : Check 1655 [(3,1), (19,1), (29,1), (881,1), (1657,1), (3109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1656 : Check 1656 [(2,4), (5,1), (827,1), (829,1), (137117,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1657 : Check 1657 [(3,1), (5,1), (7,1), (17,1), (79,1), (331,1), (373,1), (433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1658 : Check 1658 [(2,8), (3,2), (5,1), (17,2), (23,1), (29,1), (41,1), (83,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1659 : Check 1659 [(5,1), (11,1), (151,1), (1657,1), (550457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1660 : Check 1660 [(2,4), (3,1), (73,1), (277,1), (829,1), (9437,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1661 : Check 1661 [(3,1), (5,2), (7,1), (13,2), (79,1), (653,1), (1663,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1662 : Check 1662 [(2,12), (5,1), (13,1), (83,1), (449,1), (769,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1663 : Check 1663 [(3,2), (5,1), (11,1), (37,1), (41,1), (151,1), (67453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1664 : Check 1664 [(2,4), (3,1), (5,2), (7,2), (17,1), (277,1), (27689,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1665 : Check 1665 [(113,1), (1663,1), (1667,1), (24533,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1666 : Check 1666 [(2,12), (3,1), (5,1), (13,1), (139,1), (69389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1667 : Check 1667 [(3,2), (5,1), (13,1), (37,1), (181,1), (1181,1), (1669,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1668 : Check 1668 [(2,4), (5,1), (7,2), (17,1), (167,1), (349,1), (1993,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1669 : Check 1669 [(3,1), (5,1), (61,1), (557,1), (1667,1), (9133,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1670 : Check 1670 [(2,8), (3,1), (11,1), (19,1), (89,1), (139,1), (3917,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1671 : Check 1671 [(5,1), (7,1), (157,1), (239,1), (1669,1), (3557,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1672 : Check 1672 [(2,4), (3,3), (5,1), (31,1), (167,1), (701,1), (997,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1673 : Check 1673 [(3,1), (5,2), (67,1), (557,1), (2798933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1674 : Check 1674 [(2,8), (5,1), (11,1), (13,1), (17,1), (19,1), (317,1), (419,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1675 : Check 1675 [(3,1), (7,1), (13,1), (17,1), (43,1), (239,1), (165037,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1676 : Check 1676 [(2,4), (3,3), (5,1), (31,1), (839,1), (140449,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1677 : Check 1677 [(5,2), (23,1), (29,1), (37,1), (67,1), (73,1), (2621,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1678 : Check 1678 [(2,9), (3,1), (5,1), (7,1), (109,1), (419,1), (3229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1679 : Check 1679 [(3,1), (5,1), (13,1), (41,2), (43,1), (563809,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1680 : Check 1680 [(2,4), (13,1), (29,2), (839,1), (54277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1681 : Check 1681 [(3,2), (5,1), (11,1), (17,1), (23,1), (73,1), (353,1), (1601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1682 : Check 1682 [(2,9), (3,1), (5,1), (7,1), (421,1), (353641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1683 : Check 1683 [(5,1), (41,2), (337,1), (577,1), (4909,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1684 : Check 1684 [(2,4), (3,1), (5,1), (29,2), (281,1), (141793,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1685 : Check 1685 [(3,2), (7,1), (11,1), (17,1), (241,1), (773,1), (3673,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1686 : Check 1686 [(2,8), (5,2), (61,1), (211,1), (233,1), (421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1687 : Check 1687 [(3,1), (5,1), (13,1), (29,1), (337,1), (563,1), (7549,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1688 : Check 1688 [(2,4), (3,1), (5,1), (13,2), (281,1), (757,1), (941,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1689 : Check 1689 [(5,2), (7,1), (19,1), (53,1), (89,1), (241,1), (2153,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1690 : Check 1690 [(2,8), (3,2), (37,1), (47,1), (211,1), (9649,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1691 : Check 1691 [(3,1), (5,1), (17,1), (563,1), (1693,1), (33641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1692 : Check 1692 [(2,4), (5,1), (7,1), (11,2), (13,2), (17,1), (42101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1693 : Check 1693 [(3,1), (5,1), (13,1), (19,1), (89,1), (97,1), (113,1), (2273,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1694 : Check 1694 [(2,10), (3,2), (5,1), (47,1), (53,1), (71741,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1695 : Check 1695 [(1693,1), (1697,1), (2873029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1696 : Check 1696 [(2,4), (3,1), (5,1), (7,1), (11,2), (283,1), (143821,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1697 : Check 1697 [(3,1), (5,1), (101,1), (113,1), (1699,1), (28513,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1698 : Check 1698 [(2,10), (5,2), (17,1), (53,1), (73,1), (4937,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1699 : Check 1699 [(3,5), (5,1), (7,1), (41,1), (1697,1), (14081,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1700 : Check 1700 [(2,4), (3,1), (13,1), (23,1), (37,1), (149,1), (283,1), (373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1701 : Check 1701 [(5,1), (13,1), (109,1), (131,1), (1699,1), (5309,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1702 : Check 1702 [(2,8), (3,1), (5,2), (17,1), (71,1), (97,1), (3733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1703 : Check 1703 [(3,5), (5,1), (7,1), (11,1), (31,1), (53,1), (54721,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1704 : Check 1704 [(2,4), (5,1), (23,1), (37,1), (41,1), (853,1), (3541,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1705 : Check 1705 [(3,1), (13,1), (131,1), (569,1), (2907029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1706 : Check 1706 [(2,8), (3,1), (5,1), (7,1), (13,1), (29,1), (61,1), (71,1), (193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1707 : Check 1707 [(5,1), (11,1), (31,1), (137,1), (1709,1), (21269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1708 : Check 1708 [(2,4), (3,2), (5,1), (17,1), (19,1), (853,1), (42901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1709 : Check 1709 [(3,1), (5,1), (17,1), (29,1), (59,1), (569,1), (34361,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1710 : Check 1710 [(2,9), (7,1), (61,1), (107,1), (365513,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1711 : Check 1711 [(3,1), (5,2), (571,1), (1709,1), (117101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1712 : Check 1712 [(2,4), (3,2), (5,1), (19,1), (89,1), (857,1), (8233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1713 : Check 1713 [(5,1), (7,3), (13,1), (29,1), (59,1), (225721,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1714 : Check 1714 [(2,9), (3,1), (5,2), (11,1), (13,1), (37,1), (107,1), (397,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1715 : Check 1715 [(3,1), (17,1), (101,1), (389,1), (571,1), (7561,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1716 : Check 1716 [(2,4), (5,1), (29,1), (857,1), (859,1), (5077,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1717 : Check 1717 [(3,2), (5,1), (7,3), (173,1), (191,1), (17041,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1718 : Check 1718 [(2,8), (3,1), (5,1), (11,1), (13,1), (43,1), (137,1), (2693,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1719 : Check 1719 [(5,1), (13,3), (17,1), (101,1), (269,1), (1721,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1720 : Check 1720 [(2,4), (3,1), (7,1), (41,1), (859,1), (739601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1721 : Check 1721 [(3,2), (5,1), (191,1), (1723,1), (592369,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1722 : Check 1722 [(2,8), (5,1), (43,1), (431,1), (370661,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1723 : Check 1723 [(3,1), (5,2), (23,1), (1721,1), (2968733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1724 : Check 1724 [(2,4), (3,1), (5,1), (7,1), (41,1), (863,1), (148609,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1725 : Check 1725 [(11,1), (17,1), (113,1), (157,1), (1549,1), (1723,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1726 : Check 1726 [(2,11), (3,3), (5,1), (13,1), (17,1), (337,1), (431,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1727 : Check 1727 [(3,1), (5,2), (7,1), (13,1), (19,1), (23,1), (37,1), (149,1), (541,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1728 : Check 1728 [(2,4), (5,1), (173,1), (863,1), (746497,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1729 : Check 1729 [(3,1), (5,1), (11,1), (157,1), (577,1), (597889,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1730 : Check 1730 [(2,11), (3,3), (61,1), (433,1), (6133,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1731 : Check 1731 [(5,1), (7,1), (13,1), (19,1), (1733,1), (599273,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1732 : Check 1732 [(2,4), (3,1), (5,1), (13,1), (17,2), (173,1), (57689,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1733 : Check 1733 [(3,1), (5,1), (73,1), (347,1), (577,1), (41141,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1734 : Check 1734 [(2,8), (5,1), (7,1), (31,1), (433,1), (75169,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1735 : Check 1735 [(3,2), (29,1), (193,1), (1733,1), (103801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1736 : Check 1736 [(2,4), (3,1), (5,2), (11,1), (17,2), (79,1), (30137,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1737 : Check 1737 [(5,1), (37,1), (47,1), (101,1), (347,1), (29873,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1738 : Check 1738 [(2,8), (3,1), (5,1), (7,1), (29,1), (31,1), (377581,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1739 : Check 1739 [(3,2), (5,3), (13,1), (193,1), (1741,1), (1861,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1740 : Check 1740 [(2,4), (11,1), (13,1), (41,1), (67,1), (79,1), (18461,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1741 : Check 1741 [(3,1), (5,1), (7,1), (37,1), (47,1), (83,1), (293,1), (2069,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1742 : Check 1742 [(2,9), (3,1), (5,1), (17,1), (29,1), (53,1), (109,1), (421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1743 : Check 1743 [(5,1), (17,1), (173,1), (349,1), (1033,1), (1741,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1744 : Check 1744 [(2,4), (3,2), (5,1), (13,1), (67,1), (97,1), (152077,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1745 : Check 1745 [(3,1), (7,1), (13,1), (29,1), (41,1), (83,1), (197,1), (1747,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1746 : Check 1746 [(2,9), (5,1), (19,1), (23,1), (109,1), (76213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1747 : Check 1747 [(3,1), (5,1), (11,1), (53,1), (61,1), (349,1), (50033,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1748 : Check 1748 [(2,4), (3,2), (5,3), (7,1), (97,1), (461,1), (1657,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1749 : Check 1749 [(5,1), (17,1), (103,1), (1747,1), (611801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1750 : Check 1750 [(2,8), (3,1), (19,1), (23,1), (73,1), (382813,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1751 : Check 1751 [(3,1), (5,1), (11,1), (37,1), (53,1), (1753,1), (16573,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1752 : Check 1752 [(2,4), (5,3), (7,1), (13,1), (877,1), (59029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1753 : Check 1753 [(3,3), (5,1), (13,1), (17,1), (103,1), (3073013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1754 : Check 1754 [(2,8), (3,1), (5,1), (73,1), (439,1), (76913,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1755 : Check 1755 [(7,1), (251,1), (1753,1), (3080029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1756 : Check 1756 [(2,4), (3,1), (5,1), (53,1), (293,1), (877,1), (2909,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1757 : Check 1757 [(3,3), (5,1), (13,1), (1759,1), (3087053,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1758 : Check 1758 [(2,10), (5,1), (11,1), (13,1), (439,1), (29717,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1759 : Check 1759 [(3,1), (5,1), (7,1), (17,1), (89,1), (251,1), (409,1), (587,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1760 : Check 1760 [(2,4), (3,1), (17,1), (293,1), (881,1), (45553,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1761 : Check 1761 [(5,3), (41,1), (43,1), (1759,1), (24809,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1762 : Check 1762 [(2,10), (3,2), (5,1), (7,2), (11,1), (388081,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1763 : Check 1763 [(3,1), (5,1), (353,1), (587,1), (3108173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1764 : Check 1764 [(2,4), (5,2), (29,2), (37,1), (881,1), (883,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1765 : Check 1765 [(3,1), (13,1), (19,1), (31,1), (41,1), (43,1), (239633,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1766 : Check 1766 [(2,8), (3,2), (5,1), (7,2), (13,1), (17,1), (77969,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1767 : Check 1767 [(5,1), (29,1), (61,1), (257,1), (353,1), (12149,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1768 : Check 1768 [(2,4), (3,1), (5,1), (59,1), (193,1), (883,1), (4049,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1769 : Check 1769 [(3,1), (5,1), (7,1), (11,1), (19,1), (23,1), (31,1), (613,1), (1021,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1770 : Check 1770 [(2,8), (13,1), (17,1), (443,1), (391613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1771 : Check 1771 [(3,2), (5,1), (13,1), (29,1), (61,1), (73,1), (197,1), (661,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1772 : Check 1772 [(2,4), (3,1), (5,1), (59,1), (181,1), (887,1), (4337,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1773 : Check 1773 [(5,2), (7,1), (11,1), (23,1), (71,1), (3143533,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1774 : Check 1774 [(2,9), (3,1), (5,1), (29,1), (37,1), (443,1), (2713,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1775 : Check 1775 [(3,2), (197,1), (293,1), (1777,1), (10753,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1776 : Check 1776 [(2,4), (5,1), (7,1), (17,1), (127,1), (887,1), (9277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1777 : Check 1777 [(3,1), (5,2), (17,1), (71,1), (593,1), (185749,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1778 : Check 1778 [(2,9), (3,1), (5,1), (13,1), (37,1), (89,1), (113,1), (269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1779 : Check 1779 [(5,1), (13,1), (137,1), (577,1), (1097,1), (1777,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1780 : Check 1780 [(2,4), (3,4), (7,1), (11,1), (127,1), (792101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1781 : Check 1781 [(3,1), (5,1), (41,1), (593,1), (1783,1), (15473,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1782 : Check 1782 [(2,8), (5,1), (89,1), (223,1), (277,1), (1433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1783 : Check 1783 [(3,1), (5,1), (7,1), (13,1), (17,1), (137,1), (157,1), (20249,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1784 : Check 1784 [(2,4), (3,4), (5,1), (11,1), (13,1), (19,1), (47,1), (12241,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1785 : Check 1785 [(1783,1), (1787,1), (3186229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1786 : Check 1786 [(2,8), (3,1), (5,2), (41,1), (149,1), (223,1), (389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1787 : Check 1787 [(3,1), (5,1), (7,1), (17,1), (109,1), (1789,1), (29297,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1788 : Check 1788 [(2,4), (5,1), (19,1), (37,1), (47,1), (179,1), (21601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1789 : Check 1789 [(3,2), (5,2), (199,1), (1787,1), (128021,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1790 : Check 1790 [(2,13), (3,1), (7,1), (97,1), (149,1), (4129,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1791 : Check 1791 [(5,1), (11,1), (13,1), (61,1), (163,1), (809,1), (1789,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1792 : Check 1792 [(2,4), (3,1), (5,1), (13,1), (23,1), (179,1), (281,1), (2857,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1793 : Check 1793 [(3,2), (5,1), (17,1), (29,1), (199,1), (359,1), (6521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1794 : Check 1794 [(2,13), (5,1), (7,1), (17,1), (449,1), (4733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1795 : Check 1795 [(3,1), (11,1), (53,1), (163,1), (599,1), (60793,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1796 : Check 1796 [(2,4), (3,1), (5,1), (13,1), (23,1), (29,1), (31,1), (161281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1797 : Check 1797 [(5,1), (7,1), (13,1), (257,1), (359,1), (248401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1798 : Check 1798 [(2,8), (3,2), (5,2), (101,1), (449,1), (4001,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1799 : Check 1799 [(3,1), (5,1), (97,1), (599,1), (1801,1), (6673,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1800 : Check 1800 [(2,4), (17,1), (29,1), (31,1), (53,1), (241,1), (3361,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1801 : Check 1801 [(3,1), (5,1), (7,1), (37,1), (89,1), (197,1), (257,1), (601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1802 : Check 1802 [(2,8), (3,2), (5,2), (11,1), (41,1), (405901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1803 : Check 1803 [(5,1), (19,2), (29,1), (1801,1), (112097,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1804 : Check 1804 [(2,4), (3,1), (5,1), (7,1), (13,1), (17,1), (43,1), (53,1), (12517,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1805 : Check 1805 [(3,1), (13,1), (139,1), (601,1), (3258029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1806 : Check 1806 [(2,9), (5,1), (11,1), (41,1), (73,1), (113,1), (1117,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1807 : Check 1807 [(3,3), (5,1), (19,2), (67,1), (433,1), (7541,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1808 : Check 1808 [(2,4), (3,1), (5,1), (7,1), (43,1), (61,1), (181,1), (13397,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1809 : Check 1809 [(5,1), (13,1), (53,2), (139,1), (233,1), (1811,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1810 : Check 1810 [(2,9), (3,1), (13,1), (17,2), (109,1), (113,1), (151,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1811 : Check 1811 [(3,3), (5,2), (7,2), (17,1), (37,1), (67,1), (7717,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1812 : Check 1812 [(2,4), (5,1), (181,1), (907,1), (820837,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1813 : Check 1813 [(3,1), (5,1), (11,2), (317,1), (1811,1), (10369,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1814 : Check 1814 [(2,8), (3,1), (5,2), (151,1), (227,1), (16453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1815 : Check 1815 [(7,2), (23,1), (37,1), (79,1), (241,1), (13669,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1816 : Check 1816 [(2,4), (3,2), (5,1), (101,1), (907,1), (164893,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1817 : Check 1817 [(3,1), (5,1), (11,2), (13,1), (17,1), (107,1), (229,1), (1109,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1818 : Check 1818 [(2,8), (5,1), (7,1), (13,1), (227,1), (413141,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1819 : Check 1819 [(3,1), (5,1), (23,1), (79,1), (277,1), (607,1), (2389,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1820 : Check 1820 [(2,4), (3,2), (101,1), (911,1), (828101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1821 : Check 1821 [(5,1), (17,1), (107,1), (1823,1), (663209,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1822 : Check 1822 [(2,10), (3,1), (5,1), (7,1), (13,1), (19,1), (29,1), (41,1), (349,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1823 : Check 1823 [(3,1), (5,2), (13,1), (73,1), (607,1), (255641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1824 : Check 1824 [(2,4), (5,1), (11,1), (83,1), (911,1), (166349,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1825 : Check 1825 [(3,2), (7,1), (29,1), (37,1), (1823,1), (90017,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1826 : Check 1826 [(2,10), (3,1), (5,1), (19,1), (457,1), (83357,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1827 : Check 1827 [(5,2), (17,1), (31,1), (41,1), (59,1), (73,1), (4789,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1828 : Check 1828 [(2,4), (3,1), (5,1), (11,1), (17,1), (61,1), (83,1), (157,1), (313,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1829 : Check 1829 [(3,2), (5,1), (7,1), (29,1), (1831,1), (669049,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1830 : Check 1830 [(2,8), (13,2), (229,1), (457,1), (2477,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1831 : Check 1831 [(3,1), (5,1), (13,1), (31,1), (47,1), (59,1), (257,1), (2609,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1832 : Check 1832 [(2,4), (3,1), (5,1), (7,1), (29,1), (61,1), (131,1), (28933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1833 : Check 1833 [(5,1), (367,1), (701,1), (1831,1), (4793,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1834 : Check 1834 [(2,8), (3,3), (5,1), (17,1), (229,1), (84089,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1835 : Check 1835 [(3,1), (11,1), (13,1), (47,1), (167,1), (1321,1), (2549,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1836 : Check 1836 [(2,4), (5,2), (7,1), (13,1), (131,1), (919,1), (2593,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1837 : Check 1837 [(3,1), (5,1), (367,1), (613,1), (953,1), (3541,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1838 : Check 1838 [(2,9), (3,3), (5,1), (17,1), (23,1), (37,1), (101,1), (113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1839 : Check 1839 [(5,2), (7,1), (11,1), (167,1), (263,1), (135277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1840 : Check 1840 [(2,4), (3,1), (307,1), (919,1), (846401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1841 : Check 1841 [(3,1), (5,1), (19,1), (97,1), (613,1), (677857,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1842 : Check 1842 [(2,9), (5,1), (23,1), (461,1), (424121,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1843 : Check 1843 [(3,2), (5,1), (7,1), (13,1), (41,1), (263,1), (261281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1844 : Check 1844 [(2,4), (3,1), (5,1), (13,1), (17,1), (71,1), (73,1), (137,1), (307,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1845 : Check 1845 [(17,1), (19,1), (97,1), (1847,1), (200237,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1846 : Check 1846 [(2,8), (3,1), (5,1), (7,1), (11,1), (461,1), (85193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1847 : Check 1847 [(3,2), (5,1), (41,1), (43,2), (229,1), (14897,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1848 : Check 1848 [(2,4), (5,2), (13,1), (37,1), (53,1), (71,1), (89,1), (181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1849 : Check 1849 [(3,1), (5,1), (13,1), (149,1), (353,1), (617,1), (1847,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1850 : Check 1850 [(2,8), (3,1), (7,1), (11,1), (463,1), (427813,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1851 : Check 1851 [(5,1), (17,1), (29,1), (43,2), (109,1), (23629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1852 : Check 1852 [(2,4), (3,2), (5,2), (37,1), (61,1), (103,1), (14057,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1853 : Check 1853 [(3,1), (5,1), (7,1), (53,1), (617,1), (3433613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1854 : Check 1854 [(2,11), (5,1), (29,1), (463,1), (85933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1855 : Check 1855 [(3,1), (17,1), (109,1), (137,1), (619,1), (25117,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1856 : Check 1856 [(2,4), (3,2), (5,1), (13,1), (103,1), (929,1), (13249,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1857 : Check 1857 [(5,1), (7,1), (11,1), (13,2), (53,1), (3448453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1858 : Check 1858 [(2,11), (3,1), (5,1), (29,1), (31,1), (431521,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1859 : Check 1859 [(3,1), (5,1), (397,1), (619,1), (1741,1), (1861,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1860 : Check 1860 [(2,4), (7,2), (19,1), (929,1), (864901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1861 : Check 1861 [(3,4), (5,2), (11,1), (13,2), (17,1), (23,1), (29,1), (281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1862 : Check 1862 [(2,8), (3,1), (5,1), (13,1), (17,1), (31,1), (37,1), (53,1), (233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1863 : Check 1863 [(5,1), (41,1), (373,1), (1861,1), (84653,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1864 : Check 1864 [(2,4), (3,1), (5,3), (7,2), (19,1), (311,1), (6949,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1865 : Check 1865 [(3,4), (23,1), (1867,1), (3478229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1866 : Check 1866 [(2,8), (5,1), (233,1), (467,1), (87049,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1867 : Check 1867 [(3,1), (5,1), (7,1), (89,1), (373,1), (1613,1), (2161,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1868 : Check 1868 [(2,4), (3,1), (5,1), (11,1), (17,1), (41,1), (311,1), (21277,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1869 : Check 1869 [(5,1), (13,1), (61,1), (881,1), (1867,1), (1871,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1870 : Check 1870 [(2,9), (3,2), (13,1), (467,1), (437113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1871 : Check 1871 [(3,1), (5,1), (7,1), (89,1), (1873,1), (700129,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1872 : Check 1872 [(2,4), (5,1), (11,1), (17,1), (937,1), (876097,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1873 : Check 1873 [(3,1), (5,4), (821,1), (1871,1), (4273,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1874 : Check 1874 [(2,9), (3,2), (5,1), (7,1), (13,1), (67,1), (87797,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1875 : Check 1875 [(13,1), (37,1), (1873,1), (1877,1), (7309,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1876 : Check 1876 [(2,4), (3,1), (5,1), (149,1), (313,1), (937,1), (1181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1877 : Check 1877 [(3,1), (5,4), (1693,1), (1879,1), (2081,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1878 : Check 1878 [(2,8), (5,1), (7,1), (17,1), (47,1), (67,1), (25933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1879 : Check 1879 [(3,2), (5,1), (11,1), (17,1), (19,1), (73,1), (569,1), (1877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1880 : Check 1880 [(2,4), (3,1), (29,1), (313,1), (941,1), (30469,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1881 : Check 1881 [(5,1), (7,1), (269,1), (1879,1), (707633,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1882 : Check 1882 [(2,8), (3,1), (5,1), (13,1), (47,1), (157,1), (34057,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1883 : Check 1883 [(3,2), (5,1), (11,1), (13,1), (19,1), (29,1), (3545693,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1884 : Check 1884 [(2,4), (5,1), (23,1), (41,1), (941,1), (177473,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1885 : Check 1885 [(3,1), (7,1), (17,1), (37,1), (269,1), (3553229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1886 : Check 1886 [(2,10), (3,1), (5,3), (59,1), (157,1), (3557,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1887 : Check 1887 [(5,1), (13,1), (29,1), (97,1), (1889,1), (36709,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1888 : Check 1888 [(2,4), (3,3), (5,1), (7,1), (13,2), (23,1), (41,1), (5273,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1889 : Check 1889 [(3,1), (5,2), (17,1), (31,1), (37,1), (61,1), (142733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1890 : Check 1890 [(2,10), (11,1), (29,1), (43,1), (59,1), (89,1), (173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1891 : Check 1891 [(3,1), (5,1), (113,1), (631,1), (1889,1), (6329,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1892 : Check 1892 [(2,4), (3,3), (5,1), (7,1), (947,1), (894917,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1893 : Check 1893 [(5,1), (31,1), (61,1), (379,1), (853,1), (4201,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1894 : Check 1894 [(2,8), (3,1), (5,1), (11,1), (43,1), (79,1), (89681,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1895 : Check 1895 [(3,1), (7,1), (13,1), (17,1), (271,1), (631,1), (16249,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1896 : Check 1896 [(2,4), (5,1), (13,1), (17,1), (73,1), (97,1), (109,1), (947,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1897 : Check 1897 [(3,2), (5,1), (211,1), (379,1), (3598613,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1898 : Check 1898 [(2,8), (3,1), (5,2), (19,1), (79,1), (450301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1899 : Check 1899 [(5,1), (7,1), (37,1), (101,1), (193,1), (271,1), (1901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1900 : Check 1900 [(2,4), (3,1), (13,1), (73,1), (317,1), (902501,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1901 : Check 1901 [(3,2), (5,1), (11,1), (13,1), (53,1), (173,1), (211,1), (1049,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1902 : Check 1902 [(2,9), (5,2), (7,1), (17,1), (19,1), (452201,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1903 : Check 1903 [(3,1), (5,1), (127,1), (673,1), (1901,1), (5381,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1904 : Check 1904 [(2,4), (3,1), (5,1), (41,1), (317,1), (953,1), (4421,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1905 : Check 1905 [(11,1), (173,1), (1907,1), (3629029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1906 : Check 1906 [(2,9), (3,2), (5,1), (7,1), (17,1), (53,1), (90821,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1907 : Check 1907 [(3,1), (5,1), (23,1), (83,1), (127,1), (557,1), (6529,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1908 : Check 1908 [(2,4), (5,1), (13,1), (191,1), (953,1), (70009,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1909 : Check 1909 [(3,1), (5,1), (7,2), (13,1), (29,1), (41,1), (613,1), (1907,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1910 : Check 1910 [(2,8), (3,2), (53,1), (239,1), (456013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1911 : Check 1911 [(5,2), (23,1), (83,1), (1913,1), (146077,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1912 : Check 1912 [(2,4), (3,1), (5,1), (11,1), (17,1), (29,1), (37,1), (191,1), (1453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1913 : Check 1913 [(3,1), (5,1), (7,2), (13,1), (17,1), (61,1), (383,1), (3529,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1914 : Check 1914 [(2,8), (5,2), (13,1), (239,1), (479,1), (1409,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1915 : Check 1915 [(3,3), (53,1), (71,1), (1913,1), (69193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1916 : Check 1916 [(2,4), (3,1), (5,1), (7,1), (11,1), (29,1), (137,1), (173,1), (1061,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1917 : Check 1917 [(5,1), (19,1), (73,1), (101,1), (383,1), (50341,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1918 : Check 1918 [(2,12), (3,1), (5,1), (479,1), (459841,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1919 : Check 1919 [(3,3), (5,1), (17,1), (29,1), (71,1), (109,1), (113,1), (233,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1920 : Check 1920 [(2,4), (7,1), (31,2), (137,1), (921601,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1921 : Check 1921 [(3,1), (5,1), (13,1), (19,1), (101,1), (641,1), (56773,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1922 : Check 1922 [(2,12), (3,1), (5,1), (13,1), (37,1), (409,1), (1129,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1923 : Check 1923 [(5,2), (7,1), (11,1), (17,1), (113,1), (3697933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1924 : Check 1924 [(2,4), (3,2), (5,1), (31,2), (107,1), (185089,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1925 : Check 1925 [(3,1), (41,1), (47,1), (641,1), (3705629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1926 : Check 1926 [(2,8), (5,1), (13,1), (37,1), (241,1), (92737,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1927 : Check 1927 [(3,1), (5,2), (7,1), (11,1), (13,1), (643,1), (285641,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1928 : Check 1928 [(2,4), (3,2), (5,1), (107,1), (193,1), (313,1), (2969,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1929 : Check 1929 [(5,1), (17,1), (41,1), (47,1), (1931,1), (43777,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1930 : Check 1930 [(2,8), (3,1), (7,1), (17,1), (23,1), (61,1), (241,1), (449,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1931 : Check 1931 [(3,1), (5,1), (643,1), (1933,1), (745753,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1932 : Check 1932 [(2,4), (5,1), (193,1), (967,1), (933157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1933 : Check 1933 [(3,2), (5,1), (43,1), (593,1), (1931,1), (6301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1934 : Check 1934 [(2,9), (3,1), (5,1), (7,1), (11,2), (13,1), (23,1), (7193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1935 : Check 1935 [(13,1), (149,1), (709,1), (1933,1), (5281,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1936 : Check 1936 [(2,4), (3,1), (5,2), (17,1), (19,1), (37,1), (967,1), (1013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1937 : Check 1937 [(3,2), (5,1), (7,1), (43,1), (89,1), (277,1), (42157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1938 : Check 1938 [(2,9), (5,1), (11,2), (29,1), (97,1), (16189,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1939 : Check 1939 [(3,1), (5,2), (13,1), (101,1), (149,1), (647,1), (1489,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1940 : Check 1940 [(2,4), (3,1), (13,1), (17,1), (19,1), (157,1), (461,1), (971,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1941 : Check 1941 [(5,1), (7,1), (29,1), (67,1), (277,1), (753497,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1942 : Check 1942 [(2,8), (3,5), (5,1), (97,1), (197,1), (2393,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1943 : Check 1943 [(3,1), (5,1), (389,1), (509,1), (647,1), (7417,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1944 : Check 1944 [(2,4), (5,1), (7,1), (139,1), (971,1), (188957,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1945 : Check 1945 [(3,1), (11,1), (29,1), (41,1), (59,1), (67,1), (92269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1946 : Check 1946 [(2,8), (3,5), (5,1), (17,1), (487,1), (5569,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1947 : Check 1947 [(5,1), (13,1), (17,2), (389,1), (1009,1), (1949,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1948 : Check 1948 [(2,4), (3,1), (5,2), (7,1), (13,1), (29,1), (139,1), (32713,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1949 : Check 1949 [(3,1), (5,1), (11,1), (37,1), (59,1), (1951,1), (20533,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1950 : Check 1950 [(2,10), (41,1), (61,1), (487,1), (11593,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1951 : Check 1951 [(3,2), (5,1), (7,1), (31,1), (113,1), (1949,1), (6737,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1952 : Check 1952 [(2,4), (3,1), (5,2), (13,1), (73,1), (977,1), (13049,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1953 : Check 1953 [(5,1), (13,1), (17,1), (23,1), (181,1), (1621,1), (1951,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1954 : Check 1954 [(2,10), (3,1), (5,1), (53,1), (61,1), (163,1), (1801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1955 : Check 1955 [(3,2), (7,1), (19,1), (31,1), (103,1), (3822029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1956 : Check 1956 [(2,4), (5,1), (11,1), (89,1), (977,1), (191297,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1957 : Check 1957 [(3,1), (5,1), (17,1), (23,1), (653,1), (3829853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1958 : Check 1958 [(2,8), (3,1), (5,1), (7,2), (163,1), (479221,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1959 : Check 1959 [(5,1), (19,1), (37,1), (53,1), (103,1), (767537,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1960 : Check 1960 [(2,4), (3,2), (11,1), (13,1), (89,1), (109,1), (73877,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1961 : Check 1961 [(3,1), (5,2), (13,1), (151,1), (193,1), (653,1), (797,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1962 : Check 1962 [(2,8), (5,1), (7,2), (491,1), (481181,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1963 : Check 1963 [(3,1), (5,1), (17,1), (37,1), (53,1), (131,1), (226669,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1964 : Check 1964 [(2,4), (3,2), (5,2), (17,1), (109,1), (983,1), (2269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1965 : Check 1965 [(7,1), (13,1), (151,1), (281,1), (401,1), (9629,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1966 : Check 1966 [(2,9), (3,1), (5,1), (13,1), (41,1), (491,1), (7433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1967 : Check 1967 [(3,1), (5,1), (11,1), (29,1), (131,1), (179,1), (133417,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1968 : Check 1968 [(2,4), (5,1), (53,1), (197,1), (983,1), (18269,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1969 : Check 1969 [(3,3), (5,1), (7,1), (73,1), (281,1), (775393,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1970 : Check 1970 [(2,9), (3,1), (17,1), (29,1), (41,1), (485113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1971 : Check 1971 [(5,1), (11,1), (179,1), (1973,1), (776969,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1972 : Check 1972 [(2,4), (3,1), (5,1), (7,1), (47,1), (197,1), (972197,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1973 : Check 1973 [(3,3), (5,2), (13,1), (37,1), (73,1), (79,1), (8093,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1974 : Check 1974 [(2,8), (5,1), (13,1), (17,1), (19,1), (29,1), (61,1), (1597,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1975 : Check 1975 [(3,1), (659,1), (953,1), (1973,1), (4093,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1976 : Check 1976 [(2,4), (3,1), (5,1), (7,1), (23,1), (43,1), (47,1), (195229,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1977 : Check 1977 [(5,2), (29,1), (79,1), (1979,1), (134777,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1978 : Check 1978 [(2,8), (3,2), (5,1), (11,1), (13,1), (19,1), (489061,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1979 : Check 1979 [(3,1), (5,1), (7,1), (13,1), (89,1), (283,1), (659,1), (677,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1980 : Check 1980 [(2,4), (17,1), (23,1), (43,1), (991,1), (57653,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1981 : Check 1981 [(3,1), (5,1), (17,1), (137,1), (337,1), (661,1), (1979,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1982 : Check 1982 [(2,11), (3,2), (5,1), (11,1), (31,1), (491041,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1983 : Check 1983 [(5,1), (7,1), (283,1), (397,1), (1861,1), (2113,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1984 : Check 1984 [(2,4), (3,1), (5,1), (97,1), (331,1), (991,1), (2029,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1985 : Check 1985 [(3,1), (157,1), (661,1), (1987,1), (25097,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1986 : Check 1986 [(2,11), (5,2), (7,1), (13,1), (31,1), (37,1), (41,1), (71,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1987 : Check 1987 [(3,2), (5,1), (13,1), (17,1), (397,1), (3948173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1988 : Check 1988 [(2,4), (3,1), (5,1), (199,1), (269,1), (331,1), (3673,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1989 : Check 1989 [(5,3), (11,1), (181,1), (1987,1), (31649,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1990 : Check 1990 [(2,8), (3,1), (7,1), (71,1), (73,1), (83,1), (6781,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1991 : Check 1991 [(3,2), (5,1), (13,1), (17,1), (41,1), (61,1), (317,1), (1993,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1992 : Check 1992 [(2,4), (5,1), (13,1), (137,1), (199,1), (557,1), (997,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1993 : Check 1993 [(3,1), (5,1), (7,1), (11,1), (19,1), (97,1), (181,1), (40949,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1994 : Check 1994 [(2,8), (3,1), (5,1), (83,1), (499,1), (99401,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1995 : Check 1995 [(829,1), (1993,1), (1997,1), (4801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1996 : Check 1996 [(2,4), (3,3), (5,1), (29,1), (37,1), (997,1), (6869,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1997 : Check 1997 [(3,1), (5,1), (7,1), (17,1), (19,1), (1999,1), (234589,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1998 : Check 1998 [(2,9), (5,3), (17,1), (149,1), (197,1), (499,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c1999 : Check 1999 [(3,1), (5,1), (13,2), (23,1), (29,1), (1997,1), (4729,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2000 : Check 2000 [(2,4), (3,3), (7,1), (11,1), (13,1), (37,1), (101,1), (9901,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2001 : Check 2001 [(5,1), (1999,1), (2003,1), (800801,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2002 : Check 2002 [(2,9), (3,1), (5,3), (167,1), (501001,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2003 : Check 2003 [(3,1), (5,1), (23,1), (29,1), (401,1), (4012013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2004 : Check 2004 [(2,4), (5,1), (7,1), (11,1), (13,1), (17,1), (59,1), (113,1), (1777,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2005 : Check 2005 [(3,2), (13,1), (109,1), (223,1), (2003,1), (2837,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2006 : Check 2006 [(2,8), (3,1), (5,1), (29,1), (167,1), (251,1), (3469,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2007 : Check 2007 [(5,1), (7,2), (41,1), (53,1), (401,1), (76001,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2008 : Check 2008 [(2,4), (3,1), (5,1), (17,1), (59,1), (67,1), (1008017,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2009 : Check 2009 [(3,2), (5,1), (223,1), (2011,1), (807217,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2010 : Check 2010 [(2,8), (37,1), (251,1), (503,1), (13649,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2011 : Check 2011 [(3,1), (5,3), (7,2), (11,1), (41,1), (61,1), (32353,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2012 : Check 2012 [(2,4), (3,1), (5,1), (13,1), (19,1), (53,1), (67,1), (77849,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2013 : Check 2013 [(5,1), (13,1), (31,1), (2011,1), (4052173,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2014 : Check 2014 [(2,10), (3,2), (5,2), (7,1), (17,1), (503,1), (1193,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2015 : Check 2015 [(3,1), (11,1), (17,1), (61,1), (2017,1), (238837,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2016 : Check 2016 [(2,4), (5,1), (19,1), (53,1), (1009,1), (203213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2017 : Check 2017 [(3,1), (5,1), (13,1), (31,1), (349,1), (673,1), (11657,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2018 : Check 2018 [(2,10), (3,2), (5,1), (7,1), (13,1), (101,1), (39157,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2019 : Check 2019 [(5,1), (43,1), (47,1), (2017,1), (815273,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2020 : Check 2020 [(2,4), (3,1), (337,1), (1009,1), (1020101,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2021 : Check 2021 [(3,1), (5,1), (7,1), (17,2), (53,1), (673,1), (15413,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2022 : Check 2022 [(2,8), (5,1), (11,1), (23,1), (101,1), (511061,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2023 : Check 2023 [(3,4), (5,2), (37,1), (43,1), (47,1), (110609,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2024 : Check 2024 [(2,4), (3,1), (5,1), (257,1), (337,1), (797,1), (1013,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2025 : Check 2025 [(7,1), (13,1), (17,2), (29,1), (73,1), (149,1), (2027,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2026 : Check 2026 [(2,8), (3,1), (5,1), (11,1), (13,2), (23,1), (89,1), (1153,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2027 : Check 2027 [(3,4), (5,2), (41,1), (2029,1), (100213,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2028 : Check 2028 [(2,4), (5,1), (7,1), (29,1), (109,1), (1013,1), (9433,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2029 : Check 2029 [(3,1), (5,1), (181,1), (677,1), (2027,1), (4549,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2030 : Check 2030 [(2,9), (3,1), (13,2), (127,1), (373,1), (1381,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2031 : Check 2031 [(5,1), (13,1), (17,1), (19,1), (107,1), (2029,1), (3733,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2032 : Check 2032 [(2,4), (3,2), (5,1), (7,1), (17,1), (29,1), (41,1), (113,1), (1481,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2033 : Check 2033 [(3,1), (5,1), (11,1), (37,1), (521,1), (677,1), (7933,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2034 : Check 2034 [(2,9), (5,1), (127,1), (293,1), (353,1), (509,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2035 : Check 2035 [(3,1), (7,1), (19,1), (29,1), (61,1), (97,1), (107,1), (2341,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2036 : Check 2036 [(2,4), (3,2), (5,2), (113,1), (1019,1), (41453,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2037 : Check 2037 [(5,1), (11,1), (37,1), (2039,1), (4149373,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2038 : Check 2038 [(2,8), (3,1), (5,1), (13,1), (17,1), (509,1), (39937,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2039 : Check 2039 [(3,1), (5,2), (7,1), (13,1), (97,1), (157,1), (166301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2040 : Check 2040 [(2,4), (101,1), (1019,1), (1021,1), (10301,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2041 : Check 2041 [(3,2), (5,1), (227,1), (241,1), (2039,1), (3457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2042 : Check 2042 [(2,8), (3,1), (5,1), (7,1), (17,1), (73,1), (233,1), (2237,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2043 : Check 2043 [(5,1), (13,1), (157,1), (409,1), (4173853,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2044 : Check 2044 [(2,4), (3,1), (5,1), (11,1), (13,1), (31,1), (1021,1), (16069,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2045 : Check 2045 [(3,2), (23,1), (89,1), (227,1), (401,1), (10429,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2046 : Check 2046 [(2,16), (5,1), (7,1), (73,1), (229,1), (457,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2047 : Check 2047 [(3,1), (5,1), (37,1), (269,1), (409,1), (421,1), (683,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
theorem c2048 : Check 2048 [(2,4), (3,1), (5,2), (11,1), (17,1), (31,1), (41,1), (61681,1)] := by
  exact ⟨by norm_num [value], by norm_num [valid], by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_mo_181683_R2.H1 := by
  intro h d hh hmax hd hbound ha hb
  have hh0 : 0 ≤ h := by omega
  lift h to ℕ using hh0 with h heq
  have hlo : 1 ≤ h := by omega
  have hhi : h ≤ 2048 := by omega
  interval_cases h
  · exact DefectCertificate.sound c1 d hd hb ha
  · have dup : d ≤ 21 := by norm_num at hbound; omega
    interval_cases d <;> norm_num at *
  · exact DefectCertificate.sound c3 d hd hb ha
  · exact DefectCertificate.sound c4 d hd hb ha
  · exact DefectCertificate.sound c5 d hd hb ha
  · exact DefectCertificate.sound c6 d hd hb ha
  · exact DefectCertificate.sound c7 d hd hb ha
  · exact DefectCertificate.sound c8 d hd hb ha
  · exact DefectCertificate.sound c9 d hd hb ha
  · exact DefectCertificate.sound c10 d hd hb ha
  · exact DefectCertificate.sound c11 d hd hb ha
  · exact DefectCertificate.sound c12 d hd hb ha
  · exact DefectCertificate.sound c13 d hd hb ha
  · exact DefectCertificate.sound c14 d hd hb ha
  · exact DefectCertificate.sound c15 d hd hb ha
  · exact DefectCertificate.sound c16 d hd hb ha
  · exact DefectCertificate.sound c17 d hd hb ha
  · exact DefectCertificate.sound c18 d hd hb ha
  · exact DefectCertificate.sound c19 d hd hb ha
  · exact DefectCertificate.sound c20 d hd hb ha
  · exact DefectCertificate.sound c21 d hd hb ha
  · exact DefectCertificate.sound c22 d hd hb ha
  · exact DefectCertificate.sound c23 d hd hb ha
  · exact DefectCertificate.sound c24 d hd hb ha
  · exact DefectCertificate.sound c25 d hd hb ha
  · exact DefectCertificate.sound c26 d hd hb ha
  · exact DefectCertificate.sound c27 d hd hb ha
  · exact DefectCertificate.sound c28 d hd hb ha
  · exact DefectCertificate.sound c29 d hd hb ha
  · exact DefectCertificate.sound c30 d hd hb ha
  · exact DefectCertificate.sound c31 d hd hb ha
  · exact DefectCertificate.sound c32 d hd hb ha
  · exact DefectCertificate.sound c33 d hd hb ha
  · exact DefectCertificate.sound c34 d hd hb ha
  · exact DefectCertificate.sound c35 d hd hb ha
  · exact DefectCertificate.sound c36 d hd hb ha
  · exact DefectCertificate.sound c37 d hd hb ha
  · exact DefectCertificate.sound c38 d hd hb ha
  · exact DefectCertificate.sound c39 d hd hb ha
  · exact DefectCertificate.sound c40 d hd hb ha
  · exact DefectCertificate.sound c41 d hd hb ha
  · exact DefectCertificate.sound c42 d hd hb ha
  · exact DefectCertificate.sound c43 d hd hb ha
  · exact DefectCertificate.sound c44 d hd hb ha
  · exact DefectCertificate.sound c45 d hd hb ha
  · exact DefectCertificate.sound c46 d hd hb ha
  · exact DefectCertificate.sound c47 d hd hb ha
  · exact DefectCertificate.sound c48 d hd hb ha
  · exact DefectCertificate.sound c49 d hd hb ha
  · exact DefectCertificate.sound c50 d hd hb ha
  · exact DefectCertificate.sound c51 d hd hb ha
  · exact DefectCertificate.sound c52 d hd hb ha
  · exact DefectCertificate.sound c53 d hd hb ha
  · exact DefectCertificate.sound c54 d hd hb ha
  · exact DefectCertificate.sound c55 d hd hb ha
  · exact DefectCertificate.sound c56 d hd hb ha
  · exact DefectCertificate.sound c57 d hd hb ha
  · exact DefectCertificate.sound c58 d hd hb ha
  · exact DefectCertificate.sound c59 d hd hb ha
  · exact DefectCertificate.sound c60 d hd hb ha
  · exact DefectCertificate.sound c61 d hd hb ha
  · exact DefectCertificate.sound c62 d hd hb ha
  · exact DefectCertificate.sound c63 d hd hb ha
  · exact DefectCertificate.sound c64 d hd hb ha
  · exact DefectCertificate.sound c65 d hd hb ha
  · exact DefectCertificate.sound c66 d hd hb ha
  · exact DefectCertificate.sound c67 d hd hb ha
  · exact DefectCertificate.sound c68 d hd hb ha
  · exact DefectCertificate.sound c69 d hd hb ha
  · exact DefectCertificate.sound c70 d hd hb ha
  · exact DefectCertificate.sound c71 d hd hb ha
  · exact DefectCertificate.sound c72 d hd hb ha
  · exact DefectCertificate.sound c73 d hd hb ha
  · exact DefectCertificate.sound c74 d hd hb ha
  · exact DefectCertificate.sound c75 d hd hb ha
  · exact DefectCertificate.sound c76 d hd hb ha
  · exact DefectCertificate.sound c77 d hd hb ha
  · exact DefectCertificate.sound c78 d hd hb ha
  · exact DefectCertificate.sound c79 d hd hb ha
  · exact DefectCertificate.sound c80 d hd hb ha
  · exact DefectCertificate.sound c81 d hd hb ha
  · exact DefectCertificate.sound c82 d hd hb ha
  · exact DefectCertificate.sound c83 d hd hb ha
  · exact DefectCertificate.sound c84 d hd hb ha
  · exact DefectCertificate.sound c85 d hd hb ha
  · exact DefectCertificate.sound c86 d hd hb ha
  · exact DefectCertificate.sound c87 d hd hb ha
  · exact DefectCertificate.sound c88 d hd hb ha
  · exact DefectCertificate.sound c89 d hd hb ha
  · exact DefectCertificate.sound c90 d hd hb ha
  · exact DefectCertificate.sound c91 d hd hb ha
  · exact DefectCertificate.sound c92 d hd hb ha
  · exact DefectCertificate.sound c93 d hd hb ha
  · exact DefectCertificate.sound c94 d hd hb ha
  · exact DefectCertificate.sound c95 d hd hb ha
  · exact DefectCertificate.sound c96 d hd hb ha
  · exact DefectCertificate.sound c97 d hd hb ha
  · exact DefectCertificate.sound c98 d hd hb ha
  · exact DefectCertificate.sound c99 d hd hb ha
  · exact DefectCertificate.sound c100 d hd hb ha
  · exact DefectCertificate.sound c101 d hd hb ha
  · exact DefectCertificate.sound c102 d hd hb ha
  · exact DefectCertificate.sound c103 d hd hb ha
  · exact DefectCertificate.sound c104 d hd hb ha
  · exact DefectCertificate.sound c105 d hd hb ha
  · exact DefectCertificate.sound c106 d hd hb ha
  · exact DefectCertificate.sound c107 d hd hb ha
  · exact DefectCertificate.sound c108 d hd hb ha
  · exact DefectCertificate.sound c109 d hd hb ha
  · exact DefectCertificate.sound c110 d hd hb ha
  · exact DefectCertificate.sound c111 d hd hb ha
  · exact DefectCertificate.sound c112 d hd hb ha
  · exact DefectCertificate.sound c113 d hd hb ha
  · exact DefectCertificate.sound c114 d hd hb ha
  · exact DefectCertificate.sound c115 d hd hb ha
  · exact DefectCertificate.sound c116 d hd hb ha
  · exact DefectCertificate.sound c117 d hd hb ha
  · exact DefectCertificate.sound c118 d hd hb ha
  · exact DefectCertificate.sound c119 d hd hb ha
  · exact DefectCertificate.sound c120 d hd hb ha
  · exact DefectCertificate.sound c121 d hd hb ha
  · exact DefectCertificate.sound c122 d hd hb ha
  · exact DefectCertificate.sound c123 d hd hb ha
  · exact DefectCertificate.sound c124 d hd hb ha
  · exact DefectCertificate.sound c125 d hd hb ha
  · exact DefectCertificate.sound c126 d hd hb ha
  · exact DefectCertificate.sound c127 d hd hb ha
  · exact DefectCertificate.sound c128 d hd hb ha
  · exact DefectCertificate.sound c129 d hd hb ha
  · exact DefectCertificate.sound c130 d hd hb ha
  · exact DefectCertificate.sound c131 d hd hb ha
  · exact DefectCertificate.sound c132 d hd hb ha
  · exact DefectCertificate.sound c133 d hd hb ha
  · exact DefectCertificate.sound c134 d hd hb ha
  · exact DefectCertificate.sound c135 d hd hb ha
  · exact DefectCertificate.sound c136 d hd hb ha
  · exact DefectCertificate.sound c137 d hd hb ha
  · exact DefectCertificate.sound c138 d hd hb ha
  · exact DefectCertificate.sound c139 d hd hb ha
  · exact DefectCertificate.sound c140 d hd hb ha
  · exact DefectCertificate.sound c141 d hd hb ha
  · exact DefectCertificate.sound c142 d hd hb ha
  · exact DefectCertificate.sound c143 d hd hb ha
  · exact DefectCertificate.sound c144 d hd hb ha
  · exact DefectCertificate.sound c145 d hd hb ha
  · exact DefectCertificate.sound c146 d hd hb ha
  · exact DefectCertificate.sound c147 d hd hb ha
  · exact DefectCertificate.sound c148 d hd hb ha
  · exact DefectCertificate.sound c149 d hd hb ha
  · exact DefectCertificate.sound c150 d hd hb ha
  · exact DefectCertificate.sound c151 d hd hb ha
  · exact DefectCertificate.sound c152 d hd hb ha
  · exact DefectCertificate.sound c153 d hd hb ha
  · exact DefectCertificate.sound c154 d hd hb ha
  · exact DefectCertificate.sound c155 d hd hb ha
  · exact DefectCertificate.sound c156 d hd hb ha
  · exact DefectCertificate.sound c157 d hd hb ha
  · exact DefectCertificate.sound c158 d hd hb ha
  · exact DefectCertificate.sound c159 d hd hb ha
  · exact DefectCertificate.sound c160 d hd hb ha
  · exact DefectCertificate.sound c161 d hd hb ha
  · exact DefectCertificate.sound c162 d hd hb ha
  · exact DefectCertificate.sound c163 d hd hb ha
  · exact DefectCertificate.sound c164 d hd hb ha
  · exact DefectCertificate.sound c165 d hd hb ha
  · exact DefectCertificate.sound c166 d hd hb ha
  · exact DefectCertificate.sound c167 d hd hb ha
  · exact DefectCertificate.sound c168 d hd hb ha
  · exact DefectCertificate.sound c169 d hd hb ha
  · exact DefectCertificate.sound c170 d hd hb ha
  · exact DefectCertificate.sound c171 d hd hb ha
  · exact DefectCertificate.sound c172 d hd hb ha
  · exact DefectCertificate.sound c173 d hd hb ha
  · exact DefectCertificate.sound c174 d hd hb ha
  · exact DefectCertificate.sound c175 d hd hb ha
  · exact DefectCertificate.sound c176 d hd hb ha
  · exact DefectCertificate.sound c177 d hd hb ha
  · exact DefectCertificate.sound c178 d hd hb ha
  · exact DefectCertificate.sound c179 d hd hb ha
  · exact DefectCertificate.sound c180 d hd hb ha
  · exact DefectCertificate.sound c181 d hd hb ha
  · exact DefectCertificate.sound c182 d hd hb ha
  · exact DefectCertificate.sound c183 d hd hb ha
  · exact DefectCertificate.sound c184 d hd hb ha
  · exact DefectCertificate.sound c185 d hd hb ha
  · exact DefectCertificate.sound c186 d hd hb ha
  · exact DefectCertificate.sound c187 d hd hb ha
  · exact DefectCertificate.sound c188 d hd hb ha
  · exact DefectCertificate.sound c189 d hd hb ha
  · exact DefectCertificate.sound c190 d hd hb ha
  · exact DefectCertificate.sound c191 d hd hb ha
  · exact DefectCertificate.sound c192 d hd hb ha
  · exact DefectCertificate.sound c193 d hd hb ha
  · exact DefectCertificate.sound c194 d hd hb ha
  · exact DefectCertificate.sound c195 d hd hb ha
  · exact DefectCertificate.sound c196 d hd hb ha
  · exact DefectCertificate.sound c197 d hd hb ha
  · exact DefectCertificate.sound c198 d hd hb ha
  · exact DefectCertificate.sound c199 d hd hb ha
  · exact DefectCertificate.sound c200 d hd hb ha
  · exact DefectCertificate.sound c201 d hd hb ha
  · exact DefectCertificate.sound c202 d hd hb ha
  · exact DefectCertificate.sound c203 d hd hb ha
  · exact DefectCertificate.sound c204 d hd hb ha
  · exact DefectCertificate.sound c205 d hd hb ha
  · exact DefectCertificate.sound c206 d hd hb ha
  · exact DefectCertificate.sound c207 d hd hb ha
  · exact DefectCertificate.sound c208 d hd hb ha
  · exact DefectCertificate.sound c209 d hd hb ha
  · exact DefectCertificate.sound c210 d hd hb ha
  · exact DefectCertificate.sound c211 d hd hb ha
  · exact DefectCertificate.sound c212 d hd hb ha
  · exact DefectCertificate.sound c213 d hd hb ha
  · exact DefectCertificate.sound c214 d hd hb ha
  · exact DefectCertificate.sound c215 d hd hb ha
  · exact DefectCertificate.sound c216 d hd hb ha
  · exact DefectCertificate.sound c217 d hd hb ha
  · exact DefectCertificate.sound c218 d hd hb ha
  · exact DefectCertificate.sound c219 d hd hb ha
  · exact DefectCertificate.sound c220 d hd hb ha
  · exact DefectCertificate.sound c221 d hd hb ha
  · exact DefectCertificate.sound c222 d hd hb ha
  · exact DefectCertificate.sound c223 d hd hb ha
  · exact DefectCertificate.sound c224 d hd hb ha
  · exact DefectCertificate.sound c225 d hd hb ha
  · exact DefectCertificate.sound c226 d hd hb ha
  · exact DefectCertificate.sound c227 d hd hb ha
  · exact DefectCertificate.sound c228 d hd hb ha
  · exact DefectCertificate.sound c229 d hd hb ha
  · exact DefectCertificate.sound c230 d hd hb ha
  · exact DefectCertificate.sound c231 d hd hb ha
  · exact DefectCertificate.sound c232 d hd hb ha
  · exact DefectCertificate.sound c233 d hd hb ha
  · exact DefectCertificate.sound c234 d hd hb ha
  · exact DefectCertificate.sound c235 d hd hb ha
  · exact DefectCertificate.sound c236 d hd hb ha
  · exact DefectCertificate.sound c237 d hd hb ha
  · exact DefectCertificate.sound c238 d hd hb ha
  · exact DefectCertificate.sound c239 d hd hb ha
  · exact DefectCertificate.sound c240 d hd hb ha
  · exact DefectCertificate.sound c241 d hd hb ha
  · exact DefectCertificate.sound c242 d hd hb ha
  · exact DefectCertificate.sound c243 d hd hb ha
  · exact DefectCertificate.sound c244 d hd hb ha
  · exact DefectCertificate.sound c245 d hd hb ha
  · exact DefectCertificate.sound c246 d hd hb ha
  · exact DefectCertificate.sound c247 d hd hb ha
  · exact DefectCertificate.sound c248 d hd hb ha
  · exact DefectCertificate.sound c249 d hd hb ha
  · exact DefectCertificate.sound c250 d hd hb ha
  · exact DefectCertificate.sound c251 d hd hb ha
  · exact DefectCertificate.sound c252 d hd hb ha
  · exact DefectCertificate.sound c253 d hd hb ha
  · exact DefectCertificate.sound c254 d hd hb ha
  · exact DefectCertificate.sound c255 d hd hb ha
  · exact DefectCertificate.sound c256 d hd hb ha
  · exact DefectCertificate.sound c257 d hd hb ha
  · exact DefectCertificate.sound c258 d hd hb ha
  · exact DefectCertificate.sound c259 d hd hb ha
  · exact DefectCertificate.sound c260 d hd hb ha
  · exact DefectCertificate.sound c261 d hd hb ha
  · exact DefectCertificate.sound c262 d hd hb ha
  · exact DefectCertificate.sound c263 d hd hb ha
  · exact DefectCertificate.sound c264 d hd hb ha
  · exact DefectCertificate.sound c265 d hd hb ha
  · exact DefectCertificate.sound c266 d hd hb ha
  · exact DefectCertificate.sound c267 d hd hb ha
  · exact DefectCertificate.sound c268 d hd hb ha
  · exact DefectCertificate.sound c269 d hd hb ha
  · exact DefectCertificate.sound c270 d hd hb ha
  · exact DefectCertificate.sound c271 d hd hb ha
  · exact DefectCertificate.sound c272 d hd hb ha
  · exact DefectCertificate.sound c273 d hd hb ha
  · exact DefectCertificate.sound c274 d hd hb ha
  · exact DefectCertificate.sound c275 d hd hb ha
  · exact DefectCertificate.sound c276 d hd hb ha
  · exact DefectCertificate.sound c277 d hd hb ha
  · exact DefectCertificate.sound c278 d hd hb ha
  · exact DefectCertificate.sound c279 d hd hb ha
  · exact DefectCertificate.sound c280 d hd hb ha
  · exact DefectCertificate.sound c281 d hd hb ha
  · exact DefectCertificate.sound c282 d hd hb ha
  · exact DefectCertificate.sound c283 d hd hb ha
  · exact DefectCertificate.sound c284 d hd hb ha
  · exact DefectCertificate.sound c285 d hd hb ha
  · exact DefectCertificate.sound c286 d hd hb ha
  · exact DefectCertificate.sound c287 d hd hb ha
  · exact DefectCertificate.sound c288 d hd hb ha
  · exact DefectCertificate.sound c289 d hd hb ha
  · exact DefectCertificate.sound c290 d hd hb ha
  · exact DefectCertificate.sound c291 d hd hb ha
  · exact DefectCertificate.sound c292 d hd hb ha
  · exact DefectCertificate.sound c293 d hd hb ha
  · exact DefectCertificate.sound c294 d hd hb ha
  · exact DefectCertificate.sound c295 d hd hb ha
  · exact DefectCertificate.sound c296 d hd hb ha
  · exact DefectCertificate.sound c297 d hd hb ha
  · exact DefectCertificate.sound c298 d hd hb ha
  · exact DefectCertificate.sound c299 d hd hb ha
  · exact DefectCertificate.sound c300 d hd hb ha
  · exact DefectCertificate.sound c301 d hd hb ha
  · exact DefectCertificate.sound c302 d hd hb ha
  · exact DefectCertificate.sound c303 d hd hb ha
  · exact DefectCertificate.sound c304 d hd hb ha
  · exact DefectCertificate.sound c305 d hd hb ha
  · exact DefectCertificate.sound c306 d hd hb ha
  · exact DefectCertificate.sound c307 d hd hb ha
  · exact DefectCertificate.sound c308 d hd hb ha
  · exact DefectCertificate.sound c309 d hd hb ha
  · exact DefectCertificate.sound c310 d hd hb ha
  · exact DefectCertificate.sound c311 d hd hb ha
  · exact DefectCertificate.sound c312 d hd hb ha
  · exact DefectCertificate.sound c313 d hd hb ha
  · exact DefectCertificate.sound c314 d hd hb ha
  · exact DefectCertificate.sound c315 d hd hb ha
  · exact DefectCertificate.sound c316 d hd hb ha
  · exact DefectCertificate.sound c317 d hd hb ha
  · exact DefectCertificate.sound c318 d hd hb ha
  · exact DefectCertificate.sound c319 d hd hb ha
  · exact DefectCertificate.sound c320 d hd hb ha
  · exact DefectCertificate.sound c321 d hd hb ha
  · exact DefectCertificate.sound c322 d hd hb ha
  · exact DefectCertificate.sound c323 d hd hb ha
  · exact DefectCertificate.sound c324 d hd hb ha
  · exact DefectCertificate.sound c325 d hd hb ha
  · exact DefectCertificate.sound c326 d hd hb ha
  · exact DefectCertificate.sound c327 d hd hb ha
  · exact DefectCertificate.sound c328 d hd hb ha
  · exact DefectCertificate.sound c329 d hd hb ha
  · exact DefectCertificate.sound c330 d hd hb ha
  · exact DefectCertificate.sound c331 d hd hb ha
  · exact DefectCertificate.sound c332 d hd hb ha
  · exact DefectCertificate.sound c333 d hd hb ha
  · exact DefectCertificate.sound c334 d hd hb ha
  · exact DefectCertificate.sound c335 d hd hb ha
  · exact DefectCertificate.sound c336 d hd hb ha
  · exact DefectCertificate.sound c337 d hd hb ha
  · exact DefectCertificate.sound c338 d hd hb ha
  · exact DefectCertificate.sound c339 d hd hb ha
  · exact DefectCertificate.sound c340 d hd hb ha
  · exact DefectCertificate.sound c341 d hd hb ha
  · exact DefectCertificate.sound c342 d hd hb ha
  · exact DefectCertificate.sound c343 d hd hb ha
  · exact DefectCertificate.sound c344 d hd hb ha
  · exact DefectCertificate.sound c345 d hd hb ha
  · exact DefectCertificate.sound c346 d hd hb ha
  · exact DefectCertificate.sound c347 d hd hb ha
  · exact DefectCertificate.sound c348 d hd hb ha
  · exact DefectCertificate.sound c349 d hd hb ha
  · exact DefectCertificate.sound c350 d hd hb ha
  · exact DefectCertificate.sound c351 d hd hb ha
  · exact DefectCertificate.sound c352 d hd hb ha
  · exact DefectCertificate.sound c353 d hd hb ha
  · exact DefectCertificate.sound c354 d hd hb ha
  · exact DefectCertificate.sound c355 d hd hb ha
  · exact DefectCertificate.sound c356 d hd hb ha
  · exact DefectCertificate.sound c357 d hd hb ha
  · exact DefectCertificate.sound c358 d hd hb ha
  · exact DefectCertificate.sound c359 d hd hb ha
  · exact DefectCertificate.sound c360 d hd hb ha
  · exact DefectCertificate.sound c361 d hd hb ha
  · exact DefectCertificate.sound c362 d hd hb ha
  · exact DefectCertificate.sound c363 d hd hb ha
  · exact DefectCertificate.sound c364 d hd hb ha
  · exact DefectCertificate.sound c365 d hd hb ha
  · exact DefectCertificate.sound c366 d hd hb ha
  · exact DefectCertificate.sound c367 d hd hb ha
  · exact DefectCertificate.sound c368 d hd hb ha
  · exact DefectCertificate.sound c369 d hd hb ha
  · exact DefectCertificate.sound c370 d hd hb ha
  · exact DefectCertificate.sound c371 d hd hb ha
  · exact DefectCertificate.sound c372 d hd hb ha
  · exact DefectCertificate.sound c373 d hd hb ha
  · exact DefectCertificate.sound c374 d hd hb ha
  · exact DefectCertificate.sound c375 d hd hb ha
  · exact DefectCertificate.sound c376 d hd hb ha
  · exact DefectCertificate.sound c377 d hd hb ha
  · exact DefectCertificate.sound c378 d hd hb ha
  · exact DefectCertificate.sound c379 d hd hb ha
  · exact DefectCertificate.sound c380 d hd hb ha
  · exact DefectCertificate.sound c381 d hd hb ha
  · exact DefectCertificate.sound c382 d hd hb ha
  · exact DefectCertificate.sound c383 d hd hb ha
  · exact DefectCertificate.sound c384 d hd hb ha
  · exact DefectCertificate.sound c385 d hd hb ha
  · exact DefectCertificate.sound c386 d hd hb ha
  · exact DefectCertificate.sound c387 d hd hb ha
  · exact DefectCertificate.sound c388 d hd hb ha
  · exact DefectCertificate.sound c389 d hd hb ha
  · exact DefectCertificate.sound c390 d hd hb ha
  · exact DefectCertificate.sound c391 d hd hb ha
  · exact DefectCertificate.sound c392 d hd hb ha
  · exact DefectCertificate.sound c393 d hd hb ha
  · exact DefectCertificate.sound c394 d hd hb ha
  · exact DefectCertificate.sound c395 d hd hb ha
  · exact DefectCertificate.sound c396 d hd hb ha
  · exact DefectCertificate.sound c397 d hd hb ha
  · exact DefectCertificate.sound c398 d hd hb ha
  · exact DefectCertificate.sound c399 d hd hb ha
  · exact DefectCertificate.sound c400 d hd hb ha
  · exact DefectCertificate.sound c401 d hd hb ha
  · exact DefectCertificate.sound c402 d hd hb ha
  · exact DefectCertificate.sound c403 d hd hb ha
  · exact DefectCertificate.sound c404 d hd hb ha
  · exact DefectCertificate.sound c405 d hd hb ha
  · exact DefectCertificate.sound c406 d hd hb ha
  · exact DefectCertificate.sound c407 d hd hb ha
  · exact DefectCertificate.sound c408 d hd hb ha
  · exact DefectCertificate.sound c409 d hd hb ha
  · exact DefectCertificate.sound c410 d hd hb ha
  · exact DefectCertificate.sound c411 d hd hb ha
  · exact DefectCertificate.sound c412 d hd hb ha
  · exact DefectCertificate.sound c413 d hd hb ha
  · exact DefectCertificate.sound c414 d hd hb ha
  · exact DefectCertificate.sound c415 d hd hb ha
  · exact DefectCertificate.sound c416 d hd hb ha
  · exact DefectCertificate.sound c417 d hd hb ha
  · exact DefectCertificate.sound c418 d hd hb ha
  · exact DefectCertificate.sound c419 d hd hb ha
  · exact DefectCertificate.sound c420 d hd hb ha
  · exact DefectCertificate.sound c421 d hd hb ha
  · exact DefectCertificate.sound c422 d hd hb ha
  · exact DefectCertificate.sound c423 d hd hb ha
  · exact DefectCertificate.sound c424 d hd hb ha
  · exact DefectCertificate.sound c425 d hd hb ha
  · exact DefectCertificate.sound c426 d hd hb ha
  · exact DefectCertificate.sound c427 d hd hb ha
  · exact DefectCertificate.sound c428 d hd hb ha
  · exact DefectCertificate.sound c429 d hd hb ha
  · exact DefectCertificate.sound c430 d hd hb ha
  · exact DefectCertificate.sound c431 d hd hb ha
  · exact DefectCertificate.sound c432 d hd hb ha
  · exact DefectCertificate.sound c433 d hd hb ha
  · exact DefectCertificate.sound c434 d hd hb ha
  · exact DefectCertificate.sound c435 d hd hb ha
  · exact DefectCertificate.sound c436 d hd hb ha
  · exact DefectCertificate.sound c437 d hd hb ha
  · exact DefectCertificate.sound c438 d hd hb ha
  · exact DefectCertificate.sound c439 d hd hb ha
  · exact DefectCertificate.sound c440 d hd hb ha
  · exact DefectCertificate.sound c441 d hd hb ha
  · exact DefectCertificate.sound c442 d hd hb ha
  · exact DefectCertificate.sound c443 d hd hb ha
  · exact DefectCertificate.sound c444 d hd hb ha
  · exact DefectCertificate.sound c445 d hd hb ha
  · exact DefectCertificate.sound c446 d hd hb ha
  · exact DefectCertificate.sound c447 d hd hb ha
  · exact DefectCertificate.sound c448 d hd hb ha
  · exact DefectCertificate.sound c449 d hd hb ha
  · exact DefectCertificate.sound c450 d hd hb ha
  · exact DefectCertificate.sound c451 d hd hb ha
  · exact DefectCertificate.sound c452 d hd hb ha
  · exact DefectCertificate.sound c453 d hd hb ha
  · exact DefectCertificate.sound c454 d hd hb ha
  · exact DefectCertificate.sound c455 d hd hb ha
  · exact DefectCertificate.sound c456 d hd hb ha
  · exact DefectCertificate.sound c457 d hd hb ha
  · exact DefectCertificate.sound c458 d hd hb ha
  · exact DefectCertificate.sound c459 d hd hb ha
  · exact DefectCertificate.sound c460 d hd hb ha
  · exact DefectCertificate.sound c461 d hd hb ha
  · exact DefectCertificate.sound c462 d hd hb ha
  · exact DefectCertificate.sound c463 d hd hb ha
  · exact DefectCertificate.sound c464 d hd hb ha
  · exact DefectCertificate.sound c465 d hd hb ha
  · exact DefectCertificate.sound c466 d hd hb ha
  · exact DefectCertificate.sound c467 d hd hb ha
  · exact DefectCertificate.sound c468 d hd hb ha
  · exact DefectCertificate.sound c469 d hd hb ha
  · exact DefectCertificate.sound c470 d hd hb ha
  · exact DefectCertificate.sound c471 d hd hb ha
  · exact DefectCertificate.sound c472 d hd hb ha
  · exact DefectCertificate.sound c473 d hd hb ha
  · exact DefectCertificate.sound c474 d hd hb ha
  · exact DefectCertificate.sound c475 d hd hb ha
  · exact DefectCertificate.sound c476 d hd hb ha
  · exact DefectCertificate.sound c477 d hd hb ha
  · exact DefectCertificate.sound c478 d hd hb ha
  · exact DefectCertificate.sound c479 d hd hb ha
  · exact DefectCertificate.sound c480 d hd hb ha
  · exact DefectCertificate.sound c481 d hd hb ha
  · exact DefectCertificate.sound c482 d hd hb ha
  · exact DefectCertificate.sound c483 d hd hb ha
  · exact DefectCertificate.sound c484 d hd hb ha
  · exact DefectCertificate.sound c485 d hd hb ha
  · exact DefectCertificate.sound c486 d hd hb ha
  · exact DefectCertificate.sound c487 d hd hb ha
  · exact DefectCertificate.sound c488 d hd hb ha
  · exact DefectCertificate.sound c489 d hd hb ha
  · exact DefectCertificate.sound c490 d hd hb ha
  · exact DefectCertificate.sound c491 d hd hb ha
  · exact DefectCertificate.sound c492 d hd hb ha
  · exact DefectCertificate.sound c493 d hd hb ha
  · exact DefectCertificate.sound c494 d hd hb ha
  · exact DefectCertificate.sound c495 d hd hb ha
  · exact DefectCertificate.sound c496 d hd hb ha
  · exact DefectCertificate.sound c497 d hd hb ha
  · exact DefectCertificate.sound c498 d hd hb ha
  · exact DefectCertificate.sound c499 d hd hb ha
  · exact DefectCertificate.sound c500 d hd hb ha
  · exact DefectCertificate.sound c501 d hd hb ha
  · exact DefectCertificate.sound c502 d hd hb ha
  · exact DefectCertificate.sound c503 d hd hb ha
  · exact DefectCertificate.sound c504 d hd hb ha
  · exact DefectCertificate.sound c505 d hd hb ha
  · exact DefectCertificate.sound c506 d hd hb ha
  · exact DefectCertificate.sound c507 d hd hb ha
  · exact DefectCertificate.sound c508 d hd hb ha
  · exact DefectCertificate.sound c509 d hd hb ha
  · exact DefectCertificate.sound c510 d hd hb ha
  · exact DefectCertificate.sound c511 d hd hb ha
  · exact DefectCertificate.sound c512 d hd hb ha
  · exact DefectCertificate.sound c513 d hd hb ha
  · exact DefectCertificate.sound c514 d hd hb ha
  · exact DefectCertificate.sound c515 d hd hb ha
  · exact DefectCertificate.sound c516 d hd hb ha
  · exact DefectCertificate.sound c517 d hd hb ha
  · exact DefectCertificate.sound c518 d hd hb ha
  · exact DefectCertificate.sound c519 d hd hb ha
  · exact DefectCertificate.sound c520 d hd hb ha
  · exact DefectCertificate.sound c521 d hd hb ha
  · exact DefectCertificate.sound c522 d hd hb ha
  · exact DefectCertificate.sound c523 d hd hb ha
  · exact DefectCertificate.sound c524 d hd hb ha
  · exact DefectCertificate.sound c525 d hd hb ha
  · exact DefectCertificate.sound c526 d hd hb ha
  · exact DefectCertificate.sound c527 d hd hb ha
  · exact DefectCertificate.sound c528 d hd hb ha
  · exact DefectCertificate.sound c529 d hd hb ha
  · exact DefectCertificate.sound c530 d hd hb ha
  · exact DefectCertificate.sound c531 d hd hb ha
  · exact DefectCertificate.sound c532 d hd hb ha
  · exact DefectCertificate.sound c533 d hd hb ha
  · exact DefectCertificate.sound c534 d hd hb ha
  · exact DefectCertificate.sound c535 d hd hb ha
  · exact DefectCertificate.sound c536 d hd hb ha
  · exact DefectCertificate.sound c537 d hd hb ha
  · exact DefectCertificate.sound c538 d hd hb ha
  · exact DefectCertificate.sound c539 d hd hb ha
  · exact DefectCertificate.sound c540 d hd hb ha
  · exact DefectCertificate.sound c541 d hd hb ha
  · exact DefectCertificate.sound c542 d hd hb ha
  · exact DefectCertificate.sound c543 d hd hb ha
  · exact DefectCertificate.sound c544 d hd hb ha
  · exact DefectCertificate.sound c545 d hd hb ha
  · exact DefectCertificate.sound c546 d hd hb ha
  · exact DefectCertificate.sound c547 d hd hb ha
  · exact DefectCertificate.sound c548 d hd hb ha
  · exact DefectCertificate.sound c549 d hd hb ha
  · exact DefectCertificate.sound c550 d hd hb ha
  · exact DefectCertificate.sound c551 d hd hb ha
  · exact DefectCertificate.sound c552 d hd hb ha
  · exact DefectCertificate.sound c553 d hd hb ha
  · exact DefectCertificate.sound c554 d hd hb ha
  · exact DefectCertificate.sound c555 d hd hb ha
  · exact DefectCertificate.sound c556 d hd hb ha
  · exact DefectCertificate.sound c557 d hd hb ha
  · exact DefectCertificate.sound c558 d hd hb ha
  · exact DefectCertificate.sound c559 d hd hb ha
  · exact DefectCertificate.sound c560 d hd hb ha
  · exact DefectCertificate.sound c561 d hd hb ha
  · exact DefectCertificate.sound c562 d hd hb ha
  · exact DefectCertificate.sound c563 d hd hb ha
  · exact DefectCertificate.sound c564 d hd hb ha
  · exact DefectCertificate.sound c565 d hd hb ha
  · exact DefectCertificate.sound c566 d hd hb ha
  · exact DefectCertificate.sound c567 d hd hb ha
  · exact DefectCertificate.sound c568 d hd hb ha
  · exact DefectCertificate.sound c569 d hd hb ha
  · exact DefectCertificate.sound c570 d hd hb ha
  · exact DefectCertificate.sound c571 d hd hb ha
  · exact DefectCertificate.sound c572 d hd hb ha
  · exact DefectCertificate.sound c573 d hd hb ha
  · exact DefectCertificate.sound c574 d hd hb ha
  · exact DefectCertificate.sound c575 d hd hb ha
  · exact DefectCertificate.sound c576 d hd hb ha
  · exact DefectCertificate.sound c577 d hd hb ha
  · exact DefectCertificate.sound c578 d hd hb ha
  · exact DefectCertificate.sound c579 d hd hb ha
  · exact DefectCertificate.sound c580 d hd hb ha
  · exact DefectCertificate.sound c581 d hd hb ha
  · exact DefectCertificate.sound c582 d hd hb ha
  · exact DefectCertificate.sound c583 d hd hb ha
  · exact DefectCertificate.sound c584 d hd hb ha
  · exact DefectCertificate.sound c585 d hd hb ha
  · exact DefectCertificate.sound c586 d hd hb ha
  · exact DefectCertificate.sound c587 d hd hb ha
  · exact DefectCertificate.sound c588 d hd hb ha
  · exact DefectCertificate.sound c589 d hd hb ha
  · exact DefectCertificate.sound c590 d hd hb ha
  · exact DefectCertificate.sound c591 d hd hb ha
  · exact DefectCertificate.sound c592 d hd hb ha
  · exact DefectCertificate.sound c593 d hd hb ha
  · exact DefectCertificate.sound c594 d hd hb ha
  · exact DefectCertificate.sound c595 d hd hb ha
  · exact DefectCertificate.sound c596 d hd hb ha
  · exact DefectCertificate.sound c597 d hd hb ha
  · exact DefectCertificate.sound c598 d hd hb ha
  · exact DefectCertificate.sound c599 d hd hb ha
  · exact DefectCertificate.sound c600 d hd hb ha
  · exact DefectCertificate.sound c601 d hd hb ha
  · exact DefectCertificate.sound c602 d hd hb ha
  · exact DefectCertificate.sound c603 d hd hb ha
  · exact DefectCertificate.sound c604 d hd hb ha
  · exact DefectCertificate.sound c605 d hd hb ha
  · exact DefectCertificate.sound c606 d hd hb ha
  · exact DefectCertificate.sound c607 d hd hb ha
  · exact DefectCertificate.sound c608 d hd hb ha
  · exact DefectCertificate.sound c609 d hd hb ha
  · exact DefectCertificate.sound c610 d hd hb ha
  · exact DefectCertificate.sound c611 d hd hb ha
  · exact DefectCertificate.sound c612 d hd hb ha
  · exact DefectCertificate.sound c613 d hd hb ha
  · exact DefectCertificate.sound c614 d hd hb ha
  · exact DefectCertificate.sound c615 d hd hb ha
  · exact DefectCertificate.sound c616 d hd hb ha
  · exact DefectCertificate.sound c617 d hd hb ha
  · exact DefectCertificate.sound c618 d hd hb ha
  · exact DefectCertificate.sound c619 d hd hb ha
  · exact DefectCertificate.sound c620 d hd hb ha
  · exact DefectCertificate.sound c621 d hd hb ha
  · exact DefectCertificate.sound c622 d hd hb ha
  · exact DefectCertificate.sound c623 d hd hb ha
  · exact DefectCertificate.sound c624 d hd hb ha
  · exact DefectCertificate.sound c625 d hd hb ha
  · exact DefectCertificate.sound c626 d hd hb ha
  · exact DefectCertificate.sound c627 d hd hb ha
  · exact DefectCertificate.sound c628 d hd hb ha
  · exact DefectCertificate.sound c629 d hd hb ha
  · exact DefectCertificate.sound c630 d hd hb ha
  · exact DefectCertificate.sound c631 d hd hb ha
  · exact DefectCertificate.sound c632 d hd hb ha
  · exact DefectCertificate.sound c633 d hd hb ha
  · exact DefectCertificate.sound c634 d hd hb ha
  · exact DefectCertificate.sound c635 d hd hb ha
  · exact DefectCertificate.sound c636 d hd hb ha
  · exact DefectCertificate.sound c637 d hd hb ha
  · exact DefectCertificate.sound c638 d hd hb ha
  · exact DefectCertificate.sound c639 d hd hb ha
  · exact DefectCertificate.sound c640 d hd hb ha
  · exact DefectCertificate.sound c641 d hd hb ha
  · exact DefectCertificate.sound c642 d hd hb ha
  · exact DefectCertificate.sound c643 d hd hb ha
  · exact DefectCertificate.sound c644 d hd hb ha
  · exact DefectCertificate.sound c645 d hd hb ha
  · exact DefectCertificate.sound c646 d hd hb ha
  · exact DefectCertificate.sound c647 d hd hb ha
  · exact DefectCertificate.sound c648 d hd hb ha
  · exact DefectCertificate.sound c649 d hd hb ha
  · exact DefectCertificate.sound c650 d hd hb ha
  · exact DefectCertificate.sound c651 d hd hb ha
  · exact DefectCertificate.sound c652 d hd hb ha
  · exact DefectCertificate.sound c653 d hd hb ha
  · exact DefectCertificate.sound c654 d hd hb ha
  · exact DefectCertificate.sound c655 d hd hb ha
  · exact DefectCertificate.sound c656 d hd hb ha
  · exact DefectCertificate.sound c657 d hd hb ha
  · exact DefectCertificate.sound c658 d hd hb ha
  · exact DefectCertificate.sound c659 d hd hb ha
  · exact DefectCertificate.sound c660 d hd hb ha
  · exact DefectCertificate.sound c661 d hd hb ha
  · exact DefectCertificate.sound c662 d hd hb ha
  · exact DefectCertificate.sound c663 d hd hb ha
  · exact DefectCertificate.sound c664 d hd hb ha
  · exact DefectCertificate.sound c665 d hd hb ha
  · exact DefectCertificate.sound c666 d hd hb ha
  · exact DefectCertificate.sound c667 d hd hb ha
  · exact DefectCertificate.sound c668 d hd hb ha
  · exact DefectCertificate.sound c669 d hd hb ha
  · exact DefectCertificate.sound c670 d hd hb ha
  · exact DefectCertificate.sound c671 d hd hb ha
  · exact DefectCertificate.sound c672 d hd hb ha
  · exact DefectCertificate.sound c673 d hd hb ha
  · exact DefectCertificate.sound c674 d hd hb ha
  · exact DefectCertificate.sound c675 d hd hb ha
  · exact DefectCertificate.sound c676 d hd hb ha
  · exact DefectCertificate.sound c677 d hd hb ha
  · exact DefectCertificate.sound c678 d hd hb ha
  · exact DefectCertificate.sound c679 d hd hb ha
  · exact DefectCertificate.sound c680 d hd hb ha
  · exact DefectCertificate.sound c681 d hd hb ha
  · exact DefectCertificate.sound c682 d hd hb ha
  · exact DefectCertificate.sound c683 d hd hb ha
  · exact DefectCertificate.sound c684 d hd hb ha
  · exact DefectCertificate.sound c685 d hd hb ha
  · exact DefectCertificate.sound c686 d hd hb ha
  · exact DefectCertificate.sound c687 d hd hb ha
  · exact DefectCertificate.sound c688 d hd hb ha
  · exact DefectCertificate.sound c689 d hd hb ha
  · exact DefectCertificate.sound c690 d hd hb ha
  · exact DefectCertificate.sound c691 d hd hb ha
  · exact DefectCertificate.sound c692 d hd hb ha
  · exact DefectCertificate.sound c693 d hd hb ha
  · exact DefectCertificate.sound c694 d hd hb ha
  · exact DefectCertificate.sound c695 d hd hb ha
  · exact DefectCertificate.sound c696 d hd hb ha
  · exact DefectCertificate.sound c697 d hd hb ha
  · exact DefectCertificate.sound c698 d hd hb ha
  · exact DefectCertificate.sound c699 d hd hb ha
  · exact DefectCertificate.sound c700 d hd hb ha
  · exact DefectCertificate.sound c701 d hd hb ha
  · exact DefectCertificate.sound c702 d hd hb ha
  · exact DefectCertificate.sound c703 d hd hb ha
  · exact DefectCertificate.sound c704 d hd hb ha
  · exact DefectCertificate.sound c705 d hd hb ha
  · exact DefectCertificate.sound c706 d hd hb ha
  · exact DefectCertificate.sound c707 d hd hb ha
  · exact DefectCertificate.sound c708 d hd hb ha
  · exact DefectCertificate.sound c709 d hd hb ha
  · exact DefectCertificate.sound c710 d hd hb ha
  · exact DefectCertificate.sound c711 d hd hb ha
  · exact DefectCertificate.sound c712 d hd hb ha
  · exact DefectCertificate.sound c713 d hd hb ha
  · exact DefectCertificate.sound c714 d hd hb ha
  · exact DefectCertificate.sound c715 d hd hb ha
  · exact DefectCertificate.sound c716 d hd hb ha
  · exact DefectCertificate.sound c717 d hd hb ha
  · exact DefectCertificate.sound c718 d hd hb ha
  · exact DefectCertificate.sound c719 d hd hb ha
  · exact DefectCertificate.sound c720 d hd hb ha
  · exact DefectCertificate.sound c721 d hd hb ha
  · exact DefectCertificate.sound c722 d hd hb ha
  · exact DefectCertificate.sound c723 d hd hb ha
  · exact DefectCertificate.sound c724 d hd hb ha
  · exact DefectCertificate.sound c725 d hd hb ha
  · exact DefectCertificate.sound c726 d hd hb ha
  · exact DefectCertificate.sound c727 d hd hb ha
  · exact DefectCertificate.sound c728 d hd hb ha
  · exact DefectCertificate.sound c729 d hd hb ha
  · exact DefectCertificate.sound c730 d hd hb ha
  · exact DefectCertificate.sound c731 d hd hb ha
  · exact DefectCertificate.sound c732 d hd hb ha
  · exact DefectCertificate.sound c733 d hd hb ha
  · exact DefectCertificate.sound c734 d hd hb ha
  · exact DefectCertificate.sound c735 d hd hb ha
  · exact DefectCertificate.sound c736 d hd hb ha
  · exact DefectCertificate.sound c737 d hd hb ha
  · exact DefectCertificate.sound c738 d hd hb ha
  · exact DefectCertificate.sound c739 d hd hb ha
  · exact DefectCertificate.sound c740 d hd hb ha
  · exact DefectCertificate.sound c741 d hd hb ha
  · exact DefectCertificate.sound c742 d hd hb ha
  · exact DefectCertificate.sound c743 d hd hb ha
  · exact DefectCertificate.sound c744 d hd hb ha
  · exact DefectCertificate.sound c745 d hd hb ha
  · exact DefectCertificate.sound c746 d hd hb ha
  · exact DefectCertificate.sound c747 d hd hb ha
  · exact DefectCertificate.sound c748 d hd hb ha
  · exact DefectCertificate.sound c749 d hd hb ha
  · exact DefectCertificate.sound c750 d hd hb ha
  · exact DefectCertificate.sound c751 d hd hb ha
  · exact DefectCertificate.sound c752 d hd hb ha
  · exact DefectCertificate.sound c753 d hd hb ha
  · exact DefectCertificate.sound c754 d hd hb ha
  · exact DefectCertificate.sound c755 d hd hb ha
  · exact DefectCertificate.sound c756 d hd hb ha
  · exact DefectCertificate.sound c757 d hd hb ha
  · exact DefectCertificate.sound c758 d hd hb ha
  · exact DefectCertificate.sound c759 d hd hb ha
  · exact DefectCertificate.sound c760 d hd hb ha
  · exact DefectCertificate.sound c761 d hd hb ha
  · exact DefectCertificate.sound c762 d hd hb ha
  · exact DefectCertificate.sound c763 d hd hb ha
  · exact DefectCertificate.sound c764 d hd hb ha
  · exact DefectCertificate.sound c765 d hd hb ha
  · exact DefectCertificate.sound c766 d hd hb ha
  · exact DefectCertificate.sound c767 d hd hb ha
  · exact DefectCertificate.sound c768 d hd hb ha
  · exact DefectCertificate.sound c769 d hd hb ha
  · exact DefectCertificate.sound c770 d hd hb ha
  · exact DefectCertificate.sound c771 d hd hb ha
  · exact DefectCertificate.sound c772 d hd hb ha
  · exact DefectCertificate.sound c773 d hd hb ha
  · exact DefectCertificate.sound c774 d hd hb ha
  · exact DefectCertificate.sound c775 d hd hb ha
  · exact DefectCertificate.sound c776 d hd hb ha
  · exact DefectCertificate.sound c777 d hd hb ha
  · exact DefectCertificate.sound c778 d hd hb ha
  · exact DefectCertificate.sound c779 d hd hb ha
  · exact DefectCertificate.sound c780 d hd hb ha
  · exact DefectCertificate.sound c781 d hd hb ha
  · exact DefectCertificate.sound c782 d hd hb ha
  · exact DefectCertificate.sound c783 d hd hb ha
  · exact DefectCertificate.sound c784 d hd hb ha
  · exact DefectCertificate.sound c785 d hd hb ha
  · exact DefectCertificate.sound c786 d hd hb ha
  · exact DefectCertificate.sound c787 d hd hb ha
  · exact DefectCertificate.sound c788 d hd hb ha
  · exact DefectCertificate.sound c789 d hd hb ha
  · exact DefectCertificate.sound c790 d hd hb ha
  · exact DefectCertificate.sound c791 d hd hb ha
  · exact DefectCertificate.sound c792 d hd hb ha
  · exact DefectCertificate.sound c793 d hd hb ha
  · exact DefectCertificate.sound c794 d hd hb ha
  · exact DefectCertificate.sound c795 d hd hb ha
  · exact DefectCertificate.sound c796 d hd hb ha
  · exact DefectCertificate.sound c797 d hd hb ha
  · exact DefectCertificate.sound c798 d hd hb ha
  · exact DefectCertificate.sound c799 d hd hb ha
  · exact DefectCertificate.sound c800 d hd hb ha
  · exact DefectCertificate.sound c801 d hd hb ha
  · exact DefectCertificate.sound c802 d hd hb ha
  · exact DefectCertificate.sound c803 d hd hb ha
  · exact DefectCertificate.sound c804 d hd hb ha
  · exact DefectCertificate.sound c805 d hd hb ha
  · exact DefectCertificate.sound c806 d hd hb ha
  · exact DefectCertificate.sound c807 d hd hb ha
  · exact DefectCertificate.sound c808 d hd hb ha
  · exact DefectCertificate.sound c809 d hd hb ha
  · exact DefectCertificate.sound c810 d hd hb ha
  · exact DefectCertificate.sound c811 d hd hb ha
  · exact DefectCertificate.sound c812 d hd hb ha
  · exact DefectCertificate.sound c813 d hd hb ha
  · exact DefectCertificate.sound c814 d hd hb ha
  · exact DefectCertificate.sound c815 d hd hb ha
  · exact DefectCertificate.sound c816 d hd hb ha
  · exact DefectCertificate.sound c817 d hd hb ha
  · exact DefectCertificate.sound c818 d hd hb ha
  · exact DefectCertificate.sound c819 d hd hb ha
  · exact DefectCertificate.sound c820 d hd hb ha
  · exact DefectCertificate.sound c821 d hd hb ha
  · exact DefectCertificate.sound c822 d hd hb ha
  · exact DefectCertificate.sound c823 d hd hb ha
  · exact DefectCertificate.sound c824 d hd hb ha
  · exact DefectCertificate.sound c825 d hd hb ha
  · exact DefectCertificate.sound c826 d hd hb ha
  · exact DefectCertificate.sound c827 d hd hb ha
  · exact DefectCertificate.sound c828 d hd hb ha
  · exact DefectCertificate.sound c829 d hd hb ha
  · exact DefectCertificate.sound c830 d hd hb ha
  · exact DefectCertificate.sound c831 d hd hb ha
  · exact DefectCertificate.sound c832 d hd hb ha
  · exact DefectCertificate.sound c833 d hd hb ha
  · exact DefectCertificate.sound c834 d hd hb ha
  · exact DefectCertificate.sound c835 d hd hb ha
  · exact DefectCertificate.sound c836 d hd hb ha
  · exact DefectCertificate.sound c837 d hd hb ha
  · exact DefectCertificate.sound c838 d hd hb ha
  · exact DefectCertificate.sound c839 d hd hb ha
  · exact DefectCertificate.sound c840 d hd hb ha
  · exact DefectCertificate.sound c841 d hd hb ha
  · exact DefectCertificate.sound c842 d hd hb ha
  · exact DefectCertificate.sound c843 d hd hb ha
  · exact DefectCertificate.sound c844 d hd hb ha
  · exact DefectCertificate.sound c845 d hd hb ha
  · exact DefectCertificate.sound c846 d hd hb ha
  · exact DefectCertificate.sound c847 d hd hb ha
  · exact DefectCertificate.sound c848 d hd hb ha
  · exact DefectCertificate.sound c849 d hd hb ha
  · exact DefectCertificate.sound c850 d hd hb ha
  · exact DefectCertificate.sound c851 d hd hb ha
  · exact DefectCertificate.sound c852 d hd hb ha
  · exact DefectCertificate.sound c853 d hd hb ha
  · exact DefectCertificate.sound c854 d hd hb ha
  · exact DefectCertificate.sound c855 d hd hb ha
  · exact DefectCertificate.sound c856 d hd hb ha
  · exact DefectCertificate.sound c857 d hd hb ha
  · exact DefectCertificate.sound c858 d hd hb ha
  · exact DefectCertificate.sound c859 d hd hb ha
  · exact DefectCertificate.sound c860 d hd hb ha
  · exact DefectCertificate.sound c861 d hd hb ha
  · exact DefectCertificate.sound c862 d hd hb ha
  · exact DefectCertificate.sound c863 d hd hb ha
  · exact DefectCertificate.sound c864 d hd hb ha
  · exact DefectCertificate.sound c865 d hd hb ha
  · exact DefectCertificate.sound c866 d hd hb ha
  · exact DefectCertificate.sound c867 d hd hb ha
  · exact DefectCertificate.sound c868 d hd hb ha
  · exact DefectCertificate.sound c869 d hd hb ha
  · exact DefectCertificate.sound c870 d hd hb ha
  · exact DefectCertificate.sound c871 d hd hb ha
  · exact DefectCertificate.sound c872 d hd hb ha
  · exact DefectCertificate.sound c873 d hd hb ha
  · exact DefectCertificate.sound c874 d hd hb ha
  · exact DefectCertificate.sound c875 d hd hb ha
  · exact DefectCertificate.sound c876 d hd hb ha
  · exact DefectCertificate.sound c877 d hd hb ha
  · exact DefectCertificate.sound c878 d hd hb ha
  · exact DefectCertificate.sound c879 d hd hb ha
  · exact DefectCertificate.sound c880 d hd hb ha
  · exact DefectCertificate.sound c881 d hd hb ha
  · exact DefectCertificate.sound c882 d hd hb ha
  · exact DefectCertificate.sound c883 d hd hb ha
  · exact DefectCertificate.sound c884 d hd hb ha
  · exact DefectCertificate.sound c885 d hd hb ha
  · exact DefectCertificate.sound c886 d hd hb ha
  · exact DefectCertificate.sound c887 d hd hb ha
  · exact DefectCertificate.sound c888 d hd hb ha
  · exact DefectCertificate.sound c889 d hd hb ha
  · exact DefectCertificate.sound c890 d hd hb ha
  · exact DefectCertificate.sound c891 d hd hb ha
  · exact DefectCertificate.sound c892 d hd hb ha
  · exact DefectCertificate.sound c893 d hd hb ha
  · exact DefectCertificate.sound c894 d hd hb ha
  · exact DefectCertificate.sound c895 d hd hb ha
  · exact DefectCertificate.sound c896 d hd hb ha
  · exact DefectCertificate.sound c897 d hd hb ha
  · exact DefectCertificate.sound c898 d hd hb ha
  · exact DefectCertificate.sound c899 d hd hb ha
  · exact DefectCertificate.sound c900 d hd hb ha
  · exact DefectCertificate.sound c901 d hd hb ha
  · exact DefectCertificate.sound c902 d hd hb ha
  · exact DefectCertificate.sound c903 d hd hb ha
  · exact DefectCertificate.sound c904 d hd hb ha
  · exact DefectCertificate.sound c905 d hd hb ha
  · exact DefectCertificate.sound c906 d hd hb ha
  · exact DefectCertificate.sound c907 d hd hb ha
  · exact DefectCertificate.sound c908 d hd hb ha
  · exact DefectCertificate.sound c909 d hd hb ha
  · exact DefectCertificate.sound c910 d hd hb ha
  · exact DefectCertificate.sound c911 d hd hb ha
  · exact DefectCertificate.sound c912 d hd hb ha
  · exact DefectCertificate.sound c913 d hd hb ha
  · exact DefectCertificate.sound c914 d hd hb ha
  · exact DefectCertificate.sound c915 d hd hb ha
  · exact DefectCertificate.sound c916 d hd hb ha
  · exact DefectCertificate.sound c917 d hd hb ha
  · exact DefectCertificate.sound c918 d hd hb ha
  · exact DefectCertificate.sound c919 d hd hb ha
  · exact DefectCertificate.sound c920 d hd hb ha
  · exact DefectCertificate.sound c921 d hd hb ha
  · exact DefectCertificate.sound c922 d hd hb ha
  · exact DefectCertificate.sound c923 d hd hb ha
  · exact DefectCertificate.sound c924 d hd hb ha
  · exact DefectCertificate.sound c925 d hd hb ha
  · exact DefectCertificate.sound c926 d hd hb ha
  · exact DefectCertificate.sound c927 d hd hb ha
  · exact DefectCertificate.sound c928 d hd hb ha
  · exact DefectCertificate.sound c929 d hd hb ha
  · exact DefectCertificate.sound c930 d hd hb ha
  · exact DefectCertificate.sound c931 d hd hb ha
  · exact DefectCertificate.sound c932 d hd hb ha
  · exact DefectCertificate.sound c933 d hd hb ha
  · exact DefectCertificate.sound c934 d hd hb ha
  · exact DefectCertificate.sound c935 d hd hb ha
  · exact DefectCertificate.sound c936 d hd hb ha
  · exact DefectCertificate.sound c937 d hd hb ha
  · exact DefectCertificate.sound c938 d hd hb ha
  · exact DefectCertificate.sound c939 d hd hb ha
  · exact DefectCertificate.sound c940 d hd hb ha
  · exact DefectCertificate.sound c941 d hd hb ha
  · exact DefectCertificate.sound c942 d hd hb ha
  · exact DefectCertificate.sound c943 d hd hb ha
  · exact DefectCertificate.sound c944 d hd hb ha
  · exact DefectCertificate.sound c945 d hd hb ha
  · exact DefectCertificate.sound c946 d hd hb ha
  · exact DefectCertificate.sound c947 d hd hb ha
  · exact DefectCertificate.sound c948 d hd hb ha
  · exact DefectCertificate.sound c949 d hd hb ha
  · exact DefectCertificate.sound c950 d hd hb ha
  · exact DefectCertificate.sound c951 d hd hb ha
  · exact DefectCertificate.sound c952 d hd hb ha
  · exact DefectCertificate.sound c953 d hd hb ha
  · exact DefectCertificate.sound c954 d hd hb ha
  · exact DefectCertificate.sound c955 d hd hb ha
  · exact DefectCertificate.sound c956 d hd hb ha
  · exact DefectCertificate.sound c957 d hd hb ha
  · exact DefectCertificate.sound c958 d hd hb ha
  · exact DefectCertificate.sound c959 d hd hb ha
  · exact DefectCertificate.sound c960 d hd hb ha
  · exact DefectCertificate.sound c961 d hd hb ha
  · exact DefectCertificate.sound c962 d hd hb ha
  · exact DefectCertificate.sound c963 d hd hb ha
  · exact DefectCertificate.sound c964 d hd hb ha
  · exact DefectCertificate.sound c965 d hd hb ha
  · exact DefectCertificate.sound c966 d hd hb ha
  · exact DefectCertificate.sound c967 d hd hb ha
  · exact DefectCertificate.sound c968 d hd hb ha
  · exact DefectCertificate.sound c969 d hd hb ha
  · exact DefectCertificate.sound c970 d hd hb ha
  · exact DefectCertificate.sound c971 d hd hb ha
  · exact DefectCertificate.sound c972 d hd hb ha
  · exact DefectCertificate.sound c973 d hd hb ha
  · exact DefectCertificate.sound c974 d hd hb ha
  · exact DefectCertificate.sound c975 d hd hb ha
  · exact DefectCertificate.sound c976 d hd hb ha
  · exact DefectCertificate.sound c977 d hd hb ha
  · exact DefectCertificate.sound c978 d hd hb ha
  · exact DefectCertificate.sound c979 d hd hb ha
  · exact DefectCertificate.sound c980 d hd hb ha
  · exact DefectCertificate.sound c981 d hd hb ha
  · exact DefectCertificate.sound c982 d hd hb ha
  · exact DefectCertificate.sound c983 d hd hb ha
  · exact DefectCertificate.sound c984 d hd hb ha
  · exact DefectCertificate.sound c985 d hd hb ha
  · exact DefectCertificate.sound c986 d hd hb ha
  · exact DefectCertificate.sound c987 d hd hb ha
  · exact DefectCertificate.sound c988 d hd hb ha
  · exact DefectCertificate.sound c989 d hd hb ha
  · exact DefectCertificate.sound c990 d hd hb ha
  · exact DefectCertificate.sound c991 d hd hb ha
  · exact DefectCertificate.sound c992 d hd hb ha
  · exact DefectCertificate.sound c993 d hd hb ha
  · exact DefectCertificate.sound c994 d hd hb ha
  · exact DefectCertificate.sound c995 d hd hb ha
  · exact DefectCertificate.sound c996 d hd hb ha
  · exact DefectCertificate.sound c997 d hd hb ha
  · exact DefectCertificate.sound c998 d hd hb ha
  · exact DefectCertificate.sound c999 d hd hb ha
  · exact DefectCertificate.sound c1000 d hd hb ha
  · exact DefectCertificate.sound c1001 d hd hb ha
  · exact DefectCertificate.sound c1002 d hd hb ha
  · exact DefectCertificate.sound c1003 d hd hb ha
  · exact DefectCertificate.sound c1004 d hd hb ha
  · exact DefectCertificate.sound c1005 d hd hb ha
  · exact DefectCertificate.sound c1006 d hd hb ha
  · exact DefectCertificate.sound c1007 d hd hb ha
  · exact DefectCertificate.sound c1008 d hd hb ha
  · exact DefectCertificate.sound c1009 d hd hb ha
  · exact DefectCertificate.sound c1010 d hd hb ha
  · exact DefectCertificate.sound c1011 d hd hb ha
  · exact DefectCertificate.sound c1012 d hd hb ha
  · exact DefectCertificate.sound c1013 d hd hb ha
  · exact DefectCertificate.sound c1014 d hd hb ha
  · exact DefectCertificate.sound c1015 d hd hb ha
  · exact DefectCertificate.sound c1016 d hd hb ha
  · exact DefectCertificate.sound c1017 d hd hb ha
  · exact DefectCertificate.sound c1018 d hd hb ha
  · exact DefectCertificate.sound c1019 d hd hb ha
  · exact DefectCertificate.sound c1020 d hd hb ha
  · exact DefectCertificate.sound c1021 d hd hb ha
  · exact DefectCertificate.sound c1022 d hd hb ha
  · exact DefectCertificate.sound c1023 d hd hb ha
  · exact DefectCertificate.sound c1024 d hd hb ha
  · exact DefectCertificate.sound c1025 d hd hb ha
  · exact DefectCertificate.sound c1026 d hd hb ha
  · exact DefectCertificate.sound c1027 d hd hb ha
  · exact DefectCertificate.sound c1028 d hd hb ha
  · exact DefectCertificate.sound c1029 d hd hb ha
  · exact DefectCertificate.sound c1030 d hd hb ha
  · exact DefectCertificate.sound c1031 d hd hb ha
  · exact DefectCertificate.sound c1032 d hd hb ha
  · exact DefectCertificate.sound c1033 d hd hb ha
  · exact DefectCertificate.sound c1034 d hd hb ha
  · exact DefectCertificate.sound c1035 d hd hb ha
  · exact DefectCertificate.sound c1036 d hd hb ha
  · exact DefectCertificate.sound c1037 d hd hb ha
  · exact DefectCertificate.sound c1038 d hd hb ha
  · exact DefectCertificate.sound c1039 d hd hb ha
  · exact DefectCertificate.sound c1040 d hd hb ha
  · exact DefectCertificate.sound c1041 d hd hb ha
  · exact DefectCertificate.sound c1042 d hd hb ha
  · exact DefectCertificate.sound c1043 d hd hb ha
  · exact DefectCertificate.sound c1044 d hd hb ha
  · exact DefectCertificate.sound c1045 d hd hb ha
  · exact DefectCertificate.sound c1046 d hd hb ha
  · exact DefectCertificate.sound c1047 d hd hb ha
  · exact DefectCertificate.sound c1048 d hd hb ha
  · exact DefectCertificate.sound c1049 d hd hb ha
  · exact DefectCertificate.sound c1050 d hd hb ha
  · exact DefectCertificate.sound c1051 d hd hb ha
  · exact DefectCertificate.sound c1052 d hd hb ha
  · exact DefectCertificate.sound c1053 d hd hb ha
  · exact DefectCertificate.sound c1054 d hd hb ha
  · exact DefectCertificate.sound c1055 d hd hb ha
  · exact DefectCertificate.sound c1056 d hd hb ha
  · exact DefectCertificate.sound c1057 d hd hb ha
  · exact DefectCertificate.sound c1058 d hd hb ha
  · exact DefectCertificate.sound c1059 d hd hb ha
  · exact DefectCertificate.sound c1060 d hd hb ha
  · exact DefectCertificate.sound c1061 d hd hb ha
  · exact DefectCertificate.sound c1062 d hd hb ha
  · exact DefectCertificate.sound c1063 d hd hb ha
  · exact DefectCertificate.sound c1064 d hd hb ha
  · exact DefectCertificate.sound c1065 d hd hb ha
  · exact DefectCertificate.sound c1066 d hd hb ha
  · exact DefectCertificate.sound c1067 d hd hb ha
  · exact DefectCertificate.sound c1068 d hd hb ha
  · exact DefectCertificate.sound c1069 d hd hb ha
  · exact DefectCertificate.sound c1070 d hd hb ha
  · exact DefectCertificate.sound c1071 d hd hb ha
  · exact DefectCertificate.sound c1072 d hd hb ha
  · exact DefectCertificate.sound c1073 d hd hb ha
  · exact DefectCertificate.sound c1074 d hd hb ha
  · exact DefectCertificate.sound c1075 d hd hb ha
  · exact DefectCertificate.sound c1076 d hd hb ha
  · exact DefectCertificate.sound c1077 d hd hb ha
  · exact DefectCertificate.sound c1078 d hd hb ha
  · exact DefectCertificate.sound c1079 d hd hb ha
  · exact DefectCertificate.sound c1080 d hd hb ha
  · exact DefectCertificate.sound c1081 d hd hb ha
  · exact DefectCertificate.sound c1082 d hd hb ha
  · exact DefectCertificate.sound c1083 d hd hb ha
  · exact DefectCertificate.sound c1084 d hd hb ha
  · exact DefectCertificate.sound c1085 d hd hb ha
  · exact DefectCertificate.sound c1086 d hd hb ha
  · exact DefectCertificate.sound c1087 d hd hb ha
  · exact DefectCertificate.sound c1088 d hd hb ha
  · exact DefectCertificate.sound c1089 d hd hb ha
  · exact DefectCertificate.sound c1090 d hd hb ha
  · exact DefectCertificate.sound c1091 d hd hb ha
  · exact DefectCertificate.sound c1092 d hd hb ha
  · exact DefectCertificate.sound c1093 d hd hb ha
  · exact DefectCertificate.sound c1094 d hd hb ha
  · exact DefectCertificate.sound c1095 d hd hb ha
  · exact DefectCertificate.sound c1096 d hd hb ha
  · exact DefectCertificate.sound c1097 d hd hb ha
  · exact DefectCertificate.sound c1098 d hd hb ha
  · exact DefectCertificate.sound c1099 d hd hb ha
  · exact DefectCertificate.sound c1100 d hd hb ha
  · exact DefectCertificate.sound c1101 d hd hb ha
  · exact DefectCertificate.sound c1102 d hd hb ha
  · exact DefectCertificate.sound c1103 d hd hb ha
  · exact DefectCertificate.sound c1104 d hd hb ha
  · exact DefectCertificate.sound c1105 d hd hb ha
  · exact DefectCertificate.sound c1106 d hd hb ha
  · exact DefectCertificate.sound c1107 d hd hb ha
  · exact DefectCertificate.sound c1108 d hd hb ha
  · exact DefectCertificate.sound c1109 d hd hb ha
  · exact DefectCertificate.sound c1110 d hd hb ha
  · exact DefectCertificate.sound c1111 d hd hb ha
  · exact DefectCertificate.sound c1112 d hd hb ha
  · exact DefectCertificate.sound c1113 d hd hb ha
  · exact DefectCertificate.sound c1114 d hd hb ha
  · exact DefectCertificate.sound c1115 d hd hb ha
  · exact DefectCertificate.sound c1116 d hd hb ha
  · exact DefectCertificate.sound c1117 d hd hb ha
  · exact DefectCertificate.sound c1118 d hd hb ha
  · exact DefectCertificate.sound c1119 d hd hb ha
  · exact DefectCertificate.sound c1120 d hd hb ha
  · exact DefectCertificate.sound c1121 d hd hb ha
  · exact DefectCertificate.sound c1122 d hd hb ha
  · exact DefectCertificate.sound c1123 d hd hb ha
  · exact DefectCertificate.sound c1124 d hd hb ha
  · exact DefectCertificate.sound c1125 d hd hb ha
  · exact DefectCertificate.sound c1126 d hd hb ha
  · exact DefectCertificate.sound c1127 d hd hb ha
  · exact DefectCertificate.sound c1128 d hd hb ha
  · exact DefectCertificate.sound c1129 d hd hb ha
  · exact DefectCertificate.sound c1130 d hd hb ha
  · exact DefectCertificate.sound c1131 d hd hb ha
  · exact DefectCertificate.sound c1132 d hd hb ha
  · exact DefectCertificate.sound c1133 d hd hb ha
  · exact DefectCertificate.sound c1134 d hd hb ha
  · exact DefectCertificate.sound c1135 d hd hb ha
  · exact DefectCertificate.sound c1136 d hd hb ha
  · exact DefectCertificate.sound c1137 d hd hb ha
  · exact DefectCertificate.sound c1138 d hd hb ha
  · exact DefectCertificate.sound c1139 d hd hb ha
  · exact DefectCertificate.sound c1140 d hd hb ha
  · exact DefectCertificate.sound c1141 d hd hb ha
  · exact DefectCertificate.sound c1142 d hd hb ha
  · exact DefectCertificate.sound c1143 d hd hb ha
  · exact DefectCertificate.sound c1144 d hd hb ha
  · exact DefectCertificate.sound c1145 d hd hb ha
  · exact DefectCertificate.sound c1146 d hd hb ha
  · exact DefectCertificate.sound c1147 d hd hb ha
  · exact DefectCertificate.sound c1148 d hd hb ha
  · exact DefectCertificate.sound c1149 d hd hb ha
  · exact DefectCertificate.sound c1150 d hd hb ha
  · exact DefectCertificate.sound c1151 d hd hb ha
  · exact DefectCertificate.sound c1152 d hd hb ha
  · exact DefectCertificate.sound c1153 d hd hb ha
  · exact DefectCertificate.sound c1154 d hd hb ha
  · exact DefectCertificate.sound c1155 d hd hb ha
  · exact DefectCertificate.sound c1156 d hd hb ha
  · exact DefectCertificate.sound c1157 d hd hb ha
  · exact DefectCertificate.sound c1158 d hd hb ha
  · exact DefectCertificate.sound c1159 d hd hb ha
  · exact DefectCertificate.sound c1160 d hd hb ha
  · exact DefectCertificate.sound c1161 d hd hb ha
  · exact DefectCertificate.sound c1162 d hd hb ha
  · exact DefectCertificate.sound c1163 d hd hb ha
  · exact DefectCertificate.sound c1164 d hd hb ha
  · exact DefectCertificate.sound c1165 d hd hb ha
  · exact DefectCertificate.sound c1166 d hd hb ha
  · exact DefectCertificate.sound c1167 d hd hb ha
  · exact DefectCertificate.sound c1168 d hd hb ha
  · exact DefectCertificate.sound c1169 d hd hb ha
  · exact DefectCertificate.sound c1170 d hd hb ha
  · exact DefectCertificate.sound c1171 d hd hb ha
  · exact DefectCertificate.sound c1172 d hd hb ha
  · exact DefectCertificate.sound c1173 d hd hb ha
  · exact DefectCertificate.sound c1174 d hd hb ha
  · exact DefectCertificate.sound c1175 d hd hb ha
  · exact DefectCertificate.sound c1176 d hd hb ha
  · exact DefectCertificate.sound c1177 d hd hb ha
  · exact DefectCertificate.sound c1178 d hd hb ha
  · exact DefectCertificate.sound c1179 d hd hb ha
  · exact DefectCertificate.sound c1180 d hd hb ha
  · exact DefectCertificate.sound c1181 d hd hb ha
  · exact DefectCertificate.sound c1182 d hd hb ha
  · exact DefectCertificate.sound c1183 d hd hb ha
  · exact DefectCertificate.sound c1184 d hd hb ha
  · exact DefectCertificate.sound c1185 d hd hb ha
  · exact DefectCertificate.sound c1186 d hd hb ha
  · exact DefectCertificate.sound c1187 d hd hb ha
  · exact DefectCertificate.sound c1188 d hd hb ha
  · exact DefectCertificate.sound c1189 d hd hb ha
  · exact DefectCertificate.sound c1190 d hd hb ha
  · exact DefectCertificate.sound c1191 d hd hb ha
  · exact DefectCertificate.sound c1192 d hd hb ha
  · exact DefectCertificate.sound c1193 d hd hb ha
  · exact DefectCertificate.sound c1194 d hd hb ha
  · exact DefectCertificate.sound c1195 d hd hb ha
  · exact DefectCertificate.sound c1196 d hd hb ha
  · exact DefectCertificate.sound c1197 d hd hb ha
  · exact DefectCertificate.sound c1198 d hd hb ha
  · exact DefectCertificate.sound c1199 d hd hb ha
  · exact DefectCertificate.sound c1200 d hd hb ha
  · exact DefectCertificate.sound c1201 d hd hb ha
  · exact DefectCertificate.sound c1202 d hd hb ha
  · exact DefectCertificate.sound c1203 d hd hb ha
  · exact DefectCertificate.sound c1204 d hd hb ha
  · exact DefectCertificate.sound c1205 d hd hb ha
  · exact DefectCertificate.sound c1206 d hd hb ha
  · exact DefectCertificate.sound c1207 d hd hb ha
  · exact DefectCertificate.sound c1208 d hd hb ha
  · exact DefectCertificate.sound c1209 d hd hb ha
  · exact DefectCertificate.sound c1210 d hd hb ha
  · exact DefectCertificate.sound c1211 d hd hb ha
  · exact DefectCertificate.sound c1212 d hd hb ha
  · exact DefectCertificate.sound c1213 d hd hb ha
  · exact DefectCertificate.sound c1214 d hd hb ha
  · exact DefectCertificate.sound c1215 d hd hb ha
  · exact DefectCertificate.sound c1216 d hd hb ha
  · exact DefectCertificate.sound c1217 d hd hb ha
  · exact DefectCertificate.sound c1218 d hd hb ha
  · exact DefectCertificate.sound c1219 d hd hb ha
  · exact DefectCertificate.sound c1220 d hd hb ha
  · exact DefectCertificate.sound c1221 d hd hb ha
  · exact DefectCertificate.sound c1222 d hd hb ha
  · exact DefectCertificate.sound c1223 d hd hb ha
  · exact DefectCertificate.sound c1224 d hd hb ha
  · exact DefectCertificate.sound c1225 d hd hb ha
  · exact DefectCertificate.sound c1226 d hd hb ha
  · exact DefectCertificate.sound c1227 d hd hb ha
  · exact DefectCertificate.sound c1228 d hd hb ha
  · exact DefectCertificate.sound c1229 d hd hb ha
  · exact DefectCertificate.sound c1230 d hd hb ha
  · exact DefectCertificate.sound c1231 d hd hb ha
  · exact DefectCertificate.sound c1232 d hd hb ha
  · exact DefectCertificate.sound c1233 d hd hb ha
  · exact DefectCertificate.sound c1234 d hd hb ha
  · exact DefectCertificate.sound c1235 d hd hb ha
  · exact DefectCertificate.sound c1236 d hd hb ha
  · exact DefectCertificate.sound c1237 d hd hb ha
  · exact DefectCertificate.sound c1238 d hd hb ha
  · exact DefectCertificate.sound c1239 d hd hb ha
  · exact DefectCertificate.sound c1240 d hd hb ha
  · exact DefectCertificate.sound c1241 d hd hb ha
  · exact DefectCertificate.sound c1242 d hd hb ha
  · exact DefectCertificate.sound c1243 d hd hb ha
  · exact DefectCertificate.sound c1244 d hd hb ha
  · exact DefectCertificate.sound c1245 d hd hb ha
  · exact DefectCertificate.sound c1246 d hd hb ha
  · exact DefectCertificate.sound c1247 d hd hb ha
  · exact DefectCertificate.sound c1248 d hd hb ha
  · exact DefectCertificate.sound c1249 d hd hb ha
  · exact DefectCertificate.sound c1250 d hd hb ha
  · exact DefectCertificate.sound c1251 d hd hb ha
  · exact DefectCertificate.sound c1252 d hd hb ha
  · exact DefectCertificate.sound c1253 d hd hb ha
  · exact DefectCertificate.sound c1254 d hd hb ha
  · exact DefectCertificate.sound c1255 d hd hb ha
  · exact DefectCertificate.sound c1256 d hd hb ha
  · exact DefectCertificate.sound c1257 d hd hb ha
  · exact DefectCertificate.sound c1258 d hd hb ha
  · exact DefectCertificate.sound c1259 d hd hb ha
  · exact DefectCertificate.sound c1260 d hd hb ha
  · exact DefectCertificate.sound c1261 d hd hb ha
  · exact DefectCertificate.sound c1262 d hd hb ha
  · exact DefectCertificate.sound c1263 d hd hb ha
  · exact DefectCertificate.sound c1264 d hd hb ha
  · exact DefectCertificate.sound c1265 d hd hb ha
  · exact DefectCertificate.sound c1266 d hd hb ha
  · exact DefectCertificate.sound c1267 d hd hb ha
  · exact DefectCertificate.sound c1268 d hd hb ha
  · exact DefectCertificate.sound c1269 d hd hb ha
  · exact DefectCertificate.sound c1270 d hd hb ha
  · exact DefectCertificate.sound c1271 d hd hb ha
  · exact DefectCertificate.sound c1272 d hd hb ha
  · exact DefectCertificate.sound c1273 d hd hb ha
  · exact DefectCertificate.sound c1274 d hd hb ha
  · exact DefectCertificate.sound c1275 d hd hb ha
  · exact DefectCertificate.sound c1276 d hd hb ha
  · exact DefectCertificate.sound c1277 d hd hb ha
  · exact DefectCertificate.sound c1278 d hd hb ha
  · exact DefectCertificate.sound c1279 d hd hb ha
  · exact DefectCertificate.sound c1280 d hd hb ha
  · exact DefectCertificate.sound c1281 d hd hb ha
  · exact DefectCertificate.sound c1282 d hd hb ha
  · exact DefectCertificate.sound c1283 d hd hb ha
  · exact DefectCertificate.sound c1284 d hd hb ha
  · exact DefectCertificate.sound c1285 d hd hb ha
  · exact DefectCertificate.sound c1286 d hd hb ha
  · exact DefectCertificate.sound c1287 d hd hb ha
  · exact DefectCertificate.sound c1288 d hd hb ha
  · exact DefectCertificate.sound c1289 d hd hb ha
  · exact DefectCertificate.sound c1290 d hd hb ha
  · exact DefectCertificate.sound c1291 d hd hb ha
  · exact DefectCertificate.sound c1292 d hd hb ha
  · exact DefectCertificate.sound c1293 d hd hb ha
  · exact DefectCertificate.sound c1294 d hd hb ha
  · exact DefectCertificate.sound c1295 d hd hb ha
  · exact DefectCertificate.sound c1296 d hd hb ha
  · exact DefectCertificate.sound c1297 d hd hb ha
  · exact DefectCertificate.sound c1298 d hd hb ha
  · exact DefectCertificate.sound c1299 d hd hb ha
  · exact DefectCertificate.sound c1300 d hd hb ha
  · exact DefectCertificate.sound c1301 d hd hb ha
  · exact DefectCertificate.sound c1302 d hd hb ha
  · exact DefectCertificate.sound c1303 d hd hb ha
  · exact DefectCertificate.sound c1304 d hd hb ha
  · exact DefectCertificate.sound c1305 d hd hb ha
  · exact DefectCertificate.sound c1306 d hd hb ha
  · exact DefectCertificate.sound c1307 d hd hb ha
  · exact DefectCertificate.sound c1308 d hd hb ha
  · exact DefectCertificate.sound c1309 d hd hb ha
  · exact DefectCertificate.sound c1310 d hd hb ha
  · exact DefectCertificate.sound c1311 d hd hb ha
  · exact DefectCertificate.sound c1312 d hd hb ha
  · exact DefectCertificate.sound c1313 d hd hb ha
  · exact DefectCertificate.sound c1314 d hd hb ha
  · exact DefectCertificate.sound c1315 d hd hb ha
  · exact DefectCertificate.sound c1316 d hd hb ha
  · exact DefectCertificate.sound c1317 d hd hb ha
  · exact DefectCertificate.sound c1318 d hd hb ha
  · exact DefectCertificate.sound c1319 d hd hb ha
  · exact DefectCertificate.sound c1320 d hd hb ha
  · exact DefectCertificate.sound c1321 d hd hb ha
  · exact DefectCertificate.sound c1322 d hd hb ha
  · exact DefectCertificate.sound c1323 d hd hb ha
  · exact DefectCertificate.sound c1324 d hd hb ha
  · exact DefectCertificate.sound c1325 d hd hb ha
  · exact DefectCertificate.sound c1326 d hd hb ha
  · exact DefectCertificate.sound c1327 d hd hb ha
  · exact DefectCertificate.sound c1328 d hd hb ha
  · exact DefectCertificate.sound c1329 d hd hb ha
  · exact DefectCertificate.sound c1330 d hd hb ha
  · exact DefectCertificate.sound c1331 d hd hb ha
  · exact DefectCertificate.sound c1332 d hd hb ha
  · exact DefectCertificate.sound c1333 d hd hb ha
  · exact DefectCertificate.sound c1334 d hd hb ha
  · exact DefectCertificate.sound c1335 d hd hb ha
  · exact DefectCertificate.sound c1336 d hd hb ha
  · exact DefectCertificate.sound c1337 d hd hb ha
  · exact DefectCertificate.sound c1338 d hd hb ha
  · exact DefectCertificate.sound c1339 d hd hb ha
  · exact DefectCertificate.sound c1340 d hd hb ha
  · exact DefectCertificate.sound c1341 d hd hb ha
  · exact DefectCertificate.sound c1342 d hd hb ha
  · exact DefectCertificate.sound c1343 d hd hb ha
  · exact DefectCertificate.sound c1344 d hd hb ha
  · exact DefectCertificate.sound c1345 d hd hb ha
  · exact DefectCertificate.sound c1346 d hd hb ha
  · exact DefectCertificate.sound c1347 d hd hb ha
  · exact DefectCertificate.sound c1348 d hd hb ha
  · exact DefectCertificate.sound c1349 d hd hb ha
  · exact DefectCertificate.sound c1350 d hd hb ha
  · exact DefectCertificate.sound c1351 d hd hb ha
  · exact DefectCertificate.sound c1352 d hd hb ha
  · exact DefectCertificate.sound c1353 d hd hb ha
  · exact DefectCertificate.sound c1354 d hd hb ha
  · exact DefectCertificate.sound c1355 d hd hb ha
  · exact DefectCertificate.sound c1356 d hd hb ha
  · exact DefectCertificate.sound c1357 d hd hb ha
  · exact DefectCertificate.sound c1358 d hd hb ha
  · exact DefectCertificate.sound c1359 d hd hb ha
  · exact DefectCertificate.sound c1360 d hd hb ha
  · exact DefectCertificate.sound c1361 d hd hb ha
  · exact DefectCertificate.sound c1362 d hd hb ha
  · exact DefectCertificate.sound c1363 d hd hb ha
  · exact DefectCertificate.sound c1364 d hd hb ha
  · exact DefectCertificate.sound c1365 d hd hb ha
  · exact DefectCertificate.sound c1366 d hd hb ha
  · exact DefectCertificate.sound c1367 d hd hb ha
  · exact DefectCertificate.sound c1368 d hd hb ha
  · exact DefectCertificate.sound c1369 d hd hb ha
  · exact DefectCertificate.sound c1370 d hd hb ha
  · exact DefectCertificate.sound c1371 d hd hb ha
  · exact DefectCertificate.sound c1372 d hd hb ha
  · exact DefectCertificate.sound c1373 d hd hb ha
  · exact DefectCertificate.sound c1374 d hd hb ha
  · exact DefectCertificate.sound c1375 d hd hb ha
  · exact DefectCertificate.sound c1376 d hd hb ha
  · exact DefectCertificate.sound c1377 d hd hb ha
  · exact DefectCertificate.sound c1378 d hd hb ha
  · exact DefectCertificate.sound c1379 d hd hb ha
  · exact DefectCertificate.sound c1380 d hd hb ha
  · exact DefectCertificate.sound c1381 d hd hb ha
  · exact DefectCertificate.sound c1382 d hd hb ha
  · exact DefectCertificate.sound c1383 d hd hb ha
  · exact DefectCertificate.sound c1384 d hd hb ha
  · exact DefectCertificate.sound c1385 d hd hb ha
  · exact DefectCertificate.sound c1386 d hd hb ha
  · exact DefectCertificate.sound c1387 d hd hb ha
  · exact DefectCertificate.sound c1388 d hd hb ha
  · exact DefectCertificate.sound c1389 d hd hb ha
  · exact DefectCertificate.sound c1390 d hd hb ha
  · exact DefectCertificate.sound c1391 d hd hb ha
  · exact DefectCertificate.sound c1392 d hd hb ha
  · exact DefectCertificate.sound c1393 d hd hb ha
  · exact DefectCertificate.sound c1394 d hd hb ha
  · exact DefectCertificate.sound c1395 d hd hb ha
  · exact DefectCertificate.sound c1396 d hd hb ha
  · exact DefectCertificate.sound c1397 d hd hb ha
  · exact DefectCertificate.sound c1398 d hd hb ha
  · exact DefectCertificate.sound c1399 d hd hb ha
  · exact DefectCertificate.sound c1400 d hd hb ha
  · exact DefectCertificate.sound c1401 d hd hb ha
  · exact DefectCertificate.sound c1402 d hd hb ha
  · exact DefectCertificate.sound c1403 d hd hb ha
  · exact DefectCertificate.sound c1404 d hd hb ha
  · exact DefectCertificate.sound c1405 d hd hb ha
  · exact DefectCertificate.sound c1406 d hd hb ha
  · exact DefectCertificate.sound c1407 d hd hb ha
  · exact DefectCertificate.sound c1408 d hd hb ha
  · exact DefectCertificate.sound c1409 d hd hb ha
  · exact DefectCertificate.sound c1410 d hd hb ha
  · exact DefectCertificate.sound c1411 d hd hb ha
  · exact DefectCertificate.sound c1412 d hd hb ha
  · exact DefectCertificate.sound c1413 d hd hb ha
  · exact DefectCertificate.sound c1414 d hd hb ha
  · exact DefectCertificate.sound c1415 d hd hb ha
  · exact DefectCertificate.sound c1416 d hd hb ha
  · exact DefectCertificate.sound c1417 d hd hb ha
  · exact DefectCertificate.sound c1418 d hd hb ha
  · exact DefectCertificate.sound c1419 d hd hb ha
  · exact DefectCertificate.sound c1420 d hd hb ha
  · exact DefectCertificate.sound c1421 d hd hb ha
  · exact DefectCertificate.sound c1422 d hd hb ha
  · exact DefectCertificate.sound c1423 d hd hb ha
  · exact DefectCertificate.sound c1424 d hd hb ha
  · exact DefectCertificate.sound c1425 d hd hb ha
  · exact DefectCertificate.sound c1426 d hd hb ha
  · exact DefectCertificate.sound c1427 d hd hb ha
  · exact DefectCertificate.sound c1428 d hd hb ha
  · exact DefectCertificate.sound c1429 d hd hb ha
  · exact DefectCertificate.sound c1430 d hd hb ha
  · exact DefectCertificate.sound c1431 d hd hb ha
  · exact DefectCertificate.sound c1432 d hd hb ha
  · exact DefectCertificate.sound c1433 d hd hb ha
  · exact DefectCertificate.sound c1434 d hd hb ha
  · exact DefectCertificate.sound c1435 d hd hb ha
  · exact DefectCertificate.sound c1436 d hd hb ha
  · exact DefectCertificate.sound c1437 d hd hb ha
  · exact DefectCertificate.sound c1438 d hd hb ha
  · exact DefectCertificate.sound c1439 d hd hb ha
  · exact DefectCertificate.sound c1440 d hd hb ha
  · exact DefectCertificate.sound c1441 d hd hb ha
  · exact DefectCertificate.sound c1442 d hd hb ha
  · exact DefectCertificate.sound c1443 d hd hb ha
  · exact DefectCertificate.sound c1444 d hd hb ha
  · exact DefectCertificate.sound c1445 d hd hb ha
  · exact DefectCertificate.sound c1446 d hd hb ha
  · exact DefectCertificate.sound c1447 d hd hb ha
  · exact DefectCertificate.sound c1448 d hd hb ha
  · exact DefectCertificate.sound c1449 d hd hb ha
  · exact DefectCertificate.sound c1450 d hd hb ha
  · exact DefectCertificate.sound c1451 d hd hb ha
  · exact DefectCertificate.sound c1452 d hd hb ha
  · exact DefectCertificate.sound c1453 d hd hb ha
  · exact DefectCertificate.sound c1454 d hd hb ha
  · exact DefectCertificate.sound c1455 d hd hb ha
  · exact DefectCertificate.sound c1456 d hd hb ha
  · exact DefectCertificate.sound c1457 d hd hb ha
  · exact DefectCertificate.sound c1458 d hd hb ha
  · exact DefectCertificate.sound c1459 d hd hb ha
  · exact DefectCertificate.sound c1460 d hd hb ha
  · exact DefectCertificate.sound c1461 d hd hb ha
  · exact DefectCertificate.sound c1462 d hd hb ha
  · exact DefectCertificate.sound c1463 d hd hb ha
  · exact DefectCertificate.sound c1464 d hd hb ha
  · exact DefectCertificate.sound c1465 d hd hb ha
  · exact DefectCertificate.sound c1466 d hd hb ha
  · exact DefectCertificate.sound c1467 d hd hb ha
  · exact DefectCertificate.sound c1468 d hd hb ha
  · exact DefectCertificate.sound c1469 d hd hb ha
  · exact DefectCertificate.sound c1470 d hd hb ha
  · exact DefectCertificate.sound c1471 d hd hb ha
  · exact DefectCertificate.sound c1472 d hd hb ha
  · exact DefectCertificate.sound c1473 d hd hb ha
  · exact DefectCertificate.sound c1474 d hd hb ha
  · exact DefectCertificate.sound c1475 d hd hb ha
  · exact DefectCertificate.sound c1476 d hd hb ha
  · exact DefectCertificate.sound c1477 d hd hb ha
  · exact DefectCertificate.sound c1478 d hd hb ha
  · exact DefectCertificate.sound c1479 d hd hb ha
  · exact DefectCertificate.sound c1480 d hd hb ha
  · exact DefectCertificate.sound c1481 d hd hb ha
  · exact DefectCertificate.sound c1482 d hd hb ha
  · exact DefectCertificate.sound c1483 d hd hb ha
  · exact DefectCertificate.sound c1484 d hd hb ha
  · exact DefectCertificate.sound c1485 d hd hb ha
  · exact DefectCertificate.sound c1486 d hd hb ha
  · exact DefectCertificate.sound c1487 d hd hb ha
  · exact DefectCertificate.sound c1488 d hd hb ha
  · exact DefectCertificate.sound c1489 d hd hb ha
  · exact DefectCertificate.sound c1490 d hd hb ha
  · exact DefectCertificate.sound c1491 d hd hb ha
  · exact DefectCertificate.sound c1492 d hd hb ha
  · exact DefectCertificate.sound c1493 d hd hb ha
  · exact DefectCertificate.sound c1494 d hd hb ha
  · exact DefectCertificate.sound c1495 d hd hb ha
  · exact DefectCertificate.sound c1496 d hd hb ha
  · exact DefectCertificate.sound c1497 d hd hb ha
  · exact DefectCertificate.sound c1498 d hd hb ha
  · exact DefectCertificate.sound c1499 d hd hb ha
  · exact DefectCertificate.sound c1500 d hd hb ha
  · exact DefectCertificate.sound c1501 d hd hb ha
  · exact DefectCertificate.sound c1502 d hd hb ha
  · exact DefectCertificate.sound c1503 d hd hb ha
  · exact DefectCertificate.sound c1504 d hd hb ha
  · exact DefectCertificate.sound c1505 d hd hb ha
  · exact DefectCertificate.sound c1506 d hd hb ha
  · exact DefectCertificate.sound c1507 d hd hb ha
  · exact DefectCertificate.sound c1508 d hd hb ha
  · exact DefectCertificate.sound c1509 d hd hb ha
  · exact DefectCertificate.sound c1510 d hd hb ha
  · exact DefectCertificate.sound c1511 d hd hb ha
  · exact DefectCertificate.sound c1512 d hd hb ha
  · exact DefectCertificate.sound c1513 d hd hb ha
  · exact DefectCertificate.sound c1514 d hd hb ha
  · exact DefectCertificate.sound c1515 d hd hb ha
  · exact DefectCertificate.sound c1516 d hd hb ha
  · exact DefectCertificate.sound c1517 d hd hb ha
  · exact DefectCertificate.sound c1518 d hd hb ha
  · exact DefectCertificate.sound c1519 d hd hb ha
  · exact DefectCertificate.sound c1520 d hd hb ha
  · exact DefectCertificate.sound c1521 d hd hb ha
  · exact DefectCertificate.sound c1522 d hd hb ha
  · exact DefectCertificate.sound c1523 d hd hb ha
  · exact DefectCertificate.sound c1524 d hd hb ha
  · exact DefectCertificate.sound c1525 d hd hb ha
  · exact DefectCertificate.sound c1526 d hd hb ha
  · exact DefectCertificate.sound c1527 d hd hb ha
  · exact DefectCertificate.sound c1528 d hd hb ha
  · exact DefectCertificate.sound c1529 d hd hb ha
  · exact DefectCertificate.sound c1530 d hd hb ha
  · exact DefectCertificate.sound c1531 d hd hb ha
  · exact DefectCertificate.sound c1532 d hd hb ha
  · exact DefectCertificate.sound c1533 d hd hb ha
  · exact DefectCertificate.sound c1534 d hd hb ha
  · exact DefectCertificate.sound c1535 d hd hb ha
  · exact DefectCertificate.sound c1536 d hd hb ha
  · exact DefectCertificate.sound c1537 d hd hb ha
  · exact DefectCertificate.sound c1538 d hd hb ha
  · exact DefectCertificate.sound c1539 d hd hb ha
  · exact DefectCertificate.sound c1540 d hd hb ha
  · exact DefectCertificate.sound c1541 d hd hb ha
  · exact DefectCertificate.sound c1542 d hd hb ha
  · exact DefectCertificate.sound c1543 d hd hb ha
  · exact DefectCertificate.sound c1544 d hd hb ha
  · exact DefectCertificate.sound c1545 d hd hb ha
  · exact DefectCertificate.sound c1546 d hd hb ha
  · exact DefectCertificate.sound c1547 d hd hb ha
  · exact DefectCertificate.sound c1548 d hd hb ha
  · exact DefectCertificate.sound c1549 d hd hb ha
  · exact DefectCertificate.sound c1550 d hd hb ha
  · exact DefectCertificate.sound c1551 d hd hb ha
  · exact DefectCertificate.sound c1552 d hd hb ha
  · exact DefectCertificate.sound c1553 d hd hb ha
  · exact DefectCertificate.sound c1554 d hd hb ha
  · exact DefectCertificate.sound c1555 d hd hb ha
  · exact DefectCertificate.sound c1556 d hd hb ha
  · exact DefectCertificate.sound c1557 d hd hb ha
  · exact DefectCertificate.sound c1558 d hd hb ha
  · exact DefectCertificate.sound c1559 d hd hb ha
  · exact DefectCertificate.sound c1560 d hd hb ha
  · exact DefectCertificate.sound c1561 d hd hb ha
  · exact DefectCertificate.sound c1562 d hd hb ha
  · exact DefectCertificate.sound c1563 d hd hb ha
  · exact DefectCertificate.sound c1564 d hd hb ha
  · exact DefectCertificate.sound c1565 d hd hb ha
  · exact DefectCertificate.sound c1566 d hd hb ha
  · exact DefectCertificate.sound c1567 d hd hb ha
  · exact DefectCertificate.sound c1568 d hd hb ha
  · exact DefectCertificate.sound c1569 d hd hb ha
  · exact DefectCertificate.sound c1570 d hd hb ha
  · exact DefectCertificate.sound c1571 d hd hb ha
  · exact DefectCertificate.sound c1572 d hd hb ha
  · exact DefectCertificate.sound c1573 d hd hb ha
  · exact DefectCertificate.sound c1574 d hd hb ha
  · exact DefectCertificate.sound c1575 d hd hb ha
  · exact DefectCertificate.sound c1576 d hd hb ha
  · exact DefectCertificate.sound c1577 d hd hb ha
  · exact DefectCertificate.sound c1578 d hd hb ha
  · exact DefectCertificate.sound c1579 d hd hb ha
  · exact DefectCertificate.sound c1580 d hd hb ha
  · exact DefectCertificate.sound c1581 d hd hb ha
  · exact DefectCertificate.sound c1582 d hd hb ha
  · exact DefectCertificate.sound c1583 d hd hb ha
  · exact DefectCertificate.sound c1584 d hd hb ha
  · exact DefectCertificate.sound c1585 d hd hb ha
  · exact DefectCertificate.sound c1586 d hd hb ha
  · exact DefectCertificate.sound c1587 d hd hb ha
  · exact DefectCertificate.sound c1588 d hd hb ha
  · exact DefectCertificate.sound c1589 d hd hb ha
  · exact DefectCertificate.sound c1590 d hd hb ha
  · exact DefectCertificate.sound c1591 d hd hb ha
  · exact DefectCertificate.sound c1592 d hd hb ha
  · exact DefectCertificate.sound c1593 d hd hb ha
  · exact DefectCertificate.sound c1594 d hd hb ha
  · exact DefectCertificate.sound c1595 d hd hb ha
  · exact DefectCertificate.sound c1596 d hd hb ha
  · exact DefectCertificate.sound c1597 d hd hb ha
  · exact DefectCertificate.sound c1598 d hd hb ha
  · exact DefectCertificate.sound c1599 d hd hb ha
  · exact DefectCertificate.sound c1600 d hd hb ha
  · exact DefectCertificate.sound c1601 d hd hb ha
  · exact DefectCertificate.sound c1602 d hd hb ha
  · exact DefectCertificate.sound c1603 d hd hb ha
  · exact DefectCertificate.sound c1604 d hd hb ha
  · exact DefectCertificate.sound c1605 d hd hb ha
  · exact DefectCertificate.sound c1606 d hd hb ha
  · exact DefectCertificate.sound c1607 d hd hb ha
  · exact DefectCertificate.sound c1608 d hd hb ha
  · exact DefectCertificate.sound c1609 d hd hb ha
  · exact DefectCertificate.sound c1610 d hd hb ha
  · exact DefectCertificate.sound c1611 d hd hb ha
  · exact DefectCertificate.sound c1612 d hd hb ha
  · exact DefectCertificate.sound c1613 d hd hb ha
  · exact DefectCertificate.sound c1614 d hd hb ha
  · exact DefectCertificate.sound c1615 d hd hb ha
  · exact DefectCertificate.sound c1616 d hd hb ha
  · exact DefectCertificate.sound c1617 d hd hb ha
  · exact DefectCertificate.sound c1618 d hd hb ha
  · exact DefectCertificate.sound c1619 d hd hb ha
  · exact DefectCertificate.sound c1620 d hd hb ha
  · exact DefectCertificate.sound c1621 d hd hb ha
  · exact DefectCertificate.sound c1622 d hd hb ha
  · exact DefectCertificate.sound c1623 d hd hb ha
  · exact DefectCertificate.sound c1624 d hd hb ha
  · exact DefectCertificate.sound c1625 d hd hb ha
  · exact DefectCertificate.sound c1626 d hd hb ha
  · exact DefectCertificate.sound c1627 d hd hb ha
  · exact DefectCertificate.sound c1628 d hd hb ha
  · exact DefectCertificate.sound c1629 d hd hb ha
  · exact DefectCertificate.sound c1630 d hd hb ha
  · exact DefectCertificate.sound c1631 d hd hb ha
  · exact DefectCertificate.sound c1632 d hd hb ha
  · exact DefectCertificate.sound c1633 d hd hb ha
  · exact DefectCertificate.sound c1634 d hd hb ha
  · exact DefectCertificate.sound c1635 d hd hb ha
  · exact DefectCertificate.sound c1636 d hd hb ha
  · exact DefectCertificate.sound c1637 d hd hb ha
  · exact DefectCertificate.sound c1638 d hd hb ha
  · exact DefectCertificate.sound c1639 d hd hb ha
  · exact DefectCertificate.sound c1640 d hd hb ha
  · exact DefectCertificate.sound c1641 d hd hb ha
  · exact DefectCertificate.sound c1642 d hd hb ha
  · exact DefectCertificate.sound c1643 d hd hb ha
  · exact DefectCertificate.sound c1644 d hd hb ha
  · exact DefectCertificate.sound c1645 d hd hb ha
  · exact DefectCertificate.sound c1646 d hd hb ha
  · exact DefectCertificate.sound c1647 d hd hb ha
  · exact DefectCertificate.sound c1648 d hd hb ha
  · exact DefectCertificate.sound c1649 d hd hb ha
  · exact DefectCertificate.sound c1650 d hd hb ha
  · exact DefectCertificate.sound c1651 d hd hb ha
  · exact DefectCertificate.sound c1652 d hd hb ha
  · exact DefectCertificate.sound c1653 d hd hb ha
  · exact DefectCertificate.sound c1654 d hd hb ha
  · exact DefectCertificate.sound c1655 d hd hb ha
  · exact DefectCertificate.sound c1656 d hd hb ha
  · exact DefectCertificate.sound c1657 d hd hb ha
  · exact DefectCertificate.sound c1658 d hd hb ha
  · exact DefectCertificate.sound c1659 d hd hb ha
  · exact DefectCertificate.sound c1660 d hd hb ha
  · exact DefectCertificate.sound c1661 d hd hb ha
  · exact DefectCertificate.sound c1662 d hd hb ha
  · exact DefectCertificate.sound c1663 d hd hb ha
  · exact DefectCertificate.sound c1664 d hd hb ha
  · exact DefectCertificate.sound c1665 d hd hb ha
  · exact DefectCertificate.sound c1666 d hd hb ha
  · exact DefectCertificate.sound c1667 d hd hb ha
  · exact DefectCertificate.sound c1668 d hd hb ha
  · exact DefectCertificate.sound c1669 d hd hb ha
  · exact DefectCertificate.sound c1670 d hd hb ha
  · exact DefectCertificate.sound c1671 d hd hb ha
  · exact DefectCertificate.sound c1672 d hd hb ha
  · exact DefectCertificate.sound c1673 d hd hb ha
  · exact DefectCertificate.sound c1674 d hd hb ha
  · exact DefectCertificate.sound c1675 d hd hb ha
  · exact DefectCertificate.sound c1676 d hd hb ha
  · exact DefectCertificate.sound c1677 d hd hb ha
  · exact DefectCertificate.sound c1678 d hd hb ha
  · exact DefectCertificate.sound c1679 d hd hb ha
  · exact DefectCertificate.sound c1680 d hd hb ha
  · exact DefectCertificate.sound c1681 d hd hb ha
  · exact DefectCertificate.sound c1682 d hd hb ha
  · exact DefectCertificate.sound c1683 d hd hb ha
  · exact DefectCertificate.sound c1684 d hd hb ha
  · exact DefectCertificate.sound c1685 d hd hb ha
  · exact DefectCertificate.sound c1686 d hd hb ha
  · exact DefectCertificate.sound c1687 d hd hb ha
  · exact DefectCertificate.sound c1688 d hd hb ha
  · exact DefectCertificate.sound c1689 d hd hb ha
  · exact DefectCertificate.sound c1690 d hd hb ha
  · exact DefectCertificate.sound c1691 d hd hb ha
  · exact DefectCertificate.sound c1692 d hd hb ha
  · exact DefectCertificate.sound c1693 d hd hb ha
  · exact DefectCertificate.sound c1694 d hd hb ha
  · exact DefectCertificate.sound c1695 d hd hb ha
  · exact DefectCertificate.sound c1696 d hd hb ha
  · exact DefectCertificate.sound c1697 d hd hb ha
  · exact DefectCertificate.sound c1698 d hd hb ha
  · exact DefectCertificate.sound c1699 d hd hb ha
  · exact DefectCertificate.sound c1700 d hd hb ha
  · exact DefectCertificate.sound c1701 d hd hb ha
  · exact DefectCertificate.sound c1702 d hd hb ha
  · exact DefectCertificate.sound c1703 d hd hb ha
  · exact DefectCertificate.sound c1704 d hd hb ha
  · exact DefectCertificate.sound c1705 d hd hb ha
  · exact DefectCertificate.sound c1706 d hd hb ha
  · exact DefectCertificate.sound c1707 d hd hb ha
  · exact DefectCertificate.sound c1708 d hd hb ha
  · exact DefectCertificate.sound c1709 d hd hb ha
  · exact DefectCertificate.sound c1710 d hd hb ha
  · exact DefectCertificate.sound c1711 d hd hb ha
  · exact DefectCertificate.sound c1712 d hd hb ha
  · exact DefectCertificate.sound c1713 d hd hb ha
  · exact DefectCertificate.sound c1714 d hd hb ha
  · exact DefectCertificate.sound c1715 d hd hb ha
  · exact DefectCertificate.sound c1716 d hd hb ha
  · exact DefectCertificate.sound c1717 d hd hb ha
  · exact DefectCertificate.sound c1718 d hd hb ha
  · exact DefectCertificate.sound c1719 d hd hb ha
  · exact DefectCertificate.sound c1720 d hd hb ha
  · exact DefectCertificate.sound c1721 d hd hb ha
  · exact DefectCertificate.sound c1722 d hd hb ha
  · exact DefectCertificate.sound c1723 d hd hb ha
  · exact DefectCertificate.sound c1724 d hd hb ha
  · exact DefectCertificate.sound c1725 d hd hb ha
  · exact DefectCertificate.sound c1726 d hd hb ha
  · exact DefectCertificate.sound c1727 d hd hb ha
  · exact DefectCertificate.sound c1728 d hd hb ha
  · exact DefectCertificate.sound c1729 d hd hb ha
  · exact DefectCertificate.sound c1730 d hd hb ha
  · exact DefectCertificate.sound c1731 d hd hb ha
  · exact DefectCertificate.sound c1732 d hd hb ha
  · exact DefectCertificate.sound c1733 d hd hb ha
  · exact DefectCertificate.sound c1734 d hd hb ha
  · exact DefectCertificate.sound c1735 d hd hb ha
  · exact DefectCertificate.sound c1736 d hd hb ha
  · exact DefectCertificate.sound c1737 d hd hb ha
  · exact DefectCertificate.sound c1738 d hd hb ha
  · exact DefectCertificate.sound c1739 d hd hb ha
  · exact DefectCertificate.sound c1740 d hd hb ha
  · exact DefectCertificate.sound c1741 d hd hb ha
  · exact DefectCertificate.sound c1742 d hd hb ha
  · exact DefectCertificate.sound c1743 d hd hb ha
  · exact DefectCertificate.sound c1744 d hd hb ha
  · exact DefectCertificate.sound c1745 d hd hb ha
  · exact DefectCertificate.sound c1746 d hd hb ha
  · exact DefectCertificate.sound c1747 d hd hb ha
  · exact DefectCertificate.sound c1748 d hd hb ha
  · exact DefectCertificate.sound c1749 d hd hb ha
  · exact DefectCertificate.sound c1750 d hd hb ha
  · exact DefectCertificate.sound c1751 d hd hb ha
  · exact DefectCertificate.sound c1752 d hd hb ha
  · exact DefectCertificate.sound c1753 d hd hb ha
  · exact DefectCertificate.sound c1754 d hd hb ha
  · exact DefectCertificate.sound c1755 d hd hb ha
  · exact DefectCertificate.sound c1756 d hd hb ha
  · exact DefectCertificate.sound c1757 d hd hb ha
  · exact DefectCertificate.sound c1758 d hd hb ha
  · exact DefectCertificate.sound c1759 d hd hb ha
  · exact DefectCertificate.sound c1760 d hd hb ha
  · exact DefectCertificate.sound c1761 d hd hb ha
  · exact DefectCertificate.sound c1762 d hd hb ha
  · exact DefectCertificate.sound c1763 d hd hb ha
  · exact DefectCertificate.sound c1764 d hd hb ha
  · exact DefectCertificate.sound c1765 d hd hb ha
  · exact DefectCertificate.sound c1766 d hd hb ha
  · exact DefectCertificate.sound c1767 d hd hb ha
  · exact DefectCertificate.sound c1768 d hd hb ha
  · exact DefectCertificate.sound c1769 d hd hb ha
  · exact DefectCertificate.sound c1770 d hd hb ha
  · exact DefectCertificate.sound c1771 d hd hb ha
  · exact DefectCertificate.sound c1772 d hd hb ha
  · exact DefectCertificate.sound c1773 d hd hb ha
  · exact DefectCertificate.sound c1774 d hd hb ha
  · exact DefectCertificate.sound c1775 d hd hb ha
  · exact DefectCertificate.sound c1776 d hd hb ha
  · exact DefectCertificate.sound c1777 d hd hb ha
  · exact DefectCertificate.sound c1778 d hd hb ha
  · exact DefectCertificate.sound c1779 d hd hb ha
  · exact DefectCertificate.sound c1780 d hd hb ha
  · exact DefectCertificate.sound c1781 d hd hb ha
  · exact DefectCertificate.sound c1782 d hd hb ha
  · exact DefectCertificate.sound c1783 d hd hb ha
  · exact DefectCertificate.sound c1784 d hd hb ha
  · exact DefectCertificate.sound c1785 d hd hb ha
  · exact DefectCertificate.sound c1786 d hd hb ha
  · exact DefectCertificate.sound c1787 d hd hb ha
  · exact DefectCertificate.sound c1788 d hd hb ha
  · exact DefectCertificate.sound c1789 d hd hb ha
  · exact DefectCertificate.sound c1790 d hd hb ha
  · exact DefectCertificate.sound c1791 d hd hb ha
  · exact DefectCertificate.sound c1792 d hd hb ha
  · exact DefectCertificate.sound c1793 d hd hb ha
  · exact DefectCertificate.sound c1794 d hd hb ha
  · exact DefectCertificate.sound c1795 d hd hb ha
  · exact DefectCertificate.sound c1796 d hd hb ha
  · exact DefectCertificate.sound c1797 d hd hb ha
  · exact DefectCertificate.sound c1798 d hd hb ha
  · exact DefectCertificate.sound c1799 d hd hb ha
  · exact DefectCertificate.sound c1800 d hd hb ha
  · exact DefectCertificate.sound c1801 d hd hb ha
  · exact DefectCertificate.sound c1802 d hd hb ha
  · exact DefectCertificate.sound c1803 d hd hb ha
  · exact DefectCertificate.sound c1804 d hd hb ha
  · exact DefectCertificate.sound c1805 d hd hb ha
  · exact DefectCertificate.sound c1806 d hd hb ha
  · exact DefectCertificate.sound c1807 d hd hb ha
  · exact DefectCertificate.sound c1808 d hd hb ha
  · exact DefectCertificate.sound c1809 d hd hb ha
  · exact DefectCertificate.sound c1810 d hd hb ha
  · exact DefectCertificate.sound c1811 d hd hb ha
  · exact DefectCertificate.sound c1812 d hd hb ha
  · exact DefectCertificate.sound c1813 d hd hb ha
  · exact DefectCertificate.sound c1814 d hd hb ha
  · exact DefectCertificate.sound c1815 d hd hb ha
  · exact DefectCertificate.sound c1816 d hd hb ha
  · exact DefectCertificate.sound c1817 d hd hb ha
  · exact DefectCertificate.sound c1818 d hd hb ha
  · exact DefectCertificate.sound c1819 d hd hb ha
  · exact DefectCertificate.sound c1820 d hd hb ha
  · exact DefectCertificate.sound c1821 d hd hb ha
  · exact DefectCertificate.sound c1822 d hd hb ha
  · exact DefectCertificate.sound c1823 d hd hb ha
  · exact DefectCertificate.sound c1824 d hd hb ha
  · exact DefectCertificate.sound c1825 d hd hb ha
  · exact DefectCertificate.sound c1826 d hd hb ha
  · exact DefectCertificate.sound c1827 d hd hb ha
  · exact DefectCertificate.sound c1828 d hd hb ha
  · exact DefectCertificate.sound c1829 d hd hb ha
  · exact DefectCertificate.sound c1830 d hd hb ha
  · exact DefectCertificate.sound c1831 d hd hb ha
  · exact DefectCertificate.sound c1832 d hd hb ha
  · exact DefectCertificate.sound c1833 d hd hb ha
  · exact DefectCertificate.sound c1834 d hd hb ha
  · exact DefectCertificate.sound c1835 d hd hb ha
  · exact DefectCertificate.sound c1836 d hd hb ha
  · exact DefectCertificate.sound c1837 d hd hb ha
  · exact DefectCertificate.sound c1838 d hd hb ha
  · exact DefectCertificate.sound c1839 d hd hb ha
  · exact DefectCertificate.sound c1840 d hd hb ha
  · exact DefectCertificate.sound c1841 d hd hb ha
  · exact DefectCertificate.sound c1842 d hd hb ha
  · exact DefectCertificate.sound c1843 d hd hb ha
  · exact DefectCertificate.sound c1844 d hd hb ha
  · exact DefectCertificate.sound c1845 d hd hb ha
  · exact DefectCertificate.sound c1846 d hd hb ha
  · exact DefectCertificate.sound c1847 d hd hb ha
  · exact DefectCertificate.sound c1848 d hd hb ha
  · exact DefectCertificate.sound c1849 d hd hb ha
  · exact DefectCertificate.sound c1850 d hd hb ha
  · exact DefectCertificate.sound c1851 d hd hb ha
  · exact DefectCertificate.sound c1852 d hd hb ha
  · exact DefectCertificate.sound c1853 d hd hb ha
  · exact DefectCertificate.sound c1854 d hd hb ha
  · exact DefectCertificate.sound c1855 d hd hb ha
  · exact DefectCertificate.sound c1856 d hd hb ha
  · exact DefectCertificate.sound c1857 d hd hb ha
  · exact DefectCertificate.sound c1858 d hd hb ha
  · exact DefectCertificate.sound c1859 d hd hb ha
  · exact DefectCertificate.sound c1860 d hd hb ha
  · exact DefectCertificate.sound c1861 d hd hb ha
  · exact DefectCertificate.sound c1862 d hd hb ha
  · exact DefectCertificate.sound c1863 d hd hb ha
  · exact DefectCertificate.sound c1864 d hd hb ha
  · exact DefectCertificate.sound c1865 d hd hb ha
  · exact DefectCertificate.sound c1866 d hd hb ha
  · exact DefectCertificate.sound c1867 d hd hb ha
  · exact DefectCertificate.sound c1868 d hd hb ha
  · exact DefectCertificate.sound c1869 d hd hb ha
  · exact DefectCertificate.sound c1870 d hd hb ha
  · exact DefectCertificate.sound c1871 d hd hb ha
  · exact DefectCertificate.sound c1872 d hd hb ha
  · exact DefectCertificate.sound c1873 d hd hb ha
  · exact DefectCertificate.sound c1874 d hd hb ha
  · exact DefectCertificate.sound c1875 d hd hb ha
  · exact DefectCertificate.sound c1876 d hd hb ha
  · exact DefectCertificate.sound c1877 d hd hb ha
  · exact DefectCertificate.sound c1878 d hd hb ha
  · exact DefectCertificate.sound c1879 d hd hb ha
  · exact DefectCertificate.sound c1880 d hd hb ha
  · exact DefectCertificate.sound c1881 d hd hb ha
  · exact DefectCertificate.sound c1882 d hd hb ha
  · exact DefectCertificate.sound c1883 d hd hb ha
  · exact DefectCertificate.sound c1884 d hd hb ha
  · exact DefectCertificate.sound c1885 d hd hb ha
  · exact DefectCertificate.sound c1886 d hd hb ha
  · exact DefectCertificate.sound c1887 d hd hb ha
  · exact DefectCertificate.sound c1888 d hd hb ha
  · exact DefectCertificate.sound c1889 d hd hb ha
  · exact DefectCertificate.sound c1890 d hd hb ha
  · exact DefectCertificate.sound c1891 d hd hb ha
  · exact DefectCertificate.sound c1892 d hd hb ha
  · exact DefectCertificate.sound c1893 d hd hb ha
  · exact DefectCertificate.sound c1894 d hd hb ha
  · exact DefectCertificate.sound c1895 d hd hb ha
  · exact DefectCertificate.sound c1896 d hd hb ha
  · exact DefectCertificate.sound c1897 d hd hb ha
  · exact DefectCertificate.sound c1898 d hd hb ha
  · exact DefectCertificate.sound c1899 d hd hb ha
  · exact DefectCertificate.sound c1900 d hd hb ha
  · exact DefectCertificate.sound c1901 d hd hb ha
  · exact DefectCertificate.sound c1902 d hd hb ha
  · exact DefectCertificate.sound c1903 d hd hb ha
  · exact DefectCertificate.sound c1904 d hd hb ha
  · exact DefectCertificate.sound c1905 d hd hb ha
  · exact DefectCertificate.sound c1906 d hd hb ha
  · exact DefectCertificate.sound c1907 d hd hb ha
  · exact DefectCertificate.sound c1908 d hd hb ha
  · exact DefectCertificate.sound c1909 d hd hb ha
  · exact DefectCertificate.sound c1910 d hd hb ha
  · exact DefectCertificate.sound c1911 d hd hb ha
  · exact DefectCertificate.sound c1912 d hd hb ha
  · exact DefectCertificate.sound c1913 d hd hb ha
  · exact DefectCertificate.sound c1914 d hd hb ha
  · exact DefectCertificate.sound c1915 d hd hb ha
  · exact DefectCertificate.sound c1916 d hd hb ha
  · exact DefectCertificate.sound c1917 d hd hb ha
  · exact DefectCertificate.sound c1918 d hd hb ha
  · exact DefectCertificate.sound c1919 d hd hb ha
  · exact DefectCertificate.sound c1920 d hd hb ha
  · exact DefectCertificate.sound c1921 d hd hb ha
  · exact DefectCertificate.sound c1922 d hd hb ha
  · exact DefectCertificate.sound c1923 d hd hb ha
  · exact DefectCertificate.sound c1924 d hd hb ha
  · exact DefectCertificate.sound c1925 d hd hb ha
  · exact DefectCertificate.sound c1926 d hd hb ha
  · exact DefectCertificate.sound c1927 d hd hb ha
  · exact DefectCertificate.sound c1928 d hd hb ha
  · exact DefectCertificate.sound c1929 d hd hb ha
  · exact DefectCertificate.sound c1930 d hd hb ha
  · exact DefectCertificate.sound c1931 d hd hb ha
  · exact DefectCertificate.sound c1932 d hd hb ha
  · exact DefectCertificate.sound c1933 d hd hb ha
  · exact DefectCertificate.sound c1934 d hd hb ha
  · exact DefectCertificate.sound c1935 d hd hb ha
  · exact DefectCertificate.sound c1936 d hd hb ha
  · exact DefectCertificate.sound c1937 d hd hb ha
  · exact DefectCertificate.sound c1938 d hd hb ha
  · exact DefectCertificate.sound c1939 d hd hb ha
  · exact DefectCertificate.sound c1940 d hd hb ha
  · exact DefectCertificate.sound c1941 d hd hb ha
  · exact DefectCertificate.sound c1942 d hd hb ha
  · exact DefectCertificate.sound c1943 d hd hb ha
  · exact DefectCertificate.sound c1944 d hd hb ha
  · exact DefectCertificate.sound c1945 d hd hb ha
  · exact DefectCertificate.sound c1946 d hd hb ha
  · exact DefectCertificate.sound c1947 d hd hb ha
  · exact DefectCertificate.sound c1948 d hd hb ha
  · exact DefectCertificate.sound c1949 d hd hb ha
  · exact DefectCertificate.sound c1950 d hd hb ha
  · exact DefectCertificate.sound c1951 d hd hb ha
  · exact DefectCertificate.sound c1952 d hd hb ha
  · exact DefectCertificate.sound c1953 d hd hb ha
  · exact DefectCertificate.sound c1954 d hd hb ha
  · exact DefectCertificate.sound c1955 d hd hb ha
  · exact DefectCertificate.sound c1956 d hd hb ha
  · exact DefectCertificate.sound c1957 d hd hb ha
  · exact DefectCertificate.sound c1958 d hd hb ha
  · exact DefectCertificate.sound c1959 d hd hb ha
  · exact DefectCertificate.sound c1960 d hd hb ha
  · exact DefectCertificate.sound c1961 d hd hb ha
  · exact DefectCertificate.sound c1962 d hd hb ha
  · exact DefectCertificate.sound c1963 d hd hb ha
  · exact DefectCertificate.sound c1964 d hd hb ha
  · exact DefectCertificate.sound c1965 d hd hb ha
  · exact DefectCertificate.sound c1966 d hd hb ha
  · exact DefectCertificate.sound c1967 d hd hb ha
  · exact DefectCertificate.sound c1968 d hd hb ha
  · exact DefectCertificate.sound c1969 d hd hb ha
  · exact DefectCertificate.sound c1970 d hd hb ha
  · exact DefectCertificate.sound c1971 d hd hb ha
  · exact DefectCertificate.sound c1972 d hd hb ha
  · exact DefectCertificate.sound c1973 d hd hb ha
  · exact DefectCertificate.sound c1974 d hd hb ha
  · exact DefectCertificate.sound c1975 d hd hb ha
  · exact DefectCertificate.sound c1976 d hd hb ha
  · exact DefectCertificate.sound c1977 d hd hb ha
  · exact DefectCertificate.sound c1978 d hd hb ha
  · exact DefectCertificate.sound c1979 d hd hb ha
  · exact DefectCertificate.sound c1980 d hd hb ha
  · exact DefectCertificate.sound c1981 d hd hb ha
  · exact DefectCertificate.sound c1982 d hd hb ha
  · exact DefectCertificate.sound c1983 d hd hb ha
  · exact DefectCertificate.sound c1984 d hd hb ha
  · exact DefectCertificate.sound c1985 d hd hb ha
  · exact DefectCertificate.sound c1986 d hd hb ha
  · exact DefectCertificate.sound c1987 d hd hb ha
  · exact DefectCertificate.sound c1988 d hd hb ha
  · exact DefectCertificate.sound c1989 d hd hb ha
  · exact DefectCertificate.sound c1990 d hd hb ha
  · exact DefectCertificate.sound c1991 d hd hb ha
  · exact DefectCertificate.sound c1992 d hd hb ha
  · exact DefectCertificate.sound c1993 d hd hb ha
  · exact DefectCertificate.sound c1994 d hd hb ha
  · exact DefectCertificate.sound c1995 d hd hb ha
  · exact DefectCertificate.sound c1996 d hd hb ha
  · exact DefectCertificate.sound c1997 d hd hb ha
  · exact DefectCertificate.sound c1998 d hd hb ha
  · exact DefectCertificate.sound c1999 d hd hb ha
  · exact DefectCertificate.sound c2000 d hd hb ha
  · exact DefectCertificate.sound c2001 d hd hb ha
  · exact DefectCertificate.sound c2002 d hd hb ha
  · exact DefectCertificate.sound c2003 d hd hb ha
  · exact DefectCertificate.sound c2004 d hd hb ha
  · exact DefectCertificate.sound c2005 d hd hb ha
  · exact DefectCertificate.sound c2006 d hd hb ha
  · exact DefectCertificate.sound c2007 d hd hb ha
  · exact DefectCertificate.sound c2008 d hd hb ha
  · exact DefectCertificate.sound c2009 d hd hb ha
  · exact DefectCertificate.sound c2010 d hd hb ha
  · exact DefectCertificate.sound c2011 d hd hb ha
  · exact DefectCertificate.sound c2012 d hd hb ha
  · exact DefectCertificate.sound c2013 d hd hb ha
  · exact DefectCertificate.sound c2014 d hd hb ha
  · exact DefectCertificate.sound c2015 d hd hb ha
  · exact DefectCertificate.sound c2016 d hd hb ha
  · exact DefectCertificate.sound c2017 d hd hb ha
  · exact DefectCertificate.sound c2018 d hd hb ha
  · exact DefectCertificate.sound c2019 d hd hb ha
  · exact DefectCertificate.sound c2020 d hd hb ha
  · exact DefectCertificate.sound c2021 d hd hb ha
  · exact DefectCertificate.sound c2022 d hd hb ha
  · exact DefectCertificate.sound c2023 d hd hb ha
  · exact DefectCertificate.sound c2024 d hd hb ha
  · exact DefectCertificate.sound c2025 d hd hb ha
  · exact DefectCertificate.sound c2026 d hd hb ha
  · exact DefectCertificate.sound c2027 d hd hb ha
  · exact DefectCertificate.sound c2028 d hd hb ha
  · exact DefectCertificate.sound c2029 d hd hb ha
  · exact DefectCertificate.sound c2030 d hd hb ha
  · exact DefectCertificate.sound c2031 d hd hb ha
  · exact DefectCertificate.sound c2032 d hd hb ha
  · exact DefectCertificate.sound c2033 d hd hb ha
  · exact DefectCertificate.sound c2034 d hd hb ha
  · exact DefectCertificate.sound c2035 d hd hb ha
  · exact DefectCertificate.sound c2036 d hd hb ha
  · exact DefectCertificate.sound c2037 d hd hb ha
  · exact DefectCertificate.sound c2038 d hd hb ha
  · exact DefectCertificate.sound c2039 d hd hb ha
  · exact DefectCertificate.sound c2040 d hd hb ha
  · exact DefectCertificate.sound c2041 d hd hb ha
  · exact DefectCertificate.sound c2042 d hd hb ha
  · exact DefectCertificate.sound c2043 d hd hb ha
  · exact DefectCertificate.sound c2044 d hd hb ha
  · exact DefectCertificate.sound c2045 d hd hb ha
  · exact DefectCertificate.sound c2046 d hd hb ha
  · exact DefectCertificate.sound c2047 d hd hb ha
  · exact DefectCertificate.sound c2048 d hd hb ha
