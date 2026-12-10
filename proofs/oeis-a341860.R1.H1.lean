import OMAReductions.R_oeis_a341860_R1
import Mathlib

-- Step oeis-a341860.R1.H1: hypothesis H1 of reduction oeis-a341860.R1

/-!
Finite range `n ≤ 196`. For each `n` a witness `k` is given by its factorization
`k = ∏ p ^ e` (distinct primes, `e ≥ 1`). Then `k ^ 2 = ∏ p ^ (2 e)` is a product of
pairwise coprime prime powers, so `carmichael (k ^ 2)` is the lcm of the
`carmichael (p ^ (2 e))` (`carmichael_mul`), each given by Mathlib's prime-power formulas.
The kernel checks primality (trial division), distinctness and `lcm = n * k` for each row.
-/

namespace O10A341860
open ArithmeticFunction

def lamPP (p a : ℕ) : ℕ :=
  if p = 2 then (if a ≤ 2 then 2 ^ (a - 1) else 2 ^ (a - 2)) else p ^ (a - 1) * (p - 1)

lemma carm_pp (p a : ℕ) (hp : p.Prime) (ha : 0 < a) : carmichael (p ^ a) = lamPP p a := by
  unfold lamPP
  split_ifs with h2 h3
  · subst h2; exact carmichael_two_pow_of_le_two h3
  · subst h2; exact carmichael_two_pow_of_ne_two (by omega)
  · rw [carmichael_pow_of_prime_ne_two a hp h2, Nat.totient_prime_pow hp ha]

def kL : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => p ^ e * kL t

def sqL : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => p ^ (2 * e) * sqL t

def lamL : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => Nat.lcm (lamPP p (2 * e)) (lamL t)

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def T : List (List (ℕ × ℕ)) := [
  [],
  [(3, 1)],
  [(2, 1), (7, 1)],
  [(5, 1)],
  [(2, 1), (11, 1)],
  [(7, 1)],
  [(2, 2), (29, 1)],
  [(2, 5)],
  [(2, 1), (19, 1)],
  [(11, 1)],
  [(2, 1), (23, 1)],
  [(13, 1)],
  [(2, 2), (53, 1)],
  [(2, 1), (29, 1)],
  [(2, 1), (31, 1)],
  [(17, 1)],
  [(2, 1), (3, 1), (103, 1)],
  [(19, 1)],
  [(2, 2), (3, 1), (229, 1)],
  [(5, 2)],
  [(2, 1), (43, 1)],
  [(23, 1)],
  [(2, 1), (47, 1)],
  [(3, 1), (73, 1)],
  [(2, 2), (101, 1)],
  [(2, 1), (53, 1)],
  [(2, 1), (3, 4)],
  [(29, 1)],
  [(2, 1), (59, 1)],
  [(31, 1)],
  [(2, 2), (3, 1), (373, 1)],
  [(2, 7)],
  [(2, 1), (67, 1)],
  [(3, 1), (103, 1)],
  [(2, 1), (71, 1)],
  [(37, 1)],
  [(2, 2), (149, 1)],
  [(2, 1), (3, 1), (229, 1)],
  [(2, 1), (79, 1)],
  [(41, 1)],
  [(2, 1), (83, 1)],
  [(43, 1)],
  [(2, 2), (173, 1)],
  [(5, 1), (23, 1)],
  [(2, 1), (11, 1), (19, 1)],
  [(47, 1)],
  [(2, 1), (3, 1), (283, 1)],
  [(7, 1), (17, 1)],
  [(2, 2), (197, 1)],
  [(2, 1), (101, 1)],
  [(2, 1), (103, 1)],
  [(53, 1)],
  [(2, 1), (107, 1)],
  [(3, 4)],
  [(2, 1), (11, 2)],
  [(2, 1), (113, 1)],
  [(2, 2), (229, 1)],
  [(59, 1)],
  [(2, 2), (3, 1), (709, 1)],
  [(61, 1)],
  [(2, 1), (3, 1), (367, 1)],
  [(2, 1), (3, 1), (373, 1)],
  [(2, 1), (127, 1)],
  [(2, 8)],
  [(2, 1), (131, 1)],
  [(67, 1)],
  [(2, 2), (269, 1)],
  [(2, 1), (137, 1)],
  [(2, 1), (139, 1)],
  [(71, 1)],
  [(2, 2), (3, 1), (853, 1)],
  [(73, 1)],
  [(2, 2), (293, 1)],
  [(2, 1), (149, 1)],
  [(2, 1), (151, 1)],
  [(3, 1), (229, 1)],
  [(2, 2), (23, 1), (29, 1)],
  [(79, 1)],
  [(2, 2), (317, 1)],
  [(11, 1), (17, 1)],
  [(2, 1), (163, 1)],
  [(83, 1)],
  [(2, 1), (167, 1)],
  [(5, 1), (43, 1)],
  [(2, 1), (3, 1), (11, 1), (103, 1)],
  [(2, 1), (173, 1)],
  [(2, 1), (7, 1), (59, 1)],
  [(89, 1)],
  [(2, 1), (179, 1)],
  [(11, 1), (19, 1)],
  [(2, 1), (3, 1), (547, 1)],
  [(5, 1), (47, 1)],
  [(2, 2), (373, 1)],
  [(3, 1), (283, 1)],
  [(2, 1), (191, 1)],
  [(97, 1)],
  [(2, 2), (389, 1)],
  [(2, 1), (197, 1)],
  [(2, 1), (199, 1)],
  [(101, 1)],
  [(2, 1), (3, 1), (607, 1)],
  [(103, 1)],
  [(2, 1), (3, 1), (619, 1)],
  [(3, 1), (313, 1)],
  [(2, 1), (211, 1)],
  [(107, 1)],
  [(2, 1), (3, 1), (643, 1)],
  [(109, 1)],
  [(2, 2), (5, 1), (1091, 1)],
  [(11, 2)],
  [(2, 1), (223, 1)],
  [(113, 1)],
  [(2, 1), (227, 1)],
  [(2, 1), (229, 1)],
  [(2, 1), (11, 1), (47, 1)],
  [(5, 1), (59, 1)],
  [(2, 1), (19, 1), (79, 1)],
  [(2, 1), (3, 1), (709, 1)],
  [(2, 1), (239, 1)],
  [(7, 1), (41, 1)],
  [(2, 1), (3, 1), (727, 1)],
  [(3, 1), (367, 1)],
  [(2, 1), (7, 1), (83, 1)],
  [(3, 1), (373, 1)],
  [(2, 1), (251, 1)],
  [(127, 1)],
  [(2, 2), (509, 1)],
  [(2, 9)],
  [(2, 2), (7, 1), (173, 1)],
  [(131, 1)],
  [(2, 1), (263, 1)],
  [(13, 1), (23, 1)],
  [(2, 2), (3, 1), (1597, 1)],
  [(2, 1), (269, 1)],
  [(2, 1), (271, 1)],
  [(137, 1)],
  [(2, 1), (3, 1), (823, 1)],
  [(139, 1)],
  [(2, 2), (557, 1)],
  [(11, 1), (29, 1)],
  [(2, 1), (283, 1)],
  [(2, 2), (569, 1)],
  [(2, 2), (23, 1), (53, 1)],
  [(17, 1), (19, 1)],
  [(2, 1), (11, 1), (59, 1)],
  [(2, 1), (293, 1)],
  [(2, 1), (7, 3)],
  [(149, 1)],
  [(2, 2), (3, 1), (1789, 1)],
  [(151, 1)],
  [(2, 1), (3, 1), (907, 1)],
  [(3, 1), (457, 1)],
  [(2, 1), (307, 1)],
  [(2, 1), (23, 1), (29, 1)],
  [(2, 1), (311, 1)],
  [(157, 1)],
  [(2, 2), (5, 1), (1571, 1)],
  [(2, 1), (317, 1)],
  [(2, 1), (7, 1), (107, 1)],
  [(2, 7), (11, 1)],
  [(2, 2), (29, 1), (47, 1)],
  [(163, 1)],
  [(2, 2), (653, 1)],
  [(5, 1), (83, 1)],
  [(2, 1), (331, 1)],
  [(167, 1)],
  [(2, 1), (3, 1), (7, 1), (2339, 1)],
  [(2, 1), (337, 1)],
  [(2, 2), (677, 1)],
  [(3, 1), (11, 1), (103, 1)],
  [(2, 1), (19, 2)],
  [(173, 1)],
  [(2, 1), (347, 1)],
  [(7, 1), (59, 1)],
  [(2, 2), (701, 1)],
  [(17, 1), (23, 1)],
  [(2, 2), (709, 1)],
  [(179, 1)],
  [(2, 1), (359, 1)],
  [(181, 1)],
  [(2, 1), (3, 1), (1087, 1)],
  [(3, 1), (547, 1)],
  [(2, 1), (367, 1)],
  [(2, 5), (47, 1)],
  [(2, 2), (11, 1), (149, 1)],
  [(2, 1), (373, 1)],
  [(2, 1), (3, 1), (1123, 1)],
  [(3, 1), (5, 1), (283, 1)],
  [(2, 1), (379, 1)],
  [(191, 1)],
  [(2, 1), (383, 1)],
  [(193, 1)],
  [(2, 2), (773, 1)],
  [(2, 1), (389, 1)],
  [(2, 1), (11, 1), (79, 1)],
  [(197, 1)]]

lemma sqL_eq (l : List (ℕ × ℕ)) : sqL l = kL l ^ 2 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨p, e⟩ := a
    simp only [sqL, kL, ih, mul_pow, ← pow_mul, mul_comm e 2]

def validB : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: t => ptest p && 1 ≤ e && !(t.map Prod.fst).contains p && validB t

lemma cop (p : ℕ) (hp : p.Prime) (t : List (ℕ × ℕ)) (ht : validB t = true)
    (hn : (t.map Prod.fst).contains p = false) : Nat.Coprime p (sqL t) := by
  induction t with
  | nil => simp [sqL]
  | cons a t ih =>
    obtain ⟨q, f⟩ := a
    simp only [validB, Bool.and_eq_true, Bool.not_eq_true'] at ht
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at hn
    have hq : q.Prime := (ptest_iff q).mp ht.1.1.1
    have hpq : p ≠ q := by
      intro h; subst h; simp at hn
    simp only [sqL]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hq).mpr hpq))
      (ih ht.2 hn.2)

lemma carm_L (l : List (ℕ × ℕ)) (h : validB l = true) : carmichael (sqL l) = lamL l := by
  induction l with
  | nil =>
    simp only [sqL, lamL]
    simpa using carmichael_two_pow_of_le_two (n := 0) (by norm_num)
  | cons a t ih =>
    obtain ⟨p, e⟩ := a
    simp only [validB, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hp : p.Prime := (ptest_iff p).mp h.1.1.1
    have he : 1 ≤ e := by simpa using h.1.1.2
    simp only [sqL, lamL]
    rw [carmichael_mul (Nat.Coprime.pow_left _ (cop p hp t h.2 h.1.2)),
      carm_pp p (2 * e) hp (by omega), ih h.2]

def ok (n : ℕ) : Bool :=
  let l := T.getD (n - 1) []
  validB l && lamL l == n * kL l && 0 < kL l

set_option maxRecDepth 100000 in
theorem all_ok : (List.range' 1 196).all ok = true := by decide +kernel

end O10A341860

theorem OMA.solution : OMA.R_oeis_a341860_R1.H1 := by
  unfold OMA.R_oeis_a341860_R1.H1
  intro n h1 h2
  have h := List.all_eq_true.mp O10A341860.all_ok n (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  unfold O10A341860.ok at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨O10A341860.kL (O10A341860.T.getD (n - 1) []), h.2, ?_⟩
  rw [← O10A341860.sqL_eq, O10A341860.carm_L _ h.1.1, h.1.2]
