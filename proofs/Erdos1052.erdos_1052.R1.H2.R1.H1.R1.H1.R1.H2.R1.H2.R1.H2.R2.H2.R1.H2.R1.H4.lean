import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
/- References:
Mason Hargrave, exponent-13 window proof, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1.lean
aroth01, least-prime window search, 2026, https://github.com/lefttosolve2/open-math-agents/pull/48667
-/
namespace OMA.Erdos1052_LowEvenResidue


theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h


end OMA.Erdos1052_LowEvenResidue

namespace OMA.P_Erdos1052_low_even_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow)
open OMA.Erdos1052_LowEvenResidue (dvd257)

-- Section 1. The checks, as functions that the kernel evaluates. They are written with the kernel's own
-- arithmetic on numerals (`Nat.mul`, `Nat.beq`, ...) and avoid `Nat.log2`.

/-- The product of the odd primes up to 47. -/
def PRIM : ℕ := 307444891294245705

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ f, b, e => Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v

/-- A certificate that `v` is not prime: a prime factor up to 47 (for `v > 47`), or the failure of Fermat's test
to the base 3. -/
def comp (fu v : ℕ) : Bool :=
  or (and (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v PRIM) 1)))
    (and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1)))

/-- Membership in a list of numbers. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

/-- From the power of two `pw` that brings `w` into `(N, 2 * N]`, the one for `cw = c * w`, where `pc` is the power
of two with `pc ≤ c < 2 * pc`. -/
def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

/-- The candidates `2 ^ i * (w * d) - 1` of the window `(N, 2 * N)`, for the products `d` of the first components
of a sublist; `pw` is the power of two for `w`. -/
def gen (N : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc =>
    cond (and (Nat.blt N (Nat.mul pw w)) (Nat.blt (Nat.mul pw w) (Nat.mul 2 N))) (Nat.sub (Nat.mul pw w) 1 :: acc) acc
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc)

/-- The same for `w`, `3 * w`, `3 ^ 2 * w`, ... as long as the ledger allows the power of `3`. -/
def genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 14)) 0)))
      (genZ N OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc

/-- The numbers known not to be simple primes of `n`. -/
def isBad (v : ℕ) : Bool := or (Nat.beq v 3) (or (Nat.beq v 23) (or (Nat.beq v 47) (or (Nat.beq v 53) (Nat.beq v 61))))

/-- A candidate that needs no attention: certainly not prime, known not to be a simple prime, or one of the listed
members. -/
def dead (fu : ℕ) (F : List ℕ) (v : ℕ) : Bool := or (comp fu v) (or (isBad v) (memB v F))

/-- The first member of the list that is not dead, with the members after it. -/
def firstLive (fu : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | v :: r => cond (dead fu F v) (firstLive fu F r) (some (v, r))

/-- The open members that do not divide `y1`. -/
def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

/-- The primes known to divide no `p + 1`. -/
def isClosed (y : ℕ) : Bool := or (Nat.beq y 398581) (Nat.beq y 257)

/-- The new member `y` of the window of `N` joins the open members, with its power of two, unless it is closed. -/
def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

/-- The candidates that remain possible once `y` is a member: not `y`, sharing no member with `y + 1` (`D` is
`gcd (y + 1) Pi`), and within the ledger. -/
def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 14)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

/-- The members that are at least `N`. -/
def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

/-- The weight of the known members alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 1594323) Pi) (Nat.mul 1594324 S)

/-- `ledgerGo S k r`: the first `t ≥ r` with `3 ^ (14)` dividing `3 ^ (t + 1) * S`, at most `r + k`. -/
def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 14)) 0) r (ledgerGo S k (Nat.succ r))

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 13 0

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
def lowOkA (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 64) 1) 1594324) S)
        (Nat.pow (Nat.succ N) (Nat.succ (Nat.add (List.length OQ) (ledgerLeftA S)))))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 64)) 1594323) Pi)
        (Nat.pow (Nat.sub N 1) (Nat.add (List.length OQ) (ledgerLeftA S)))) (Nat.sub N 3)))

/-- The next window starts at `2 * N - 1`. -/
def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1
/-- The power of two of the next window. -/
def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN
/-- The number of steps of the Fermat test in the next window. -/
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

/-- Equality of lists of numbers. -/
def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

/-- Equality of lists of pairs of numbers. -/
def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

/-- Is the state at the start of a window one of the listed states (proved by another evaluation)? -/
def isHole : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)) → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqL h.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2 OQ)))))))
      (isHole t Pi N S PN fu F OQ)

/-- The search with fuel. A step is a contradiction of one of the two kinds; or a split on the first live candidate
`y` of the window (with `y` as a member, or without it); or, when no candidate is left, the next window, which is
either a listed state or searched in turn. -/
def search (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, N, PN, fu, F, OQ, S, Pi, l =>
    or (upOkA Pi S) (or (lowOkA OQ S Pi N)
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (search holes f (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 14 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (search holes f N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (search holes f N PN fu F OQ S Pi r)))

-- Section 2. The same functions in the usual notation (all by unfolding).

theorem powMod_zero (v b e : ℕ) : powMod v 0 b e = 1 % v := rfl
theorem powMod_succ (v f b e : ℕ) :
    powMod v (f + 1) b e = (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v := rfl
theorem comp_eq (fu v : ℕ) : comp fu v =
    ((Nat.blt 47 v && !(Nat.beq (Nat.gcd v PRIM) 1)) || (Nat.blt 3 v && !(Nat.beq (powMod v fu 3 (v - 1)) 1))) := rfl
theorem memB_cons (v x : ℕ) (t : List ℕ) : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl
theorem gen_nil (N w pw : ℕ) (acc : List ℕ) : gen N [] w pw acc =
    cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N)) ((pw * w - 1) :: acc) acc := rfl
theorem gen_cons (N : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) : gen N (e :: t) w pw acc =
    cond (Nat.ble (e.1 * w) N) (gen N t (e.1 * w) (stepP N (e.1 * w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc) := rfl
theorem genZ_zero (N : ℕ) (OQ : List (ℕ × ℕ)) (S w pw : ℕ) (acc : List ℕ) : genZ N OQ S 0 w pw acc = acc := rfl
theorem genZ_succ (N : ℕ) (OQ : List (ℕ × ℕ)) (S k w pw : ℕ) (acc : List ℕ) : genZ N OQ S (k + 1) w pw acc =
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 14) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl
theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 14) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (2 * 1594323 * Pi) (1594324 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 14) 0) r (ledgerGo S k (r + 1)) := rfl
theorem lowOkA_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : lowOkA OQ S Pi N =
    (Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * 1594324 * S * (N + 1) ^ (OQ.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 1594323 * Pi * (N - 1) ^ (OQ.length + ledgerLeftA S) * (N - 3))) := rfl
theorem advN_eq (N : ℕ) : advN N = 2 * N - 1 := rfl
theorem advP_eq (PN N' : ℕ) : advP PN N' = cond (Nat.ble (2 * PN) N') (2 * PN) PN := rfl
theorem advFu_eq (fu N' : ℕ) : advFu fu N' = cond (Nat.ble (2 * N') (256 ^ fu)) fu (fu + 1) := rfl

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hlt
    rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have h2 : Nat.blt a b = true := by
      rw [Nat.blt_eq]
      exact not_le.mp hlt
    rw [h2] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb
      exact absurd hb (not_lt.mpr h)

-- Section 3. The setting.

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  forbidden23 : 23 ∉ P
  forbidden47 : 47 ∉ P
  forbidden53 : 53 ∉ P
  forbidden61 : 61 ∉ P
  E : (2 ^ m + 1) * 1594324 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc398581 : ∀ p ∈ P, ¬ 398581 ∣ p + 1
  hc257 : ∀ p ∈ P, ¬ 257 ∣ p + 1
  led : ¬ 3 ^ 14 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

/-- What the numbers of a state say about the list `X` of known simple primes. -/
structure Base (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu

/-- The state at the start of a window: every simple prime below `N` is in `X`, and the members of `X` that are
at least `N` are listed in `F`. -/
structure Inv (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

/-- The state inside a window: every simple prime below `2 * N - 1` is in `X` or among the candidates `l` still
to be decided. -/
structure Win (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * N → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * N
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, N ≤ v ∧ v + 1 < 2 * N

-- Section 4. Elementary lemmas.

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero, powMod_zero]
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    rw [powMod_succ, powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prim_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p PRIM = 1 := by
  have hP : PRIM = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem not_comp {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) : comp fu p = false := by
  rw [comp_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
  refine ⟨?_, ?_⟩
  · by_cases h47 : 47 < p
    · right
      rw [prim_coprime hp h47]
      rfl
    · left
      rw [blt_false]
      omega
  · by_cases h3 : 3 < p
    · right
      have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
      have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at h
      have h1 : 3 ^ (p - 1) % p = 1 := by
        have h2 : 3 ^ (p - 1) % p = 1 % p := h
        rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
        exact h2
      rw [powMod_eq p fu 3 (p - 1) hfu, h1]
      rfl
    · left
      rw [blt_false]
      omega

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    rw [memB_cons, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem firstLive_none (fu : ℕ) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu F l = none → ∀ v ∈ l, dead fu F v = true
  | [], _, v, hv => absurd hv List.not_mem_nil
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : dead fu F u
    · rw [hd, cond_false] at h
      exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact firstLive_none fu F r h v hv

theorem firstLive_some (fu : ℕ) (F : List ℕ) : ∀ (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive fu F l = some (y, r) →
    ∃ pre : List ℕ, l = pre ++ y :: r ∧ (∀ v ∈ pre, dead fu F v = true) ∧ dead fu F y = false
  | [], y, r, h => by
    have h0 : firstLive fu F [] = none := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | u :: t, y, r, h => by
    rw [firstLive_cons] at h
    cases hd : dead fu F u
    · rw [hd, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun v hv => absurd hv List.not_mem_nil, hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact hpre v hv

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem mem_keepR (y D S2 : ℕ) : ∀ (t : List ℕ) (v : ℕ), v ∈ keepR y D S2 t ↔
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 14 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 14) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 14 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 14) 0))) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)⟩
        rw [hb] at hd
        exact absurd hd (by simp)
      rw [cond_false, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 14 ∣ (a + 1) * S2 :=
        ⟨hd.1, Nat.eq_of_beq_eq_true hd.2.1, fun h0 => hd.2.2 (Nat.mod_eq_zero_of_dvd h0)⟩
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]
    simp
  | a :: t, x => by
    rw [keepGe_cons]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqL [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqL (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqP [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqP (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) (Pi N S PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)), isHole hs Pi N S PN fu F OQ = true → (Pi, N, S, PN, fu, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu F OQ = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7) :: t, Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7) :: t) Pi N S PN fu F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqL a6 F && eqP a7 OQ)))))) || isHole t Pi N S PN fu F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, eqL_eq _ _ h6, eqP_eq _ _ h7]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ _ _ h)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 398581 ∧ c ≠ 257 := by
  unfold isClosed
  simp only [Bool.or_eq_false_iff, beq_false_iff]

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx
    rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]
    exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd
  rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 14 ∣ 3 ^ a * s) :
    3 ^ 14 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 14 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by
    have h0 : ledgerGo S 0 r = r := rfl
    rw [h0]
    omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 14) 0
    · rw [cond_false]
      exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]
      by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 14 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 13 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)

-- Section 5. The candidates.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw
  subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by
      rw [pow_succ]
      exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt
      omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5
      exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N t w pw acc
  | [], w, pw, acc, v, h => by
    rw [gen_nil]
    cases (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact List.mem_cons_of_mem _ h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons]
    cases Nat.ble (e.1 * w) N
    · rw [cond_false]
      exact acc_sub_gen N t w pw acc v h
    · rw [cond_true]
      exact acc_sub_gen N t _ _ _ v (acc_sub_gen N t w pw acc v h)

theorem gen_bounds (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ gen N t w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | [], w, pw, acc, v, h => by
    rw [gen_nil] at h
    cases hb : (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hb
      rcases List.mem_cons.mp h with rfl | h
      · right
        omega
      · exact Or.inl h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons] at h
    cases hb : Nat.ble (e.1 * w) N
    · rw [hb, cond_false] at h
      exact gen_bounds N t w pw acc v h
    · rw [hb, cond_true] at h
      rcases gen_bounds N t _ _ _ v h with h | h
      · exact gen_bounds N t w pw acc v h
      · exact Or.inr h

theorem mem_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → T - 1 ∈ gen N t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2 => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    subst hd
    rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]
      rw [ha] at h1 h2
      rw [hT] at hNT hT2
      exact pow_unique h1 h2 hNT hT2
    have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]
      exact ⟨hNT, hT2⟩
    rw [gen_nil, hEq, hg, cond_true]
    exact List.mem_cons_self
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2 => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd
    rw [gen_cons]
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT
          omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (e.1 * w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]
        exact hle
      · rw [hT]
        ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2
      cases hg : Nat.ble (e.1 * w) N
      · rw [cond_false]
        exact ih
      · rw [cond_true]
        exact acc_sub_gen N t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ]
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 14) 0))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 14) 0))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N OQ S k _ _ _ v h with h | h
      · exact gen_bounds N OQ w pw acc v h
      · exact Or.inr h

theorem mem_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 14 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → T - 1 ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2 => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT
        omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT
        omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 3 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 14) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]
      exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2
      · rw [mul_comm]
        exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N := by
        have h3 : 3 * w ≤ 3 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2
      · rw [e]
        exact hle
      · rw [e]
        exact hled
      · rw [e]
        exact hT

/-- A simple prime of the window `[N, 2 * N - 1)` outside `X` is one of the candidates. -/
theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ genZ N OQ S 14 1 (2 * PN) [] := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc398581 p hp (e ▸ hcp), fun e => C.hc257 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 14 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 14 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ i * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 14 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 14 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN'
  rwa [Nat.add_sub_cancel] at hmem

theorem bad_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p : ℕ} (hp : p ∈ P) : isBad p = false := by
  unfold isBad
  simp only [Bool.or_eq_false_iff, beq_false_iff]
  exact ⟨fun e => C.hz (e ▸ hp), fun e => C.forbidden23 (e ▸ hp), fun e => C.forbidden47 (e ▸ hp), fun e => C.forbidden53 (e ▸ hp), fun e => C.forbidden61 (e ▸ hp)⟩

/-- A simple prime of the window that the scan skips is one of the listed members. -/
theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {N fu : ℕ} {F : List ℕ} (hfu : 2 * N ≤ 256 ^ fu)
    {p : ℕ} (hp : p ∈ P) (hpb : p + 1 < 2 * N) (hd : dead fu F p = true) : p ∈ F := by
  rw [dead_eq, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hd | hd | hd
  · rw [not_comp (C.hP p hp).1 (by omega)] at hd
    exact absurd hd (by simp)
  · rw [bad_false C hp] at hd
    exact absurd hd (by simp)
  · exact (memB_iff p F).mp hd

-- Section 6. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [upOkA_eq, b.hS, b.hPi, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 1594323 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 1594324 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 1594324 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 1594323 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 1594324 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 1594323 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hchk : lowOkA OQ S Pi N = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [lowOkA_eq, b.hS, b.hPi, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc398581 q hqP (e ▸ (hg q).1), fun e => C.hc257 q hqP (e ▸ (hg q).1)⟩,
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ OQ.length := by
    have hlen : (OQ.map Prod.fst).toFinset.card ≤ OQ.length :=
      (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))
    refine (Finset.card_le_card_of_injOn g (t := (OQ.map Prod.fst).toFinset) ?_ ?_).trans hlen
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 14 ∣
      3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      ledgerLeftA (succProd X) := ledger_spec hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 7. The search is sound.

theorem win_cl {P : Finset ℕ} {X : List ℕ} {N PN fu : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l) : ∀ p ∈ P, p < N → p ∈ X := fun p hp hpN => by
  rcases w.cov p hp (by omega) with h | h
  · exact h
  · have := (w.lb p h).1
    omega

/-- The start of a window: the candidates are those of `genZ`. -/
theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv P X N PN fu F OQ S Pi) :
    Win P X N PN fu F OQ S Pi (genZ N OQ S 14 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 14 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
    rcases genZ_bounds N OQ S _ _ _ _ v hv with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  refine ⟨i.base, fun p hp hp2 => ?_, fun x hx => ?_, fun v hv hvX => i.fge v hvX (hbnd v hv).1, hbnd⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i.base i.cl hp hpN hp2 hpX)
  · by_cases hxN : N ≤ x
    · exact Or.inl (i.fge x hx hxN)
    · right
      omega

/-- When no candidate of the window is left, the next window starts. -/
theorem adv_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l)
    (hall : ∀ v ∈ l, dead fu F v = true) :
    Inv P X (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi := by
  have b := w.base
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hf := b.hfu
  rw [advN_eq]
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, ?_, ?_, ?_, ?_⟩,
    fun p hp hpN => ?_, fun x hx hxN => ?_⟩
  · rw [advP_eq]
    cases Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ⟨kp, hkp⟩
    · rw [cond_true]
      exact ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ble_false.mp hb
    · rw [cond_true]
      omega
  · rw [advFu_eq]
    cases hb : Nat.ble (2 * (2 * N - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · exact b.fX p (live_of_mem C hf hp (by omega) (hall p h))
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxN⟩
    · omega

/-- The candidate `y` is a simple prime: it joins the members. -/
theorem incl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hy : dead fu F y = false) (hyP : y ∈ P) :
    Win P (y :: X) N PN fu F (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
      (keepR y (Nat.gcd (y + 1) Pi) ((y + 1) * S) r) := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [dead_eq, (memB_iff y F).mpr hF, Bool.or_true, Bool.or_true] at hy
    exact absurd hy (by simp)
  have hyp := (C.hP y hyP).1
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  refine ⟨⟨hXP', hnd', hS', by rw [List.prod_cons, b.hPi], fun e he => ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu⟩, fun p hp hpb => ?_,
    fun x hx => ?_, fun v hv hvX => ?_, fun v hv => w.lb v (hrl v ((mem_keepR _ _ _ r v).mp hv).1)⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]
          exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]
          have := Nat.le_of_ble_eq_true hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]
      exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]
        exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]
        exact ⟨e, hk, hec⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h))))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ List.mem_cons_self)
          · by_cases hpX : p ∈ X
            · exact Or.inl (List.mem_cons_of_mem _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (Nat.gcd_dvd_left _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]
                  exact (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (Nat.prime_dvd_prime_iff_eq hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (Finset.singleton_subset_iff.mpr hp)
                  (fun q hq => by
                    rw [Finset.mem_singleton.mp hq]
                    exact fun hm => (List.mem_cons.mp hm).elim hpy hpX)
                rw [Finset.prod_singleton, ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases List.mem_cons.mp hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h

/-- The candidate `y` is not a simple prime: it is dropped. -/
theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hyP : y ∉ P) : Win P X N PN fu F OQ S Pi r := by
  have b := w.base
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  refine ⟨b, fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX, fun v hv => w.lb v (hrl v hv)⟩
  rcases w.cov p hp hpb with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h)))
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hp hyP
      · exact Or.inr h

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False) :
    ∀ (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ), 1 ≤ N →
      Win P X N PN fu F OQ S Pi l → search holes f N PN fu F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, N, PN, fu, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact up_kill C w.base h
    · exact low_kill C w.base (win_cl hN w) h
    · split at h
      · rename_i hnone
        have hi := adv_inv C hN w (firstLive_none fu F l hnone)
        have hN' : 1 ≤ advN N := by
          rw [advN_eq]
          omega
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact hh _ _ _ _ _ _ _ (isHole_mem _ _ _ _ _ _ _ _ h) X hi
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C hN' hi) h
      · rename_i y r hsome
        obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu F l y r hsome
        subst hl
        rw [Bool.and_eq_true] at h
        by_cases hyP : y ∈ P
        · exact sound C holes hh f _ _ _ _ _ _ _ _ (y :: X) hN (incl_win C w hpre hy hyP) h.1
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN (excl_win C w hpre hyP) h.2

/-- One evaluation of the search, started at the beginning of a window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 1 ≤ N)
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 14 1 (2 * PN) []) = true) :
    ∀ X, Inv P X N PN fu F OQ S Pi → False :=
  fun X i => sound C holes hh f N PN fu F OQ S Pi _ X hN (win_of_inv C hN i) h

/-- The open members of a list with their powers of two, for the root of the search. -/
def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ Nat.log2 c))

/-- The root: the state made from a list of simple primes that contains all those below `N`. -/
theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv P X N (2 ^ Nat.log2 N) fu (keepGe N X) (mkOQ X) (succProd X) X.prod := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨hXP, hn, rfl, rfl, fun e he => ?_, fun c hc => ⟨(c, 2 ^ Nat.log2 c), ?_, rfl⟩,
    fun x hx => ((mem_keepGe N X x).mp hx).1, ⟨_, rfl⟩, Nat.log2_self_le hN0, ?_, hfu⟩, hcl,
    fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    have hcX := (mem_opens_iff.mp hc).1
    have hc0 : c ≠ 0 := (C.hP c (hXP c hcX)).1.ne_zero
    refine ⟨hcX, Nat.log2 c, rfl, Nat.log2_self_le hc0, ?_⟩
    have h1 : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega
  · exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega

/-- The starting list of forced simple primes. -/
def x0 : List ℕ := [71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]


abbrev WindowState := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)

def ClosedAt (P : Finset ℕ) (s : WindowState) : Prop :=
  ∀ X, Inv P X s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 s.2.2.1 s.1 → False

def checkAt (holes : List WindowState) (f : ℕ) (s : WindowState) : Bool :=
  let (pi, n, sum, pn, fu, fixed, opened) := s
  search holes f n pn fu fixed opened sum pi (genZ n opened sum 14 1 (2 * pn) [])

theorem closeAt {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (s : WindowState) (holes : List WindowState)
    (f : ℕ) (hN : 1 ≤ s.2.1) (hc : checkAt holes f s = true)
    (hh : ∀ t ∈ holes, ClosedAt P t) : ClosedAt P s := by
  obtain ⟨pi,n,sum,pn,fu,fixed,opened⟩ := s
  apply chunk_sound C holes _ f n pn fu fixed opened sum pi hN hc
  intro pi n sum pn fu fixed opened hmem
  exact hh _ hmem

theorem closedCons {P : Finset ℕ} {t : WindowState} {ts : List WindowState}
    (ht : ClosedAt P t) (hs : ∀ s ∈ ts, ClosedAt P s) : ∀ s ∈ t :: ts, ClosedAt P s := by
  intro s hm
  rcases List.mem_cons.mp hm with rfl | h
  · exact ht
  · exact hs _ h

theorem closedNil {P : Finset ℕ} : ∀ s ∈ ([] : List WindowState), ClosedAt P s := by simp

def s0 : WindowState := (30811503979878817115537705733404102673535066142793135739115, 2097153, 61622946177857458999058665349370994739591718207494459228160, 2097152, 3, [], [(524287, 262144), (438271, 262144), (131071, 65536), (63487, 32768), (8191, 4096), (761, 512), (191, 128), (71, 64)])
theorem w0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s0 :=
  closeAt C s0 [] 45 (by decide) (by decide +kernel) closedNil

def s1 : WindowState := (22808384958823339459703051333075046321599680336195168700145816054486846866288458227515, 268435457, 45616741102320927241181462784549849884355910827022402966679782608392274786683128381440, 268435456, 4, [], [(33554167, 16777216), (2096893, 1048576), (1048573, 524288), (63487, 32768), (761, 512), (191, 128), (107, 64), (71, 64)])
theorem w1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s1 :=
  closeAt C s1 [] 26 (by decide) (by decide +kernel) closedNil

def s2 : WindowState := (73708342357107830927289647188772086758557649244903346984555, 1048577, 147416341163209826711825212580811278595793155326398106173440, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (63487, 32768), (761, 512), (191, 128), (107, 64), (71, 64)])
theorem w2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s2 :=
  closeAt C s2 [] 41 (by decide) (by decide +kernel) closedNil

def s3 : WindowState := (134091445892452514359333539099337500880135413995, 262145, 268181499484828364308830635036241727679165890560, 262144, 3, [398581], [(131071, 65536), (63487, 32768), (8191, 4096), (761, 512), (191, 128), (107, 64), (71, 64)])
theorem w3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s3 :=
  closeAt C s3 [s0, s1, s2] 39 (by decide) (by decide +kernel) (closedCons (w0 C) (closedCons (w1 C) (closedCons (w2 C) closedNil)))

def s4 : WindowState := (1023044349188245411718332347348669811629845, 131073, 2046062465551974215002675133027967282708480, 131072, 3, [398581], [(63487, 32768), (8191, 4096), (761, 512), (191, 128), (107, 64), (71, 64)])
theorem w4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s4 :=
  closeAt C s4 [] 39 (by decide) (by decide +kernel) closedNil

def s5 : WindowState := (228236579686932933579850072748964507420547717985, 131073, 456467823798663097025278101110231123621251645440, 131072, 3, [398581], [(131071, 65536), (108061, 65536), (8191, 4096), (191, 128), (107, 64), (31, 16)])
theorem w5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s5 :=
  closeAt C s5 [] 40 (by decide) (by decide +kernel) closedNil

def s6 : WindowState := (6967925283956535077853796981204958412920814342613315250487872285, 1048577, 13935829249295174353373054540160901502450009321396390636719964160, 1048576, 3, [], [(524221, 262144), (219133, 131072), (131071, 65536), (761, 512), (191, 128), (71, 64), (31, 16)])
theorem w6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s6 :=
  closeAt C s6 [] 38 (by decide) (by decide +kernel) closedNil

def s7 : WindowState := (6968802553407284153749532464142039390705475341975440153546948895, 1048577, 13937583782165701499329009501226348239708578592840954508098928640, 1048576, 3, [], [(524287, 262144), (262111, 131072), (219133, 131072), (131071, 65536), (761, 512), (191, 128), (71, 64), (31, 16)])
theorem w7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s7 :=
  closeAt C s7 [] 37 (by decide) (by decide +kernel) closedNil

def s8 : WindowState := (37666669205756129378034305321945328360008756783422565482067937804421352898605269977689338582356635, 134217729, 75333290713892696856866171680483808014852733410108312002891655559037407428175244381281229188628480, 134217728, 4, [], [(33554167, 16777216), (8126431, 4194304), (1163263, 1048576), (2096893, 1048576), (219133, 131072), (761, 512), (191, 128)])
theorem w8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s8 :=
  closeAt C s8 [] 42 (by decide) (by decide +kernel) closedNil

def s9 : WindowState := (13502066167030409919684878846441889427041334077363260609205295295, 1048577, 27004068577946046654949955908626049714435371023629349359441674240, 1048576, 3, [], [(1048447, 524288), (253951, 131072), (219133, 131072), (131071, 65536), (761, 512), (191, 128), (71, 64)])
theorem w9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s9 :=
  closeAt C s9 [s8] 41 (by decide) (by decide +kernel) (closedCons (w8 C) closedNil)

def s10 : WindowState := (12878158044260138967143669490629368415419505303904976225985, 262145, 25756230712392075386619036813104750750094779162752324730880, 262144, 3, [398581], [(253951, 131072), (219133, 131072), (131071, 65536), (8191, 4096), (761, 512), (191, 128), (71, 64)])
theorem w10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s10 :=
  closeAt C s10 [s9] 50 (by decide) (by decide +kernel) (closedCons (w9 C) closedNil)

def s11 : WindowState := (7728931143973549033726714395269771176781868702143757522867226445, 524289, 15457832837272363559310301397973011102047076112867976885504573440, 524288, 3, [], [(524287, 262144), (290701, 262144), (219133, 131072), (131071, 65536), (8191, 4096), (71, 64), (31, 16)])
theorem w11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s11 :=
  closeAt C s11 [] 35 (by decide) (by decide +kernel) closedNil

def s12 : WindowState := (8076074243680017241259178301768036057139025927496109679662128565, 1048577, 16152113668570574293161264892054330173183864442802787697211473920, 1048576, 3, [], [(524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (109567, 65536), (761, 512), (191, 128), (71, 64)])
theorem w12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s12 :=
  closeAt C s12 [] 47 (by decide) (by decide +kernel) closedNil

def s13 : WindowState := (15403918547818307990202271469191561219597331094412239249995, 262145, 30807711922780178629229097160442982050292710195165229219840, 262144, 3, [398581], [(253951, 131072), (262111, 131072), (131071, 65536), (109567, 65536), (761, 512), (191, 128), (71, 64)])
theorem w13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s13 :=
  closeAt C s13 [s12] 36 (by decide) (by decide +kernel) (closedCons (w12 C) closedNil)

def s14 : WindowState := (60657050170380537939217689511722974981777315680632245, 262145, 121313129736250073357284436273165724429391027419217920, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (109567, 65536), (761, 512), (191, 128), (71, 64), (31, 16)])
theorem w14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s14 :=
  closeAt C s14 [] 38 (by decide) (by decide +kernel) closedNil

def s15 : WindowState := (19691750858975898151736009139753157500464358901133327133245268110549081973965, 2097153, 39383458388005559643065323511544714950735703569576119734890808227399561379840, 2097152, 3, [], [(2096893, 1048576), (524287, 262144), (290701, 262144), (253951, 131072), (131071, 65536), (109567, 65536), (71, 64)])
theorem w15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s15 :=
  closeAt C s15 [] 60 (by decide) (by decide +kernel) closedNil

def s16 : WindowState := (58768684060639606846726278062315435901573497847905045, 262145, 117536442142214696882359820078603734473403393187512320, 262144, 3, [398581], [(253951, 131072), (131071, 65536), (109567, 65536), (8191, 4096), (761, 512), (191, 128), (71, 64)])
theorem w16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s16 :=
  closeAt C s16 [s15] 36 (by decide) (by decide +kernel) (closedCons (w15 C) closedNil)

def s17 : WindowState := (231417415409427829962182775662688612770075714795, 131073, 462829362014139273887820612078675239704366940160, 131072, 3, [398581], [(131071, 65536), (109567, 65536), (8191, 4096), (761, 512), (191, 128), (71, 64), (31, 16)])
theorem w17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s17 :=
  closeAt C s17 [s6, s7, s10, s11, s13, s14, s16] 37 (by decide) (by decide +kernel) (closedCons (w6 C) (closedCons (w7 C) (closedCons (w10 C) (closedCons (w11 C) (closedCons (w13 C) (closedCons (w14 C) (closedCons (w16 C) closedNil)))))))

def s18 : WindowState := (25753270236277050490321996123157329880248277305520193052385, 262145, 51506173282520383176708137337925052098150960967310618132480, 262144, 3, [398581], [(253951, 131072), (262111, 131072), (219133, 131072), (761, 512), (191, 128), (71, 64)])
theorem w18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s18 :=
  closeAt C s18 [] 38 (by decide) (by decide +kernel) closedNil

def s19 : WindowState := (1765588233929914549840794498116964185594645, 131073, 3531107803452600661375584503774072568545280, 131072, 3, [398581], [(109567, 65536), (8191, 4096), (761, 512), (191, 128), (71, 64), (31, 16)])
theorem w19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s19 :=
  closeAt C s19 [s18] 39 (by decide) (by decide +kernel) (closedCons (w18 C) closedNil)

def s20 : WindowState := (2500364217270077738666921547895298802936649474833323250498019297415680517691274745, 524289, 5000720011570198635006540457499189547764719592999311003966146597962548435054755840, 524288, 3, [], [(524287, 262144), (438271, 262144), (290701, 262144), (524221, 262144), (507901, 262144), (131071, 65536), (71, 64)])
theorem w20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s20 :=
  closeAt C s20 [] 47 (by decide) (by decide +kernel) closedNil

def s21 : WindowState := (140589032718047477709550060412273414619340961187330485, 262145, 281174356771869328902864861642477566901766119625850880, 262144, 3, [398581], [(253951, 131072), (262111, 131072), (131071, 65536), (761, 512), (191, 128), (107, 64), (71, 64)])
theorem w21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s21 :=
  closeAt C s21 [s20] 22 (by decide) (by decide +kernel) (closedCons (w20 C) closedNil)

def s22 : WindowState := (2112108713476026814297943501808834893444885, 131073, 4224128961139559669682942210122255035269120, 131072, 3, [398581], [(131071, 65536), (8191, 4096), (761, 512), (191, 128), (107, 64), (71, 64), (31, 16)])
theorem w22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s22 :=
  closeAt C s22 [s21] 31 (by decide) (by decide +kernel) (closedCons (w21 C) closedNil)

def s23 : WindowState := (16114233609845250393282598757992499435, 65537, 32227546395412900311912095719316520960, 65536, 3, [398581], [(8191, 4096), (761, 512), (191, 128), (107, 64), (71, 64), (31, 16)])
theorem w23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s23 :=
  closeAt C s23 [s5, s17, s19, s22] 36 (by decide) (by decide +kernel) (closedCons (w5 C) (closedCons (w17 C) (closedCons (w19 C) (closedCons (w22 C) closedNil))))

def s24 : WindowState := (1967309682559547111864558510315285, 4097, 3934026659596301307606456996986880, 4096, 2, [398581], [(761, 512), (191, 128), (107, 64), (71, 64), (31, 16)])
theorem w24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s24 :=
  closeAt C s24 [s3, s4, s23] 54 (by decide) (by decide +kernel) (closedCons (w3 C) (closedCons (w4 C) (closedCons (w23 C) closedNil)))

def s25 : WindowState := (1920776733431988835894043328730955, 8193, 3841096895983790253096068249026560, 8192, 2, [398581], [(743, 512), (191, 128), (127, 64), (107, 64), (71, 64)])
theorem w25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s25 :=
  closeAt C s25 [] 34 (by decide) (by decide +kernel) closedNil

def s26 : WindowState := (1026732170947728424613700796626327309821654571174515, 131073, 2053417173252274478013668116530724691833573060116480, 131072, 3, [398581], [(131071, 65536), (109567, 65536), (8191, 4096), (3407, 2048), (991, 512), (191, 128), (127, 64)])
theorem w26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s26 :=
  closeAt C s26 [] 35 (by decide) (by decide +kernel) closedNil

def s27 : WindowState := (71494196009939662519191313591017242529395, 65537, 142982711667510009119281431540340233338880, 65536, 3, [398581], [(8191, 4096), (3407, 2048), (991, 512), (191, 128), (127, 64), (107, 64)])
theorem w27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s27 :=
  closeAt C s27 [s26] 19 (by decide) (by decide +kernel) (closedCons (w26 C) closedNil)

def s28 : WindowState := (546096597449687820798182209522370827962403251796405300616045, 262145, 1092187749209759713692548251972891516189467446625760538787840, 262144, 3, [398581], [(131071, 65536), (73327, 65536), (36067, 32768), (16381, 8192), (991, 512), (107, 64)])
theorem w28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s28 :=
  closeAt C s28 [] 40 (by decide) (by decide +kernel) closedNil

def s29 : WindowState := (1575393033471182696373424871459818068908902655, 32769, 3150615996229545444745669483065676459073863680, 32768, 3, [398581], [(16381, 8192), (4583, 4096), (991, 512), (127, 64), (107, 64), (71, 64)])
theorem w29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s29 :=
  closeAt C s29 [s28] 45 (by decide) (by decide +kernel) (closedCons (w28 C) closedNil)

def s30 : WindowState := (13163759760291482437680628152495046936861014171633435545, 524289, 26327475414044751600625555499675361549867024466543902720, 524288, 3, [], [(524287, 262144), (24571, 16384), (8191, 4096), (7927, 4096), (191, 128), (127, 64), (107, 64), (71, 64)])
theorem w30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s30 :=
  closeAt C s30 [] 40 (by decide) (by decide +kernel) closedNil

def s31 : WindowState := (290938858568928710616500481045671435709056780530460993320693710133995215, 2097153, 581877181355158619054653316643755379361479621662744035923710216440381440, 2097152, 3, [], [(524287, 262144), (438271, 262144), (262111, 131072), (131071, 65536), (36067, 32768), (7927, 4096), (6143, 4096), (191, 128)])
theorem w31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s31 :=
  closeAt C s31 [] 35 (by decide) (by decide +kernel) closedNil

def s32 : WindowState := (1266163840534500132168691923935841279245802880635763471513295, 262145, 2532314741353663724919612739843374602851221240703295202263040, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (36067, 32768), (7927, 4096), (6143, 4096), (191, 128), (107, 64)])
theorem w32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s32 :=
  closeAt C s32 [s31] 44 (by decide) (by decide +kernel) (closedCons (w31 C) closedNil)

def s33 : WindowState := (1021852064264154224397620863411068149586718085, 65537, 2043613634884541930902829411608910188007915520, 65536, 3, [398581], [(8191, 4096), (7927, 4096), (6143, 4096), (191, 128), (127, 64), (107, 64), (71, 64)])
theorem w33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s33 :=
  closeAt C s33 [] 20 (by decide) (by decide +kernel) closedNil

def s34 : WindowState := (1021852064264154224397620863411068149586718085, 16385, 2043613634884541930902829411608910188007915520, 16384, 2, [398581], [(8191, 4096), (7927, 4096), (6143, 4096), (191, 128), (127, 64), (107, 64), (71, 64)])
theorem w34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s34 :=
  closeAt C s34 [s30, s32, s33] 47 (by decide) (by decide +kernel) (closedCons (w30 C) (closedCons (w32 C) (closedCons (w33 C) closedNil)))

def s35 : WindowState := (37073878284640829394124740948217437438491102788296820059482777838588782836002169663912417609715, 16777217, 74147700635930687975796945164391374166744263269259248505513505124600864607412667597293795409920, 16777216, 4, [], [(16777183, 8388608), (2029567, 1048576), (1572511, 1048576), (131071, 65536), (109567, 65536), (36067, 32768), (16381, 8192), (191, 128)])
theorem w35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s35 :=
  closeAt C s35 [] 45 (by decide) (by decide +kernel) closedNil

def s36 : WindowState := (692391763823824931299338123473978956923757434376672190772102971845528961165, 1048577, 1384780837575140510218033546441529414381071765583152557551468758546702663680, 1048576, 3, [], [(524287, 262144), (131071, 65536), (109567, 65536), (36067, 32768), (49141, 32768), (16381, 8192), (991, 512), (191, 128)])
theorem w36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s36 :=
  closeAt C s36 [s35] 23 (by decide) (by decide +kernel) (closedCons (w35 C) closedNil)

def s37 : WindowState := (51885070436560702965352194745737408414627941382605, 32769, 103763014043948753984724561139789472773847761551360, 32768, 3, [398581], [(24571, 16384), (16381, 8192), (991, 512), (191, 128), (127, 64), (107, 64), (71, 64)])
theorem w37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s37 :=
  closeAt C s37 [s36] 46 (by decide) (by decide +kernel) (closedCons (w36 C) closedNil)

def s38 : WindowState := (2561897365856125082598919163892835, 4097, 5121462527978387004128090998702080, 4096, 2, [398581], [(991, 512), (191, 128), (127, 64), (107, 64), (71, 64)])
theorem w38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s38 :=
  closeAt C s38 [s29, s34, s37] 38 (by decide) (by decide +kernel) (closedCons (w29 C) (closedCons (w34 C) (closedCons (w37 C) closedNil)))

def s39 : WindowState := (2585163840419904220584176754685, 1025, 5162764645139503028354930442240, 1024, 2, [398581], [(191, 128), (127, 64), (107, 64), (71, 64), (31, 16)])
theorem w39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s39 :=
  closeAt C s39 [] 57 (by decide) (by decide +kernel) closedNil

def s40 : WindowState := (30958123361638873946925189161422262676485, 131073, 61915826402333707764014931305446433095680, 131072, 3, [398581], [(9187, 8192), (283, 256), (127, 64), (107, 64), (31, 16)])
theorem w40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s40 :=
  closeAt C s40 [] 43 (by decide) (by decide +kernel) closedNil

def s41 : WindowState := (1217717927331885062275343202563533425797280712382177124399732609942389520456155, 8388609, 2435434116348930518942232622532911716524138595065558849753308464445436398141440, 8388608, 4, [], [(4194271, 2097152), (1048573, 524288), (98047, 65536), (126943, 65536), (8191, 4096), (6791, 4096), (127, 64), (107, 64)])
theorem w41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s41 :=
  closeAt C s41 [] 31 (by decide) (by decide +kernel) closedNil

def s42 : WindowState := (276879971384153868730670543636964669599629761399629569502864223785, 524289, 553758887382321923353967606962158994927397320455637142197480980480, 524288, 3, [], [(524287, 262144), (131071, 65536), (98047, 65536), (126943, 65536), (8191, 4096), (6791, 4096), (127, 64), (107, 64)])
theorem w42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s42 :=
  closeAt C s42 [s41] 38 (by decide) (by decide +kernel) (closedCons (w41 C) closedNil)

def s43 : WindowState := (590157475785476885365810188591850357625544906922382384432855, 131073, 1180309185095972719493786962622719955588388334204634907279360, 131072, 3, [398581], [(131071, 65536), (109567, 65536), (126943, 65536), (8191, 4096), (6791, 4096), (383, 256), (127, 64)])
theorem w43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s43 :=
  closeAt C s43 [] 40 (by decide) (by decide +kernel) closedNil

def s44 : WindowState := (4648995815330320579833548825786773257489935694936958985, 131073, 9297872960486298836445889231651121404622418816207421440, 131072, 3, [398581], [(131071, 65536), (109567, 65536), (8191, 4096), (6791, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s44 :=
  closeAt C s44 [] 41 (by decide) (by decide +kernel) closedNil

def s45 : WindowState := (323722415129755074521434543098926407714436105, 65537, 647425718430485321292106322014660576558448640, 65536, 3, [398581], [(8191, 4096), (6791, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s45 :=
  closeAt C s45 [s42, s43, s44] 52 (by decide) (by decide +kernel) (closedCons (w42 C) (closedCons (w43 C) (closedCons (w44 C) closedNil)))

def s46 : WindowState := (59360000860662459504396014570345296985323261830807648042183245, 4194305, 118719910500077395435546824244715596816887511635126605882327040, 4194304, 3, [], [(1572607, 1048576), (1015423, 524288), (131071, 65536), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s46 :=
  closeAt C s46 [] 42 (by decide) (by decide +kernel) closedNil

def s47 : WindowState := (59215055300007480959535867886558358519181599403112552339008845, 4194305, 118430019785849630348206241082796219647385100325582914023587840, 4194304, 3, [], [(1568767, 1048576), (1015423, 524288), (131071, 65536), (6143, 4096), (283, 256), (127, 64), (107, 64)])
theorem w47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s47 :=
  closeAt C s47 [] 40 (by decide) (by decide +kernel) closedNil

def s48 : WindowState := (37746239753900662723996532236181892224391257212264506035, 2097153, 75492373496813824828276865083171137891252945193669754880, 2097152, 3, [], [(1015423, 524288), (131071, 65536), (6143, 4096), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s48 :=
  closeAt C s48 [] 27 (by decide) (by decide +kernel) closedNil

def s49 : WindowState := (21544793524752746198935893852161128555379736355051933235, 16777217, 43089558451225639584323414231261680621655532060624814080, 16777216, 4, [], [(579583, 524288), (131071, 65536), (7933, 4096), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s49 :=
  closeAt C s49 [] 42 (by decide) (by decide +kernel) closedNil

def s50 : WindowState := (65167627300858462203832304743910516582510132711794148915, 524289, 130334494820668365668483542692438157640060549271713218560, 524288, 3, [], [(524287, 262144), (438271, 262144), (7933, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s50 :=
  closeAt C s50 [] 47 (by decide) (by decide +kernel) closedNil

def s51 : WindowState := (283609049913925764152231484128004059012601395, 65537, 567212417185012206176189438920529705655336960, 65536, 3, [398581], [(7933, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s51 :=
  closeAt C s51 [s46, s47, s48, s49, s50] 53 (by decide) (by decide +kernel) (closedCons (w46 C) (closedCons (w47 C) (closedCons (w48 C) (closedCons (w49 C) (closedCons (w50 C) closedNil)))))

def s52 : WindowState := (577871828336382751946424916296173138682791534349726948550858479593090580781043315, 16777217, 1155742871239148817627339730338235510222310889528597376264120426779307801659310080, 16777216, 4, [], [(14024671, 8388608), (4600447, 4194304), (1048573, 524288), (126943, 65536), (8191, 4096), (6143, 4096), (383, 256)])
theorem w52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s52 :=
  closeAt C s52 [] 31 (by decide) (by decide +kernel) closedNil

def s53 : WindowState := (8956509873793829677839739005247632247590045617730204857259715758995, 4194305, 17913002403048654223764942001953917987621286758585128247405240647680, 4194304, 3, [], [(1048573, 524288), (438271, 262144), (126943, 65536), (8191, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s53 :=
  closeAt C s53 [s52] 27 (by decide) (by decide +kernel) (closedCons (w52 C) closedNil)

def s54 : WindowState := (41198997776567304630827099362749402192261211538807763195319972896611760335, 8388609, 82397933690383921597693762249822787329633964875822134474539409094245089280, 8388608, 4, [], [(4600447, 4194304), (1048447, 524288), (524287, 262144), (438271, 262144), (126943, 65536), (6143, 4096), (383, 256)])
theorem w54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s54 :=
  closeAt C s54 [] 29 (by decide) (by decide +kernel) closedNil

def s55 : WindowState := (8955433629942330523713695508881941731371149703237047007675552592305, 8388609, 17910849919482607258617804668115537297592313808529546356037370511360, 8388608, 4, [], [(1048447, 524288), (524287, 262144), (438271, 262144), (126943, 65536), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s55 :=
  closeAt C s55 [] 23 (by decide) (by decide +kernel) closedNil

def s56 : WindowState := (8541617869040905762249971156273938245205670580617853842564815, 1048577, 17083202905134644024899474907783254198198016314141994983096320, 1048576, 3, [], [(524287, 262144), (438271, 262144), (126943, 65536), (8191, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s56 :=
  closeAt C s56 [] 49 (by decide) (by decide +kernel) closedNil

def s57 : WindowState := (9899953822129607928339926002598428788990161988474323063226095245745, 2097153, 19799884871928038492925151254205847871947753155522896948275686932480, 2097152, 3, [], [(579583, 524288), (1048447, 524288), (438271, 262144), (126943, 65536), (6143, 4096), (383, 256), (127, 64)])
theorem w57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s57 :=
  closeAt C s57 [] 32 (by decide) (by decide +kernel) closedNil

def s58 : WindowState := (16291874238806046616166281361685371266511797127561533745, 524289, 32583623705167091417120885673109539410015137317928304640, 524288, 3, [], [(438271, 262144), (126943, 65536), (8191, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s58 :=
  closeAt C s58 [s57] 43 (by decide) (by decide +kernel) (closedCons (w57 C) closedNil)

def s59 : WindowState := (86364934720213635305039353969052975089644133183060085637120965528724997588917035, 16777217, 172729753189860474758052619236589804865873781007763573051565766749066827944427520, 16777216, 4, [], [(4636663, 4194304), (1572607, 1048576), (1048573, 524288), (126943, 65536), (8191, 4096), (383, 256), (127, 64), (107, 64)])
theorem w59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s59 :=
  closeAt C s59 [] 33 (by decide) (by decide +kernel) closedNil

def s60 : WindowState := (86154048370778830322248770486185886602600495788960383213790442068235311360417835, 16777217, 172307981043051438925174418147781592742646024746146048455151394862165313632337920, 16777216, 4, [], [(4636663, 4194304), (1568767, 1048576), (1048573, 524288), (126943, 65536), (8191, 4096), (6143, 4096), (127, 64), (107, 64)])
theorem w60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s60 :=
  closeAt C s60 [] 35 (by decide) (by decide +kernel) closedNil

def s61 : WindowState := (115144003379312937433443377334407402517452177104302765616016000925571131044478635, 8388609, 230287815183095946471880081798744452987445761915050043653406865281531306018078720, 8388608, 4, [], [(4636663, 4194304), (2096893, 1048576), (524287, 262144), (126943, 65536), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s61 :=
  closeAt C s61 [] 29 (by decide) (by decide +kernel) closedNil

def s62 : WindowState := (86354556823992059012260086375284967831340424084331560707726181148756583992823865, 16777217, 172708997431180665398084210111412363583319473828292235587348174775004546769879040, 16777216, 4, [], [(4636663, 4194304), (1572607, 1048576), (1048447, 524288), (524287, 262144), (126943, 65536), (383, 256), (127, 64), (107, 64)])
theorem w62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s62 :=
  closeAt C s62 [] 44 (by decide) (by decide +kernel) closedNil

def s63 : WindowState := (2167524156877094037425907418570010048983620705742360299127780991527368536321666070317255, 134217729, 4335045575713894881523548322048962412702030789098597661406288343126949325233433629163520, 134217728, 4, [], [(25161727, 16777216), (4636663, 4194304), (1568767, 1048576), (1048447, 524288), (524287, 262144), (126943, 65536), (127, 64), (107, 64)])
theorem w63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s63 :=
  closeAt C s63 [] 56 (by decide) (by decide +kernel) closedNil

def s64 : WindowState := (11842939846676749663850801864883422436102970669862339547562169977265, 1048577, 23685843585110176888732891219984565678591704709410568311955961937920, 1048576, 3, [], [(579583, 524288), (1048447, 524288), (524287, 262144), (126943, 65536), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s64 :=
  closeAt C s64 [s61, s62, s63] 43 (by decide) (by decide +kernel) (closedCons (w61 C) (closedCons (w62 C) (closedCons (w63 C) closedNil)))

def s65 : WindowState := (19489352179452680561228032783994237002233026097135913265, 524289, 38978540507115772910200685665028234060578855856960962560, 524288, 3, [], [(524287, 262144), (126943, 65536), (8191, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s65 :=
  closeAt C s65 [s59, s60, s64] 27 (by decide) (by decide +kernel) (closedCons (w59 C) (closedCons (w60 C) (closedCons (w64 C) closedNil)))

def s66 : WindowState := (37173060135865815023504364563672639226669793638095, 131073, 74345665945273919887925502138191669579656326021120, 131072, 3, [398581], [(126943, 65536), (8191, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s66 :=
  closeAt C s66 [s53, s54, s55, s56, s58, s65] 51 (by decide) (by decide +kernel) (closedCons (w53 C) (closedCons (w54 C) (closedCons (w55 C) (closedCons (w56 C) (closedCons (w58 C) (closedCons (w65 C) closedNil))))))

def s67 : WindowState := (18595817051998511360355616417571145856183254058619957165, 524289, 37191491841945195345783556926604485618489675264829685760, 524288, 3, [], [(524287, 262144), (121123, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s67 :=
  closeAt C s67 [] 33 (by decide) (by decide +kernel) closedNil

def s68 : WindowState := (15052996330154454920607870700804951477103436264669063185, 524289, 30105936000454431105836879475081045919237109741801963520, 524288, 3, [], [(524287, 262144), (98047, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (283, 256), (127, 64), (107, 64)])
theorem w68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s68 :=
  closeAt C s68 [] 44 (by decide) (by decide +kernel) closedNil

def s69 : WindowState := (28711366732637763134710322210554431975432227510255, 524289, 57422515870007383548425444555437175596689433559040, 524288, 3, [], [(98047, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (283, 256), (127, 64), (107, 64)])
theorem w69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s69 :=
  closeAt C s69 [] 47 (by decide) (by decide +kernel) closedNil

def s70 : WindowState := (729982735828605513245248893181584723166302192414540710585999018129622828589311665, 33554433, 1459964496936655299145992002361821271435632586500709865927552567381710026110402560, 33554432, 4, [], [(16777183, 8388608), (1568767, 1048576), (1572607, 1048576), (1048447, 524288), (109567, 65536), (3967, 2048), (283, 256), (127, 64)])
theorem w70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s70 :=
  closeAt C s70 [] 46 (by decide) (by decide +kernel) closedNil

def s71 : WindowState := (17636601327532548174850063365723350027480331453109879268854895, 1048577, 35273132088721419008810587085871599480070570110697524806287360, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (109567, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s71 :=
  closeAt C s71 [s70] 44 (by decide) (by decide +kernel) (closedCons (w70 C) closedNil)

def s72 : WindowState := (9749538419410134101985245106043544765712652088839763150908655, 1048577, 19499052874829762577450169493935612555946714865247026287738880, 1048576, 3, [], [(579583, 524288), (524287, 262144), (109567, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s72 :=
  closeAt C s72 [] 46 (by decide) (by decide +kernel) closedNil

def s73 : WindowState := (16821643180373016637798632993106327766191644835752192785, 524289, 33643186966565265047775938421239393351001261016948408320, 524288, 3, [], [(524287, 262144), (109567, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s73 :=
  closeAt C s73 [s71, s72] 37 (by decide) (by decide +kernel) (closedCons (w71 C) (closedCons (w72 C) closedNil))

def s74 : WindowState := (19496715171681344127975944999010153558980354165920160439379055, 1048577, 38993345238703756169896078692584619737734263052060154375700480, 1048576, 3, [], [(579583, 524288), (1048447, 524288), (109567, 65536), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s74 :=
  closeAt C s74 [] 30 (by decide) (by decide +kernel) closedNil

def s75 : WindowState := (669577993237408142162003551881207962100834686224669850330608344505607711091713238264455, 4294967297, 1339155146186465076162792135712380976734257238031396449858197150608685622476795679866880, 4294967296, 5, [], [(2147483647, 1073741824), (294428671, 268435456), (200800771, 134217728), (524221, 262144), (6143, 4096), (3967, 2048), (107, 64)])
theorem w75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s75 :=
  closeAt C s75 [] 48 (by decide) (by decide +kernel) closedNil

def s76 : WindowState := (5273826418283201140324353907080689694048104897265868441733165, 134217729, 10547646124902868376052259546200636603890708512390751547555840, 134217728, 4, [], [(524221, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s76 :=
  closeAt C s76 [s75] 39 (by decide) (by decide +kernel) (closedCons (w75 C) closedNil)

def s77 : WindowState := (1059121738716159160806793488497515242798040141682301472448782947498605, 268435457, 2118242139595733362214471981642242233562009448286561028662924064849920, 268435456, 4, [], [(200800771, 134217728), (524287, 262144), (262111, 131072), (6143, 4096), (3967, 2048), (283, 256), (127, 64), (107, 64)])
theorem w77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s77 :=
  closeAt C s77 [] 31 (by decide) (by decide +kernel) closedNil

def s78 : WindowState := (5274490398825008300425268230157917286074763834857494010562255, 268435457, 10548974082608274843756437259326085825815497603199259755151360, 268435456, 4, [], [(524287, 262144), (262111, 131072), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s78 :=
  closeAt C s78 [] 30 (by decide) (by decide +kernel) closedNil

def s79 : WindowState := (94003262842279033102901796503371534459736837231702802198373924731665, 16777217, 188006383456812029054317324058627490073821656130946385976150447882240, 16777216, 4, [], [(16121887, 8388608), (579583, 524288), (262111, 131072), (131071, 65536), (6143, 4096), (383, 256), (107, 64)])
theorem w79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s79 :=
  closeAt C s79 [] 36 (by decide) (by decide +kernel) closedNil

def s80 : WindowState := (5830785369124534435882213819224234387682833729804879676825295, 4194305, 11661561192883366331183874001520633940256975866036681682452480, 4194304, 3, [], [(579583, 524288), (262111, 131072), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s80 :=
  closeAt C s80 [s79] 38 (by decide) (by decide +kernel) (closedCons (w79 C) closedNil)

def s81 : WindowState := (10060311239502425771429137533751394343317236236751042865, 1048577, 20120571294037389457238077658321544314986224371336478720, 1048576, 3, [], [(262111, 131072), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s81 :=
  closeAt C s81 [] 41 (by decide) (by decide +kernel) closedNil

def s82 : WindowState := (17121555438829446138364868252273776326628207369310690850073601273489741398669228233029045, 67108865, 34243088802855455298536022298355748915220284354286821010679733327310183128042557480632320, 67108864, 4, [], [(56098687, 33554432), (16248823, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s82 :=
  closeAt C s82 [] 29 (by decide) (by decide +kernel) closedNil

def s83 : WindowState := (305204209838805071112713712038817884037610494686100065944031832215426742495225035, 33554433, 610408015297175137117930856036343468767402980160370613492417742948109287832944640, 33554432, 4, [], [(16248823, 8388608), (1048573, 524288), (438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s83 :=
  closeAt C s83 [s82] 37 (by decide) (by decide +kernel) (closedCons (w82 C) closedNil)

def s84 : WindowState := (17678192608314949626942698346620061031206811493680213538911610253396398407183541089294445, 67108865, 35356362665834809019016091088775203353581480727275596888514690407676010623001717207203840, 67108864, 4, [], [(67108351, 33554432), (14024671, 8388608), (2031103, 1048576), (1048573, 524288), (8191, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s84 :=
  closeAt C s84 [] 44 (by decide) (by decide +kernel) closedNil

def s85 : WindowState := (2974708466044958046646068940260936508295794465261228147933121268528777883806708224307842146492715, 134217729, 5949413160953113479892157490883116712863258315862820614019439100595299701058665716084839777566720, 134217728, 4, [], [(100646911, 67108864), (112197367, 67108864), (2031103, 1048576), (1048573, 524288), (131071, 65536), (8191, 4096), (283, 256), (383, 256), (127, 64)])
theorem w85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s85 :=
  closeAt C s85 [] 32 (by decide) (by decide +kernel) closedNil

def s86 : WindowState := (471462656745182775514541793027697084895117770119908781449224040765479263581444915, 33554433, 942924668361691992485090271800516734809905000760891285756825919482389136597319680, 33554432, 4, [], [(25100287, 16777216), (2031103, 1048576), (1048573, 524288), (438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (283, 256), (127, 64)])
theorem w86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s86 :=
  closeAt C s86 [] 36 (by decide) (by decide +kernel) closedNil

def s87 : WindowState := (18783158007124889668175578750461980171585997009512631526851626866476836045, 16777217, 37566288815558291302677095649281663015575956768340318874302395234763407360, 16777216, 4, [], [(2031103, 1048576), (1048573, 524288), (438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s87 :=
  closeAt C s87 [s86] 30 (by decide) (by decide +kernel) (closedCons (w86 C) closedNil)

def s88 : WindowState := (2559735117385323387009819740488607297901346469859487811272700650153214699223217475904755, 16777217, 5119466681231826249472052490594188334213963614691288507124316359217541287734966254305280, 16777216, 4, [], [(14024671, 8388608), (4705537, 4194304), (4194271, 2097152), (1048573, 524288), (8191, 4096), (3967, 2048), (283, 256), (127, 64)])
theorem w88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s88 :=
  closeAt C s88 [] 45 (by decide) (by decide +kernel) closedNil

def s89 : WindowState := (83971580483213125393055896039492469059161974482247175517920170620011644776401514967586655290635, 67108865, 167943050213747096834466667418971007897192686020879040697679364421734602615533657092104482979840, 67108864, 4, [], [(33554167, 16777216), (14024671, 8388608), (4600447, 4194304), (1048573, 524288), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256)])
theorem w89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s89 :=
  closeAt C s89 [] 25 (by decide) (by decide +kernel) closedNil

def s90 : WindowState := (2502567877283710407504853153991051813599246093108113085266583152548881478011405110059405, 16777217, 5005132304688559014023732235559260712326191071728526861332975516535966638050261210234880, 16777216, 4, [], [(14024671, 8388608), (4600447, 4194304), (4194271, 2097152), (1048573, 524288), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256)])
theorem w90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s90 :=
  closeAt C s90 [s89] 30 (by decide) (by decide +kernel) (closedCons (w89 C) closedNil)

def s91 : WindowState := (178440398158624213538046857141322731463664715778937921985234673422918903267777555, 16777217, 356880524884186882518445510565898490340892897297600033807063403446153082086359040, 16777216, 4, [], [(4600447, 4194304), (4194271, 2097152), (1048573, 524288), (438271, 262144), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256)])
theorem w91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s91 :=
  closeAt C s91 [] 29 (by decide) (by decide +kernel) closedNil

def s92 : WindowState := (38787621759064763388872180712292247136781429234797818991335988312205075565, 8388609, 77575167654147353153094114000614394585243197466333720934801002738462228480, 8388608, 4, [], [(4194271, 2097152), (1048573, 524288), (438271, 262144), (8191, 4096), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s92 :=
  closeAt C s92 [] 20 (by decide) (by decide +kernel) closedNil

def s93 : WindowState := (9247762426191527297323463532111360266606861892042221161039901406515, 4194305, 18495502355151824477071137494329026487848951490588526670373548195840, 4194304, 3, [], [(1048573, 524288), (438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s93 :=
  closeAt C s93 [] 19 (by decide) (by decide +kernel) closedNil

def s94 : WindowState := (9247762426191527297323463532111360266606861892042221161039901406515, 2097153, 18495502355151824477071137494329026487848951490588526670373548195840, 2097152, 3, [], [(1048573, 524288), (438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s94 :=
  closeAt C s94 [s88, s90, s91, s92, s93] 61 (by decide) (by decide +kernel) (closedCons (w88 C) (closedCons (w90 C) (closedCons (w91 C) (closedCons (w92 C) (closedCons (w93 C) closedNil)))))

def s95 : WindowState := (325296796541544405672471296729010023287162600260067390071127673270480279934916115, 33554433, 650593150844704872609133271009710016823952831076450665918390078504796574481121280, 33554432, 4, [], [(16777183, 8388608), (2096893, 1048576), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s95 :=
  closeAt C s95 [] 40 (by decide) (by decide +kernel) closedNil

def s96 : WindowState := (325296796541544405672471296729010023287162600260067390071127673270480279934916115, 16777217, 650593150844704872609133271009710016823952831076450665918390078504796574481121280, 16777216, 4, [], [(16777183, 8388608), (2096893, 1048576), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s96 :=
  closeAt C s96 [s95] 46 (by decide) (by decide +kernel) (closedCons (w95 C) closedNil)

def s97 : WindowState := (7627392388712426320373613202447699023688773176082161002711106920571313351605413222152455, 134217729, 15254775130353885641001481049031876538042390323334139394430932704174757252436332726190080, 134217728, 4, [], [(28049341, 16777216), (2096893, 1048576), (524287, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s97 :=
  closeAt C s97 [] 35 (by decide) (by decide +kernel) closedNil

def s98 : WindowState := (9769043176477643846812530487383898146789678707799274942990921800931773706367666977389005, 67108865, 19538073844433967664681604256940844368984008780281124046835722952048186686763547733524480, 67108864, 4, [], [(35925151, 33554432), (14024671, 8388608), (2096893, 1048576), (524287, 262144), (131071, 65536), (6143, 4096), (383, 256), (127, 64)])
theorem w98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s98 :=
  closeAt C s98 [] 37 (by decide) (by decide +kernel) closedNil

def s99 : WindowState := (271927685884400147596109769653686303135919420569708250996381944252141729518900755, 33554433, 543855008447395508992741471405349777475792135278401161582718507413641191741194240, 33554432, 4, [], [(14024671, 8388608), (2096893, 1048576), (524287, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s99 :=
  closeAt C s99 [s98] 26 (by decide) (by decide +kernel) (closedCons (w98 C) closedNil)

def s100 : WindowState := (271927685884400147596109769653686303135919420569708250996381944252141729518900755, 16777217, 543855008447395508992741471405349777475792135278401161582718507413641191741194240, 16777216, 4, [], [(14024671, 8388608), (2096893, 1048576), (524287, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s100 :=
  closeAt C s100 [s97, s99] 55 (by decide) (by decide +kernel) (closedCons (w97 C) (closedCons (w99 C) closedNil))

def s101 : WindowState := (486675442079482116015749339275867278218546265019220814967939195318503926088589235, 33554433, 973350203289749672978049029725475515960608249777451432394338374474107418795048960, 33554432, 4, [], [(25100287, 16777216), (2096893, 1048576), (524287, 262144), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (127, 64)])
theorem w101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s101 :=
  closeAt C s101 [] 41 (by decide) (by decide +kernel) closedNil

def s102 : WindowState := (19389238142156785538577679979351123683109530381832718285967773807466979405, 16777217, 38778447613419801118538919940897710654180870346087321085492659465664593920, 16777216, 4, [], [(2096893, 1048576), (524287, 262144), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s102 :=
  closeAt C s102 [s101] 38 (by decide) (by decide +kernel) (closedCons (w101 C) closedNil)

def s103 : WindowState := (1324536752389441085392341897049589015459175907439822955343820595167476299303937894778270943250897347096568603042145, 8589934593, 2649071843001087263404525040165325816073569421096793754092637449277754800000362482531068537748469357202451747307520, 8589934592, 5, [], [(2147483647, 1073741824), (536866807, 268435456), (56098687, 33554432), (16248823, 8388608), (1048447, 524288), (524287, 262144), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s103 :=
  closeAt C s103 [] 53 (by decide) (by decide +kernel) closedNil

def s104 : WindowState := (305167535491439947808031823483879991250566827795639937170633177080439341742435865, 33554433, 610334666720987434516801265480158994159922065341292316016703063168130514975457280, 33554432, 4, [], [(16248823, 8388608), (1048447, 524288), (524287, 262144), (438271, 262144), (131071, 65536), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s104 :=
  closeAt C s104 [s103] 37 (by decide) (by decide +kernel) (closedCons (w103 C) closedNil)

def s105 : WindowState := (17676169637349210000139448074396971301532883152952841605362177498974964227899813097595855, 67108865, 35352316420364891782287255256544338951461227412576623553808098405203189479046570563338240, 67108864, 4, [], [(56098687, 33554432), (16777183, 8388608), (2031103, 1048576), (1048447, 524288), (131071, 65536), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s105 :=
  closeAt C s105 [] 41 (by decide) (by decide +kernel) closedNil

def s106 : WindowState := (315090612323051518124469616809337646379012099747590199488308478574105740262687665, 16777217, 630180806017511350395347129268768976405673291549645930289993562865555598716436480, 16777216, 4, [], [(16777183, 8388608), (2031103, 1048576), (1048447, 524288), (438271, 262144), (131071, 65536), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s106 :=
  closeAt C s106 [s105] 43 (by decide) (by decide +kernel) (closedCons (w105 C) closedNil)

def s107 : WindowState := (17676068338217733998032746650370325316392552440425739404153321738536748248158556537739855, 67108865, 35352114132401884699000149412291535366751222427363872274698256993352017106722944115015680, 67108864, 4, [], [(67108351, 33554432), (14024671, 8388608), (2031103, 1048576), (1048447, 524288), (524287, 262144), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s107 :=
  closeAt C s107 [] 62 (by decide) (by decide +kernel) closedNil

def s108 : WindowState := (471406004232911438154420149359663013988564974235373218826056552923300940863607185, 33554433, 942811363522726337041551597968963725572039053264485812893675240497544212890255360, 33554432, 4, [], [(25100287, 16777216), (2031103, 1048576), (1048447, 524288), (524287, 262144), (438271, 262144), (131071, 65536), (6143, 4096), (283, 256), (127, 64)])
theorem w108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s108 :=
  closeAt C s108 [] 53 (by decide) (by decide +kernel) closedNil

def s109 : WindowState := (18780900960730506314705491190585311394589431357313692023762778207408582255, 16777217, 37561774730342788777624846295347835274720316088185355199656483642639646720, 16777216, 4, [], [(2031103, 1048576), (1048447, 524288), (524287, 262144), (438271, 262144), (131071, 65536), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s109 :=
  closeAt C s109 [s108] 39 (by decide) (by decide +kernel) (closedCons (w108 C) closedNil)

def s110 : WindowState := (2559427531146892156426194911995692103137094892091223421989150186540362465709573575668945, 16777217, 5118851509768643669980825854597286954120511975211908794913353981873394465286331626946560, 16777216, 4, [], [(14024671, 8388608), (4705537, 4194304), (4194271, 2097152), (1048447, 524288), (524287, 262144), (3967, 2048), (283, 256), (127, 64)])
theorem w110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s110 :=
  closeAt C s110 [] 39 (by decide) (by decide +kernel) closedNil

def s111 : WindowState := (182494657532208217677704875358266308217646951724658883048960662716463185889321295, 8388609, 364989035734214937075236116366734776693566307662090692382207154782186311757332480, 8388608, 4, [], [(4705537, 4194304), (4194271, 2097152), (1048447, 524288), (524287, 262144), (438271, 262144), (3967, 2048), (283, 256), (127, 64)])
theorem w111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s111 :=
  closeAt C s111 [s110] 41 (by decide) (by decide +kernel) (closedCons (w110 C) closedNil)

def s112 : WindowState := (178418956170161811157949530675735875170240775095563329869883487030697009530468145, 8388609, 356837640980775766519767950246520646517011175544953584816091197394091696539566080, 8388608, 4, [], [(4600447, 4194304), (4194271, 2097152), (1048447, 524288), (524287, 262144), (438271, 262144), (6143, 4096), (3967, 2048), (383, 256)])
theorem w112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s112 :=
  closeAt C s112 [] 44 (by decide) (by decide +kernel) closedNil

def s113 : WindowState := (147118930503022228510387065755934598096646819846621830067004698402243802740527342992068832351185, 16777217, 294237630061386567405556974941888213719892883175308244739645010395342590261215178694513959895040, 16777216, 4, [], [(16121887, 8388608), (14024671, 8388608), (16777183, 8388608), (4194271, 2097152), (1048447, 524288), (6143, 4096), (283, 256), (383, 256)])
theorem w113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s113 :=
  closeAt C s113 [] 35 (by decide) (by decide +kernel) closedNil

def s114 : WindowState := (38782960910138039011850268175187297054012528585931612704131465275156307535, 8388609, 77565845974299843519537216863775146793749472995880745704785968104430632960, 8388608, 4, [], [(4194271, 2097152), (1048447, 524288), (524287, 262144), (438271, 262144), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s114 :=
  closeAt C s114 [s113] 23 (by decide) (by decide +kernel) (closedCons (w113 C) closedNil)

def s115 : WindowState := (9246651184469968443109724711442655244263551064280684940036412829585, 8388609, 18493279876531575329291285082077449148207239062197383885638787399680, 8388608, 4, [], [(1048447, 524288), (524287, 262144), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s115 :=
  closeAt C s115 [] 18 (by decide) (by decide +kernel) closedNil

def s116 : WindowState := (9246651184469968443109724711442655244263551064280684940036412829585, 4194305, 18493279876531575329291285082077449148207239062197383885638787399680, 4194304, 3, [], [(1048447, 524288), (524287, 262144), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s116 :=
  closeAt C s116 [s115] 32 (by decide) (by decide +kernel) (closedCons (w115 C) closedNil)

def s117 : WindowState := (9246651184469968443109724711442655244263551064280684940036412829585, 2097153, 18493279876531575329291285082077449148207239062197383885638787399680, 2097152, 3, [], [(1048447, 524288), (524287, 262144), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s117 :=
  closeAt C s117 [s111, s112, s114, s116] 37 (by decide) (by decide +kernel) (closedCons (w111 C) (closedCons (w112 C) (closedCons (w114 C) (closedCons (w116 C) closedNil))))

def s118 : WindowState := (9246651184469968443109724711442655244263551064280684940036412829585, 1048577, 18493279876531575329291285082077449148207239062197383885638787399680, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s118 :=
  closeAt C s118 [s96, s100, s102, s104, s106, s107, s109, s117] 54 (by decide) (by decide +kernel) (closedCons (w96 C) (closedCons (w100 C) (closedCons (w102 C) (closedCons (w104 C) (closedCons (w106 C) (closedCons (w107 C) (closedCons (w109 C) (closedCons (w117 C) closedNil))))))))

def s119 : WindowState := (27800868085124653423790218797300219729433213589758868487517973115716017496298377079853256420465, 16777217, 55601698779193147341776856974936594995469065243559421871653310252634555713817484493786416414720, 16777216, 4, [], [(14024671, 8388608), (16777183, 8388608), (4194271, 2097152), (2031103, 1048576), (1572607, 1048576), (8191, 4096), (283, 256), (383, 256), (127, 64)])
theorem w119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s119 :=
  closeAt C s119 [] 38 (by decide) (by decide +kernel) closedNil

def s120 : WindowState := (118153511481949416795210613823565224930891653643119920767667884649239592577555505, 8388609, 236306833117768529476649808567494308336701876433091740715314325092438190472560640, 8388608, 4, [], [(4194271, 2097152), (2031103, 1048576), (1572607, 1048576), (524287, 262144), (438271, 262144), (8191, 4096), (283, 256), (383, 256), (127, 64)])
theorem w120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s120 :=
  closeAt C s120 [s119] 37 (by decide) (by decide +kernel) (closedCons (w119 C) closedNil)

def s121 : WindowState := (129595576307920911321008175850530203779785739959943005622635117504553314736848785, 8388609, 259190938928846769092179681843407403191534424575436221682877590257107094743285760, 8388608, 4, [], [(4600447, 4194304), (2031103, 1048576), (1572607, 1048576), (524287, 262144), (438271, 262144), (131071, 65536), (8191, 4096), (383, 256)])
theorem w121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s121 :=
  closeAt C s121 [] 28 (by decide) (by decide +kernel) closedNil

def s122 : WindowState := (21757883300615030225621452799762426571204179125983091381641923002770061295, 8388609, 43515727580291709033684228418063592358342453116361007474275683859997655040, 8388608, 4, [], [(1568767, 1048576), (1572607, 1048576), (524287, 262144), (438271, 262144), (131071, 65536), (8191, 4096), (3967, 2048), (283, 256), (127, 64)])
theorem w122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s122 :=
  closeAt C s122 [] 27 (by decide) (by decide +kernel) closedNil

def s123 : WindowState := (21757883300615030225621452799762426571204179125983091381641923002770061295, 2097153, 43515727580291709033684228418063592358342453116361007474275683859997655040, 2097152, 3, [], [(1568767, 1048576), (1572607, 1048576), (524287, 262144), (438271, 262144), (131071, 65536), (8191, 4096), (3967, 2048), (283, 256), (127, 64)])
theorem w123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s123 :=
  closeAt C s123 [s122] 41 (by decide) (by decide +kernel) (closedCons (w122 C) closedNil)

def s124 : WindowState := (117865003619469670895253657789996449983473370531071214068697420523712312058329905, 8388609, 235729818223292454604087583737848790735358798434313232476549924168396749343293440, 8388608, 4, [], [(4194271, 2097152), (1568767, 1048576), (2031103, 1048576), (524287, 262144), (438271, 262144), (8191, 4096), (6143, 4096), (283, 256), (127, 64)])
theorem w124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s124 :=
  closeAt C s124 [] 43 (by decide) (by decide +kernel) closedNil

def s125 : WindowState := (129279129151687716187403485425480565833042289599206864208034445594014009793789585, 8388609, 258558045540610939442760392371219366231112315448196836476098628210247806704680960, 8388608, 4, [], [(4600447, 4194304), (1568767, 1048576), (2031103, 1048576), (524287, 262144), (438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096)])
theorem w125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s125 :=
  closeAt C s125 [] 32 (by decide) (by decide +kernel) closedNil

def s126 : WindowState := (28101427785536430739752786071762280020407210342648630493522574131168995055, 8388609, 56202797105979882707675511683040296560489829566206777356487591688950251520, 8388608, 4, [], [(1568767, 1048576), (2031103, 1048576), (524287, 262144), (438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (283, 256), (127, 64)])
theorem w126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s126 :=
  closeAt C s126 [] 17 (by decide) (by decide +kernel) closedNil

def s127 : WindowState := (75132255854100494780457300408535142556844560429350702856891699356062635215, 4194305, 150264295436477831396412716053520208683093228848569853844896073969125294080, 4194304, 3, [], [(4194271, 2097152), (2031103, 1048576), (524287, 262144), (438271, 262144), (8191, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s127 :=
  closeAt C s127 [] 18 (by decide) (by decide +kernel) closedNil

def s128 : WindowState := (17913066622090106905456824418006166639409938086821453086100468795665, 2097153, 35826073138908928986105983601807467108259366309235513062790413680640, 2097152, 3, [], [(2031103, 1048576), (524287, 262144), (438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64)])
theorem w128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s128 :=
  closeAt C s128 [s127] 18 (by decide) (by decide +kernel) (closedCons (w127 C) closedNil)

def s129 : WindowState := (58030047525639847361386230924771638850158446189617766341095168745116477135, 4194305, 116059944849349149331638155278040312428786905266452743176395656829190799360, 4194304, 3, [], [(4194271, 2097152), (1568767, 1048576), (524287, 262144), (438271, 262144), (8191, 4096), (6143, 4096), (3967, 2048), (283, 256), (127, 64)])
theorem w129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s129 :=
  closeAt C s129 [] 16 (by decide) (by decide +kernel) closedNil

def s130 : WindowState := (8819378742530588997927148164325574153260537789970007964195055, 1048577, 17638719208326569681368351202994759061209749136053847101276160, 1048576, 3, [], [(524287, 262144), (438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s130 :=
  closeAt C s130 [s120, s121, s123, s124, s125, s126, s128, s129] 37 (by decide) (by decide +kernel) (closedCons (w120 C) (closedCons (w121 C) (closedCons (w123 C) (closedCons (w124 C) (closedCons (w125 C) (closedCons (w126 C) (closedCons (w128 C) (closedCons (w129 C) closedNil))))))))

def s131 : WindowState := (1393816199996514616949984395709126465423241443502902926059304450084815170886114409120085, 268435457, 2787630631661050414208026334459127991946463293091263351959621175409271062553782890004480, 268435456, 4, [], [(14024671, 8388608), (4636663, 4194304), (2096893, 1048576), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s131 :=
  closeAt C s131 [] 25 (by decide) (by decide +kernel) closedNil

def s132 : WindowState := (2494545978665875005919188619670339703613648883614963144392358346053610464815575066520245, 33554433, 4989088635535596396061223599846644315583131586822074727881825391258435244700622305361920, 33554432, 4, [], [(25100287, 16777216), (4636663, 4194304), (2096893, 1048576), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (127, 64)])
theorem w132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s132 :=
  closeAt C s132 [] 39 (by decide) (by decide +kernel) closedNil

def s133 : WindowState := (99383165565631779665275883884130078019173600828347625841583339108975545371874635, 16777217, 198766190871419339732724325706806404595163672497386274128879532826811996926115840, 16777216, 4, [], [(4636663, 4194304), (2096893, 1048576), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s133 :=
  closeAt C s133 [s132] 39 (by decide) (by decide +kernel) (closedCons (w132 C) closedNil)

def s134 : WindowState := (100859424708288324510710242867441044331258943796652981305677497105317220777644365, 8388609, 201718706436506250409183015663363658756795247004313017633337144796088582306529280, 8388608, 4, [], [(4705537, 4194304), (2096893, 1048576), (579583, 524288), (438271, 262144), (131071, 65536), (3967, 2048), (127, 64)])
theorem w134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s134 :=
  closeAt C s134 [] 37 (by decide) (by decide +kernel) closedNil

def s135 : WindowState := (21434200752919023803385297547855015130315401578322087639663123912386029645, 8388609, 42868362010147670767759821653414266074739009015401218231228213393683906560, 8388608, 4, [], [(2096893, 1048576), (579583, 524288), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s135 :=
  closeAt C s135 [] 24 (by decide) (by decide +kernel) closedNil

def s136 : WindowState := (21434200752919023803385297547855015130315401578322087639663123912386029645, 2097153, 42868362010147670767759821653414266074739009015401218231228213393683906560, 2097152, 3, [], [(2096893, 1048576), (579583, 524288), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s136 :=
  closeAt C s136 [s131, s133, s134, s135] 48 (by decide) (by decide +kernel) (closedCons (w131 C) (closedCons (w133 C) (closedCons (w134 C) (closedCons (w135 C) closedNil))))

def s137 : WindowState := (147707789278692318916396375698658941329311418119009919207651915875541066413870954296023922513684452265965, 1073741825, 295415392638399409063720622727678698614849888011577989426525576235641780608742222828760558141449563013120, 1073741824, 4, [], [(519962623, 268435456), (50200573, 33554432), (14024671, 8388608), (1572607, 1048576), (579583, 524288), (1048447, 524288), (131071, 65536), (127, 64)])
theorem w137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s137 :=
  closeAt C s137 [] 36 (by decide) (by decide +kernel) closedNil

def s138 : WindowState := (225446714529512536532180430481933784633827034524548445875334855404203507069270705, 16777217, 450893117477819681454142304309415269583757155881654861416717803029092261680906240, 16777216, 4, [], [(14024671, 8388608), (1572607, 1048576), (579583, 524288), (1048447, 524288), (131071, 65536), (3967, 2048), (383, 256), (127, 64)])
theorem w138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s138 :=
  closeAt C s138 [s137] 36 (by decide) (by decide +kernel) (closedCons (w137 C) closedNil)

def s139 : WindowState := (16075009141356152777643085565567547690339904196294404758253142295045887855, 8388609, 32149993773673971231137691085354100943234690685219223766282577091934289920, 8388608, 4, [], [(1572607, 1048576), (579583, 524288), (1048447, 524288), (438271, 262144), (131071, 65536), (3967, 2048), (383, 256), (127, 64)])
theorem w139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s139 :=
  closeAt C s139 [s138] 36 (by decide) (by decide +kernel) (closedCons (w138 C) closedNil)

def s140 : WindowState := (96265019593203565739158289709922372698548546904042956836480185118772182048130585, 16777217, 192529906301273839597278312036944793393874614484151917516223392619116252039741440, 16777216, 4, [], [(4636663, 4194304), (2031103, 1048576), (1048447, 524288), (438271, 262144), (131071, 65536), (6143, 4096), (383, 256), (127, 64)])
theorem w140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s140 :=
  closeAt C s140 [] 35 (by decide) (by decide +kernel) closedNil

def s141 : WindowState := (20761702887012397868716852984554273773735237368780728044388860074319005295, 8388609, 41523368158933629781514966803060302276350974425611154380870253401824296960, 8388608, 4, [], [(2031103, 1048576), (579583, 524288), (1048447, 524288), (438271, 262144), (131071, 65536), (6143, 4096), (383, 256), (127, 64)])
theorem w141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s141 :=
  closeAt C s141 [] 28 (by decide) (by decide +kernel) closedNil

def s142 : WindowState := (20761702887012397868716852984554273773735237368780728044388860074319005295, 2097153, 41523368158933629781514966803060302276350974425611154380870253401824296960, 2097152, 3, [], [(2031103, 1048576), (579583, 524288), (1048447, 524288), (438271, 262144), (131071, 65536), (6143, 4096), (383, 256), (127, 64)])
theorem w142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s142 :=
  closeAt C s142 [s140, s141] 48 (by decide) (by decide +kernel) (closedCons (w140 C) (closedCons (w141 C) closedNil))

def s143 : WindowState := (5658777229640380131956904935644580683449973765535864652514703241536408128926116636448335, 33554433, 11317547105911107616567230631149964378149944734690430938159704870757488146762110724997120, 33554432, 4, [], [(25161727, 16777216), (14024671, 8388608), (1568767, 1048576), (579583, 524288), (1048447, 524288), (131071, 65536), (3967, 2048), (127, 64)])
theorem w143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s143 :=
  closeAt C s143 [] 40 (by decide) (by decide +kernel) closedNil

def s144 : WindowState := (224896217562505949291831396773543432986534420532257768018654015343875566606621105, 16777217, 449792125004733681906394927691371768192945442168774375836178853485638512059351040, 16777216, 4, [], [(14024671, 8388608), (1568767, 1048576), (579583, 524288), (1048447, 524288), (131071, 65536), (6143, 4096), (3967, 2048), (127, 64)])
theorem w144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s144 :=
  closeAt C s144 [s143] 38 (by decide) (by decide +kernel) (closedCons (w143 C) closedNil)

def s145 : WindowState := (16035757099935246202340960210299652162003259864866546104265405965236230255, 8388609, 32071489800598094693864849580180682171600550955400195871688040439422648320, 8388608, 4, [], [(1568767, 1048576), (579583, 524288), (1048447, 524288), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (127, 64)])
theorem w145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s145 :=
  closeAt C s145 [s144] 38 (by decide) (by decide +kernel) (closedCons (w144 C) closedNil)

def s146 : WindowState := (198789317919477994408134486010766475191417624990838552556665310680107172689516345, 8388609, 397578260474134475514476708422523175808680041515192147415693790868102254082129920, 8388608, 4, [], [(4636663, 4194304), (4194271, 2097152), (1048447, 524288), (438271, 262144), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s146 :=
  closeAt C s146 [] 24 (by decide) (by decide +kernel) closedNil

def s147 : WindowState := (42873359120444594400786618740841522273975405370379204302030428064344372815, 4194305, 85746618791901780140738407704876431807152737725915043103337613177944801280, 4194304, 3, [], [(4194271, 2097152), (579583, 524288), (1048447, 524288), (438271, 262144), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s147 :=
  closeAt C s147 [s146] 38 (by decide) (by decide +kernel) (closedCons (w146 C) closedNil)

def s148 : WindowState := (10221885786694420651595144601014460504334461309338191142639669221265, 2097153, 20443742988509514914802475305577805113057221307038514217327253258240, 2097152, 3, [], [(579583, 524288), (1048447, 524288), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w148 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s148 :=
  closeAt C s148 [s147] 23 (by decide) (by decide +kernel) (closedCons (w147 C) closedNil)

def s149 : WindowState := (17636621133978085367574867794629001375703671966462424092217455, 1048577, 35273132088721419008810587085871599480070570110697524806287360, 1048576, 3, [], [(1048447, 524288), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64)])
theorem w149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s149 :=
  closeAt C s149 [] 31 (by decide) (by decide +kernel) closedNil

def s150 : WindowState := (605617915860265277107884864773498254187592814508723505203875170201595903868876738763335, 8388609, 1211234899445858295198913458053426787486410108518372897862441823807947526902195190497280, 8388608, 4, [], [(4636663, 4194304), (4194271, 2097152), (2031103, 1048576), (1572607, 1048576), (438271, 262144), (8191, 4096), (383, 256), (127, 64)])
theorem w150 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s150 :=
  closeAt C s150 [] 37 (by decide) (by decide +kernel) closedNil

def s151 : WindowState := (604139114864909527919375416525633254670179782258635912906509788606846466615413866808135, 8388609, 1208277301612277329151707906715187913676822585870191944994472325621862680263169807482880, 8388608, 4, [], [(4636663, 4194304), (4194271, 2097152), (1568767, 1048576), (2031103, 1048576), (438271, 262144), (8191, 4096), (6143, 4096), (127, 64)])
theorem w151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s151 :=
  closeAt C s151 [] 41 (by decide) (by decide +kernel) closedNil

def s152 : WindowState := (31065255900345728842100107402682495543600493989023800337081205680601120495, 2097153, 62130435863251198462000663305860952838353991278267648405804642374894223360, 2097152, 3, [], [(1568767, 1048576), (2031103, 1048576), (579583, 524288), (438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (127, 64)])
theorem w152 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s152 :=
  closeAt C s152 [s151] 26 (by decide) (by decide +kernel) (closedCons (w151 C) closedNil)

def s153 : WindowState := (9749549368441533669889984520929012629474318977819757357920495, 1048577, 19499052874829762577450169493935612555946714865247026287738880, 1048576, 3, [], [(579583, 524288), (438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w153 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s153 :=
  closeAt C s153 [s150, s152] 34 (by decide) (by decide +kernel) (closedCons (w150 C) (closedCons (w152 C) closedNil))

def s154 : WindowState := (87080706974749653950475736589651677004789297616322598010722154545882341342227395, 33554433, 174161296975542687658089099202208613596489786629443162375066580362258041442140160, 33554432, 4, [], [(6791503, 4194304), (579583, 524288), (1048447, 524288), (1048573, 524288), (131071, 65536), (6143, 4096), (383, 256), (127, 64)])
theorem w154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s154 :=
  closeAt C s154 [] 57 (by decide) (by decide +kernel) closedNil

def s155 : WindowState := (206714966882444986666231822549460657829601417385771938947135466771530752826703955, 16777217, 413429620857830305281818983152906428537461736484846385451092630018818154451435520, 16777216, 4, [], [(16121887, 8388608), (579583, 524288), (1048447, 524288), (1048573, 524288), (131071, 65536), (6143, 4096), (383, 256), (107, 64)])
theorem w155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s155 :=
  closeAt C s155 [] 47 (by decide) (by decide +kernel) closedNil

def s156 : WindowState := (12822008173264394339585175268221434490243072500494014065917684869738309965, 4194305, 25643995347060487287954052475299817771805742384815375559679649803969495040, 4194304, 3, [], [(579583, 524288), (1048447, 524288), (1048573, 524288), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s156 :=
  closeAt C s156 [s154, s155] 33 (by decide) (by decide +kernel) (closedCons (w154 C) (closedCons (w155 C) closedNil))

def s157 : WindowState := (523420188493763401575553721136536057084625107836547695835850436374693729178817397955448899079703725480771585, 268435457, 1046839716355947095893798064159895888312422352531313271728420308190500692264628098554156995379225290646487040, 268435456, 4, [], [(25100287, 16777216), (33554167, 16777216), (2031103, 1048576), (1572607, 1048576), (2096893, 1048576), (1048573, 524288), (283, 256), (127, 64), (107, 64)])
theorem w157 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s157 :=
  closeAt C s157 [] 28 (by decide) (by decide +kernel) closedNil

def s158 : WindowState := (148172917748837695288263771096892414469198592427336149207542359610481882735401499747815, 2097153, 296345557188971970143573305564201441654161384509300163745838708237298085446128479764480, 2097152, 3, [], [(2031103, 1048576), (1572607, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w158 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s158 :=
  closeAt C s158 [s157] 37 (by decide) (by decide +kernel) (closedCons (w157 C) closedNil)

def s159 : WindowState := (114444606530585039126171194366981203006248953522521924680269097558842083209550478018535, 4194305, 228889031315102121633453140471064587151084064062640711297516965474938576709588520796160, 4194304, 3, [], [(1568767, 1048576), (1572607, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (3967, 2048), (283, 256), (127, 64), (107, 64)])
theorem w159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s159 :=
  closeAt C s159 [] 46 (by decide) (by decide +kernel) closedNil

def s160 : WindowState := (523420187729973237758625064221452362157622581048766334281251979046114426653651903206715832421075111793827585, 268435457, 1046839716355947095893798064159895888312422352531313271728420308190500692264628098554156995379225290646487040, 268435456, 4, [], [(25161727, 16777216), (33554167, 16777216), (1568767, 1048576), (2031103, 1048576), (2096893, 1048576), (1048573, 524288), (283, 256), (127, 64), (107, 64)])
theorem w160 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s160 :=
  closeAt C s160 [] 43 (by decide) (by decide +kernel) closedNil

def s161 : WindowState := (619959845201251443798727897421237086827649807592950066395205767983228585838867957426110379065, 16777217, 1239918823502590322460097710609326675256645949344490997829403471169806851411066918920792309760, 16777216, 4, [], [(4194271, 2097152), (1568767, 1048576), (2031103, 1048576), (2096893, 1048576), (1048573, 524288), (6143, 4096), (283, 256), (127, 64), (107, 64)])
theorem w161 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s161 :=
  closeAt C s161 [s160] 37 (by decide) (by decide +kernel) (closedCons (w160 C) closedNil)

def s162 : WindowState := (679997169943611559880018806488144874850719248801892952100049136000306131396054899203479511705, 8388609, 1359993360407919334697633246622359180456366765047656642674171713264231692641855364891766947840, 8388608, 4, [], [(4600447, 4194304), (1568767, 1048576), (2031103, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (6143, 4096), (107, 64)])
theorem w162 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s162 :=
  closeAt C s162 [] 37 (by decide) (by decide +kernel) closedNil

def s163 : WindowState := (147811108343083087334778295780419788522880330716100620678827326127288529005128175415015, 2097153, 295621939517177312882926455558754099699935042206249618009848543721009713106605131694080, 2097152, 3, [], [(1568767, 1048576), (2031103, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (6143, 4096), (283, 256), (127, 64), (107, 64)])
theorem w163 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s163 :=
  closeAt C s163 [s161, s162] 58 (by decide) (by decide +kernel) (closedCons (w161 C) (closedCons (w162 C) closedNil))

def s164 : WindowState := (94221199415262487886842530331413006853713987300918887686206636248269200592011545, 2097153, 188442102029858661626783855585245300579776641419412952080772009450096963417538560, 2097152, 3, [], [(2031103, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (6143, 4096), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s164 :=
  closeAt C s164 [] 21 (by decide) (by decide +kernel) closedNil

def s165 : WindowState := (50523868965692120756110052454014243673810416845134379855080834122725314697302480183617489780604988085, 33554433, 101047669078099948171082278692627522628187551640039684179835805622420834696100395852995762201317867520, 33554432, 4, [], [(28049407, 16777216), (16248823, 8388608), (1568767, 1048576), (1572607, 1048576), (1048447, 524288), (1048573, 524288), (131071, 65536), (283, 256), (127, 64)])
theorem w165 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s165 :=
  closeAt C s165 [] 33 (by decide) (by decide +kernel) closedNil

def s166 : WindowState := (22122816185540974009909150662150950752943189328351614981663859826355, 1048577, 44245519798787556744068249771042364474874638335108242393992328642560, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w166 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s166 :=
  closeAt C s166 [s158, s159, s163, s164, s165] 45 (by decide) (by decide +kernel) (closedCons (w158 C) (closedCons (w159 C) (closedCons (w163 C) (closedCons (w164 C) (closedCons (w165 C) closedNil)))))

def s167 : WindowState := (2621430134342549838923677388196942399626407257162179489990194771002010296586403273655245, 1073741825, 5242856968073688082375174039056826381619979053924757018082696140771017131039302321438720, 1073741824, 4, [], [(67108351, 33554432), (2031103, 1048576), (1572607, 1048576), (579583, 524288), (1048573, 524288), (8191, 4096), (383, 256), (127, 64), (107, 64)])
theorem w167 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s167 :=
  closeAt C s167 [] 26 (by decide) (by decide +kernel) closedNil

def s168 : WindowState := (10490965917855797515857850990877249353204493961117998862250655535820171456623340110369059990315, 33554433, 20981918259470687734039799738138391729013281056147672816500757855646314810074587954671266037760, 33554432, 4, [], [(28049407, 16777216), (4636663, 4194304), (4194271, 2097152), (1572607, 1048576), (1048573, 524288), (8191, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s168 :=
  closeAt C s168 [] 35 (by decide) (by decide +kernel) closedNil

def s169 : WindowState := (19232235685096909418589612753941692264270571155036344210208634914253705165, 2097153, 38464427644241868736394028654808150548700445725777280445150064398921891840, 2097152, 3, [], [(1572607, 1048576), (579583, 524288), (1048573, 524288), (131071, 65536), (8191, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w169 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s169 :=
  closeAt C s169 [s168] 29 (by decide) (by decide +kernel) (closedCons (w168 C) closedNil)

def s170 : WindowState := (38967268209674673308448247171167336479552496590936817604474863128390019492172595, 33554433, 77934486316109472509719785899400185733412124770833012228148871265629709596098560, 33554432, 4, [], [(1568767, 1048576), (2031103, 1048576), (579583, 524288), (1048573, 524288), (131071, 65536), (8191, 4096), (6143, 4096), (127, 64), (107, 64)])
theorem w170 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s170 :=
  closeAt C s170 [] 56 (by decide) (by decide +kernel) closedNil

def s171 : WindowState := (325118806312395744631060863892398280023887109270270291354546199255104535000486791698105, 8388609, 650237143501326549278952248984586865689196620945746231734865634646405444962882221506560, 8388608, 4, [], [(3120643, 2097152), (4194271, 2097152), (2031103, 1048576), (579583, 524288), (1048573, 524288), (8191, 4096), (383, 256), (107, 64)])
theorem w171 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s171 :=
  closeAt C s171 [] 38 (by decide) (by decide +kernel) closedNil

def s172 : WindowState := (7849200864822364598859044228283401171106219459889317128001277228866769402191406796217952368515, 16777217, 15698389725137774777294354403146307696519627834860418004578438499380890096205511145976118640640, 16777216, 4, [], [(16248823, 8388608), (4636663, 4194304), (4194271, 2097152), (1048573, 524288), (8191, 4096), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w172 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s172 :=
  closeAt C s172 [] 33 (by decide) (by decide +kernel) closedNil

def s173 : WindowState := (483062734132950097299911767657472862564028142831595687146156815719315140683814870542805, 8388609, 966124670015366944542839186586445129599509960527630676815653766659106535722555130511360, 8388608, 4, [], [(4636663, 4194304), (4194271, 2097152), (2031103, 1048576), (1048573, 524288), (8191, 4096), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s173 :=
  closeAt C s173 [s172] 24 (by decide) (by decide +kernel) (closedCons (w172 C) closedNil)

def s174 : WindowState := (77514973713523934107038115537216903729846523810757648076279811022011819217329255, 4194305, 155029798616142813169711513460401916158321782885265007070324870358051515248148480, 4194304, 3, [], [(3120643, 2097152), (2031103, 1048576), (579583, 524288), (1048573, 524288), (131071, 65536), (8191, 4096), (383, 256), (107, 64)])
theorem w174 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s174 :=
  closeAt C s174 [] 35 (by decide) (by decide +kernel) closedNil

def s175 : WindowState := (24839423706436120410773714115077214449024295252855789039720279129016622285, 4194305, 49678783807490637563820645181059395483214933483365935707605503978682449920, 4194304, 3, [], [(2031103, 1048576), (579583, 524288), (1048573, 524288), (131071, 65536), (8191, 4096), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w175 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s175 :=
  closeAt C s175 [] 20 (by decide) (by decide +kernel) closedNil

def s176 : WindowState := (326781178742282273915649539168182789464918208086045798779638267198540943238637047649427181249929139707191569635, 536870913, 653561946071391526844931796378780643515208005708528649670376744776739176265966012438571568967256661038160936960, 536870912, 4, [], [(519962623, 268435456), (50200543, 33554432), (33554167, 16777216), (4636663, 4194304), (1048573, 524288), (8191, 4096), (6143, 4096), (127, 64), (107, 64)])
theorem w176 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s176 :=
  closeAt C s176 [] 38 (by decide) (by decide +kernel) closedNil

def s177 : WindowState := (628470517470795730476283752357682043358947760531713832014495140352695972992345351041563580330521449245, 536870913, 1256940241288172910760854604000884193390038753455726559435119599628644031664025936676886162047017943040, 536870912, 4, [], [(50200543, 33554432), (33554167, 16777216), (4636663, 4194304), (1048573, 524288), (8191, 4096), (6143, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w177 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s177 :=
  closeAt C s177 [] 25 (by decide) (by decide +kernel) closedNil

def s178 : WindowState := (12519197600527861431225629419141582658955457125866424034785742065632556464425999357050053827715, 33554433, 25038378892630584058229620061505393116657037689785325024269051738336621046656903492457893724160, 33554432, 4, [], [(33554167, 16777216), (4636663, 4194304), (1568767, 1048576), (1048573, 524288), (8191, 4096), (6143, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w178 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s178 :=
  closeAt C s178 [s176, s177] 39 (by decide) (by decide +kernel) (closedCons (w176 C) (closedCons (w177 C) closedNil))

def s179 : WindowState := (373104109558966593664078426358835928156269149100510348976499463259885321081760109170645, 16777217, 746207710846252663997796639198605464354146337044784571152801396784346464697229372293120, 16777216, 4, [], [(4636663, 4194304), (4194271, 2097152), (1568767, 1048576), (1048573, 524288), (8191, 4096), (6143, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w179 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s179 :=
  closeAt C s179 [s178] 40 (by decide) (by decide +kernel) (closedCons (w178 C) closedNil)

def s180 : WindowState := (19185274311383850700062107717416269130394911824233836297063646269238940365, 4194305, 38370505063310137004171025166313584008210374639030306782985445976980848640, 4194304, 3, [], [(1568767, 1048576), (579583, 524288), (1048573, 524288), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w180 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s180 :=
  closeAt C s180 [] 20 (by decide) (by decide +kernel) closedNil

def s181 : WindowState := (19185274311383850700062107717416269130394911824233836297063646269238940365, 2097153, 38370505063310137004171025166313584008210374639030306782985445976980848640, 2097152, 3, [], [(1568767, 1048576), (579583, 524288), (1048573, 524288), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w181 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s181 :=
  closeAt C s181 [s179, s180] 29 (by decide) (by decide +kernel) (closedCons (w179 C) (closedCons (w180 C) closedNil))

def s182 : WindowState := (12229524404442374616537769928495607780119617396486435714840792972595, 2097153, 24459005450971805266407158462126703252622678840357724522036047380480, 2097152, 3, [], [(579583, 524288), (1048573, 524288), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w182 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s182 :=
  closeAt C s182 [] 21 (by decide) (by decide +kernel) closedNil

def s183 : WindowState := (12229524404442374616537769928495607780119617396486435714840792972595, 1048577, 24459005450971805266407158462126703252622678840357724522036047380480, 1048576, 3, [], [(579583, 524288), (1048573, 524288), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w183 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s183 :=
  closeAt C s183 [s167, s169, s170, s171, s173, s174, s175, s181, s182] 60 (by decide) (by decide +kernel) (closedCons (w167 C) (closedCons (w169 C) (closedCons (w170 C) (closedCons (w171 C) (closedCons (w173 C) (closedCons (w174 C) (closedCons (w175 C) (closedCons (w181 C) (closedCons (w182 C) closedNil)))))))))

def s184 : WindowState := (14197325706014197248883140634307622174961058367533694756368535236606858429186889508553967555755, 16777217, 28394632041946158430772054235258460953747537114662430356134106919328558043830825406527029903360, 16777216, 4, [], [(16777183, 8388608), (16248823, 8388608), (2096893, 1048576), (579583, 524288), (131071, 65536), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w184 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s184 :=
  closeAt C s184 [] 46 (by decide) (by decide +kernel) closedNil

def s185 : WindowState := (846228219958868973944144296113812561677431686090191348354997095555723414901470020834485, 16777217, 1692455184490207559908269125215439072120061216152986720306227011596735068521083478999040, 16777216, 4, [], [(16248823, 8388608), (2096893, 1048576), (579583, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w185 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s185 :=
  closeAt C s185 [] 51 (by decide) (by decide +kernel) closedNil

def s186 : WindowState := (873744867921460972827578996602253724775084224102490054594633422778182667703801654344685, 16777217, 1747488436205977640644766306488300996659668239046864582700514629201999975126250700144640, 16777216, 4, [], [(16777183, 8388608), (2031103, 1048576), (2096893, 1048576), (579583, 524288), (131071, 65536), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w186 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s186 :=
  closeAt C s186 [] 41 (by decide) (by decide +kernel) closedNil

def s187 : WindowState := (241238460975982005505719465080166812653314554565111094016049369685497989153541356151382082981187781630445, 2147483649, 482476619186525055248543095640063533614463922342751832596461984605629597925993088893085892162037103984640, 2147483648, 5, [], [(1186985983, 1073741824), (100646911, 67108864), (50200543, 33554432), (2096893, 1048576), (524287, 262144), (131071, 65536), (3967, 2048), (127, 64), (107, 64)])
theorem w187 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s187 :=
  closeAt C s187 [] 28 (by decide) (by decide +kernel) closedNil

def s188 : WindowState := (2019298433673620211705168861152532124705930329117035324373148826477000057591673448886765, 67108865, 4038594289505448179810632494831239708368168904453741605623927431070467725945993250734080, 67108864, 4, [], [(50200543, 33554432), (2096893, 1048576), (579583, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w188 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s188 :=
  closeAt C s188 [s187] 46 (by decide) (by decide +kernel) (closedCons (w187 C) closedNil)

def s189 : WindowState := (271687158292253942136921460056202081139214038489200026273924793733441073722040984258163966623155, 268435457, 543373972419667099892932779212858365184235793657974053866346518618401782069005096722410168647680, 268435456, 4, [], [(100646911, 67108864), (67108351, 33554432), (1568767, 1048576), (2096893, 1048576), (579583, 524288), (524287, 262144), (3967, 2048), (127, 64), (107, 64)])
theorem w189 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s189 :=
  closeAt C s189 [] 29 (by decide) (by decide +kernel) closedNil

def s190 : WindowState := (40224633300751751065823508346364542803967883955299752920464402675425245053458355, 16777217, 80449213648072183835510477632099757890435786999713421544275046722012967149240320, 16777216, 4, [], [(1568767, 1048576), (2096893, 1048576), (579583, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s190 :=
  closeAt C s190 [s188, s189] 40 (by decide) (by decide +kernel) (closedCons (w188 C) (closedCons (w189 C) closedNil))

def s191 : WindowState := (8365939310228984464809517354031017070914840243474272898482615057699163274065042411635001549835, 16777217, 16731865536682428611605191230761498026666486279452073902826043318932751705673524318240537313280, 16777216, 4, [], [(16777183, 8388608), (4636663, 4194304), (4194271, 2097152), (2096893, 1048576), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s191 :=
  closeAt C s191 [] 55 (by decide) (by decide +kernel) closedNil

def s192 : WindowState := (498649821619576091219218229546105390333695486511309610110506338143844724949655875580245, 8388609, 997298803940066974982523362130468261340311120117182591716586247068205945984351385681920, 8388608, 4, [], [(4636663, 4194304), (4194271, 2097152), (2096893, 1048576), (524287, 262144), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w192 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s192 :=
  closeAt C s192 [s191] 45 (by decide) (by decide +kernel) (closedCons (w191 C) closedNil)

def s193 : WindowState := (107544978278467960949333222954979775397456206437972656220757544411540093586628115, 4194305, 215089729154423735466387765456040865014223829916763990601127501813417134815969280, 4194304, 3, [], [(4194271, 2097152), (2096893, 1048576), (579583, 524288), (524287, 262144), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w193 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s193 :=
  closeAt C s193 [s192] 40 (by decide) (by decide +kernel) (closedCons (w192 C) closedNil)

def s194 : WindowState := (80016165777045186889643057609271539973369371799584314849162938127999290525208295, 4194305, 160032175487755086828124208907720145274662089031605495944341457055963299771842560, 4194304, 3, [], [(3120643, 2097152), (2096893, 1048576), (579583, 524288), (524287, 262144), (131071, 65536), (3967, 2048), (383, 256), (107, 64)])
theorem w194 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s194 :=
  closeAt C s194 [] 35 (by decide) (by decide +kernel) closedNil

def s195 : WindowState := (25640922648648110946892373658015844802936244805825054275405080981066815565, 4194305, 51281778853260765030591188519972206145482179009078092837357115087771402240, 4194304, 3, [], [(2096893, 1048576), (579583, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w195 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s195 :=
  closeAt C s195 [] 31 (by decide) (by decide +kernel) closedNil

def s196 : WindowState := (2621115134626815062918855231464971602416911182673896428519282622261630510632187509171055, 1073741825, 5242226969639645959741598085496160982588452316316543845350701622774445455450826017341440, 1073741824, 4, [], [(67108351, 33554432), (2031103, 1048576), (1572607, 1048576), (579583, 524288), (1048447, 524288), (524287, 262144), (383, 256), (127, 64), (107, 64)])
theorem w196 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s196 :=
  closeAt C s196 [] 29 (by decide) (by decide +kernel) closedNil

def s197 : WindowState := (80655515400913000646503217737653699854245024633016975583092155701029490753694385, 4194305, 161310885903665136046135441781174209401280421765593485284071545043189733743656960, 4194304, 3, [], [(4194271, 2097152), (1572607, 1048576), (579583, 524288), (1048447, 524288), (524287, 262144), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w197 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s197 :=
  closeAt C s197 [] 72 (by decide) (by decide +kernel) closedNil

def s198 : WindowState := (19229924676043345946531165424850635510734767646872835728328511844139181935, 4194305, 38459805635796900164351630457246027296579816894467856468076353904369991680, 4194304, 3, [], [(1572607, 1048576), (579583, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w198 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s198 :=
  closeAt C s198 [] 25 (by decide) (by decide +kernel) closedNil

def s199 : WindowState := (131671655309791802405010049888448673908773157176658727744683009204820772314710057718022110693935353055, 16777217, 263343124968659995035275380564319040188809772227259768577028075004782327353383611999621914184667627520, 16777216, 4, [], [(16777183, 8388608), (16248823, 8388608), (4636663, 4194304), (4194271, 2097152), (1048447, 524288), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w199 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s199 :=
  closeAt C s199 [] 39 (by decide) (by decide +kernel) closedNil

def s200 : WindowState := (7848257678883982037092284794679099221172777168649750541833096128522933338374508862305555747585, 16777217, 15696503356502497381877398529116628880556461217046899442542209408014022338515427380400782049280, 16777216, 4, [], [(16248823, 8388608), (4636663, 4194304), (4194271, 2097152), (1048447, 524288), (524287, 262144), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w200 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s200 :=
  closeAt C s200 [] 35 (by decide) (by decide +kernel) closedNil

def s201 : WindowState := (8103458035686141845782309887211441340014175622237913955040497961287458932546071658114689949785, 16777217, 16206903648452343076352810551970963571813552305524373245536296965539310866643863703589989908480, 16777216, 4, [], [(16777183, 8388608), (4636663, 4194304), (4194271, 2097152), (2031103, 1048576), (1048447, 524288), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w201 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s201 :=
  closeAt C s201 [] 36 (by decide) (by decide +kernel) closedNil

def s202 : WindowState := (104170755501750022956857387164499231362353488358626585127590826392625812907039665, 4194305, 208341293954041867066586129756118537748617754564255040248058544420098868227604480, 4194304, 3, [], [(4194271, 2097152), (2031103, 1048576), (579583, 524288), (1048447, 524288), (524287, 262144), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w202 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s202 :=
  closeAt C s202 [s199, s200, s201] 24 (by decide) (by decide +kernel) (closedCons (w199 C) (closedCons (w200 C) (closedCons (w201 C) closedNil)))

def s203 : WindowState := (77505659257889558612249019496638241748401301912043724044612381805172578182874445, 4194305, 155011169740521603799214644712277310130100647758279650394600638273653929106472960, 4194304, 3, [], [(3120643, 2097152), (2031103, 1048576), (579583, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (383, 256), (107, 64)])
theorem w203 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s203 :=
  closeAt C s203 [] 39 (by decide) (by decide +kernel) closedNil

def s204 : WindowState := (24836438919123257165990797248079399581561012237556081885884537835687253615, 4194305, 49672814246200977682559960287773071881989950714749792156555069490032803840, 4194304, 3, [], [(2031103, 1048576), (579583, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (383, 256), (127, 64), (107, 64)])
theorem w204 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s204 :=
  closeAt C s204 [] 20 (by decide) (by decide +kernel) closedNil

def s205 : WindowState := (326741911634964492925185955000046483235907371745401092335121543592585977624561472302738082994645538974001695265, 536870913, 653483411981088891711519694413307795284102794050868556429595963000877988465954271047341898941402620847110225920, 536870912, 4, [], [(519962623, 268435456), (50200543, 33554432), (33554167, 16777216), (4636663, 4194304), (1048447, 524288), (524287, 262144), (6143, 4096), (127, 64), (107, 64)])
theorem w205 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s205 :=
  closeAt C s205 [] 46 (by decide) (by decide +kernel) closedNil

def s206 : WindowState := (12517693252334968317879840018397131066729614587866819649179415178043166214901628926074825296385, 33554433, 25035370201073792211787369030936496997229416189777778631784536672619723227092543924282400440320, 33554432, 4, [], [(33554167, 16777216), (4636663, 4194304), (1568767, 1048576), (1048447, 524288), (524287, 262144), (6143, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w206 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s206 :=
  closeAt C s206 [s205] 33 (by decide) (by decide +kernel) (closedCons (w205 C) closedNil)

def s207 : WindowState := (373059276135061505710448422647390741863137731533219693672604513711908455808234754451655, 16777217, 746118044145031169057369237435316441082056219953890039287653822101019558198926104330240, 16777216, 4, [], [(4636663, 4194304), (4194271, 2097152), (1568767, 1048576), (1048447, 524288), (524287, 262144), (6143, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w207 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s207 :=
  closeAt C s207 [s206] 40 (by decide) (by decide +kernel) (closedCons (w206 C) closedNil)

def s208 : WindowState := (80458570341442003809733082315318310143121838169653411014042753098922318876363185, 8388609, 160916996389005364429548752602154575160515452479172534237471988934505402634076160, 8388608, 4, [], [(4194271, 2097152), (1568767, 1048576), (579583, 524288), (1048447, 524288), (524287, 262144), (6143, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w208 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s208 :=
  closeAt C s208 [] 30 (by decide) (by decide +kernel) closedNil

def s209 : WindowState := (19182968945364284713537366163349557084680946502897264152469583653255194735, 4194305, 38365894340902393652473838750122685214624958152254439921271674544356065280, 4194304, 3, [], [(1568767, 1048576), (579583, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w209 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s209 :=
  closeAt C s209 [] 26 (by decide) (by decide +kernel) closedNil

def s210 : WindowState := (19182968945364284713537366163349557084680946502897264152469583653255194735, 2097153, 38365894340902393652473838750122685214624958152254439921271674544356065280, 2097152, 3, [], [(1568767, 1048576), (579583, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w210 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s210 :=
  closeAt C s210 [s207, s208, s209] 36 (by decide) (by decide +kernel) (closedCons (w207 C) (closedCons (w208 C) (closedCons (w209 C) closedNil)))

def s211 : WindowState := (51287775903905426242222766233174403938329808167594939856615260965409343055, 4194305, 102575394442648858486116973703029750199210751672122668385301069969877893120, 4194304, 3, [], [(4194271, 2097152), (579583, 524288), (1048447, 524288), (524287, 262144), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w211 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s211 :=
  closeAt C s211 [] 18 (by decide) (by decide +kernel) closedNil

def s212 : WindowState := (12228054864338862758801891015905840118182589576971764546595883042705, 1048577, 24456066378777737468174923730037000509077797451410559063718583336960, 1048576, 3, [], [(579583, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w212 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s212 :=
  closeAt C s212 [s184, s185, s186, s190, s193, s194, s195, s196, s197, s198, s202, s203, s204, s210, s211] 61 (by decide) (by decide +kernel) (closedCons (w184 C) (closedCons (w185 C) (closedCons (w186 C) (closedCons (w190 C) (closedCons (w193 C) (closedCons (w194 C) (closedCons (w195 C) (closedCons (w196 C) (closedCons (w197 C) (closedCons (w198 C) (closedCons (w202 C) (closedCons (w203 C) (closedCons (w204 C) (closedCons (w210 C) (closedCons (w211 C) closedNil)))))))))))))))

def s213 : WindowState := (21098021964651935544696602584799485350989572808332481364353135, 1048577, 42195896330433099375025749037304343303261990412797039020605440, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w213 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s213 :=
  closeAt C s213 [] 44 (by decide) (by decide +kernel) closedNil

def s214 : WindowState := (270973628170034458484236346298697555453366593399807703378821703812350501184748001504615, 8388609, 541946852585890411266037538979140216164922418268460994418268741711878416437435726561280, 8388608, 4, [], [(4636663, 4194304), (1568767, 1048576), (2031103, 1048576), (1572607, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (127, 64), (107, 64)])
theorem w214 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s214 :=
  closeAt C s214 [] 40 (by decide) (by decide +kernel) closedNil

def s215 : WindowState := (58441518861740535916506406935051685976178685705605023133840372658601779164185105, 2097153, 116882925436453970196252637452086287935662885701543392926092712715840185192939520, 2097152, 3, [], [(1568767, 1048576), (2031103, 1048576), (1572607, 1048576), (579583, 524288), (524287, 262144), (131071, 65536), (8191, 4096), (127, 64), (107, 64)])
theorem w215 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s215 :=
  closeAt C s215 [s214] 34 (by decide) (by decide +kernel) (closedCons (w214 C) closedNil)

def s216 : WindowState := (28773291586758788656462231080871667254776683263037385663770066145637015535, 2097153, 57546499557114736712769330104261666529957543139860584650560834263454842880, 2097152, 3, [], [(1568767, 1048576), (1572607, 1048576), (579583, 524288), (524287, 262144), (131071, 65536), (8191, 4096), (3967, 2048), (127, 64), (107, 64)])
theorem w216 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s216 :=
  closeAt C s216 [] 19 (by decide) (by decide +kernel) closedNil

def s217 : WindowState := (37162189193956618479064640393341557029937349703775338106621916765346828015, 2097153, 74324259724263115917159671992057962273918793304843542018158824523237949440, 2097152, 3, [], [(1568767, 1048576), (2031103, 1048576), (579583, 524288), (524287, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (127, 64), (107, 64)])
theorem w217 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s217 :=
  closeAt C s217 [] 32 (by decide) (by decide +kernel) closedNil

def s218 : WindowState := (11663016694538553459356449125140174103395392973580700356428015, 1048577, 23325969794188874859005810235736059880011023390202050138603520, 1048576, 3, [], [(579583, 524288), (524287, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w218 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s218 :=
  closeAt C s218 [s215, s216, s217] 22 (by decide) (by decide +kernel) (closedCons (w215 C) (closedCons (w216 C) (closedCons (w217 C) closedNil)))

def s219 : WindowState := (20123117300780998509888055938735563505822967501774034705, 524289, 40246055436638821739395515120734975223627676730555105280, 524288, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w219 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s219 :=
  closeAt C s219 [s156, s166, s183, s212, s213, s218] 23 (by decide) (by decide +kernel) (closedCons (w156 C) (closedCons (w166 C) (closedCons (w183 C) (closedCons (w212 C) (closedCons (w213 C) (closedCons (w218 C) closedNil))))))

def s220 : WindowState := (23323208212942267801417717807051939335101937635248946753583215, 1048577, 46646244771533465324735496006082535761027903464146726729809920, 1048576, 3, [], [(579583, 524288), (1048447, 524288), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)])
theorem w220 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s220 :=
  closeAt C s220 [] 20 (by decide) (by decide +kernel) closedNil

def s221 : WindowState := (38381873479184108150474942042689525976846588799215, 262145, 76763258813169139364996938935728025862937310658560, 262144, 3, [398581], [(131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w221 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s221 :=
  closeAt C s221 [s83, s84, s85, s87, s94, s118, s130, s136, s139, s142, s145, s148, s149, s153, s219, s220] 62 (by decide) (by decide +kernel) (closedCons (w83 C) (closedCons (w84 C) (closedCons (w85 C) (closedCons (w87 C) (closedCons (w94 C) (closedCons (w118 C) (closedCons (w130 C) (closedCons (w136 C) (closedCons (w139 C) (closedCons (w142 C) (closedCons (w145 C) (closedCons (w148 C) (closedCons (w149 C) (closedCons (w153 C) (closedCons (w219 C) (closedCons (w220 C) closedNil))))))))))))))))

def s222 : WindowState := (3110548129909783946004996007453958935961107778560791887897118811139156465870496263234729017987274855, 33554433, 6221092212265489555851869890456365692165624511155592568640716244689706310073009800704120570888847360, 33554432, 4, [], [(25100287, 16777216), (14024671, 8388608), (1572607, 1048576), (579583, 524288), (1048573, 524288), (524221, 262144), (3967, 2048), (127, 64)])
theorem w222 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s222 :=
  closeAt C s222 [] 40 (by decide) (by decide +kernel) closedNil

def s223 : WindowState := (11412408259585377479844023581581143453820907899789160611155237363088105595586157555335, 4194305, 22824795855778234702374695940495050959194767231614988366645538222665908750220399738880, 4194304, 3, [], [(2031103, 1048576), (579583, 524288), (1048573, 524288), (438271, 262144), (524221, 262144), (6143, 4096), (383, 256), (127, 64)])
theorem w223 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s223 :=
  closeAt C s223 [] 37 (by decide) (by decide +kernel) closedNil

def s224 : WindowState := (8814624107278150774688663914142367803415318781582490954166365887096635744652491591815, 8388609, 17629234812731159850788018240906689220814914746072176545349616615641125387112504360960, 8388608, 4, [], [(1568767, 1048576), (579583, 524288), (1048573, 524288), (438271, 262144), (524221, 262144), (6143, 4096), (3967, 2048), (127, 64)])
theorem w224 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s224 :=
  closeAt C s224 [] 39 (by decide) (by decide +kernel) closedNil

def s225 : WindowState := (5618823003848341260804608915245136979178755533219713924481051607470475695021945, 1048577, 11237630301441105281844108396465691052351217481534667041493462778206290150686720, 1048576, 3, [], [(579583, 524288), (1048573, 524288), (438271, 262144), (524221, 262144), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w225 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s225 :=
  closeAt C s225 [s222, s223, s224] 41 (by decide) (by decide +kernel) (closedCons (w222 C) (closedCons (w223 C) (closedCons (w224 C) closedNil)))

def s226 : WindowState := (5358542518115897758958707610481232092738183734675329161137137431032913965, 1048577, 10717059836922434927667583209640608151977082668018344000035727357541089280, 1048576, 3, [], [(579583, 524288), (524287, 262144), (438271, 262144), (524221, 262144), (6143, 4096), (3967, 2048), (383, 256), (127, 64)])
theorem w226 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s226 :=
  closeAt C s226 [] 45 (by decide) (by decide +kernel) closedNil

def s227 : WindowState := (76754669144985738808959552713806977465016946820815, 262145, 153507776596354594858078595415661196250810427637760, 262144, 3, [398581], [(262111, 131072), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w227 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s227 :=
  closeAt C s227 [s225, s226] 22 (by decide) (by decide +kernel) (closedCons (w225 C) (closedCons (w226 C) closedNil))

def s228 : WindowState := (292832689757338451301011986195951247620347665, 262145, 585657186990120997352576743589233595756052480, 262144, 3, [398581], [(8191, 4096), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w228 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s228 :=
  closeAt C s228 [] 18 (by decide) (by decide +kernel) closedNil

def s229 : WindowState := (292832689757338451301011986195951247620347665, 65537, 585657186990120997352576743589233595756052480, 65536, 3, [398581], [(8191, 4096), (6143, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w229 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s229 :=
  closeAt C s229 [s66, s67, s68, s69, s73, s74, s76, s77, s78, s80, s81, s221, s227, s228] 71 (by decide) (by decide +kernel) (closedCons (w66 C) (closedCons (w67 C) (closedCons (w68 C) (closedCons (w69 C) (closedCons (w73 C) (closedCons (w74 C) (closedCons (w76 C) (closedCons (w77 C) (closedCons (w78 C) (closedCons (w80 C) (closedCons (w81 C) (closedCons (w221 C) (closedCons (w227 C) (closedCons (w228 C) closedNil))))))))))))))

def s230 : WindowState := (104686375433228874580610499527792494391261448859222562382714592595, 524289, 209371734805330197169167964469791563453114887946124290512828497920, 524288, 3, [], [(524287, 262144), (131071, 65536), (109567, 65536), (36767, 32768), (8191, 4096), (7933, 4096), (283, 256), (127, 64)])
theorem w230 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s230 :=
  closeAt C s230 [] 43 (by decide) (by decide +kernel) closedNil

def s231 : WindowState := (13903837735255715855715857554300676871582995308205, 65537, 27807021540078038395581511053640048290047239127040, 65536, 3, [398581], [(36767, 32768), (8191, 4096), (7933, 4096), (283, 256), (127, 64), (107, 64)])
theorem w231 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s231 :=
  closeAt C s231 [s230] 40 (by decide) (by decide +kernel) (closedCons (w230 C) closedNil)

def s232 : WindowState := (17622102723635529637969181234950139592579008700851926372612064092880165, 8388609, 35244179875448147401547091099383575756813628576697736694903215730196480, 8388608, 4, [], [(438271, 262144), (262111, 131072), (131071, 65536), (63463, 32768), (48767, 32768), (283, 256), (383, 256)])
theorem w232 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s232 :=
  closeAt C s232 [] 46 (by decide) (by decide +kernel) closedNil

def s233 : WindowState := (21080654140170581506195819760212982005595786019936418157070993168756005, 2097153, 42161261907078157639233903371225212120300415493619722401379547789393920, 2097152, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (63463, 32768), (48767, 32768), (283, 256), (383, 256), (107, 64)])
theorem w233 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s233 :=
  closeAt C s233 [] 30 (by decide) (by decide +kernel) closedNil

def s234 : WindowState := (40208233544166804643631865295559458856686864293672012003103249115, 262145, 80416225256115260389774138205004142990685301768531269839057059840, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (63463, 32768), (48767, 32768), (283, 256), (383, 256), (107, 64)])
theorem w234 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s234 :=
  closeAt C s234 [s232, s233] 44 (by decide) (by decide +kernel) (closedCons (w232 C) (closedCons (w233 C) closedNil))

def s235 : WindowState := (543474791534864082564630812224489600031669341725013825572999463075006485292924869848748305, 33554433, 1086948871541438146564586458913302996659748030612922211939992519236955766950503797101690880, 33554432, 4, [], [(14024671, 8388608), (1048447, 524288), (1048573, 524288), (131071, 65536), (63463, 32768), (48767, 32768), (283, 256), (383, 256)])
theorem w235 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s235 :=
  closeAt C s235 [] 38 (by decide) (by decide +kernel) closedNil

def s236 : WindowState := (38751339802186025081417654091457090154319437634224277031026215379669618295710813455, 16777217, 77502623344163638662250814772231607032217796652422403314672351641233090296194007040, 16777216, 4, [], [(1048447, 524288), (1048573, 524288), (438271, 262144), (131071, 65536), (63463, 32768), (48767, 32768), (283, 256), (383, 256)])
theorem w236 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s236 :=
  closeAt C s236 [] 29 (by decide) (by decide +kernel) closedNil

def s237 : WindowState := (57982733593072386118611936469933973725063108787691811226635111572180728339064698255, 2097153, 115965346319871756250097178103829883504683349502147353805960730278958949416451440640, 2097152, 3, [], [(1568767, 1048576), (1048573, 524288), (438271, 262144), (131071, 65536), (63463, 32768), (48767, 32768), (8191, 4096), (283, 256)])
theorem w237 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s237 :=
  closeAt C s237 [] 30 (by decide) (by decide +kernel) closedNil

def s238 : WindowState := (77493329669775266663407420313891099756489389426526762501437338026176112599645360655, 2097153, 154986472938139481742863889426024127430410542788286399411120785106622727288248074240, 2097152, 3, [], [(2096893, 1048576), (524287, 262144), (438271, 262144), (131071, 65536), (63463, 32768), (48767, 32768), (283, 256), (383, 256)])
theorem w238 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s238 :=
  closeAt C s238 [] 30 (by decide) (by decide +kernel) closedNil

def s239 : WindowState := (57975766196016838130392761358620587169535398316692415697459216308753103584497565445, 2097153, 115951411553573618168009016234051420024450585670469979994880586147962807200807649280, 2097152, 3, [], [(1568767, 1048576), (1048447, 524288), (524287, 262144), (438271, 262144), (131071, 65536), (63463, 32768), (48767, 32768), (283, 256)])
theorem w239 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s239 :=
  closeAt C s239 [] 34 (by decide) (by decide +kernel) closedNil

def s240 : WindowState := (35248575491553963501348467336846999311644573233262068063216199423388805, 524289, 70496965337485343306915827197204310242904955512222649006140188807659520, 524288, 3, [], [(524287, 262144), (438271, 262144), (131071, 65536), (63463, 32768), (48767, 32768), (8191, 4096), (283, 256), (383, 256)])
theorem w240 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s240 :=
  closeAt C s240 [s235, s236, s237, s238, s239] 43 (by decide) (by decide +kernel) (closedCons (w235 C) (closedCons (w236 C) (closedCons (w237 C) (closedCons (w238 C) (closedCons (w239 C) closedNil)))))

def s241 : WindowState := (40854001550108740934175869323512099986146084129702925330131139401380524427515, 1048577, 81707850995726956254313076990980521485748280419987124098315141543080786657280, 1048576, 3, [], [(579583, 524288), (1048447, 524288), (438271, 262144), (131071, 65536), (63463, 32768), (48767, 32768), (383, 256)])
theorem w241 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s241 :=
  closeAt C s241 [] 32 (by decide) (by decide +kernel) closedNil

def s242 : WindowState := (51245959181808476889329406260713062655094502311028129067342504953316683925431891215, 1048577, 102491786945786494118770937292250209299615123610446449243234932310602638101976186880, 1048576, 3, [], [(579583, 524288), (1048447, 524288), (1048573, 524288), (131071, 65536), (63463, 32768), (48767, 32768), (383, 256), (107, 64)])
theorem w242 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s242 :=
  closeAt C s242 [] 42 (by decide) (by decide +kernel) closedNil

def s243 : WindowState := (48872094915478919340217043792576256164420123645209374137368123109518063048955, 1048577, 97743971284607947668710970606032773366128784053816372753124655303872342917120, 1048576, 3, [], [(579583, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (63463, 32768), (48767, 32768), (383, 256), (107, 64)])
theorem w243 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s243 :=
  closeAt C s243 [] 28 (by decide) (by decide +kernel) closedNil

def s244 : WindowState := (153401549512102905424159479363931536092292442109152275192965, 262145, 306801005891051384102117179698007504390051969267073883832320, 262144, 3, [398581], [(131071, 65536), (63463, 32768), (48767, 32768), (8191, 4096), (283, 256), (383, 256), (107, 64)])
theorem w244 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s244 :=
  closeAt C s244 [s240, s241, s242, s243] 25 (by decide) (by decide +kernel) (closedCons (w240 C) (closedCons (w241 C) (closedCons (w242 C) (closedCons (w243 C) closedNil))))

def s245 : WindowState := (1170369872146416105959056384432342288471839248263553915, 65537, 2340705916527186463181436002334651980514922861229506560, 65536, 3, [398581], [(63463, 32768), (48767, 32768), (8191, 4096), (283, 256), (383, 256), (107, 64)])
theorem w245 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s245 :=
  closeAt C s245 [s234, s244] 44 (by decide) (by decide +kernel) (closedCons (w234 C) (closedCons (w244 C) closedNil))

def s246 : WindowState := (198114661150992444743425258407492294472226333267152147220045, 131073, 396225010160758123405044250006430276610636573570337666498560, 131072, 3, [398581], [(109567, 65536), (98047, 65536), (48767, 32768), (8191, 4096), (7933, 4096), (283, 256)])
theorem w246 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s246 :=
  closeAt C s246 [] 27 (by decide) (by decide +kernel) closedNil

def s247 : WindowState := (14273830313344122178579236839265616284521959758117347610448140369835503870995, 524289, 28547535697790681077069533572687719618713607731959747847913922200963047751680, 524288, 3, [], [(524287, 262144), (438271, 262144), (262111, 131072), (131071, 65536), (98047, 65536), (48767, 32768), (7933, 4096), (283, 256)])
theorem w247 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s247 :=
  closeAt C s247 [] 31 (by decide) (by decide +kernel) closedNil

def s248 : WindowState := (62119607870805393613509816690571171588509477701994229092042044435, 262145, 124238151612120084625875688622277924680932693618444377051239546880, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (98047, 65536), (48767, 32768), (7933, 4096), (283, 256), (107, 64)])
theorem w248 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s248 :=
  closeAt C s248 [s247] 47 (by decide) (by decide +kernel) (closedCons (w247 C) closedNil)

def s249 : WindowState := (7975373666590592472394726873219935475654775218837848358232550548110739164985, 524289, 15950696820943984342216453089092461730293294398496826515851341760122176143360, 524288, 3, [], [(524287, 262144), (262111, 131072), (219133, 131072), (131071, 65536), (48767, 32768), (7933, 4096), (283, 256), (383, 256)])
theorem w249 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s249 :=
  closeAt C s249 [] 35 (by decide) (by decide +kernel) closedNil

def s250 : WindowState := (15211847073436099831570736778176715187778402323227255984284467377811655, 262145, 30423539773834198650772958925423549137674893185609486610129054565662720, 262144, 3, [398581], [(262111, 131072), (219133, 131072), (131071, 65536), (48767, 32768), (7933, 4096), (283, 256), (383, 256)])
theorem w250 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s250 :=
  closeAt C s250 [s249] 53 (by decide) (by decide +kernel) (closedCons (w249 C) closedNil)

def s251 : WindowState := (30427466480195766192165635449179681416097665564733446357583430485980135, 524289, 60854508076486327761477738863892006967606574283118767991741476010721280, 524288, 3, [], [(524287, 262144), (219133, 131072), (131071, 65536), (48767, 32768), (8191, 4096), (7933, 4096), (283, 256), (383, 256)])
theorem w251 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s251 :=
  closeAt C s251 [] 31 (by decide) (by decide +kernel) closedNil

def s252 : WindowState := (69418330755459469051081930965106648417985434978881574132077174035, 262145, 138835323472551948354764477102702223925428702007034447461959598080, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (109567, 65536), (48767, 32768), (7933, 4096), (283, 256), (383, 256)])
theorem w252 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s252 :=
  closeAt C s252 [] 25 (by decide) (by decide +kernel) closedNil

def s253 : WindowState := (18441767205244254226227193552658120297997876688205, 65537, 36882420215038233694400542076368523580532630487040, 65536, 3, [398581], [(48767, 32768), (8191, 4096), (7933, 4096), (283, 256), (383, 256), (107, 64)])
theorem w253 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s253 :=
  closeAt C s253 [s246, s248, s250, s251, s252] 36 (by decide) (by decide +kernel) (closedCons (w246 C) (closedCons (w248 C) (closedCons (w250 C) (closedCons (w251 C) (closedCons (w252 C) closedNil)))))

def s254 : WindowState := (22169307469306508327972154467114200400729224895826484605139510765, 262145, 44338472303366891295259171987049780524444457195851828259601776640, 262144, 3, [398581], [(131071, 65536), (98047, 65536), (71881, 65536), (63463, 32768), (8191, 4096), (107, 64)])
theorem w254 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s254 :=
  closeAt C s254 [] 38 (by decide) (by decide +kernel) closedNil

def s255 : WindowState := (169139683601303937011025737707915560274425501413939655645715, 131073, 338275698115286951410363555809400791354709298674406648709120, 131072, 3, [398581], [(98047, 65536), (71881, 65536), (63463, 32768), (8191, 4096), (107, 64)])
theorem w255 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s255 :=
  closeAt C s255 [] 35 (by decide) (by decide +kernel) closedNil

def s256 : WindowState := (28555477581449531364498745039965067463170728075140235250733613696413817167183083705, 2097153, 57110900835277960069310521754641703206778884907662826866337476803612281018976829440, 2097152, 3, [], [(2096893, 1048576), (524287, 262144), (131071, 65536), (109567, 65536), (71881, 65536), (63463, 32768), (383, 256)])
theorem w256 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s256 :=
  closeAt C s256 [] 50 (by decide) (by decide +kernel) closedNil

def s257 : WindowState := (12988729630231406733664287340785837899156152562636581667579099571438355, 524289, 25977397383474416869605701948969817446278779179634127172835512281989120, 524288, 3, [], [(524287, 262144), (131071, 65536), (109567, 65536), (71881, 65536), (63463, 32768), (8191, 4096), (383, 256)])
theorem w257 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s257 :=
  closeAt C s257 [s256] 34 (by decide) (by decide +kernel) (closedCons (w256 C) closedNil)

def s258 : WindowState := (24774082955006335716247565437986900112259416240792889519631613165, 262145, 49547953383396943797313121698321947948987539634006742807074570240, 262144, 3, [398581], [(131071, 65536), (109567, 65536), (71881, 65536), (63463, 32768), (8191, 4096), (383, 256)])
theorem w258 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s258 :=
  closeAt C s258 [s257] 40 (by decide) (by decide +kernel) (closedCons (w257 C) closedNil)

def s259 : WindowState := (189012695066081251506798341646793723342763969457720544740115, 131073, 378020884577918577555184339129043181983852688858083670097920, 131072, 3, [398581], [(109567, 65536), (71881, 65536), (63463, 32768), (8191, 4096), (383, 256)])
theorem w259 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s259 :=
  closeAt C s259 [] 43 (by decide) (by decide +kernel) closedNil

def s260 : WindowState := (2718316433566339496460292213477167270995243632506172871838969089399320285281238589821505, 8388609, 5436628093287824544358506160759824380127207409213148091198992981459986039853098897244160, 8388608, 4, [], [(524287, 262144), (438271, 262144), (524221, 262144), (380777, 262144), (131071, 65536), (71881, 65536), (383, 256)])
theorem w260 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s260 :=
  closeAt C s260 [] 28 (by decide) (by decide +kernel) closedNil

def s261 : WindowState := (7138867194096123180917682038245921552497245454704913563158933153523769254133623065, 524289, 14277684354893992153849503282121930311433978352775496723022320043332298714350878720, 524288, 3, [], [(524287, 262144), (438271, 262144), (524221, 262144), (131071, 65536), (71881, 65536), (63463, 32768), (383, 256)])
theorem w261 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s261 :=
  closeAt C s261 [] 28 (by decide) (by decide +kernel) closedNil

def s262 : WindowState := (59265651678148216715994465710626232125771699967056367929031202445, 262145, 118530165351461555678677505791750898262312189585908069606526812160, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (71881, 65536), (63463, 32768), (383, 256), (107, 64)])
theorem w262 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s262 :=
  closeAt C s262 [s260, s261] 34 (by decide) (by decide +kernel) (closedCons (w260 C) (closedCons (w261 C) closedNil))

def s263 : WindowState := (226108983133665571898907202332699627736995776472778204382995, 131073, 452211899308164279692183134659042311158253683867614110023680, 131072, 3, [398581], [(131071, 65536), (71881, 65536), (63463, 32768), (8191, 4096), (383, 256), (107, 64)])
theorem w263 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s263 :=
  closeAt C s263 [s262] 20 (by decide) (by decide +kernel) (closedCons (w262 C) closedNil)

def s264 : WindowState := (37356367170807476359663489176837735912654608409137203083266968495, 131073, 74712071440319013678625691379753173482134754644978671240588820480, 131072, 3, [398581], [(131071, 65536), (98047, 65536), (121123, 65536), (63463, 32768), (8191, 4096), (127, 64)])
theorem w264 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s264 :=
  closeAt C s264 [] 41 (by decide) (by decide +kernel) closedNil

def s265 : WindowState := (3482834475003308126238522435481748674072328811490943589031187947347170029955, 2097153, 6965661930689390778309319938242239165085354642520813228269597220110723973120, 2097152, 3, [], [(524287, 262144), (196583, 131072), (131071, 65536), (109567, 65536), (98047, 65536), (63463, 32768), (283, 256), (127, 64)])
theorem w265 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s265 :=
  closeAt C s265 [] 41 (by decide) (by decide +kernel) closedNil

def s266 : WindowState := (4643785205626082093957795710140534159666767610163151010334330557917592486235, 524289, 9287549240919187704412426584322985553447139523361084304359462960147631964160, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (109567, 65536), (98047, 65536), (63463, 32768), (283, 256), (127, 64)])
theorem w266 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s266 :=
  closeAt C s266 [] 30 (by decide) (by decide +kernel) closedNil

def s267 : WindowState := (6746174709350933999301698811267677341719472934348784111548448507892408613645, 524289, 13492302622004053441699559615451935787260769798507458488147767317173937111040, 524288, 3, [], [(524287, 262144), (380777, 262144), (131071, 65536), (109567, 65536), (98047, 65536), (8191, 4096), (283, 256), (127, 64)])
theorem w267 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s267 :=
  closeAt C s267 [] 40 (by decide) (by decide +kernel) closedNil

def s268 : WindowState := (17716865013776919297388494607782710987584525678674878239884364097338885, 524289, 35433514073827935021717535192295604754635955329634218594949727445319680, 524288, 3, [], [(524287, 262144), (131071, 65536), (109567, 65536), (98047, 65536), (63463, 32768), (8191, 4096), (283, 256), (127, 64)])
theorem w268 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s268 :=
  closeAt C s268 [] 26 (by decide) (by decide +kernel) closedNil

def s269 : WindowState := (33792302715453404904925154748797339982842461626313218218045391355, 131073, 67584064624458189052043028244582376012107763919132649602794127360, 131072, 3, [398581], [(131071, 65536), (109567, 65536), (98047, 65536), (63463, 32768), (8191, 4096), (283, 256), (127, 64)])
theorem w269 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s269 :=
  closeAt C s269 [s265, s266, s267, s268] 42 (by decide) (by decide +kernel) (closedCons (w265 C) (closedCons (w266 C) (closedCons (w267 C) (closedCons (w268 C) closedNil))))

def s270 : WindowState := (257816776521529590107080549845483287552871814713500455616005, 131073, 515625493045487892547935701328906066986906157830296704122880, 131072, 3, [398581], [(109567, 65536), (98047, 65536), (63463, 32768), (8191, 4096), (283, 256), (127, 64)])
theorem w270 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s270 :=
  closeAt C s270 [] 35 (by decide) (by decide +kernel) closedNil

def s271 : WindowState := (80839433926731656548366179929741797988836241380475726636214330715, 262145, 161676715344315720363692886784863972521955226127808274794534666240, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (98047, 65536), (63463, 32768), (283, 256), (127, 64), (107, 64)])
theorem w271 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s271 :=
  closeAt C s271 [] 29 (by decide) (by decide +kernel) closedNil

def s272 : WindowState := (308416792605925186460568919006610931967129351230874425858565, 131073, 616823019717966824730240838972896977330130730862411010539520, 131072, 3, [398581], [(131071, 65536), (98047, 65536), (63463, 32768), (8191, 4096), (283, 256), (127, 64), (107, 64)])
theorem w272 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s272 :=
  closeAt C s272 [s271] 33 (by decide) (by decide +kernel) (closedCons (w271 C) closedNil)

def s273 : WindowState := (3861617191157872935460377805080433987384492509844993121149127087569441820945, 262145, 7723198112826454332690620260972320489893597684526081832900921275820875448320, 262144, 3, [398581], [(262111, 131072), (219133, 131072), (195071, 131072), (131071, 65536), (63463, 32768), (283, 256), (383, 256)])
theorem w273 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s273 :=
  closeAt C s273 [] 35 (by decide) (by decide +kernel) closedNil

def s274 : WindowState := (1200732758103817639597360177924633545096202138692225275798544095848536692500083396439403606315, 1048577, 2401461539466147565260511524347854323330611337898358916670085297384320162987679191178485432320, 1048576, 3, [], [(579583, 524288), (524287, 262144), (524221, 262144), (380777, 262144), (219133, 131072), (131071, 65536), (383, 256), (127, 64)])
theorem w274 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s274 :=
  closeAt C s274 [] 38 (by decide) (by decide +kernel) closedNil

def s275 : WindowState := (19795957324040338827710822239494512189841096369245008848824925732525295, 262145, 39591525758829838893796240675095967078276726975301846666363810674114560, 262144, 3, [398581], [(262111, 131072), (219133, 131072), (131071, 65536), (63463, 32768), (283, 256), (383, 256), (127, 64)])
theorem w275 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s275 :=
  closeAt C s275 [s274] 51 (by decide) (by decide +kernel) (closedCons (w274 C) closedNil)

def s276 : WindowState := (344654122160325200209339956845159362171636680635952331208965, 131073, 689295698274908096565386629452741269705733558248333975224320, 131072, 3, [398581], [(131071, 65536), (109567, 65536), (63463, 32768), (8191, 4096), (283, 256), (383, 256), (127, 64)])
theorem w276 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s276 :=
  closeAt C s276 [s273, s275] 23 (by decide) (by decide +kernel) (closedCons (w273 C) (closedCons (w275 C) closedNil))

def s277 : WindowState := (2629522336446087999705045027848718344802715174492849915, 131073, 5258908830832733891032307658788614423414104906069442560, 131072, 3, [398581], [(109567, 65536), (63463, 32768), (8191, 4096), (283, 256), (383, 256), (127, 64)])
theorem w277 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s277 :=
  closeAt C s277 [] 19 (by decide) (by decide +kernel) closedNil

def s278 : WindowState := (3145601523819445637914152590151773455252372344190790395, 131073, 6291031124734485402356405423597594824271078766139146240, 131072, 3, [398581], [(131071, 65536), (63463, 32768), (8191, 4096), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w278 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s278 :=
  closeAt C s278 [] 20 (by decide) (by decide +kernel) closedNil

def s279 : WindowState := (23999218162823550883980076371979869347547301418245, 65537, 47996758458972819537020915402203329652947073105920, 65536, 3, [398581], [(63463, 32768), (8191, 4096), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w279 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s279 :=
  closeAt C s279 [s254, s255, s258, s259, s263, s264, s269, s270, s272, s276, s277, s278] 37 (by decide) (by decide +kernel) (closedCons (w254 C) (closedCons (w255 C) (closedCons (w258 C) (closedCons (w259 C) (closedCons (w263 C) (closedCons (w264 C) (closedCons (w269 C) (closedCons (w270 C) (closedCons (w272 C) (closedCons (w276 C) (closedCons (w277 C) (closedCons (w278 C) closedNil))))))))))))

def s280 : WindowState := (9816528243075071978813883329325388277135535146470740534124653157079217825570525687205953043555, 2097153, 19633037619254385017652165786876206536159112541516865538737040235893154957374158650488421089280, 2097152, 3, [], [(2096893, 1048576), (1015423, 524288), (524287, 262144), (219133, 131072), (131071, 65536), (98047, 65536), (71881, 65536)])
theorem w280 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s280 :=
  closeAt C s280 [] 37 (by decide) (by decide +kernel) closedNil

def s281 : WindowState := (4397321031351492647988632965258565329162435899583136762072613281673799514335, 524289, 8794612367869702106318414183624520990949211973297280191809155791101425090560, 524288, 3, [], [(524287, 262144), (219133, 131072), (131071, 65536), (98047, 65536), (71881, 65536), (8191, 4096), (7933, 4096)])
theorem w281 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s281 :=
  closeAt C s281 [s280] 34 (by decide) (by decide +kernel) (closedCons (w280 C) closedNil)

def s282 : WindowState := (2757274792412328517777838294630744289136794352063841360346362996677176653805817345, 524289, 5514537358300162858867374014423496089024796378785342488256698425913294246914293760, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (109567, 65536), (98047, 65536), (71881, 65536), (7933, 4096)])
theorem w282 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s282 :=
  closeAt C s282 [] 36 (by decide) (by decide +kernel) closedNil

def s283 : WindowState := (38274656279871833950032696980891253097185745775664882509987248885, 131073, 76548558763004278731863055531908961813033062618730195366633799680, 131072, 3, [398581], [(131071, 65536), (109567, 65536), (98047, 65536), (71881, 65536), (8191, 4096), (7933, 4096)])
theorem w283 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s283 :=
  closeAt C s283 [s281, s282] 56 (by decide) (by decide +kernel) (closedCons (w281 C) (closedCons (w282 C) closedNil))

def s284 : WindowState := (390370498637100920477247615744400676177606104987045830162955, 131073, 780725346391606955081827834651486637290236033562440798044160, 131072, 3, [398581], [(131071, 65536), (109567, 65536), (71881, 65536), (8191, 4096), (7933, 4096), (383, 256)])
theorem w284 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s284 :=
  closeAt C s284 [] 26 (by decide) (by decide +kernel) closedNil

def s285 : WindowState := (532472507058497154324963439307901296548263738340658623419085, 131073, 1064919712348074326421956199492348040024388061249411471114240, 131072, 3, [398581], [(131071, 65536), (109567, 65536), (98047, 65536), (8191, 4096), (7933, 4096), (283, 256), (127, 64)])
theorem w285 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s285 :=
  closeAt C s285 [] 22 (by decide) (by decide +kernel) closedNil

def s286 : WindowState := (4062473827608678916960757446787628816048277180617059635, 131073, 8124692629608721362472200008333954162783722391124049920, 131072, 3, [398581], [(109567, 65536), (98047, 65536), (8191, 4096), (7933, 4096), (283, 256), (127, 64)])
theorem w286 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s286 :=
  closeAt C s286 [] 20 (by decide) (by decide +kernel) closedNil

def s287 : WindowState := (4859789051981866386092194176238295258136699356016488755, 131073, 9719258472802956396228426178193889091928191271625031680, 131072, 3, [398581], [(131071, 65536), (98047, 65536), (8191, 4096), (7933, 4096), (283, 256), (127, 64), (107, 64)])
theorem w287 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s287 :=
  closeAt C s287 [] 21 (by decide) (by decide +kernel) closedNil

def s288 : WindowState := (5430788367400299390343033844053375386786579276680149555, 131073, 10861207901722363805706961891036513136671712439309434880, 131072, 3, [398581], [(131071, 65536), (109567, 65536), (8191, 4096), (7933, 4096), (283, 256), (383, 256), (127, 64)])
theorem w288 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s288 :=
  closeAt C s288 [] 21 (by decide) (by decide +kernel) closedNil

def s289 : WindowState := (378160789165711530875944666529786952201240115, 65537, 756283222913349608234919251894039607540449280, 65536, 3, [398581], [(8191, 4096), (7933, 4096), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w289 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s289 :=
  closeAt C s289 [s283, s284, s285, s286, s287, s288] 26 (by decide) (by decide +kernel) (closedCons (w283 C) (closedCons (w284 C) (closedCons (w285 C) (closedCons (w286 C) (closedCons (w287 C) (closedCons (w288 C) closedNil))))))

def s290 : WindowState := (293449334050235915948814569165839889313698668649705232417248542090141805, 16777217, 586898252449126203998573568913642897283180540799444042608043547573616640, 16777216, 4, [], [(4194271, 2097152), (524287, 262144), (126943, 65536), (16381, 8192), (10271, 8192), (283, 256), (383, 256), (127, 64)])
theorem w290 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s290 :=
  closeAt C s290 [] 32 (by decide) (by decide +kernel) closedNil

def s291 : WindowState := (69964323728780499864890601767468027057311906800897040848635803955, 4194305, 139928514995957869207951598969652635137439951629137080906541957120, 4194304, 3, [], [(524287, 262144), (131071, 65536), (126943, 65536), (16381, 8192), (10271, 8192), (283, 256), (383, 256), (127, 64)])
theorem w291 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s291 :=
  closeAt C s291 [] 29 (by decide) (by decide +kernel) closedNil

def s292 : WindowState := (133446611738953092227903041211145855337461937452000604341965, 262145, 266892461769023645797637174548440237307433989771150743306240, 262144, 3, [398581], [(131071, 65536), (126943, 65536), (16381, 8192), (10271, 8192), (283, 256), (383, 256), (127, 64)])
theorem w292 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s292 :=
  closeAt C s292 [s290, s291] 41 (by decide) (by decide +kernel) (closedCons (w290 C) (closedCons (w291 C) closedNil))

def s293 : WindowState := (780871282909809729897749852820426076390837555, 16385, 1561561855024765979594712274329235801705021440, 16384, 2, [398581], [(16381, 8192), (3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w293 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s293 :=
  closeAt C s293 [] 21 (by decide) (by decide +kernel) closedNil

def s294 : WindowState := (47669329278420714846331106331751790268655, 8193, 95321807778340006079520954360226822225920, 8192, 2, [398581], [(8191, 4096), (3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w294 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s294 :=
  closeAt C s294 [s292, s293] 29 (by decide) (by decide +kernel) (closedCons (w292 C) (closedCons (w293 C) closedNil))

def s295 : WindowState := (5819720336762387357628019329966034705, 4097, 11635962863566895273379022749051125760, 4096, 2, [398581], [(3967, 2048), (283, 256), (383, 256), (127, 64), (107, 64)])
theorem w295 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s295 :=
  closeAt C s295 [s45, s51, s229, s231, s245, s253, s279, s289, s294] 45 (by decide) (by decide +kernel) (closedCons (w45 C) (closedCons (w51 C) (closedCons (w229 C) (closedCons (w231 C) (closedCons (w245 C) (closedCons (w253 C) (closedCons (w279 C) (closedCons (w289 C) (closedCons (w294 C) closedNil)))))))))

def s296 : WindowState := (275989395230668568871993398660127356842493332261675704481126244063135, 262145, 551976998506126329750474839176455328362829787291591042133374785290240, 262144, 3, [398581], [(219133, 131072), (49141, 32768), (16381, 8192), (7873, 4096), (283, 256), (383, 256)])
theorem w296 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s296 :=
  closeAt C s296 [] 38 (by decide) (by decide +kernel) closedNil

def s297 : WindowState := (10093731373817915592209997776720908040772096017615508327926848059346609295408967734713871889854149493793018704105, 16777217, 20187448380862392031680058266699837414899315402890993724819916939077623121373981209566717894906272846683905720320, 16777216, 4, [], [(4636663, 4194304), (4194271, 2097152), (1568767, 1048576), (1572511, 1048576), (1048573, 524288), (438271, 262144), (16381, 8192), (7873, 4096)])
theorem w297 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s297 :=
  closeAt C s297 [] 31 (by decide) (by decide +kernel) closedNil

def s298 : WindowState := (519026728118932288734510710447642429932533016221700042447928559085257093923108157352876733401000385, 2097153, 1038052246116216035714538699743866530558610722291566910032094069918916729145716456518661836940247040, 2097152, 3, [], [(1568767, 1048576), (1572511, 1048576), (579583, 524288), (1048573, 524288), (438271, 262144), (131071, 65536), (16381, 8192), (7873, 4096)])
theorem w298 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s298 :=
  closeAt C s298 [s297] 33 (by decide) (by decide +kernel) (closedCons (w297 C) closedNil)

def s299 : WindowState := (210396051870715775635208791386066059047238454348176106776699686649010209944322651051105, 1048577, 420791077376207722554640485522601589510068918869461582434916952036240492829657729597440, 1048576, 3, [], [(579583, 524288), (1048573, 524288), (438271, 262144), (131071, 65536), (49141, 32768), (16381, 8192), (7873, 4096), (383, 256)])
theorem w299 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s299 :=
  closeAt C s299 [s298] 21 (by decide) (by decide +kernel) (closedCons (w298 C) closedNil)

def s300 : WindowState := (1506646797083731059584663696615052491391135957133789545872236235, 262145, 3013265548898735123281831797476808754599017286027251937643069440, 262144, 3, [398581], [(131071, 65536), (49141, 32768), (16381, 8192), (7873, 4096), (283, 256), (383, 256), (107, 64)])
theorem w300 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s300 :=
  closeAt C s300 [s299] 22 (by decide) (by decide +kernel) (closedCons (w299 C) closedNil)

def s301 : WindowState := (11494890533250917896290283103165860422146286799778666111285, 65537, 22989391699972039209608702068151922261039865768640532971520, 65536, 3, [398581], [(49141, 32768), (16381, 8192), (7873, 4096), (283, 256), (383, 256), (107, 64)])
theorem w301 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s301 :=
  closeAt C s301 [s296, s300] 42 (by decide) (by decide +kernel) (closedCons (w296 C) (closedCons (w300 C) closedNil))

def s302 : WindowState := (110927612476347214615065650612915641231912325285121380088661659567878156345, 524289, 221854615893310838731565221422289713064632656595909000154709078507960401920, 524288, 3, [], [(524287, 262144), (131071, 65536), (109567, 65536), (62983, 32768), (24571, 16384), (16381, 8192), (283, 256), (383, 256)])
theorem w302 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s302 :=
  closeAt C s302 [] 32 (by decide) (by decide +kernel) closedNil

def s303 : WindowState := (14732762671816661481493068938090299077512455617721652544455, 65537, 29464894526698932025110790994678292940648221593994044375040, 65536, 3, [398581], [(62983, 32768), (24571, 16384), (16381, 8192), (283, 256), (383, 256), (107, 64)])
theorem w303 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s303 :=
  closeAt C s303 [s302] 35 (by decide) (by decide +kernel) (closedCons (w302 C) closedNil)

def s304 : WindowState := (233916496067457273891257465317471366519734779507512385, 65537, 467815548817142957340130683898740838000892632954306560, 65536, 3, [398581], [(24571, 16384), (16381, 8192), (7873, 4096), (283, 256), (383, 256), (107, 64)])
theorem w304 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s304 :=
  closeAt C s304 [] 44 (by decide) (by decide +kernel) closedNil

def s305 : WindowState := (581162532508073009098277632296628225993193135, 8193, 1162163480433521354121519475559885416578416640, 8192, 2, [398581], [(8191, 4096), (7873, 4096), (6143, 4096), (283, 256), (383, 256), (107, 64)])
theorem w305 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s305 :=
  closeAt C s305 [s301, s303, s304] 39 (by decide) (by decide +kernel) (closedCons (w301 C) (closedCons (w303 C) (closedCons (w304 C) closedNil)))

def s306 : WindowState := (73817164042686778749940001561873266352495, 8193, 147595057205171622316677606751318950543360, 8192, 2, [398581], [(8191, 4096), (6143, 4096), (283, 256), (383, 256), (127, 64), (107, 64), (31, 16)])
theorem w306 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s306 :=
  closeAt C s306 [] 21 (by decide) (by decide +kernel) closedNil

def s307 : WindowState := (158127914313906066460465680941098760023818109032503817897977325888593217755, 524289, 316254756782288731272631897431914288133145305687415912249808820124747038720, 524288, 3, [], [(391711, 262144), (131071, 65536), (41023, 32768), (8191, 4096), (7927, 4096), (127, 64), (71, 64)])
theorem w307 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s307 :=
  closeAt C s307 [] 36 (by decide) (by decide +kernel) closedNil

def s308 : WindowState := (211646876937065514796260943561875580712840652752473964668535829369491467835, 524289, 423292046002860760817809084839840184361853826352636410938719688663005921280, 524288, 3, [], [(524287, 262144), (131071, 65536), (41023, 32768), (12241, 8192), (8191, 4096), (7927, 4096), (127, 64), (71, 64)])
theorem w308 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s308 :=
  closeAt C s308 [] 40 (by decide) (by decide +kernel) closedNil

def s309 : WindowState := (3079896783676548050063349146924289523570020247678235505435127355, 131073, 6159709970275591488721097773520744294537199695371039138098708480, 131072, 3, [398581], [(41023, 32768), (12241, 8192), (8191, 4096), (7927, 4096), (127, 64), (71, 64)])
theorem w309 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s309 :=
  closeAt C s309 [] 27 (by decide) (by decide +kernel) closedNil

def s310 : WindowState := (2707813599611487665983346261417213520381247599468856982047357295, 65537, 5415571841066205972484217884539445329937785652609268711801487360, 65536, 3, [398581], [(36067, 32768), (12241, 8192), (8191, 4096), (7927, 4096), (641, 512)])
theorem w310 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s310 :=
  closeAt C s310 [] 49 (by decide) (by decide +kernel) closedNil

def s311 : WindowState := (75077317204410892671509863903768362225337499638696231514885, 32769, 150148936482926859611961236679035303591487902090752709099520, 32768, 3, [398581], [(12241, 8192), (8191, 4096), (7927, 4096), (641, 512), (127, 64), (71, 64)])
theorem w311 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s311 :=
  closeAt C s311 [s307, s308, s309, s310] 48 (by decide) (by decide +kernel) (closedCons (w307 C) (closedCons (w308 C) (closedCons (w309 C) (closedCons (w310 C) closedNil))))

def s312 : WindowState := (5183862570056666578448898937405, 513, 10325529290279006056709860884480, 512, 2, [617, 398581], [(383, 256), (127, 64), (107, 64), (71, 64), (31, 16)])
theorem w312 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s312 :=
  closeAt C s312 [s311] 34 (by decide) (by decide +kernel) (closedCons (w311 C) closedNil)

def s313 : WindowState := (71959582461755457251122544600794238415559226797052826933605, 131073, 143917095304275284442741906763673105567896559184677405982720, 131072, 3, [398581], [(131071, 65536), (109567, 65536), (95071, 65536), (8191, 4096), (761, 512), (283, 256)])
theorem w313 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s313 :=
  closeAt C s313 [] 35 (by decide) (by decide +kernel) closedNil

def s314 : WindowState := (52705287805786936581895325920125074188726715, 65537, 105406184809827437269566524699828474672578560, 65536, 3, [398581], [(8191, 4096), (2971, 2048), (761, 512), (283, 256), (107, 64)])
theorem w314 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s314 :=
  closeAt C s314 [s313] 21 (by decide) (by decide +kernel) (closedCons (w313 C) closedNil)

def s315 : WindowState := (177622170552960948835016381674288003995245255, 16385, 355227142508709788593499784027768402833571840, 16384, 2, [398581], [(11887, 8192), (8191, 4096), (641, 512), (283, 256), (127, 64)])
theorem w315 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s315 :=
  closeAt C s315 [] 65 (by decide) (by decide +kernel) closedNil

def s316 : WindowState := (3830373648370852850394356133905, 513, 7636589370935514896108334612480, 512, 2, [617, 398581], [(283, 256), (127, 64), (107, 64), (31, 16)])
theorem w316 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s316 :=
  closeAt C s316 [s314, s315] 56 (by decide) (by decide +kernel) (closedCons (w314 C) (closedCons (w315 C) closedNil))

def s317 : WindowState := (13534889216858137280545428035, 129, 26889399193434911606015262720, 128, 2, [617, 257, 398581], [(127, 64), (107, 64), (71, 64), (31, 16)])
theorem w317 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s317 :=
  closeAt C s317 [s24, s25, s27, s38, s39, s40, s295, s305, s306, s312, s316] 41 (by decide) (by decide +kernel) (closedCons (w24 C) (closedCons (w25 C) (closedCons (w27 C) (closedCons (w38 C) (closedCons (w39 C) (closedCons (w40 C) (closedCons (w295 C) (closedCons (w305 C) (closedCons (w306 C) (closedCons (w312 C) (closedCons (w316 C) closedNil)))))))))))

def s318 : WindowState := (3984697202324829015613189388938188399181501199224759173697338141744365, 1048577, 7969385460010184777954664112278228675606375115904649741038649889259520, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (27583, 16384), (6121, 4096), (991, 512), (283, 256), (191, 128), (127, 64)])
theorem w318 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s318 :=
  closeAt C s318 [] 46 (by decide) (by decide +kernel) closedNil

def s319 : WindowState := (3800570941902479587058944695285682918813732310002088015605307795, 524289, 7601126102591816454373191719835631977557661530094625332909834240, 524288, 3, [], [(524287, 262144), (27583, 16384), (8191, 4096), (6121, 4096), (991, 512), (283, 256), (191, 128), (127, 64)])
theorem w319 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s319 :=
  closeAt C s319 [s318] 57 (by decide) (by decide +kernel) (closedCons (w318 C) closedNil)

def s320 : WindowState := (7249027616367523106731512883755811070680242519845214578285, 262145, 14497997479613907726999648513480438189616511402310610452480, 262144, 3, [398581], [(27583, 16384), (8191, 4096), (6121, 4096), (991, 512), (283, 256), (191, 128), (127, 64)])
theorem w320 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s320 :=
  closeAt C s320 [s319] 44 (by decide) (by decide +kernel) (closedCons (w319 C) closedNil)

def s321 : WindowState := (262807802500363379861926290967473120062366041396701395, 65537, 525594456192499555068142710030468321839345685988638720, 65536, 3, [398581], [(8191, 4096), (6121, 4096), (991, 512), (283, 256), (431, 256), (191, 128), (127, 64)])
theorem w321 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s321 :=
  closeAt C s321 [] 20 (by decide) (by decide +kernel) closedNil

def s322 : WindowState := (392751838653027485397367809514447376716325566199123645, 16385, 785440348231027777483423224632933739740877671859486720, 16384, 2, [398581], [(12241, 8192), (991, 512), (283, 256), (431, 256), (191, 128), (127, 64)])
theorem w322 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s322 :=
  closeAt C s322 [] 43 (by decide) (by decide +kernel) closedNil

def s323 : WindowState := (157997255169902559303555475215337651848735318545834463012955398761765, 262145, 315993197840483324073426329321684963291191146591070037630749444669440, 262144, 3, [398581], [(216211, 131072), (131071, 65536), (16381, 8192), (7927, 4096), (3061, 2048), (431, 256), (127, 64)])
theorem w323 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s323 :=
  closeAt C s323 [] 28 (by decide) (by decide +kernel) closedNil

def s324 : WindowState := (148695148124370124399607056229821825191239333986483708585171117269566296055, 524289, 297389019040179473759712862263190966591088721282264930628233163753358622720, 524288, 3, [], [(524287, 262144), (388111, 262144), (131071, 65536), (16381, 8192), (7927, 4096), (3061, 2048), (283, 256), (431, 256)])
theorem w324 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s324 :=
  closeAt C s324 [] 39 (by decide) (by decide +kernel) closedNil

def s325 : WindowState := (730754934623597131059730888878630836769337908551528197052672615, 262145, 1461497039204499861586897717618286511808739323400505233894277120, 262144, 3, [398581], [(131071, 65536), (16381, 8192), (7927, 4096), (3061, 2048), (283, 256), (431, 256), (191, 128), (127, 64)])
theorem w325 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s325 :=
  closeAt C s325 [s324] 37 (by decide) (by decide +kernel) (closedCons (w324 C) closedNil)

def s326 : WindowState := (340349199545888010482844258862793566857437609892444365, 8193, 680645679303191191208793761045663648406130774014689280, 8192, 2, [398581], [(8191, 4096), (7927, 4096), (3061, 2048), (283, 256), (431, 256), (191, 128), (127, 64)])
theorem w326 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s326 :=
  closeAt C s326 [s323, s325] 51 (by decide) (by decide +kernel) (closedCons (w323 C) (closedCons (w325 C) closedNil))

def s327 : WindowState := (398696290480695433226133916941893850533853988734073619855145587635918109139058502511185, 524289, 797391317288870604044618718268460719495418366516214716805739524597178862658659423354880, 524288, 3, [], [(524287, 262144), (388111, 262144), (131071, 65536), (63463, 32768), (16381, 8192), (6121, 4096), (1723, 1024), (283, 256)])
theorem w327 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s327 :=
  closeAt C s327 [] 42 (by decide) (by decide +kernel) closedNil

def s328 : WindowState := (760454275007191544375759683039811878863778786683769805192853508929113461022414255, 524289, 1520903238847485740746724545037194670668446286232404168712119149393422818486517760, 524288, 3, [], [(388111, 262144), (131071, 65536), (63463, 32768), (16381, 8192), (6121, 4096), (1723, 1024), (283, 256)])
theorem w328 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s328 :=
  closeAt C s328 [] 35 (by decide) (by decide +kernel) closedNil

def s329 : WindowState := (1027273873919305129785380772361241630703211165707938244098068819579754526769554335, 524289, 2054539198192456311695125938565312898069161392887142672233117050225653581076234240, 524288, 3, [], [(524287, 262144), (131071, 65536), (63463, 32768), (16381, 8192), (6121, 4096), (1723, 1024), (283, 256), (191, 128), (127, 64)])
theorem w329 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s329 :=
  closeAt C s329 [] 38 (by decide) (by decide +kernel) closedNil

def s330 : WindowState := (14948944893620234038802157850362830309856802387397242220574600696701855, 131073, 29897480245453426493551901346149867430637261610349271682689389129891840, 131072, 3, [398581], [(63463, 32768), (16381, 8192), (6121, 4096), (1723, 1024), (283, 256), (191, 128), (127, 64)])
theorem w330 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s330 :=
  closeAt C s330 [] 38 (by decide) (by decide +kernel) closedNil

def s331 : WindowState := (30874259901859314808626091291065763224922253056403635741974591303868535, 131073, 61747172109102349637004204166811978820567363446862784224024070528696320, 131072, 3, [398581], [(131071, 65536), (16381, 8192), (6121, 4096), (7933, 4096), (1723, 1024), (283, 256), (191, 128), (127, 64)])
theorem w331 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s331 :=
  closeAt C s331 [] 17 (by decide) (by decide +kernel) closedNil

def s332 : WindowState := (235553706783798970089692542904729217179408511847804897665956552585, 32769, 471093537209337994667085297903533773960627467703726075927918018560, 32768, 3, [398581], [(16381, 8192), (6121, 4096), (7933, 4096), (1723, 1024), (283, 256), (191, 128), (127, 64)])
theorem w332 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s332 :=
  closeAt C s332 [s327, s328, s329, s330, s331] 40 (by decide) (by decide +kernel) (closedCons (w327 C) (closedCons (w328 C) (closedCons (w329 C) (closedCons (w330 C) (closedCons (w331 C) closedNil)))))

def s333 : WindowState := (46137247122681935789378246826745828384822313167662194729424317569278035, 262145, 92274033320267451691431331470960967373216023354064233944153158131384320, 262144, 3, [398581], [(262111, 131072), (12241, 8192), (7933, 4096), (1723, 1024), (283, 256), (191, 128), (127, 64)])
theorem w333 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s333 :=
  closeAt C s333 [] 37 (by decide) (by decide +kernel) closedNil

def s334 : WindowState := (38820373399733861473943660090232783933043128342327195013606553214787955, 262145, 77640414802012364431369153521897568933732735069736381436101033554083840, 262144, 3, [398581], [(220543, 131072), (12241, 8192), (8191, 4096), (7933, 4096), (283, 256), (191, 128), (127, 64)])
theorem w334 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s334 :=
  closeAt C s334 [] 34 (by decide) (by decide +kernel) closedNil

def s335 : WindowState := (26760125749919396068358781228558520092993957825898951529423195452089476777885, 524289, 53520054499861633996117199254789026729997488564351745435703887217293095075840, 524288, 3, [], [(388111, 262144), (391711, 262144), (8191, 4096), (7933, 4096), (1723, 1024), (283, 256)])
theorem w335 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s335 :=
  closeAt C s335 [] 40 (by decide) (by decide +kernel) closedNil

def s336 : WindowState := (36149416143958791187293378270590786718221135620137238059489936832477398248045, 524289, 72298517782556211517696680759406638409059558283245166114405943700220972892160, 524288, 3, [], [(524287, 262144), (391711, 262144), (8191, 4096), (7933, 4096), (1723, 1024), (283, 256), (191, 128), (127, 64)])
theorem w336 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s336 :=
  closeAt C s336 [] 39 (by decide) (by decide +kernel) closedNil

def s337 : WindowState := (35817186775576867656235388676798100701781474522459373365840374342282028106045, 524289, 71634063632524549578660582680374431332757033954606567863620005568836702044160, 524288, 3, [], [(524287, 262144), (388111, 262144), (12241, 8192), (8191, 4096), (7933, 4096), (1723, 1024), (283, 256)])
theorem w337 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s337 :=
  closeAt C s337 [] 49 (by decide) (by decide +kernel) closedNil

def s338 : WindowState := (68315992530001445117341053043081557814291551235219208879564769567588035, 524289, 136631133332299327046700635300396788278116290959561477401008616578744320, 524288, 3, [], [(388111, 262144), (12241, 8192), (8191, 4096), (7933, 4096), (1723, 1024), (283, 256)])
theorem w338 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s338 :=
  closeAt C s338 [] 28 (by decide) (by decide +kernel) closedNil

def s339 : WindowState := (92285935661645425293885998275746115677683638243851303791545136165380595, 524289, 184570597231017205287805021953390854528478980177388402996093925384519680, 524288, 3, [], [(524287, 262144), (12241, 8192), (8191, 4096), (7933, 4096), (1723, 1024), (283, 256), (191, 128), (127, 64)])
theorem w339 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s339 :=
  closeAt C s339 [] 31 (by decide) (by decide +kernel) closedNil

def s340 : WindowState := (176021788946980232761609573145521662138644746567912810715400412685, 262145, 352040476285967264724359554201871594483335457186486059181392527360, 262144, 3, [398581], [(12241, 8192), (8191, 4096), (7933, 4096), (1723, 1024), (283, 256), (191, 128), (127, 64)])
theorem w340 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s340 :=
  closeAt C s340 [s335, s336, s337, s338, s339] 41 (by decide) (by decide +kernel) (closedCons (w335 C) (closedCons (w336 C) (closedCons (w337 C) (closedCons (w338 C) (closedCons (w339 C) closedNil)))))

def s341 : WindowState := (176021788946980232761609573145521662138644746567912810715400412685, 65537, 352040476285967264724359554201871594483335457186486059181392527360, 65536, 3, [398581], [(12241, 8192), (8191, 4096), (7933, 4096), (1723, 1024), (283, 256), (191, 128), (127, 64)])
theorem w341 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s341 :=
  closeAt C s341 [s333, s334, s340] 41 (by decide) (by decide +kernel) (closedCons (w333 C) (closedCons (w334 C) (closedCons (w340 C) closedNil)))

def s342 : WindowState := (196275517442122674938100553491435448620637741390624100311974723153047882483740963987748250485084536358945, 33554433, 392550777017032971284385287524054248641822809706398976558103094050866182190088364094339950378858850549760, 33554432, 4, [], [(33548287, 16777216), (1048573, 524288), (131071, 65536), (71881, 65536), (126943, 65536), (24481, 16384), (1723, 1024), (191, 128)])
theorem w342 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s342 :=
  closeAt C s342 [] 35 (by decide) (by decide +kernel) closedNil

def s343 : WindowState := (8898125779726682093104715319757358439049483220620566408264920763353645, 65537, 17795664889611070647762965221452501916050184993022124522787667139624960, 65536, 3, [398581], [(24481, 16384), (16381, 8192), (3967, 2048), (1723, 1024), (283, 256), (191, 128), (127, 64)])
theorem w343 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s343 :=
  closeAt C s343 [s342] 41 (by decide) (by decide +kernel) (closedCons (w342 C) closedNil)

def s344 : WindowState := (36153701905150683979829440192630105918097623206695, 4097, 72271115769384273749632954158392582180799648890880, 4096, 2, [398581], [(3967, 2048), (3061, 2048), (1723, 1024), (283, 256), (191, 128), (127, 64)])
theorem w344 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s344 :=
  closeAt C s344 [s332, s341, s343] 25 (by decide) (by decide +kernel) (closedCons (w332 C) (closedCons (w341 C) (closedCons (w343 C) closedNil)))

def s345 : WindowState := (1128669461945669741882908243622346845, 513, 2252121844561334569041101177235701760, 512, 2, [617, 398581], [(283, 256), (383, 256), (431, 256), (191, 128), (127, 64), (31, 16)])
theorem w345 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s345 :=
  closeAt C s345 [s320, s321, s322, s326, s344] 32 (by decide) (by decide +kernel) (closedCons (w320 C) (closedCons (w321 C) (closedCons (w322 C) (closedCons (w326 C) (closedCons (w344 C) closedNil)))))

def s346 : WindowState := (92761679661272480284453035174333971090383307440185667907558186046186965, 131073, 185519743842175191976842531491273953920199871798125205535948663517347840, 131072, 3, [398581], [(131071, 65536), (97927, 65536), (8191, 4096), (1697, 1024), (743, 512), (761, 512), (191, 128)])
theorem w346 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s346 :=
  closeAt C s346 [] 33 (by decide) (by decide +kernel) closedNil

def s347 : WindowState := (947253358739392407450989361201037212315125628684486075419018105795, 131073, 1894450451782689240838601130333244362390734741832011330119564001280, 131072, 3, [398581], [(131071, 65536), (12241, 8192), (8191, 4096), (1697, 1024), (743, 512), (761, 512), (191, 128)])
theorem w347 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s347 :=
  closeAt C s347 [] 18 (by decide) (by decide +kernel) closedNil

def s348 : WindowState := (590394962233272418761531050504282245730470664283016092845, 8193, 1180649396875914156794007321325316372201745206257354014720, 8192, 2, [398581], [(8191, 4096), (6121, 4096), (1697, 1024), (743, 512), (761, 512), (191, 128)])
theorem w348 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s348 :=
  closeAt C s348 [s346, s347] 25 (by decide) (by decide +kernel) (closedCons (w346 C) (closedCons (w347 C) closedNil))

def s349 : WindowState := (1407519729807615631403315579582531114625661918675510819532760590239685, 16385, 2814809724697300201606390019753365770813106358610127336455553249443840, 16384, 2, [398581], [(12241, 8192), (16381, 8192), (6791, 4096), (2971, 2048), (761, 512), (191, 128)])
theorem w349 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s349 :=
  closeAt C s349 [] 47 (by decide) (by decide +kernel) closedNil

def s350 : WindowState := (124502258844239273883912826318228545343562643367644829590258032309042889755, 262145, 249003757544117263663484013285514534408462742181722977231750299019861032960, 262144, 3, [398581], [(131071, 65536), (12241, 8192), (16381, 8192), (4583, 4096), (2971, 2048), (761, 512), (283, 256)])
theorem w350 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s350 :=
  closeAt C s350 [] 39 (by decide) (by decide +kernel) closedNil

def s351 : WindowState := (13643628693248361220475760309975394859388193568116628882148276103204915870003385, 131073, 27286995086538929424988550121403585387133326418076379302861656638583051523194880, 131072, 3, [398581], [(131071, 65536), (73327, 65536), (24481, 16384), (8191, 4096), (2971, 2048), (761, 512), (283, 256)])
theorem w351 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s351 :=
  closeAt C s351 [] 33 (by decide) (by decide +kernel) closedNil

def s352 : WindowState := (2968465435410023931057888939308385710405622713158220778843616380217120080798467046093897516467866679698640373475002037306538914355, 268435457, 5936927118957505824885940101332422444978695842140529526726213683520860253803110525263558626252608556057999782745568538349619118080, 268435456, 4, [], [(48676351, 33554432), (33554167, 16777216), (579583, 524288), (1048573, 524288), (293311, 262144), (262111, 131072), (24481, 16384), (761, 512)])
theorem w352 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s352 :=
  closeAt C s352 [] 40 (by decide) (by decide +kernel) closedNil

def s353 : WindowState := (4636596295306115786169755474388825859509125048436541772960175490923049341241141909655, 262145, 9273109906847528581328370578935540457499495936773186800555053490183777551524497981440, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (95071, 65536), (24481, 16384), (4583, 4096), (761, 512), (283, 256)])
theorem w353 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s353 :=
  closeAt C s353 [s352] 57 (by decide) (by decide +kernel) (closedCons (w352 C) closedNil)

def s354 : WindowState := (17689438044592236823978220961305805019663902119470536425255618768090806342508105, 262145, 35378425660967558071848563129255968660341746798212927300371800948387626478469120, 262144, 3, [398581], [(131071, 65536), (95071, 65536), (24481, 16384), (8191, 4096), (4583, 4096), (761, 512), (283, 256)])
theorem w354 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s354 :=
  closeAt C s354 [] 24 (by decide) (by decide +kernel) closedNil

def s355 : WindowState := (1419578331425617729638366302018408129210703721687013706635825244276905, 65537, 2839068992574265337186850198970421093262292912512179241190996762951680, 65536, 3, [398581], [(24481, 16384), (8191, 4096), (4583, 4096), (2971, 2048), (761, 512), (283, 256)])
theorem w355 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s355 :=
  closeAt C s355 [s351, s353, s354] 39 (by decide) (by decide +kernel) (closedCons (w351 C) (closedCons (w353 C) (closedCons (w354 C) closedNil)))

def s356 : WindowState := (65508823395402554847927591273481430294039955701567936962293780209868923555, 262145, 131016518134066712486209250776963335953017802075733851887540595711677562880, 262144, 3, [398581], [(47533, 32768), (12241, 8192), (8191, 4096), (4583, 4096), (761, 512), (283, 256)])
theorem w356 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s356 :=
  closeAt C s356 [] 28 (by decide) (by decide +kernel) closedNil

def s357 : WindowState := (4636592028120499615619637716950289597607701668502114710624120589256014713198375435145, 262145, 9273109906847528581328370578935540457499495936773186800555053490183777551524497981440, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (97927, 65536), (23767, 16384), (4583, 4096), (761, 512), (283, 256)])
theorem w357 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s357 :=
  closeAt C s357 [] 37 (by decide) (by decide +kernel) closedNil

def s358 : WindowState := (2720257152001699809519313193140178568631737433732328108515960231316446184427436191288803615, 524289, 5440492948668922668342336945425390858247685242553594089217276604461073824561356878873886720, 524288, 3, [], [(524287, 262144), (391711, 262144), (131071, 65536), (73327, 65536), (23767, 16384), (8191, 4096), (761, 512), (283, 256)])
theorem w358 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s358 :=
  closeAt C s358 [] 31 (by decide) (by decide +kernel) closedNil

def s359 : WindowState := (13245705778049663049999893602679024942734332606242715519873292681870480596477695, 131073, 26491189413318245019734002911752324870573682799805546249097943590631564766085120, 131072, 3, [398581], [(131071, 65536), (73327, 65536), (23767, 16384), (12241, 8192), (8191, 4096), (761, 512), (283, 256)])
theorem w359 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s359 :=
  closeAt C s359 [s358] 37 (by decide) (by decide +kernel) (closedCons (w358 C) closedNil)

def s360 : WindowState := (1378175654711517363682653972471365794164895035061282413529417041000335, 65537, 2756269578282212994618783413492728067341646023388182183017221267128320, 65536, 3, [398581], [(23767, 16384), (12241, 8192), (8191, 4096), (4583, 4096), (761, 512), (283, 256)])
theorem w360 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s360 :=
  closeAt C s360 [s357, s359] 27 (by decide) (by decide +kernel) (closedCons (w357 C) (closedCons (w359 C) closedNil))

def s361 : WindowState := (57986942176611156800717548385213354405894519083657273258274794505, 65537, 115965566235367426565919867615816562914071273282909045061310218240, 65536, 3, [398581], [(12241, 8192), (8191, 4096), (4583, 4096), (2971, 2048), (761, 512), (283, 256)])
theorem w361 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s361 :=
  closeAt C s361 [] 17 (by decide) (by decide +kernel) closedNil

def s362 : WindowState := (4737108257218459014844992107279908047209747494784517054021305, 8193, 9472763129829066048514937723886339071562757170634622207262720, 8192, 2, [398581], [(8191, 4096), (6121, 4096), (4583, 4096), (2971, 2048), (761, 512), (283, 256)])
theorem w362 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s362 :=
  closeAt C s362 [s350, s355, s356, s360, s361] 45 (by decide) (by decide +kernel) (closedCons (w350 C) (closedCons (w355 C) (closedCons (w356 C) (closedCons (w360 C) (closedCons (w361 C) closedNil)))))

def s363 : WindowState := (83977490093026071966210688651861264543128672746872349564624246927389166436264414024901655, 524289, 167954566632822437665019447925680508766230870406835959331653128814208579013211707439841280, 524288, 3, [], [(216211, 131072), (131071, 65536), (95071, 65536), (24481, 16384), (16381, 8192), (6143, 4096), (761, 512)])
theorem w363 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s363 :=
  closeAt C s363 [] 31 (by decide) (by decide +kernel) closedNil

def s364 : WindowState := (1886211678645496050451795020694432772863599825818637830746857688080085278819588743474511178107514525798132005377434379784005, 67108865, 3772420929871508686613099994588295977549394714690515602295898283203899482366116947429551035941794310247663021974615679303680, 67108864, 4, [], [(48676351, 33554432), (67108351, 33554432), (9302431, 8388608), (1048573, 524288), (24481, 16384), (16381, 8192), (6143, 4096), (283, 256)])
theorem w364 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s364 :=
  closeAt C s364 [] 30 (by decide) (by decide +kernel) closedNil

def s365 : WindowState := (577425352346586021136368778578618439225357412468653243059280932111443193183725317152317620077453144672648005, 16777217, 1154849920654246365141457700547161651192362081466233590255267067972444493875288286326864441027254183442513920, 16777216, 4, [], [(9302431, 8388608), (1048573, 524288), (131071, 65536), (95071, 65536), (24481, 16384), (16381, 8192), (6143, 4096), (283, 256)])
theorem w365 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s365 :=
  closeAt C s365 [s364] 37 (by decide) (by decide +kernel) (closedCons (w364 C) closedNil)

def s366 : WindowState := (778033811654458400576685194079203417133398772830551363781563794261675381894277518935437126932286700662351205, 16777217, 1556066523749783056268978832111072992956486072844599201133216223736879537645123066659858390898591180070584320, 16777216, 4, [], [(12534271, 8388608), (1048573, 524288), (290701, 262144), (131071, 65536), (95071, 65536), (16381, 8192), (6143, 4096), (283, 256)])
theorem w366 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s366 :=
  closeAt C s366 [] 45 (by decide) (by decide +kernel) closedNil

def s367 : WindowState := (59197139293499935296772046769967791935521446850825353425281008524517934845098042397238324886135, 1048577, 118394072571078779083166046139574271984810183912220600548519660797535375030864877895825164861440, 1048576, 3, [], [(524287, 262144), (290701, 262144), (131071, 65536), (95071, 65536), (24481, 16384), (16381, 8192), (6143, 4096), (283, 256)])
theorem w367 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s367 :=
  closeAt C s367 [] 32 (by decide) (by decide +kernel) closedNil

def s368 : WindowState := (112909798056217177417658738000308594215613675049782568374346509687476391451815594125428105, 524289, 225818772451551016012508480338238281221027725052300644967116662592955350934724574844026880, 524288, 3, [], [(290701, 262144), (131071, 65536), (95071, 65536), (24481, 16384), (16381, 8192), (6143, 4096), (283, 256)])
theorem w368 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s368 :=
  closeAt C s368 [] 33 (by decide) (by decide +kernel) closedNil

def s369 : WindowState := (1494864750345455600649323139136786877226752967958092547235634599944485775748516370779737041011097313760722150575908542235922036073628015, 67108865, 2989727523896254243757149178200508942031353870411176237973484220729396393179853133218483065176687890617855026434183650725342076689448960, 67108864, 4, [], [(24338143, 16777216), (33554167, 16777216), (4636663, 4194304), (1048573, 524288), (24481, 16384), (16381, 8192), (6143, 4096), (761, 512), (191, 128)])
theorem w369 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s369 :=
  closeAt C s369 [] 28 (by decide) (by decide +kernel) closedNil

def s370 : WindowState := (1830492698675809142216533750641063222275326353499329177546499938716950597831527640381892352525212960240970769416317145815, 16777217, 3660982717197549575034410737263587472749292673511511240451204179706516178990604554724593516055834956250997637287646330880, 16777216, 4, [], [(4636663, 4194304), (4194271, 2097152), (760567, 524288), (1048573, 524288), (24481, 16384), (16381, 8192), (6143, 4096), (761, 512), (191, 128)])
theorem w370 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s370 :=
  closeAt C s370 [s369] 41 (by decide) (by decide +kernel) (closedCons (w369 C) closedNil)

def s371 : WindowState := (94125215052155455949558892395359980206204832735733678291078476756775817840340583671319271759339679237190655, 2097153, 188250206805839945482078577796419713607716086440759159291707568679133890770312469996292218265014755508879360, 2097152, 3, [], [(579583, 524288), (760567, 524288), (1048573, 524288), (131071, 65536), (24481, 16384), (16381, 8192), (6143, 4096), (761, 512), (191, 128)])
theorem w371 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s371 :=
  closeAt C s371 [s370] 43 (by decide) (by decide +kernel) (closedCons (w370 C) closedNil)

def s372 : WindowState := (162401614699112044262096873778837509392450835748691176744449848868541378612451682798355493103385846785, 1048577, 324802283717010727490887563832714004540698305061490930204608078689428781281595886008399504239272919040, 1048576, 3, [], [(760567, 524288), (1048573, 524288), (131071, 65536), (24481, 16384), (16381, 8192), (6143, 4096), (761, 512), (283, 256), (191, 128)])
theorem w372 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s372 :=
  closeAt C s372 [] 35 (by decide) (by decide +kernel) closedNil

def s373 : WindowState := (6508420538264471498775475134750119696115296377705579466998823542762326828739664191537164801583875484178220625027026639299457995, 16777217, 13016831223932664037448710480549626244753065006089008240980259709516573071057637456513369999586836105451819157940905290152017920, 16777216, 4, [], [(4636663, 4194304), (4194271, 2097152), (2325613, 2097152), (1048573, 524288), (95071, 65536), (24481, 16384), (16381, 8192), (6143, 4096)])
theorem w373 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s373 :=
  closeAt C s373 [] 32 (by decide) (by decide +kernel) closedNil

def s374 : WindowState := (123756638208278108239719699113109009733797065525763908098929452312256274385216008150918027944072881465, 1048577, 247512657390055781313542744102328409304251673013799107103779765489915288008846638297025668007350763520, 1048576, 3, [], [(579583, 524288), (1048573, 524288), (131071, 65536), (95071, 65536), (24481, 16384), (16381, 8192), (6143, 4096), (761, 512), (191, 128)])
theorem w374 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s374 :=
  closeAt C s374 [s373] 36 (by decide) (by decide +kernel) (closedCons (w373 C) closedNil)

def s375 : WindowState := (104379436566792897839576955528676928076191569818162656536658954905491766825459851700449800287307125393043645, 2097153, 208758605950066600283933062321113449638042834403681835042325953648141496221387811076231683921502228573061120, 2097152, 3, [], [(1162807, 1048576), (579583, 524288), (760567, 524288), (524287, 262144), (131071, 65536), (24481, 16384), (16381, 8192), (6143, 4096)])
theorem w375 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s375 :=
  closeAt C s375 [] 38 (by decide) (by decide +kernel) closedNil

def s376 : WindowState := (89765056941343574505121619949550465447999169095269168947778053370414666256274559493062735507532312235, 1048577, 179529729714679121818849769111593186182106447843222470986032047980527736497674432130009153636285808640, 1048576, 3, [], [(579583, 524288), (760567, 524288), (524287, 262144), (131071, 65536), (24481, 16384), (16381, 8192), (6143, 4096), (761, 512), (191, 128)])
theorem w376 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s376 :=
  closeAt C s376 [s375] 46 (by decide) (by decide +kernel) (closedCons (w375 C) closedNil)

def s377 : WindowState := (203635829575749430847406946553220635414124639580962409573001154191137749251285831136591635, 524289, 407269549473614832657381256887033016576460374927659942306966105487872030570360293000478720, 524288, 3, [], [(524287, 262144), (131071, 65536), (95071, 65536), (24481, 16384), (16381, 8192), (6143, 4096), (761, 512), (283, 256), (191, 128)])
theorem w377 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s377 :=
  closeAt C s377 [s371, s372, s374, s376] 22 (by decide) (by decide +kernel) (closedCons (w371 C) (closedCons (w372 C) (closedCons (w374 C) (closedCons (w376 C) closedNil))))

def s378 : WindowState := (388405261957190300059713375600044699590347728593236928577289069137967848242061754605, 262145, 776805018374662080111277116560045273926659345488853344549114428497070370808334909440, 262144, 3, [398581], [(131071, 65536), (95071, 65536), (24481, 16384), (16381, 8192), (6143, 4096), (761, 512), (283, 256), (191, 128)])
theorem w378 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s378 :=
  closeAt C s378 [s365, s366, s367, s368, s377] 35 (by decide) (by decide +kernel) (closedCons (w365 C) (closedCons (w366 C) (closedCons (w367 C) (closedCons (w368 C) (closedCons (w377 C) closedNil)))))

def s379 : WindowState := (845154013116769707104298829621663020498989952989111429685410096308307670497516424158898305, 1048577, 1690304350830014689745882186102046199551767243469043014180079557068092213280024808589885440, 1048576, 3, [], [(1048573, 524288), (49141, 32768), (12241, 8192), (16381, 8192), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w379 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s379 :=
  closeAt C s379 [] 46 (by decide) (by decide +kernel) closedNil

def s380 : WindowState := (734592547123687092836283841814787454411869217709595615282750323641227514683713801087951645185205, 8388609, 1469183967712968653554346170772956528561098007850228440764983192171140887488813823272751181332480, 8388608, 4, [], [(1572511, 1048576), (579583, 524288), (524287, 262144), (12241, 8192), (16381, 8192), (2971, 2048), (761, 512), (191, 128)])
theorem w380 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s380 :=
  closeAt C s380 [] 37 (by decide) (by decide +kernel) closedNil

def s381 : WindowState := (806003981713023039029518049407778972469241486276216753326101374256544532900920035285, 524289, 1612002920947891793755979250011965011102475593967657994743413013357275894004643266560, 524288, 3, [], [(524287, 262144), (49141, 32768), (12241, 8192), (16381, 8192), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w381 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s381 :=
  closeAt C s381 [s379, s380] 37 (by decide) (by decide +kernel) (closedCons (w379 C) (closedCons (w380 C) closedNil))

def s382 : WindowState := (1537333524792762435516268855431813057484243336714846550317099936211549271488555, 262145, 3074651567359717929374655246757440588192893207488361348616434122767020977029120, 262144, 3, [398581], [(49141, 32768), (12241, 8192), (16381, 8192), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w382 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s382 :=
  closeAt C s382 [s381] 46 (by decide) (by decide +kernel) (closedCons (w381 C) closedNil)

def s383 : WindowState := (190913453286799071856664999386875719722241048949451612333434043796626864399223952357411428669302064645, 8388609, 381826611461336835797129432514764397333341385260138010104520287966474385067351979074402628997029560320, 8388608, 4, [], [(4194271, 2097152), (524287, 262144), (216211, 131072), (97927, 65536), (24571, 16384), (16381, 8192), (2971, 2048), (761, 512)])
theorem w383 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s383 :=
  closeAt C s383 [] 40 (by decide) (by decide +kernel) closedNil

def s384 : WindowState := (61199628515774343867675580866103942589469488140270967297408271903345366782053639306776376103045, 524289, 122398988186492248385710033900270069472010932307770304471483722026129217235712377131278018805760, 524288, 3, [], [(524287, 262144), (290701, 262144), (131071, 65536), (97927, 65536), (24571, 16384), (16381, 8192), (2971, 2048), (283, 256)])
theorem w384 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s384 :=
  closeAt C s384 [] 39 (by decide) (by decide +kernel) closedNil

def s385 : WindowState := (401544027786527339698533534214683023460672199630040976875881293466170185325043594535, 262145, 803081997286359669828942330364920585279614331763383725271829339323039934008010997760, 262144, 3, [398581], [(131071, 65536), (97927, 65536), (24571, 16384), (16381, 8192), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w385 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s385 :=
  closeAt C s385 [s384] 50 (by decide) (by decide +kernel) (closedCons (w384 C) closedNil)

def s386 : WindowState := (3294952349587282712671943157474212808041824869001685411487727900716341149788242153980963768354569744337722342755758535, 268435457, 6589900548797258265061836457074434853965463409600731216743991415120042619946617031877296763583461432156991871579586560, 268435456, 4, [], [(48676351, 33554432), (55350013, 33554432), (524287, 262144), (131071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (761, 512)])
theorem w386 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s386 :=
  closeAt C s386 [] 49 (by decide) (by decide +kernel) closedNil

def s387 : WindowState := (1222963222837837784938904957543898620178208376068981001370427222058790975956981911194511621169793886445, 33554433, 2445924810771794023831337572936847458880552901781530557891635889684825935190722454525172225555321323520, 33554432, 4, [], [(27675007, 16777216), (524287, 262144), (131071, 65536), (95071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (761, 512)])
theorem w387 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s387 :=
  closeAt C s387 [s386] 38 (by decide) (by decide +kernel) (closedCons (w386 C) closedNil)

def s388 : WindowState := (44190168509725680825985155398294881015864183017875334281593035263145226158641329745445470751635, 8388609, 88380274750843577853033956591334949528489852714099687266274173784695055379594558907631471165440, 8388608, 4, [], [(524287, 262144), (216211, 131072), (131071, 65536), (95071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (761, 512)])
theorem w388 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s388 :=
  closeAt C s388 [s387] 35 (by decide) (by decide +kernel) (closedCons (w387 C) closedNil)

def s389 : WindowState := (66271809112777011043051180212694029016978385971133857907829943197882953643674317654798146307955, 1048577, 132543440606871188441583090051616885062531992861214808094459394779281140486573358576624321167360, 1048576, 3, [], [(786271, 524288), (216211, 131072), (131071, 65536), (95071, 65536), (12241, 8192), (16381, 8192), (761, 512)])
theorem w389 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s389 :=
  closeAt C s389 [] 53 (by decide) (by decide +kernel) closedNil

def s390 : WindowState := (80059641262993816975211581308173433070496760082118694547349993459915914009127907071879741519135, 524289, 160118837914650618688914755907650804533068549323559361637868338304767864562798289913724209725440, 524288, 3, [], [(524287, 262144), (391711, 262144), (131071, 65536), (95071, 65536), (24571, 16384), (16381, 8192), (761, 512), (283, 256), (191, 128)])
theorem w390 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s390 :=
  closeAt C s390 [] 38 (by decide) (by decide +kernel) closedNil

def s391 : WindowState := (152701938562264212111327538749145855362610097298080430274544273384455296448563300390587105, 524289, 305402446584035146119908820929814919534813974997633670116173435792480210424038486316154880, 524288, 3, [], [(391711, 262144), (131071, 65536), (95071, 65536), (24571, 16384), (16381, 8192), (761, 512), (283, 256), (191, 128)])
theorem w391 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s391 :=
  closeAt C s391 [] 49 (by decide) (by decide +kernel) closedNil

def s392 : WindowState := (59414766945001711947101260617821110887941565727365293861058766408885673668514521455109794566285, 524289, 118829309338148344074485584745593456874877699497225904610661919169881514388465475845773055754240, 524288, 3, [], [(524287, 262144), (290701, 262144), (131071, 65536), (95071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (283, 256)])
theorem w392 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s392 :=
  closeAt C s392 [] 37 (by decide) (by decide +kernel) closedNil

def s393 : WindowState := (113324890651497580422747961741986947774676018530624054880358975921366872854971649983901555, 524289, 226648920704170883320780915728747285604243659014179047795604551639330891396456672374292480, 524288, 3, [], [(290701, 262144), (131071, 65536), (95071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (283, 256)])
theorem w393 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s393 :=
  closeAt C s393 [] 42 (by decide) (by decide +kernel) closedNil

def s394 : WindowState := (4821000731072694666731491265674587025965631671231164559751680861648908653674705996519711728390276479484641925672574291455, 33554433, 9641995208534492349154986914849147969639986866352022586427947360181931234831922253064712284152637733025587048241189355520, 33554432, 4, [], [(33548287, 16777216), (1521133, 1048576), (579583, 524288), (1048573, 524288), (131071, 65536), (24571, 16384), (12241, 8192), (761, 512), (191, 128)])
theorem w394 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s394 :=
  closeAt C s394 [] 32 (by decide) (by decide +kernel) closedNil

def s395 : WindowState := (94471249501511854423292003800759367413367874888677431856953933760497472331808687610309457391394765676933605, 1048577, 188942246615190717277413398154302148630373322278503964631804524858413445143702230730695710612202539513282560, 1048576, 3, [], [(579583, 524288), (760567, 524288), (1048573, 524288), (131071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (761, 512), (191, 128)])
theorem w395 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s395 :=
  closeAt C s395 [s394] 39 (by decide) (by decide +kernel) (closedCons (w394 C) closedNil)

def s396 : WindowState := (4984811910997228103626878019221143299521403704006593561655277320756232367340328094356285144047853711752427841816137093655, 16777217, 9969616647668937644316514376736692875071783898798356946055655740479685871075300530773938055413027124320312670307368304640, 16777216, 4, [], [(16777183, 8388608), (4194271, 2097152), (579583, 524288), (786271, 524288), (760567, 524288), (12241, 8192), (16381, 8192), (761, 512), (191, 128)])
theorem w396 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s396 :=
  closeAt C s396 [] 37 (by decide) (by decide +kernel) closedNil

def s397 : WindowState := (328457194050610021670102745167842206245796025405430238177675500690064348856957221992860741932390278001545176997105, 8388609, 656913861274749810380320005224107891976541269826081448125305615907486653904621333732089961591762661128214696427520, 8388608, 4, [], [(4636663, 4194304), (786271, 524288), (760567, 524288), (524287, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (761, 512), (191, 128)])
theorem w397 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s397 :=
  closeAt C s397 [] 35 (by decide) (by decide +kernel) closedNil

def s398 : WindowState := (90095062052438747157605625741612045526031926140266277938640355760159256753519962473103405667888421385, 1048577, 180189711565603111728321890638431001179099731901138083370181336613737747782895847818747852428347965440, 1048576, 3, [], [(579583, 524288), (760567, 524288), (524287, 262144), (131071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (761, 512), (191, 128)])
theorem w398 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s398 :=
  closeAt C s398 [] 35 (by decide) (by decide +kernel) closedNil

def s399 : WindowState := (204384460132581972360264535099023088630385054497113163907447055252254631626704144310166785, 524289, 408766741674114192797041591545959287775377188657889882459226008661383528109422968695685120, 524288, 3, [], [(524287, 262144), (131071, 65536), (95071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (761, 512), (283, 256), (191, 128)])
theorem w399 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s399 :=
  closeAt C s399 [s395, s396, s397, s398] 35 (by decide) (by decide +kernel) (closedCons (w395 C) (closedCons (w396 C) (closedCons (w397 C) (closedCons (w398 C) closedNil))))

def s400 : WindowState := (389833164149753803470741283112156297276844656642474758877193322077897471474028813055, 524289, 779660685871342073053439314929884505797151925388126149099781052897231155604215562240, 524288, 3, [], [(131071, 65536), (95071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (761, 512), (283, 256), (191, 128)])
theorem w400 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s400 :=
  closeAt C s400 [] 25 (by decide) (by decide +kernel) closedNil

def s401 : WindowState := (643057718747720087602997181397581655671535732979271616845807580317417965872475556755, 262145, 1286102266034047029869310158993684301509199616180553672402663124153260365413655511040, 262144, 3, [398581], [(216211, 131072), (95071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (761, 512)])
theorem w401 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s401 :=
  closeAt C s401 [] 26 (by decide) (by decide +kernel) closedNil

def s402 : WindowState := (177563440996052258611828565417730277231626207571712938969025874898269000147763362709543016680685, 524289, 355124408107488740189398936247756226954437968639048412680447400526982328522755344196315423703040, 524288, 3, [], [(524287, 262144), (290701, 262144), (391711, 262144), (95071, 65536), (24571, 16384), (16381, 8192), (283, 256)])
theorem w402 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s402 :=
  closeAt C s402 [] 36 (by decide) (by decide +kernel) closedNil

def s403 : WindowState := (2974213702113768899838570569478803833623338928080771176516493519374212995048705, 262145, 5948338973017441353251947898329807325722899821381577675626991675546502346833920, 262144, 3, [398581], [(95071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (761, 512), (283, 256), (191, 128)])
theorem w403 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s403 :=
  closeAt C s403 [s402] 22 (by decide) (by decide +kernel) (closedCons (w402 C) closedNil)

def s404 : WindowState := (4100442449850677950907650946262859308062865191724866246039205668162714933828705, 262145, 8200739290972547890582288317589663684335576461924921628868447628084306163793920, 262144, 3, [398581], [(131071, 65536), (24571, 16384), (12241, 8192), (16381, 8192), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w404 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s404 :=
  closeAt C s404 [] 23 (by decide) (by decide +kernel) closedNil

def s405 : WindowState := (31284131881580806974141121577334874289986840656780418597853115244125053855, 65537, 62566675498752959370287233868329343294796573348426220923373776459383439360, 65536, 3, [398581], [(24571, 16384), (12241, 8192), (16381, 8192), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w405 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s405 :=
  closeAt C s405 [s383, s385, s388, s389, s390, s391, s392, s393, s399, s400, s401, s403, s404] 43 (by decide) (by decide +kernel) (closedCons (w383 C) (closedCons (w385 C) (closedCons (w388 C) (closedCons (w389 C) (closedCons (w390 C) (closedCons (w391 C) (closedCons (w392 C) (closedCons (w393 C) (closedCons (w399 C) (closedCons (w400 C) (closedCons (w401 C) (closedCons (w403 C) (closedCons (w404 C) closedNil)))))))))))))

def s406 : WindowState := (59197084812763372703717615499763640206907383689301211988014423439290599988159572072937777495465, 8388609, 118394072571078779083166046139574271984810183912220600548519660797535375030864877895825164861440, 8388608, 4, [], [(524287, 262144), (290701, 262144), (131071, 65536), (97927, 65536), (23767, 16384), (16381, 8192), (6143, 4096), (283, 256)])
theorem w406 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s406 :=
  closeAt C s406 [] 38 (by decide) (by decide +kernel) closedNil

def s407 : WindowState := (123756524311679648157156473012702098291854280466020485983218964218891975281898933703743300360923552935, 1048577, 247512657390055781313542744102328409304251673013799107103779765489915288008846638297025668007350763520, 1048576, 3, [], [(579583, 524288), (1048573, 524288), (131071, 65536), (97927, 65536), (23767, 16384), (16381, 8192), (6143, 4096), (761, 512), (191, 128)])
theorem w407 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s407 :=
  closeAt C s407 [] 32 (by decide) (by decide +kernel) closedNil

def s408 : WindowState := (203635642164159644114459927897611773633071037558526499695613098817309193942090230418669965, 524289, 407269549473614832657381256887033016576460374927659942306966105487872030570360293000478720, 524288, 3, [], [(524287, 262144), (131071, 65536), (97927, 65536), (23767, 16384), (16381, 8192), (6143, 4096), (761, 512), (283, 256), (191, 128)])
theorem w408 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s408 :=
  closeAt C s408 [s407] 33 (by decide) (by decide +kernel) (closedCons (w407 C) closedNil)

def s409 : WindowState := (388404904497268946425259310067981417874315093753090386936187810907592967100252782195, 131073, 776805018374662080111277116560045273926659345488853344549114428497070370808334909440, 131072, 3, [398581], [(131071, 65536), (97927, 65536), (23767, 16384), (16381, 8192), (6143, 4096), (761, 512), (283, 256), (191, 128)])
theorem w409 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s409 :=
  closeAt C s409 [s406, s408] 44 (by decide) (by decide +kernel) (closedCons (w406 C) (closedCons (w408 C) closedNil))

def s410 : WindowState := (30260468130297140505246511600200152914009085584213105238499653657039605835, 65537, 60519483283996432456169093870358612706768881464487808029739049279123619840, 65536, 3, [398581], [(23767, 16384), (12241, 8192), (16381, 8192), (6143, 4096), (761, 512), (283, 256), (191, 128)])
theorem w410 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s410 :=
  closeAt C s410 [s409] 21 (by decide) (by decide +kernel) (closedCons (w409 C) closedNil)

def s411 : WindowState := (1273213620999585160316679076038210666638998846476757909643608939161005, 16385, 2546258973577769793679278604441207199039417766092553350291949229178880, 16384, 2, [398581], [(12241, 8192), (16381, 8192), (6143, 4096), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w411 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s411 :=
  closeAt C s411 [s363, s378, s382, s405, s410] 40 (by decide) (by decide +kernel) (closedCons (w363 C) (closedCons (w378 C) (closedCons (w382 C) (closedCons (w405 C) (closedCons (w410 C) closedNil)))))

def s412 : WindowState := (582580987108620303490299258124867266613918948697682975885067936835596863305558621795, 524289, 1165160109357965854748767019174303044251365732960084506303310934991454837718374154240, 524288, 3, [], [(524287, 262144), (23767, 16384), (24571, 16384), (24481, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w412 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s412 :=
  closeAt C s412 [] 58 (by decide) (by decide +kernel) closedNil

def s413 : WindowState := (6185928137765465610396977726920780964279027079392521384411913410003880511055235308995892073516648657302955, 33554433, 12371847290851145460655518328602548289961949895226674690427790229451879479877201116769775644499202476605440, 33554432, 4, [], [(1572511, 1048576), (524221, 262144), (131071, 65536), (95071, 65536), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w413 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s413 :=
  closeAt C s413 [] 21 (by decide) (by decide +kernel) closedNil

def s414 : WindowState := (339057353913460804519028706747993131351550034227799123067785156793366479469334128235917592149950273638086826371798490777884580455, 268435457, 678114279658834555495589453975579747348030066566759074869462264400507564250826782117132522228472335647265460924087865135448719360, 268435456, 4, [], [(48676351, 33554432), (67108351, 33554432), (16777183, 8388608), (1572511, 1048576), (262111, 131072), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w414 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s414 :=
  closeAt C s414 [] 50 (by decide) (by decide +kernel) closedNil

def s415 : WindowState := (5052386906563399308068659096510852000394854497733063401718590236159527738497614525439875465721848442350890522876929143705, 67108865, 10104767282302425717377018198503514843398777942971376720284567029756706948351626666635063877421283354525908502776045895680, 67108864, 4, [], [(48676351, 33554432), (16777183, 8388608), (1572511, 1048576), (262111, 131072), (131071, 65536), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w415 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s415 :=
  closeAt C s415 [] 39 (by decide) (by decide +kernel) closedNil

def s416 : WindowState := (103795514716446171325961946007638329347959022189914428912688838079903067066338118184739761321095092817267476004455, 33554433, 207590890999851955162478449463581717122079689598994121833217226914554051798122149059877450911302542855428206755840, 33554432, 4, [], [(16777183, 8388608), (1572511, 1048576), (262111, 131072), (131071, 65536), (95071, 65536), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w416 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s416 :=
  closeAt C s416 [s414, s415] 48 (by decide) (by decide +kernel) (closedCons (w414 C) (closedCons (w415 C) closedNil))

def s417 : WindowState := (6186706952916122529387796867187914046592864975598968486705356797973954689910583808064784256158801678283385, 33554433, 12373404917049962327556188777781880267992512307130572200508573245340460699371369418126275000101479655669760, 33554432, 4, [], [(1572511, 1048576), (524287, 262144), (262111, 131072), (131071, 65536), (95071, 65536), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w417 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s417 :=
  closeAt C s417 [] 21 (by decide) (by decide +kernel) closedNil

def s418 : WindowState := (3934285326408605427490044182322358346995896992516407507931808933593440484620192677866663098801090535, 1048577, 7868559932801760703610648934813775836364054650858354149608125880972902400345033562940235114327572480, 1048576, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w418 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s418 :=
  closeAt C s418 [s416, s417] 37 (by decide) (by decide +kernel) (closedCons (w416 C) (closedCons (w417 C) closedNil))

def s419 : WindowState := (13651963614510036147332102437210663156912690920249155920585646943809103958414481874010006873165627994919689615405, 33554433, 27303909164805601132747161750497671928531177666897937468862423739544471293348662246381994205281538460342277898240, 33554432, 4, [], [(1572511, 1048576), (1521133, 1048576), (262111, 131072), (131071, 65536), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w419 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s419 :=
  closeAt C s419 [] 29 (by decide) (by decide +kernel) closedNil

def s420 : WindowState := (56364199871534892065263075813886151653606742257297299788945544522980300096836577533361265983744365134947605978694768482439239148715154105, 1073741825, 112728328910247202691950572206397402244874658010433366914421324233624928481578201887301342255406737337956490205408205866951318400894238720, 1073741824, 4, [], [(802193407, 536870912), (48676351, 33554432), (50320351, 33554432), (4194271, 2097152), (579583, 524288), (262111, 131072), (761, 512), (191, 128)])
theorem w420 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s420 :=
  closeAt C s420 [] 42 (by decide) (by decide +kernel) closedNil

def s421 : WindowState := (103912687063837299890805040448512225665401455857110645662999532227182609263007762609685182253793039954687321813627428471102669415, 134217729, 207825241944220399246251312430617611360387831266627004541200063094501761416817658292093105243972134535527446151346957017195479040, 134217728, 4, [], [(74419711, 67108864), (48676351, 33554432), (4194271, 2097152), (1572511, 1048576), (579583, 524288), (262111, 131072), (24481, 16384)])
theorem w421 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s421 :=
  closeAt C s421 [] 40 (by decide) (by decide +kernel) closedNil

def s422 : WindowState := (28685510426824720052707606466670616464156194117479319698650092533256767927580658279588468412430003504245660391015, 33554433, 57370982414348942282817271632477452311938897789004859722084894335840690673078405920489225540292399288170798120960, 33554432, 4, [], [(4194271, 2097152), (1572511, 1048576), (579583, 524288), (262111, 131072), (95071, 65536), (24481, 16384), (761, 512), (191, 128)])
theorem w422 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s422 :=
  closeAt C s422 [s420, s421] 48 (by decide) (by decide +kernel) (closedCons (w420 C) (closedCons (w421 C) closedNil))

def s423 : WindowState := (5212545627094230707107245803180109901431713105816668800897408562277365898799696138477590265455645990619554310222837828339651681209640545, 268435457, 10425084608789055236364551286440955738840068081123658732850388816087130855966511494955235349674141912118204625321854221926131166252892160, 268435456, 4, [], [(48676351, 33554432), (67108351, 33554432), (50320351, 33554432), (4636663, 4194304), (262111, 131072), (24481, 16384), (761, 512), (191, 128)])
theorem w423 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s423 :=
  closeAt C s423 [] 27 (by decide) (by decide +kernel) closedNil

def s424 : WindowState := (860358102772483654063437649802839547073643968757034823089557329116532268278203892738229907501994287274598559704697202076233187844460952468199645, 268435457, 1720715117728602693456307805937468967792579550053365101570762337691617608915041519002004212719288574177205762790032706126719934243208252484485120, 268435456, 4, [], [(148839421, 134217728), (48676351, 33554432), (50320351, 33554432), (4636663, 4194304), (262111, 131072), (131071, 65536), (24481, 16384)])
theorem w424 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s424 :=
  closeAt C s424 [] 40 (by decide) (by decide +kernel) closedNil

def s425 : WindowState := (5780445106491536634393637219287755406369418547771929474850331009528263807732790715023205495417738068697529800957081135623560292165211745, 134217729, 11560882826651951748753148248166866489125304115017089367430910459270781157125438978135807412093340258854309194979490757003342395694120960, 134217728, 4, [], [(74419711, 67108864), (48676351, 33554432), (50320351, 33554432), (4636663, 4194304), (262111, 131072), (131071, 65536), (24481, 16384)])
theorem w425 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s425 :=
  closeAt C s425 [s424] 49 (by decide) (by decide +kernel) (closedCons (w424 C) closedNil)

def s426 : WindowState := (7708931504525205298950456022825171863622067651511192979268004029892539343176056810758697758917112043598740849712831629193216238819271745, 134217729, 15417853081824907732011529524796754821771220532352701334144301589568078641567158892275993371726989011264589289310223793778842538040360960, 134217728, 4, [], [(74419711, 67108864), (48676351, 33554432), (67108351, 33554432), (4636663, 4194304), (1572511, 1048576), (262111, 131072), (24481, 16384)])
theorem w426 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s426 :=
  closeAt C s426 [] 35 (by decide) (by decide +kernel) closedNil

def s427 : WindowState := (31711123299417797980566207744462000797407666668494719323549201755329573446589387705422827164621202907014400463295, 33554433, 63422202662403588541901112268476969053624528303829229219860093601653979565225720675463883708675621717687161323520, 33554432, 4, [], [(4636663, 4194304), (1572511, 1048576), (262111, 131072), (131071, 65536), (95071, 65536), (24481, 16384), (761, 512), (191, 128)])
theorem w427 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s427 :=
  closeAt C s427 [s423, s425, s426] 42 (by decide) (by decide +kernel) (closedCons (w423 C) (closedCons (w425 C) (closedCons (w426 C) closedNil)))

def s428 : WindowState := (4349230273372940316050106673106408165426422868798267003892222422373408107387032546708185018496419815, 1048577, 8698447113214446402819584564657416256605576039816071188824607907481763200381423821531588036541808640, 1048576, 3, [], [(579583, 524288), (262111, 131072), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (761, 512), (191, 128)])
theorem w428 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s428 :=
  closeAt C s428 [s422, s427] 37 (by decide) (by decide +kernel) (closedCons (w422 C) (closedCons (w427 C) closedNil))

def s429 : WindowState := (7504068051293672029804370854746271311315933815861174333774838845123835770523001100287939809305, 524289, 15008087030032655150624559278132964775779828359333713816848994981714062500658099294548483112960, 524288, 3, [], [(262111, 131072), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w429 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s429 :=
  closeAt C s429 [s419, s428] 28 (by decide) (by decide +kernel) (closedCons (w419 C) (closedCons (w428 C) closedNil))

def s430 : WindowState := (76899633161708927944849808633151774268723955984411194725315704054029171628859620868025721212973451725843278141866500860421937515, 134217729, 153799168029155788732859490232916581849773257346129337996738089083126111953677037595364842180262477167241046509617289849659719680, 134217728, 4, [], [(48676351, 33554432), (33554167, 16777216), (1729687, 1048576), (1048447, 524288), (49141, 32768), (24481, 16384), (761, 512)])
theorem w430 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s430 :=
  closeAt C s430 [] 28 (by decide) (by decide +kernel) closedNil

def s431 : WindowState := (6489866799695424143353193529608393569038367032548862123408311551742531795285771404013622500883187835, 1048577, 12979714051749681741707348842574738320403632996913043727074219611945443525569155858691666523277230080, 1048576, 3, [], [(1048447, 524288), (216211, 131072), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (761, 512)])
theorem w431 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s431 :=
  closeAt C s431 [s430] 33 (by decide) (by decide +kernel) (closedCons (w430 C) closedNil)

def s432 : WindowState := (6189980799883469687407368736434358216522501406889296381608523417724054525680145399828148204805, 524289, 12379931147514880796861025861630465526572260137758900514927034637812694120804423165184793640960, 524288, 3, [], [(216211, 131072), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (8191, 4096), (761, 512)])
theorem w432 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s432 :=
  closeAt C s432 [s431] 34 (by decide) (by decide +kernel) (closedCons (w431 C) closedNil)

def s433 : WindowState := (4574815804952654838452866747370750369921288652325997686085357146276808750280343304279456124781543179599195, 8388609, 9149624438341349760244091466592937052730813660455301071997525639402338694340407787255408912821015900323840, 8388608, 4, [], [(1048447, 524288), (524287, 262144), (290701, 262144), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (283, 256)])
theorem w433 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s433 :=
  closeAt C s433 [] 50 (by decide) (by decide +kernel) closedNil

def s434 : WindowState := (6861527741757002702731140383609973641924957141331709611781779194798488435478467609479345956673393358839035, 2097153, 13723040365173125032601480245386507133080359970956963434837944312228980764820595137148029831062676790312960, 2097152, 3, [], [(1572511, 1048576), (524287, 262144), (290701, 262144), (131071, 65536), (95071, 65536), (24481, 16384), (8191, 4096), (283, 256)])
theorem w434 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s434 :=
  closeAt C s434 [] 28 (by decide) (by decide +kernel) closedNil

def s435 : WindowState := (6636544358958787520036891060521297488970591959048435460182842276601009753769347448832248570833768434994995, 1048577, 13273070449486548813723236386420549294131030052385649539426830445306697723535719432711166088116558878474240, 1048576, 3, [], [(1048447, 524288), (760567, 524288), (290701, 262144), (131071, 65536), (49141, 32768), (24481, 16384), (283, 256)])
theorem w435 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s435 :=
  closeAt C s435 [] 45 (by decide) (by decide +kernel) closedNil

def s436 : WindowState := (5057316829678924995727584067583940879041613164127774895990954478960095607775382974066112680972942568977755, 4194305, 10114623890822663992769835488460160882511016663706446106934764671683054103509122671067502821595107421061120, 4194304, 3, [], [(579583, 524288), (1048447, 524288), (290701, 262144), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384)])
theorem w436 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s436 :=
  closeAt C s436 [] 43 (by decide) (by decide +kernel) closedNil

def s437 : WindowState := (8322581221616497410395444723211142670360470473214246025549020938138209317147341938548189089755, 524289, 16645101772542092378818446432333541105514999937870182494451366359320601105887219131988741980160, 524288, 3, [], [(290701, 262144), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (8191, 4096), (283, 256)])
theorem w437 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s437 :=
  closeAt C s437 [s435, s436] 32 (by decide) (by decide +kernel) (closedCons (w435 C) (closedCons (w436 C) closedNil))

def s438 : WindowState := (251802817067541484435805228478109105479236961046365797222883949114087730527236738340689422540031678680350064627622107683468520013035, 33554433, 503605300749247710369295457568762654601648542604478744625834125916084620930702417813465824631014484903164564650718612767305650667520, 33554432, 4, [], [(6290047, 4194304), (1521133, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w438 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s438 :=
  closeAt C s438 [] 27 (by decide) (by decide +kernel) closedNil

def s439 : WindowState := (1510663645493936860246112616382334037270078549524171500332202286829583297664662936980310533216583721727131856082354729423480803336185, 67108865, 3021325351063049505718576787484393701351782021902915360300768840688859401932037727184191312889793069824455457351553970706496660439040, 67108864, 4, [], [(50320351, 33554432), (1521133, 1048576), (1048447, 524288), (1048573, 524288), (131071, 65536), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w439 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s439 :=
  closeAt C s439 [] 31 (by decide) (by decide +kernel) closedNil

def s440 : WindowState := (149930042008176901451886890417582225596300175064740616955033662499615998185797454550112236787384615387181429830810104025147406354412098122535, 134217729, 299859894021668418667579048894145511832153080364146970861832461705706299613957832689564107507542035462159927079562812119426991007633747476480, 134217728, 4, [], [(74419711, 67108864), (67108351, 33554432), (1572511, 1048576), (1521133, 1048576), (1048447, 524288), (1048573, 524288), (24481, 16384), (283, 256)])
theorem w440 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s440 :=
  closeAt C s440 [] 32 (by decide) (by decide +kernel) closedNil

def s441 : WindowState := (30020928222339642667558352611299035598342280035450696683975878602865534416973024233879261557944691636334807284678016841008935, 33554433, 60041816699991476723345989063915802921088112060561805297005252282195072918648059679395551781708384508607083220553663271403520, 33554432, 4, [], [(1572511, 1048576), (1521133, 1048576), (1048447, 524288), (1048573, 524288), (131071, 65536), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w441 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s441 :=
  closeAt C s441 [s439, s440] 35 (by decide) (by decide +kernel) (closedCons (w439 C) (closedCons (w440 C) closedNil))

def s442 : WindowState := (12550563803290214830635113019268892596992349153054676971776329760600802506028146414021833512016286163354692861245, 1048577, 25101078526900812495233090328025703369530074390358827349878150347970086407606772900011712642686916286563682877440, 1048576, 3, [], [(1048447, 524288), (760567, 524288), (1048573, 524288), (131071, 65536), (49141, 32768), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w442 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s442 :=
  closeAt C s442 [s438, s441] 30 (by decide) (by decide +kernel) (closedCons (w438 C) (closedCons (w441 C) closedNil))

def s443 : WindowState := (134925616931138760847556915580492270183572032289851483931474772710193496432406368389979701053482257050000680780929698750525765, 8388609, 269851036978535106973991659012106000572298958434999290997096482635600631862154922109803274754983595127235143096577804111708160, 8388608, 4, [], [(4636663, 4194304), (4194271, 2097152), (760567, 524288), (1048573, 524288), (49141, 32768), (24481, 16384), (8191, 4096), (761, 512), (191, 128)])
theorem w443 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s443 :=
  closeAt C s443 [] 42 (by decide) (by decide +kernel) closedNil

def s444 : WindowState := (2302643065885680473445737240979513277968447183101674595711702072115897611453604038396737343851931042442343715045900320403781314758505, 16777217, 4605282876748624135329388071410838000732615663309601356921234173593693882947294783490542320927370404354490726502551723630937799393280, 16777216, 4, [], [(12580093, 8388608), (4194271, 2097152), (579583, 524288), (760567, 524288), (1048573, 524288), (24481, 16384), (8191, 4096), (761, 512), (191, 128)])
theorem w444 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s444 :=
  closeAt C s444 [] 26 (by decide) (by decide +kernel) closedNil

def s445 : WindowState := (31906175326400067652737403487018728282357871670464688953347040111885806761366207139574024965362624373936809236557310804112993933125304168815, 33554433, 63812309189558254599407972689939278972553089119744345055958769904362405088537341247193430442013375274741490917788779157882045898638145617920, 33554432, 4, [], [(12534271, 8388608), (12580093, 8388608), (4636663, 4194304), (760567, 524288), (1048573, 524288), (131071, 65536), (8191, 4096), (761, 512), (191, 128)])
theorem w445 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s445 :=
  closeAt C s445 [] 39 (by decide) (by decide +kernel) closedNil

def s446 : WindowState := (11970623029385572022844371741508052001667560833360844154999088900631889362102372760875689006708289654464835, 1048577, 23941176412087974315591321961628715367409804196640012046260902160116750098819181208807411185568493894369280, 1048576, 3, [], [(760567, 524288), (1048573, 524288), (131071, 65536), (49141, 32768), (24481, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w446 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s446 :=
  closeAt C s446 [] 34 (by decide) (by decide +kernel) closedNil

def s447 : WindowState := (1916611270771481492882463850611753038394634246571040340249956418503052394329238774882903250492540488888423255408995163520426124842724896740229889505, 134217729, 3833220101959325345489658119746686275535065308896936253334613048067213141965047023005496379900784311806539373074757627599503281686747666314082385920, 134217728, 4, [], [(74419711, 67108864), (48676351, 33554432), (6290047, 4194304), (4194271, 2097152), (2096893, 1048576), (579583, 524288), (1048573, 524288), (24481, 16384)])
theorem w447 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s447 :=
  closeAt C s447 [] 31 (by decide) (by decide +kernel) closedNil

def s448 : WindowState := (142186920814602102975934237356481195465620849115331851366545203563135049795219323093049174466944280774256866502208943515889922702463005169981165614005353015, 134217729, 284373658413298132699511362818194389969080288886580864578103684382456268090819564638028109869060643045090497211492768009856372545260834903720295869269934080, 134217728, 4, [], [(74419711, 67108864), (48676351, 33554432), (67108351, 33554432), (6290047, 4194304), (4636663, 4194304), (2096893, 1048576), (1048573, 524288), (24481, 16384)])
theorem w448 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s448 :=
  closeAt C s448 [] 21 (by decide) (by decide +kernel) closedNil

def s449 : WindowState := (20054769107030028272477684188066966651773632905691320016991467365148131784937924549208696802891280875396768361083366465, 2097153, 40109495384531834218815908275072961505371102981440042317536181576865276262575543001080428942672218508020967450272071680, 2097152, 3, [], [(2096893, 1048576), (579583, 524288), (1048573, 524288), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (761, 512), (191, 128)])
theorem w449 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s449 :=
  closeAt C s449 [s447, s448] 31 (by decide) (by decide +kernel) (closedCons (w447 C) (closedCons (w448 C) closedNil))

def s450 : WindowState := (91739682415514788283213216412406727810732997308928642278605818970780208233842075883087973781330395114375369839478321365418031896042137055602882295441119697885, 1073741825, 183479249298449595966709161057656235198611035042969986399189278614699598691560957690954630714659977209945298264072707674223322554070647716390372198122793205760, 1073741824, 4, [], [(1073733343, 536870912), (200548351, 134217728), (201281407, 134217728), (579583, 524288), (1048447, 524288), (1048573, 524288), (95071, 65536), (761, 512), (191, 128)])
theorem w450 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s450 :=
  closeAt C s450 [] 25 (by decide) (by decide +kernel) closedNil

def s451 : WindowState := (426031486405808693722630311107612373510038915053768691586973713358778290984144992567941812870191834495528679615329156241125639244914745456445, 268435457, 852062431245670826685551218788393010025938925860849434884453514598429516334636876456243393085994883121155076608259959958135854840048800235520, 268435456, 4, [], [(201281407, 134217728), (33554167, 16777216), (579583, 524288), (1048447, 524288), (1048573, 524288), (95071, 65536), (24481, 16384), (761, 512), (191, 128)])
theorem w451 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s451 :=
  closeAt C s451 [] 18 (by decide) (by decide +kernel) closedNil

def s452 : WindowState := (2116596325292026072346713629180922674641473045017857469502752995753742376135839474571746275949828960086356508901635192967056511309635, 134217729, 4233189938961828142048525509064369273618847727162408536432999885406353657535209990463915043191643825947178770769826689398634646077440, 134217728, 4, [], [(33554167, 16777216), (1572511, 1048576), (579583, 524288), (1048447, 524288), (1048573, 524288), (95071, 65536), (24481, 16384), (761, 512), (191, 128)])
theorem w452 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s452 :=
  closeAt C s452 [s450, s451] 30 (by decide) (by decide +kernel) (closedCons (w450 C) (closedCons (w451 C) closedNil))

def s453 : WindowState := (428602404343105952713003109728403662224143795935615797687093846100865271566729788575003948680784375305318068307953303967983832409449762672752572368027724961637153610155, 2147483649, 857204270691840808511467727460198520082130606983069764476917592843868895205359460675058772429507497288374547594322799898695128241252196014551478234324182165167464775680, 2147483648, 5, [], [(2147477503, 1073741824), (1610251231, 1073741824), (802193407, 536870912), (48676351, 33554432), (4194271, 2097152), (579583, 524288), (1048447, 524288), (761, 512), (191, 128)])
theorem w453 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s453 :=
  closeAt C s453 [] 29 (by decide) (by decide +kernel) closedNil

def s454 : WindowState := (428603630587929754270179873638421755350635889920305251462228918845136271138746495279391251789244783115793685604425482221624694552007129272248847226933489788334928007595, 2147483649, 857206723179948050947068810458885669756555035603510066877697920730223523454118122283150936900953251205833670729901136331542146126878398249959068983308471263348035420160, 2147483648, 5, [], [(2147483647, 1073741824), (1610251231, 1073741824), (802193407, 536870912), (48676351, 33554432), (4194271, 2097152), (579583, 524288), (1048447, 524288), (1048573, 524288), (761, 512), (191, 128)])
theorem w454 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s454 :=
  closeAt C s454 [] 44 (by decide) (by decide +kernel) closedNil

def s455 : WindowState := (315941411154471639434626529456772751273819886278347035356462469505968836934363261596589477318488319126659243919048492395491973910894644138442468564113165323108834851915, 4294967297, 631882425869901165125977121912605722629890563155499163579141589645243059154092596591221823235388791371046498995507106962665399228490655350415074056359344516444098396160, 4294967296, 5, [], [(2147477503, 1073741824), (1186985983, 1073741824), (802193407, 536870912), (48676351, 33554432), (50320351, 33554432), (4194271, 2097152), (1048447, 524288), (761, 512), (191, 128)])
theorem w455 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s455 :=
  closeAt C s455 [] 38 (by decide) (by decide +kernel) closedNil

def s456 : WindowState := (315942315072686112610298575761509747818637159900505811547462795019233431386570719589167688483920325420525743248049676643957312969064842132220281188084042801161625973835, 4294967297, 631884233705195045192978063126394116778097592777365706487924037242853273921378672312978700119944951186695112052964228709382974443757198997796850284835730116715657297920, 4294967296, 5, [], [(2147483647, 1073741824), (1186985983, 1073741824), (802193407, 536870912), (48676351, 33554432), (50320351, 33554432), (4194271, 2097152), (1048447, 524288), (1048573, 524288), (761, 512), (191, 128)])
theorem w456 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s456 :=
  closeAt C s456 [] 47 (by decide) (by decide +kernel) closedNil

def s457 : WindowState := (147122105220243436205453244953864716353128606571645670625897341242586622307615979526556873698941059000541829619832106988778999055663049774190099426672860154805, 2147483649, 294244025696625488434442348371443393071227517340968226309830340204226446301387004700013762395803328224781487161742629813674359789005107710974686911718794199040, 2147483648, 5, [], [(1186985983, 1073741824), (802193407, 536870912), (48676351, 33554432), (50320351, 33554432), (4194271, 2097152), (1048447, 524288), (1048573, 524288), (761, 512), (191, 128)])
theorem w457 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s457 :=
  closeAt C s457 [] 36 (by decide) (by decide +kernel) closedNil

def s458 : WindowState := (571598168454809155577990340565616668074610806087463249023837856923795069118482350803176260855416585054162386058724696178086940807115565936038189333651628798369469916235, 2147483649, 1143195619245142601013377870963490057873264273022743405084624586131495206028406282729543507178214401217231101896903222127777787929276423609244640877529285772141154795520, 2147483648, 5, [], [(2147483647, 1073741824), (2147477503, 1073741824), (802193407, 536870912), (48676351, 33554432), (50320351, 33554432), (4194271, 2097152), (579583, 524288), (1048447, 524288), (761, 512), (191, 128)])
theorem w458 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s458 :=
  closeAt C s458 [] 28 (by decide) (by decide +kernel) closedNil

def s459 : WindowState := (123945949933128600563645615479744646953534081094237884210884856963459712824271809051814956182967039300363692348532229456646413537019038053956614773835, 1073741825, 247891744016267582511271125819328455584550118277528225901806722769378923265691235575713219538574878593327591610165659558179214177650397353786013122560, 1073741824, 4, [], [(802193407, 536870912), (48676351, 33554432), (50320351, 33554432), (4194271, 2097152), (579583, 524288), (1048447, 524288), (1048573, 524288), (761, 512), (191, 128)])
theorem w459 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s459 :=
  closeAt C s459 [s453, s454, s455, s456, s457, s458] 48 (by decide) (by decide +kernel) (closedCons (w453 C) (closedCons (w454 C) (closedCons (w455 C) (closedCons (w456 C) (closedCons (w457 C) (closedCons (w458 C) closedNil))))))

def s460 : WindowState := (1361918033418473907683015571812812304402450024393716236730707976940022448294951163444294245795678922438282981976530105143553518632254115384665036010992603388391661426149960814165, 4294967297, 2723834357484938795404857665780093722089685399833347795363290189283587212514370666712420429466306721351630643574586871859733946298595518897240088071379685127717726538315826462720, 4294967296, 5, [], [(2147483647, 1073741824), (2147477503, 1073741824), (1186985983, 1073741824), (1610251231, 1073741824), (48676351, 33554432), (4194271, 2097152), (1048447, 524288), (24481, 16384), (761, 512), (191, 128)])
theorem w460 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s460 :=
  closeAt C s460 [] 25 (by decide) (by decide +kernel) closedNil

def s461 : WindowState := (154508811530445052091590694760901527770265109015334857035149949771975267336336770780534420651212157494537588924028927423790723746273619092405, 1073741825, 309017428395855856386283251307056933063890395715553207215842295689095120644136776022613762912615306100006735046825091285441246330523819704320, 1073741824, 4, [], [(48676351, 33554432), (50320351, 33554432), (4194271, 2097152), (579583, 524288), (1048447, 524288), (1048573, 524288), (24481, 16384), (761, 512), (191, 128)])
theorem w461 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s461 :=
  closeAt C s461 [s460] 51 (by decide) (by decide +kernel) (closedCons (w460 C) closedNil)

def s462 : WindowState := (28204621584731178871740471745230149551172362184002131275179395790881396976935883423291948341272208245949818683828211906681196238700560488664354571379062927135, 1073741825, 56409207683009532781117790330128677790868020192438713308158113713588449290208589378234706307889660091176898623195090823777895899618192972427656266780686417920, 1073741824, 4, [], [(802193407, 536870912), (148839421, 134217728), (50320351, 33554432), (4194271, 2097152), (579583, 524288), (1048447, 524288), (1048573, 524288), (95071, 65536)])
theorem w462 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s462 :=
  closeAt C s462 [] 30 (by decide) (by decide +kernel) closedNil

def s463 : WindowState := (236223563698297526000585480090640027559206395859556412286988728955769821248883719327289262303487797604836308423427913372522114192136548193205, 134217729, 472446826422000868630840707058219985881809730702857592978194123557190572106593225396418813866600197294044229531519326013507490143029606481920, 134217728, 4, [], [(74419711, 67108864), (50320351, 33554432), (4194271, 2097152), (579583, 524288), (1048447, 524288), (1048573, 524288), (95071, 65536), (24481, 16384)])
theorem w463 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s463 :=
  closeAt C s463 [s462] 24 (by decide) (by decide +kernel) (closedCons (w462 C) closedNil)

def s464 : WindowState := (45994005089714692830089755211585284870529054084490953396067509598124433774043636974379947718631509283582166938656220082255470739363359514531528099435, 536870913, 91987952096800859303122241250779202104872003394870014406717221930405201675767653440845686892772448987017377680980119231344989379354557886141678223360, 536870912, 4, [], [(201281407, 134217728), (74419711, 67108864), (48676351, 33554432), (4194271, 2097152), (579583, 524288), (1048447, 524288), (1048573, 524288), (24481, 16384)])
theorem w464 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s464 :=
  closeAt C s464 [] 34 (by decide) (by decide +kernel) closedNil

def s465 : WindowState := (228505979639315085024667753895347546286424031626979601727781590865590649284579161225656315680620760384401361714727183332216426425136026173205, 268435457, 457011668443818016729703327844264692866576148925140738317555995685429633301092833377068223274612869296986325140273855950694608512250460241920, 268435456, 4, [], [(74419711, 67108864), (48676351, 33554432), (4194271, 2097152), (1572511, 1048576), (579583, 524288), (1048447, 524288), (1048573, 524288), (24481, 16384)])
theorem w465 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s465 :=
  closeAt C s465 [] 25 (by decide) (by decide +kernel) closedNil

def s466 : WindowState := (228505979639315085024667753895347546286424031626979601727781590865590649284579161225656315680620760384401361714727183332216426425136026173205, 134217729, 457011668443818016729703327844264692866576148925140738317555995685429633301092833377068223274612869296986325140273855950694608512250460241920, 134217728, 4, [], [(74419711, 67108864), (48676351, 33554432), (4194271, 2097152), (1572511, 1048576), (579583, 524288), (1048447, 524288), (1048573, 524288), (24481, 16384)])
theorem w466 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s466 :=
  closeAt C s466 [s464, s465] 39 (by decide) (by decide +kernel) (closedCons (w464 C) (closedCons (w465 C) closedNil))

def s467 : WindowState := (3070503453571797464043736395258879012395305211907898993692431711614556649979185772780766585893094376359528750585005407132210261138155, 134217729, 6141002916590405734568058095202850191983760282828570182017850266410996501855487338852752121301045471621636014128539706666623602524160, 134217728, 4, [], [(48676351, 33554432), (4194271, 2097152), (1572511, 1048576), (579583, 524288), (1048447, 524288), (1048573, 524288), (24481, 16384), (761, 512), (191, 128)])
theorem w467 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s467 :=
  closeAt C s467 [] 18 (by decide) (by decide +kernel) closedNil

def s468 : WindowState := (63079984232421149729233738068387234129265466343356324998404907377189318278586366771428009997978163489689865014429808165616405, 33554433, 126159883891677127623862570785971187651526562278713289402169050515761668044792825453574502076512337482102931915040381552558080, 33554432, 4, [], [(4194271, 2097152), (1572511, 1048576), (579583, 524288), (1048447, 524288), (1048573, 524288), (95071, 65536), (24481, 16384), (761, 512), (191, 128)])
theorem w468 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s468 :=
  closeAt C s468 [s459, s461, s463, s466, s467] 49 (by decide) (by decide +kernel) (closedCons (w459 C) (closedCons (w461 C) (closedCons (w463 C) (closedCons (w466 C) (closedCons (w467 C) closedNil)))))

def s469 : WindowState := (697178449176147200472162935890426519320022906004312649281607810390025273790571857748253511805880788403130172251505227605064637931114296746465010353584926267726196432600362815, 1073741825, 1394356021362422607918362733006212774496513540507026552361251201860465726994414477441352596304207224444269181811577748060959871894971997287775247130064931581125856271343288320, 1073741824, 4, [], [(778821613, 536870912), (200548351, 134217728), (67108351, 33554432), (50320351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (761, 512), (191, 128)])
theorem w469 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s469 :=
  closeAt C s469 [] 29 (by decide) (by decide +kernel) closedNil

def s470 : WindowState := (895170906326847404107881294622503650678763207364036839180023898990108372596706375363845368536120463830951969551344779648615937846494119759957162813848267289580465755, 536870913, 1790340684307745223822669529824082122220754829368444507963092048778792272956120703452064950401090466454708820923372252559184717098737320466526301528741254966154362880, 536870912, 4, [], [(389410807, 268435456), (200548351, 134217728), (67108351, 33554432), (50320351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (761, 512), (191, 128)])
theorem w470 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s470 :=
  closeAt C s470 [s469] 42 (by decide) (by decide +kernel) (closedCons (w469 C) closedNil)

def s471 : WindowState := (732453423450530321357989361133949792626358429993897572284257147515080640808433775110973496290710058185694085938307842092015115929525214881778290193268143223761702866555926565, 1073741825, 1464905925092459559106521542472202782474422029328050709325677919677572337927768107504950930614807816287068976174778818745599483740026632713542727913787578297318557230636728320, 1073741824, 4, [], [(593492863, 536870912), (536866807, 268435456), (200548351, 134217728), (48676351, 33554432), (50320351, 33554432), (1048447, 524288), (1048573, 524288), (761, 512), (191, 128)])
theorem w471 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s471 :=
  closeAt C s471 [] 30 (by decide) (by decide +kernel) closedNil

def s472 : WindowState := (2298782905444243112923882707298628336934581292614297782393142209302137761669019050526364484116950724048477600549346797272156696582111342790641048680110891965, 268435457, 4597562901509773256788161693303803016737929958452628536091099065691038223459171948437715037434427003512210736902228590838661871703204807983979482995606159360, 268435456, 4, [], [(200548351, 134217728), (48676351, 33554432), (67108351, 33554432), (50320351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (761, 512), (191, 128)])
theorem w472 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s472 :=
  closeAt C s472 [s470, s471] 35 (by decide) (by decide +kernel) (closedCons (w470 C) (closedCons (w471 C) closedNil))

def s473 : WindowState := (2396367478478996141033525198015763317274800159521677365878475504565529968281614294889570676388783957561845879567425086462421326620420599817366777833290958559113802035, 536870913, 4792731921411325623812267220802272015112457850531833135758082968630181043208060099765989056497017529442329205769661342453810491303274963183626890884552558235898347520, 536870912, 4, [], [(536866807, 268435456), (389410807, 268435456), (50320351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (24481, 16384), (761, 512), (191, 128)])
theorem w473 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s473 :=
  closeAt C s473 [] 27 (by decide) (by decide +kernel) closedNil

def s474 : WindowState := (4463616389081391170889663882713768365409113772089987611915212900404792521064939473692532971942115165190024272756771655772008506050962841175179559635712324005, 536870913, 8927227107344892187509322090186421089218199256847767604508124049699457380513008171974731312681594443891061348254670537303566159939012216198746432624593469440, 536870912, 4, [], [(389410807, 268435456), (67108351, 33554432), (50320351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (24481, 16384), (761, 512), (191, 128)])
theorem w474 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s474 :=
  closeAt C s474 [] 17 (by decide) (by decide +kernel) closedNil

def s475 : WindowState := (11462487195640133251077605256892031672375013906817402763850908997512214706113534937648849000593132396528543884907569233875957905942150293674770971715, 268435457, 22924959769850281575927194322214141239804004764160956735715779233583720615461212807361862726423336570286106050386435440958706415613950335448179015680, 268435456, 4, [], [(48676351, 33554432), (67108351, 33554432), (50320351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (24481, 16384), (761, 512), (191, 128)])
theorem w475 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s475 :=
  closeAt C s475 [s473, s474] 34 (by decide) (by decide +kernel) (closedCons (w473 C) (closedCons (w474 C) closedNil))

def s476 : WindowState := (17524628837538359778585001611768017599778488296428219187103525789806198443242370473666572954632111629205558961591812091615910099924704864870449794115, 134217729, 35049235071762243768789574338422312201899126931194151975818327643346839469216719533431373490847454994979076695624520387697499092424643636942161838080, 134217728, 4, [], [(74419711, 67108864), (67108351, 33554432), (50320351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (95071, 65536), (24481, 16384)])
theorem w476 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s476 :=
  closeAt C s476 [] 21 (by decide) (by decide +kernel) closedNil

def s477 : WindowState := (573791674198352191373732123169338045807694699969947458579101107921471814288716113252591181221811019211227514753644120865704814413942456117836688420261302703304928374100408765, 1073741825, 1147582626924617345036425011579128127321172502428620302494497398710306671547881812408797709645940263684964900351791243865654858218453261582596335534277367922333220674333573120, 1073741824, 4, [], [(778821613, 536870912), (148839421, 134217728), (50320351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (24481, 16384)])
theorem w477 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s477 :=
  closeAt C s477 [] 32 (by decide) (by decide +kernel) closedNil

def s478 : WindowState := (736743388499610361190287259233184693100825259159760193479763006938370384295840173676062558399764156533785760197751626681814766758331417951849634173238208148320773905, 536870913, 1473485848743557526687266554956098236021955731737846071763613636318915349912055486956218076461781739515211888240933236177052038284152270050631049299920132830742446080, 536870912, 4, [], [(389410807, 268435456), (148839421, 134217728), (50320351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (24481, 16384)])
theorem w478 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s478 :=
  closeAt C s478 [s477] 32 (by decide) (by decide +kernel) (closedCons (w477 C) closedNil)

def s479 : WindowState := (992698511463231384642557209729569659370091089400553045404600323675619103609433168853081968519038382860657661352636695883179719980454515351381550546317772724609662555, 536870913, 1985395768742247148704510065761763933645954751268646593654915216806511247083222836229685381249467085699036261492115573099541910987316555661664780565526090062527201280, 536870912, 4, [], [(389410807, 268435456), (200548351, 134217728), (74419711, 67108864), (50320351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536)])
theorem w479 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s479 :=
  closeAt C s479 [] 46 (by decide) (by decide +kernel) closedNil

def s480 : WindowState := (4949921086427837966329412550141435266002716169930278037562125473051728575965369911483749714396995380234553319027971942203502436080636311745996607802164240805, 536870913, 9899835869717080241599342914379889462497077768400942001532454461687679423479993673693640630113315943374275453991841194982953093463049527635434174824463728640, 536870912, 4, [], [(389410807, 268435456), (74419711, 67108864), (50320351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (24481, 16384)])
theorem w480 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s480 :=
  closeAt C s480 [] 17 (by decide) (by decide +kernel) closedNil

def s481 : WindowState := (12711308976147233546934953323320159591777113083382603805246025113657743391711699237673570046547258202401540743649602775927845361725249478620650114115, 134217729, 25422601700662299649370140015168478483774075855647391280245242863643577718777630007880111612396017378578448325943334359078582876577605230811760558080, 134217728, 4, [], [(74419711, 67108864), (48676351, 33554432), (50320351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (24481, 16384)])
theorem w481 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s481 :=
  closeAt C s481 [s478, s479, s480] 41 (by decide) (by decide +kernel) (closedCons (w478 C) (closedCons (w479 C) (closedCons (w480 C) closedNil)))

def s482 : WindowState := (507860940277031098548905033144469878663380602238971288715966223546937984296873446980305372426862650562695720457921652450601780567428535730615274194169344964733412905, 268435457, 1015721238065908188487449253209440298529572245194395795051788544072354104358617479997517596008379546800448833465939223976225564930805583189224745693739387386415022080, 268435456, 4, [], [(201281407, 134217728), (148839421, 134217728), (48676351, 33554432), (67108351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (24481, 16384)])
theorem w482 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s482 :=
  closeAt C s482 [] 37 (by decide) (by decide +kernel) closedNil

def s483 : WindowState := (684299048098743074186652454477928793710579295147974271468927129890110119751150229532175967794500978835693326518605257717062041315396121778244981583565256864493171555, 268435457, 1368597228128966763821908152900405396041471707936866325195524792928784582283292880644854412095757105945606846094286495553516219830133805148732214953767630579989217280, 268435456, 4, [], [(200548351, 134217728), (201281407, 134217728), (74419711, 67108864), (48676351, 33554432), (67108351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288)])
theorem w483 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s483 :=
  closeAt C s483 [] 33 (by decide) (by decide +kernel) closedNil

def s484 : WindowState := (713347911424920894059672334387403486773499170721328771431886793244357985809909887792991945092562065496432994123192673829381358182572622599615371238489948366806312633310166445, 536870913, 1426694917138549945849317074556581969241315043394872275180693744790252430973613554813104691918639093600198640410267741771783800261472909667744465340335306531115132334857256960, 536870912, 4, [], [(536866807, 268435456), (389410807, 268435456), (201281407, 134217728), (74419711, 67108864), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (24481, 16384)])
theorem w484 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s484 :=
  closeAt C s484 [] 21 (by decide) (by decide +kernel) closedNil

def s485 : WindowState := (3412139988619218685007549398787770604558993831607093450840326928891627335051736374198239943615896292439190021156570156575668085724604745208027073648515099805, 268435457, 6824275614735376951997631737708846373574147883981945287665713617675524864364344817178325215535837990559039079484864056890959741370169948585427493085396336640, 268435456, 4, [], [(201281407, 134217728), (74419711, 67108864), (48676351, 33554432), (67108351, 33554432), (4636663, 4194304), (1048447, 524288), (1048573, 524288), (24481, 16384)])
theorem w485 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s485 :=
  closeAt C s485 [s484] 19 (by decide) (by decide +kernel) (closedCons (w484 C) closedNil)

def s486 : WindowState := (16952087326273602037209275861171670985780588425671594450054330795152019853735106165062925775433874488164671966728502432297028238304220246274545734115, 134217729, 33904152810454192331552210414331195326168166927677420100646919250860590484166052818839210502421753680096668836323243808444343460525524287794268078080, 134217728, 4, [], [(74419711, 67108864), (48676351, 33554432), (67108351, 33554432), (4636663, 4194304), (1572511, 1048576), (1048447, 524288), (1048573, 524288), (24481, 16384)])
theorem w486 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s486 :=
  closeAt C s486 [s482, s483, s485] 35 (by decide) (by decide +kernel) (closedCons (w482 C) (closedCons (w483 C) (closedCons (w485 C) closedNil)))

def s487 : WindowState := (69733364613552759315503955670337600541191164083576280105906149853989109444178761723672531202980309441282139038560254599335965, 33554433, 139466632560959145538717833013873280231009757202553357362760154429806545403646039464982854019980106382971182771388883622952960, 33554432, 4, [], [(4636663, 4194304), (1572511, 1048576), (1048447, 524288), (1048573, 524288), (131071, 65536), (95071, 65536), (24481, 16384), (761, 512), (191, 128)])
theorem w487 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s487 :=
  closeAt C s487 [s472, s475, s476, s481, s486] 22 (by decide) (by decide +kernel) (closedCons (w472 C) (closedCons (w475 C) (closedCons (w476 C) (closedCons (w481 C) (closedCons (w486 C) closedNil)))))

def s488 : WindowState := (876903518185584661583010629542376887745068314546181377518928312398862104132630870551403540251840828451431196968477725738868330545155, 16777217, 1753805836088671876005978557822533731545069511249803203251137124776304940284507829056608999793302530097155016263920762089676692520960, 16777216, 4, [], [(12534271, 8388608), (4194271, 2097152), (1162807, 1048576), (1572511, 1048576), (579583, 524288), (1048573, 524288), (95071, 65536), (8191, 4096)])
theorem w488 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s488 :=
  closeAt C s488 [] 38 (by decide) (by decide +kernel) closedNil

def s489 : WindowState := (9122101809887068449875171427446183312295287476950456880047171310739135844909625992012031105182068960135915, 1048577, 18244158036656283863806629713330849269894136954888195061874912851407246280771760476019809674580747500912640, 1048576, 3, [], [(579583, 524288), (1048573, 524288), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (8191, 4096), (761, 512), (191, 128)])
theorem w489 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s489 :=
  closeAt C s489 [s488] 45 (by decide) (by decide +kernel) (closedCons (w488 C) closedNil)

def s490 : WindowState := (16377668736840415994895738567311477580796122147349298702565881454163544903089099940649468984442359378885442304173743393765268127070755, 268435457, 32755316766500789163787248965940572410180895368687887515649198521946083969500417848426728207208426881754997935049271839378021998919680, 268435456, 4, [], [(67108351, 33554432), (16777183, 8388608), (2096893, 1048576), (579583, 524288), (760567, 524288), (49141, 32768), (24481, 16384), (761, 512), (191, 128)])
theorem w490 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s490 :=
  closeAt C s490 [] 35 (by decide) (by decide +kernel) closedNil

def s491 : WindowState := (14546431746217485585756580447775718643756339957430651171986260717669269709667216741817699770339893189656699077779127235, 8388609, 29092842932995294646001500823933925680225800994863395530848427053840043179093278671076852639937976610337936256018677760, 8388608, 4, [], [(2096893, 1048576), (579583, 524288), (760567, 524288), (524287, 262144), (131071, 65536), (49141, 32768), (24481, 16384), (761, 512), (191, 128)])
theorem w491 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s491 :=
  closeAt C s491 [s490] 33 (by decide) (by decide +kernel) (closedCons (w490 C) closedNil)

def s492 : WindowState := (55086946936325447863052350239520241263162370582712292180434601117386222577527400248224687135739181527342923152424905151725702516803885686615, 536870913, 110173824595970222076194187152967384261249761963342756462307906817022407576831121518713421620397239375505506709829732928713114463631017246720, 536870912, 4, [], [(24338143, 16777216), (16777183, 8388608), (4636663, 4194304), (4194271, 2097152), (1048447, 524288), (49141, 32768), (24481, 16384), (761, 512), (191, 128)])
theorem w492 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s492 :=
  closeAt C s492 [] 46 (by decide) (by decide +kernel) closedNil

def s493 : WindowState := (134909403822720631176216158025831658069734340420931989259215077084460729728943201588605702827004235239036351081635136386205335, 8388609, 269818610816281135939540372837705790996177378395094801747252757579656000696767804443157110332997995700789292228608382017208320, 8388608, 4, [], [(4636663, 4194304), (4194271, 2097152), (1048447, 524288), (760567, 524288), (524287, 262144), (49141, 32768), (24481, 16384), (761, 512), (191, 128)])
theorem w493 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s493 :=
  closeAt C s493 [s492] 40 (by decide) (by decide +kernel) (closedCons (w492 C) closedNil)

def s494 : WindowState := (183016641663819958010333059819509924130038840166227736681306797144817503374592891120791943527034315164288386499511792148931615, 8388609, 366032995560542563911086514590461080475946397370891931686381353772539926954099528195718192117404534135265847601632056170250240, 8388608, 4, [], [(6290047, 4194304), (4194271, 2097152), (579583, 524288), (1048447, 524288), (760567, 524288), (524287, 262144), (24481, 16384), (761, 512), (191, 128)])
theorem w494 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s494 :=
  closeAt C s494 [] 37 (by decide) (by decide +kernel) closedNil

def s495 : WindowState := (202320377197108255038376136435129810006687283382895858718704160501284003739708282636673818942526486450826587745995870252695095, 8388609, 404640427069996301278084502647197328939068216515120923855368396066921760885012449073896851595665082489108547562955787342970880, 8388608, 4, [], [(6290047, 4194304), (4636663, 4194304), (1048447, 524288), (760567, 524288), (524287, 262144), (131071, 65536), (24481, 16384), (761, 512), (191, 128)])
theorem w495 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s495 :=
  closeAt C s495 [] 38 (by decide) (by decide +kernel) closedNil

def s496 : WindowState := (21885974795323283112223704507593937751256895930373179581038346255056317759778789655159094056305536663790505152650790505, 2097153, 43771887739025210680364087685117013260474933480756740155859353463077209847905860948478396900429206619647711045757173760, 2097152, 3, [], [(1162807, 1048576), (1572511, 1048576), (1048447, 524288), (760567, 524288), (524287, 262144), (131071, 65536), (24481, 16384), (283, 256)])
theorem w496 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s496 :=
  closeAt C s496 [] 37 (by decide) (by decide +kernel) closedNil

def s497 : WindowState := (11969184599727643979613353595094373588669886744227323201890883858921412725702594301037537216785370368448065, 1048577, 23938299563884678139294976156213775441246945270776146795436612340159193731302485947593314961735572583874560, 1048576, 3, [], [(1048447, 524288), (760567, 524288), (524287, 262144), (131071, 65536), (49141, 32768), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w497 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s497 :=
  closeAt C s497 [s496] 46 (by decide) (by decide +kernel) (closedCons (w496 C) closedNil)

def s498 : WindowState := (7693808275710286464640932417937643075576046918371524911648286961765316654497684361560980839884923033996329509495, 2097153, 15387596895552087888534517349274197857159888181676570921104587843508514972314534187413486469889989314879516835840, 2097152, 3, [], [(1162807, 1048576), (579583, 524288), (760567, 524288), (524287, 262144), (131071, 65536), (49141, 32768), (24481, 16384), (8191, 4096)])
theorem w498 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s498 :=
  closeAt C s498 [] 50 (by decide) (by decide +kernel) closedNil

def s499 : WindowState := (6616582352626262539390399626023616193896361922805353692958751505422066305498405463297848086470861487758785, 1048577, 13233136421104849543978470520734461628368473713352996299565008018098013577748462504053538047459244617236480, 1048576, 3, [], [(579583, 524288), (760567, 524288), (524287, 262144), (131071, 65536), (49141, 32768), (24481, 16384), (8191, 4096), (761, 512), (191, 128)])
theorem w499 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s499 :=
  closeAt C s499 [s498] 53 (by decide) (by decide +kernel) (closedCons (w498 C) closedNil)

def s500 : WindowState := (51720662532023335624459765970669109075288463573496397309591885469263441920968774781311386129253169985156991659774298846819655, 8388609, 103441249395755375195819497975612121257218110487804416267200818034545745078062716213011627934959990645656066292300436566179840, 8388608, 4, [], [(2325613, 2097152), (2096893, 1048576), (579583, 524288), (524287, 262144), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384)])
theorem w500 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s500 :=
  closeAt C s500 [] 43 (by decide) (by decide +kernel) closedNil

def s501 : WindowState := (22239582652841782198697619066744599843262169403721254271278964070661559735419768801305886288584201234322731967775506435, 2097153, 44479113643001536452661317817837406060170823914804613434216004046477938762865512597108388552425290975052638267700674560, 2097152, 3, [], [(1162807, 1048576), (2096893, 1048576), (579583, 524288), (524287, 262144), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384)])
theorem w501 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s501 :=
  closeAt C s501 [s500] 56 (by decide) (by decide +kernel) (closedCons (w500 C) closedNil)

def s502 : WindowState := (96455661132295163691230816767229707250542504484072846179713101626793194148491476268170642476891358417718976692187520687131579599842060936617006351433303095, 134217729, 192911199914500518475082912966573467395801801275502425097838124571631277818911835782494640004717796192613181851691082834286289974567410429832671431785185280, 134217728, 4, [], [(48676351, 33554432), (50320351, 33554432), (33554167, 16777216), (16777183, 8388608), (1162807, 1048576), (579583, 524288), (1048447, 524288), (24481, 16384)])
theorem w502 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s502 :=
  closeAt C s502 [] 48 (by decide) (by decide +kernel) closedNil

def s503 : WindowState := (69952065545602394733796402598662329238068106962814356465806591560670911438276760307946027622033939795279682833559591886912895, 8388609, 139904024196969691617423651750371060860460300207888086699801243681544453415619170206413719594978664474695296711785983623823360, 8388608, 4, [], [(4194271, 2097152), (1162807, 1048576), (1572511, 1048576), (579583, 524288), (1048447, 524288), (524287, 262144), (95071, 65536), (24481, 16384)])
theorem w503 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s503 :=
  closeAt C s503 [s502] 45 (by decide) (by decide +kernel) (closedCons (w502 C) closedNil)

def s504 : WindowState := (10605969237744502079361044682177202100089117281483248916982871358081485195200598600551332990564707514557362711295, 2097153, 21211903721886531437765246034295203315079743618325300866050455600749460279282363627874555677313822718293169930240, 2097152, 3, [], [(1162807, 1048576), (579583, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384)])
theorem w504 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s504 :=
  closeAt C s504 [] 39 (by decide) (by decide +kernel) closedNil

def s505 : WindowState := (9121005667960806977736670558551162918772519671349801744384813092870515223249084844304629220983970267256185, 1048577, 18241965760371902702565897408940429817372897003052353325785904122391194659206303730172612914009727072993280, 1048576, 3, [], [(579583, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (761, 512), (191, 128)])
theorem w505 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s505 :=
  closeAt C s505 [s501, s503, s504] 40 (by decide) (by decide +kernel) (closedCons (w501 C) (closedCons (w503 C) (closedCons (w504 C) closedNil)))

def s506 : WindowState := (15009997010459711448546776679812592172766106697225250019769521056321331361980964850260626600185, 524289, 30019838591143330727363298646432730421972495158017771599957750431010035406028848595028976599040, 524288, 3, [], [(524287, 262144), (131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w506 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s506 :=
  closeAt C s506 [s442, s443, s444, s445, s446, s449, s452, s468, s487, s489, s491, s493, s494, s495, s497, s499, s505] 43 (by decide) (by decide +kernel) (closedCons (w442 C) (closedCons (w443 C) (closedCons (w444 C) (closedCons (w445 C) (closedCons (w446 C) (closedCons (w449 C) (closedCons (w452 C) (closedCons (w468 C) (closedCons (w487 C) (closedCons (w489 C) (closedCons (w491 C) (closedCons (w493 C) (closedCons (w494 C) (closedCons (w495 C) (closedCons (w497 C) (closedCons (w499 C) (closedCons (w505 C) closedNil)))))))))))))))))

def s507 : WindowState := (13231561945773874005337241466421220300411909829691570958886114169539296514696886843996206147999312045227585, 1048577, 26463042096013140286798743172689447069815959029803318527767817547910358695150795012378547399106121254830080, 1048576, 3, [], [(579583, 524288), (1048447, 524288), (760567, 524288), (131071, 65536), (49141, 32768), (24481, 16384), (761, 512), (191, 128)])
theorem w507 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s507 :=
  closeAt C s507 [] 42 (by decide) (by decide +kernel) closedNil

def s508 : WindowState := (28629351882575214431307235693070002065216392352328495689897939594766475922502302842261255, 524289, 57258298094069158034063908856263600200600614849124472808757305967350073635156342687662080, 524288, 3, [], [(131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w508 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s508 :=
  closeAt C s508 [s507] 21 (by decide) (by decide +kernel) (closedCons (w507 C) closedNil)

def s509 : WindowState := (28629351882575214431307235693070002065216392352328495689897939594766475922502302842261255, 131073, 57258298094069158034063908856263600200600614849124472808757305967350073635156342687662080, 131072, 3, [398581], [(131071, 65536), (95071, 65536), (49141, 32768), (24481, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w509 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s509 :=
  closeAt C s509 [s413, s418, s429, s432, s433, s434, s437, s506, s508] 48 (by decide) (by decide +kernel) (closedCons (w413 C) (closedCons (w418 C) (closedCons (w429 C) (closedCons (w432 C) (closedCons (w433 C) (closedCons (w434 C) (closedCons (w437 C) (closedCons (w506 C) (closedCons (w508 C) closedNil)))))))))

def s510 : WindowState := (12378497588621862374102836072628926814405393765677841504831668954559510919887302232334809028005, 262145, 24756839850901950343527505574368931427771821969820105985783042167559516001833259312995274588160, 262144, 3, [398581], [(216211, 131072), (262111, 131072), (95071, 65536), (49141, 32768), (24481, 16384), (761, 512)])
theorem w510 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s510 :=
  closeAt C s510 [] 32 (by decide) (by decide +kernel) closedNil

def s511 : WindowState := (4574252988641850412454652333862660404479136268429177590529652747533079764444535656075082519163154479132785, 524289, 9148472637779577358273845895386281295121483991072080304269193431355996694611582281209192220872609324072960, 524288, 3, [], [(524287, 262144), (290701, 262144), (524221, 262144), (95071, 65536), (49141, 32768), (24481, 16384), (283, 256)])
theorem w511 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s511 :=
  closeAt C s511 [] 54 (by decide) (by decide +kernel) closedNil

def s512 : WindowState := (8725810275898619880650817754082076842551397728113100372800121985828648154966198714044425002361894085, 524289, 17451523663218211670387442525087236504994990654860117095942546156696965588265243124495332551614791680, 524288, 3, [], [(524287, 262144), (290701, 262144), (262111, 131072), (95071, 65536), (49141, 32768), (24481, 16384), (283, 256)])
theorem w512 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s512 :=
  closeAt C s512 [] 38 (by decide) (by decide +kernel) closedNil

def s513 : WindowState := (57251932550248888234654277870362409009742306199397077414339089845380257803198274982932455, 262145, 114502617111455193715092157578529089170683504938764296088020286420547962193741602283847680, 262144, 3, [398581], [(262111, 131072), (95071, 65536), (49141, 32768), (24481, 16384), (761, 512), (283, 256), (191, 128)])
theorem w513 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s513 :=
  closeAt C s513 [s511, s512] 32 (by decide) (by decide +kernel) (closedCons (w511 C) (closedCons (w512 C) closedNil))

def s514 : WindowState := (218426287146471869683661799277261957757371137416579530864172392022388445365506502905, 262145, 436846146347573532364379187440975953678898733895297796697672317255783642846346608640, 262144, 3, [398581], [(95071, 65536), (49141, 32768), (24481, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w514 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s514 :=
  closeAt C s514 [] 19 (by decide) (by decide +kernel) closedNil

def s515 : WindowState := (1783698596047804332900002461148201521897144521132678838016180968550322676974253287201131623869294963874031629745, 524289, 3567387494127407811527342725504546620990361853969170226843117972835933511148326891057348769567440165665641594880, 524288, 3, [], [(524287, 262144), (380287, 262144), (524221, 262144), (216211, 131072), (131071, 65536), (49141, 32768), (24481, 16384), (761, 512)])
theorem w515 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s515 :=
  closeAt C s515 [] 40 (by decide) (by decide +kernel) closedNil

def s516 : WindowState := (1457486430318263929102529067793712058106457156721600306596214014524327904964547967395426261641453852830278957864616274203405, 2097153, 2914969290974518340226624608124404326986652254817488979760339394943060722421597792290586188022795522305549190603860533575680, 2097152, 3, [], [(579583, 524288), (1048573, 524288), (290701, 262144), (380287, 262144), (524221, 262144), (131071, 65536), (49141, 32768), (24481, 16384)])
theorem w516 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s516 :=
  closeAt C s516 [] 44 (by decide) (by decide +kernel) closedNil

def s517 : WindowState := (78931199327804188762129049391994102421515854633496800641361075881434251985600247186712455, 262145, 157860222042585147578935535995171709607243229966064812109232949572051313748086705807687680, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (49141, 32768), (24481, 16384), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w517 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s517 :=
  closeAt C s517 [s516] 25 (by decide) (by decide +kernel) (closedCons (w516 C) closedNil)

def s518 : WindowState := (301136538824407173915360474730149068224972834537645503780310921256392337542492482905, 131073, 602262475745426182620160603082543758420992667127276935467406870238872366576450928640, 131072, 3, [398581], [(131071, 65536), (49141, 32768), (24481, 16384), (8191, 4096), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w518 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s518 :=
  closeAt C s518 [s515, s517] 21 (by decide) (by decide +kernel) (closedCons (w515 C) (closedCons (w517 C) closedNil))

def s519 : WindowState := (2297506991053758450880518762580197512988936031140721469892736923166774782694055, 65537, 4594898038829240284882817101154661242835942589777198299159293138419131214725120, 65536, 3, [398581], [(49141, 32768), (24481, 16384), (8191, 4096), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w519 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s519 :=
  closeAt C s519 [s509, s510, s513, s514, s518] 23 (by decide) (by decide +kernel) (closedCons (w509 C) (closedCons (w510 C) (closedCons (w513 C) (closedCons (w514 C) (closedCons (w518 C) closedNil)))))

def s520 : WindowState := (582596037577078497208181268046437843454882732389013159884779300274037482397637468555, 131073, 1165160109357965854748767019174303044251365732960084506303310934991454837718374154240, 131072, 3, [398581], [(131071, 65536), (95071, 65536), (24571, 16384), (24481, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w520 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s520 :=
  closeAt C s520 [] 17 (by decide) (by decide +kernel) closedNil

def s521 : WindowState := (46753362590377860663814712003829745283753607601406594694709853750773789355, 65537, 93502463042392256824769384663926198421634092828480694704311854186218127360, 65536, 3, [398581], [(24571, 16384), (24481, 16384), (8191, 4096), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w521 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s521 :=
  closeAt C s521 [s520] 16 (by decide) (by decide +kernel) (closedCons (w520 C) closedNil)

def s522 : WindowState := (73850165229810317611450120459991495468347644366522732838026067576674332104090233644548955, 262145, 147698598973684749264037785834260768203319301313868619519190420976718972024013566341283840, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (47533, 32768), (24481, 16384), (6143, 4096), (761, 512), (283, 256), (191, 128)])
theorem w522 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s522 :=
  closeAt C s522 [] 32 (by decide) (by decide +kernel) closedNil

def s523 : WindowState := (281751491657390638361038340474041514733634392934759444807833580340673730229140454405, 131073, 563494227558008596569549604116792700079810544018849268706470596450063224972582584320, 131072, 3, [398581], [(131071, 65536), (47533, 32768), (24481, 16384), (8191, 4096), (6143, 4096), (761, 512), (283, 256), (191, 128)])
theorem w523 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s523 :=
  closeAt C s523 [s522] 23 (by decide) (by decide +kernel) (closedCons (w522 C) closedNil)

def s524 : WindowState := (105264743885888479704618309090421642852136422666725720749791806756658206861634362539938509061494070482222752699731644845, 1073741825, 210529355580443855066460540889449769313933803800533437405400501246361905984808961642817043178779858289799624980577648640, 1073741824, 4, [], [(4194271, 2097152), (2096893, 1048576), (786271, 524288), (524287, 262144), (97927, 65536), (47533, 32768), (761, 512), (283, 256), (191, 128)])
theorem w524 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s524 :=
  closeAt C s524 [] 45 (by decide) (by decide +kernel) closedNil

def s525 : WindowState := (14518824022143869601141045005127689426496057154765179961149251507007464327295085234144283122895, 524289, 29037544413971899450459627973210968374873643417875071328647423975166477208704881549715261358080, 524288, 3, [], [(524287, 262144), (131071, 65536), (97927, 65536), (47533, 32768), (24571, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w525 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s525 :=
  closeAt C s525 [s524] 39 (by decide) (by decide +kernel) (closedCons (w524 C) closedNil)

def s526 : WindowState := (27692511967956233134029729909625242331959512928539483071579595730978384600982067520545585, 131073, 55384720638221548939627891489431320905444418750524656922621581983883814256105197047644160, 131072, 3, [398581], [(131071, 65536), (97927, 65536), (47533, 32768), (24571, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w526 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s526 :=
  closeAt C s526 [s525] 44 (by decide) (by decide +kernel) (closedCons (w525 C) closedNil)

def s527 : WindowState := (211278711293544972831745618097254482928790601494911025868266784650902065300349181135, 131073, 422551884752056495205901271739435736888461446766087775593731552001066698120919777280, 131072, 3, [398581], [(97927, 65536), (47533, 32768), (24571, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w527 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s527 :=
  closeAt C s527 [] 31 (by decide) (by decide +kernel) closedNil

def s528 : WindowState := (6281232781850495019748900834353202790475308808823226268424551906769001786193623669706519962867194455417883119983805905658485, 536870913, 12562457662341559002446630007115669065762837444315836867965191010904994269368724152810134766513562465009277309469204383006720, 536870912, 4, [], [(1729687, 1048576), (786271, 524288), (1048573, 524288), (524221, 262144), (131071, 65536), (47533, 32768), (12241, 8192), (761, 512)])
theorem w528 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s528 :=
  closeAt C s528 [] 28 (by decide) (by decide +kernel) closedNil

def s529 : WindowState := (16025918684228641969525091501720598045889283441250614311266073265510903442260332098719071828955, 262145, 32051605072071827924088410130405544211480992575927845264549839604810293292340452294276079943680, 262144, 3, [398581], [(216211, 131072), (262111, 131072), (131071, 65536), (47533, 32768), (24571, 16384), (12241, 8192), (761, 512)])
theorem w529 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s529 :=
  closeAt C s529 [s528] 34 (by decide) (by decide +kernel) (closedCons (w528 C) closedNil)

def s530 : WindowState := (7979844356663617631535216097848288543374945897091281271599953939318541932977686536938582506896205149331285, 524289, 15959600858538959540586377799449212000974844661568673089792064667914204779051026713017323924674239245844480, 524288, 3, [], [(524287, 262144), (391711, 262144), (524221, 262144), (131071, 65536), (47533, 32768), (24571, 16384), (761, 512), (283, 256), (191, 128)])
theorem w530 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s530 :=
  closeAt C s530 [] 24 (by decide) (by decide +kernel) closedNil

def s531 : WindowState := (4425135075333628963938718317008657279749647853157985958089008662594286490733004694536431911993670099282085, 524289, 8850234993531352397204888766697095557049092355542759373984176137384533952561494114187428416874245448007680, 524288, 3, [], [(524287, 262144), (290701, 262144), (391711, 262144), (262111, 131072), (131071, 65536), (47533, 32768), (24571, 16384), (283, 256)])
theorem w531 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s531 :=
  closeAt C s531 [] 56 (by decide) (by decide +kernel) closedNil

def s532 : WindowState := (74121662099655623300965683992584087053338097697391040748463645538436543202058785624778905, 262145, 148241564168833496402088737583508520394247278485596753485235970273667943001963130142064640, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (47533, 32768), (24571, 16384), (12241, 8192), (761, 512), (283, 256), (191, 128)])
theorem w532 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s532 :=
  closeAt C s532 [s530, s531] 45 (by decide) (by decide +kernel) (closedCons (w530 C) (closedCons (w531 C) closedNil))

def s533 : WindowState := (12556614010041734510229641510670728011702445343089893014343055221702927090065399792781281637480186085, 524289, 25113062211334769295931108333375559577072720762662419688438067330074777480993999398508144355012771840, 524288, 3, [], [(524287, 262144), (391711, 262144), (216211, 131072), (131071, 65536), (47533, 32768), (24571, 16384), (8191, 4096), (761, 512)])
theorem w533 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s533 :=
  closeAt C s533 [] 56 (by decide) (by decide +kernel) closedNil

def s534 : WindowState := (16882675947723021788245126366343485316334102167242069039792334784096380887231000204250992564194826235, 524289, 33765088944921836456190059084273499714050071555452475941521853777715381030099705905061303629266288640, 524288, 3, [], [(524287, 262144), (290701, 262144), (391711, 262144), (131071, 65536), (47533, 32768), (24571, 16384), (8191, 4096), (283, 256)])
theorem w534 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s534 :=
  closeAt C s534 [] 39 (by decide) (by decide +kernel) closedNil

def s535 : WindowState := (58075740873691599919660153788062254056002910782013371263918372431110938342939997469052368461735, 524289, 116150177655887597801838511892843873499494573671500285314589695900665908834819526198861045432320, 524288, 3, [], [(524287, 262144), (391711, 262144), (131071, 65536), (47533, 32768), (24571, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w535 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s535 :=
  closeAt C s535 [] 17 (by decide) (by decide +kernel) closedNil

def s536 : WindowState := (282787300417211117812551491515365959663417779861932695493373591869233047075699934855, 262145, 565565728272011569108200836220808358237117257071773720719524364674902114370815262720, 262144, 3, [398581], [(131071, 65536), (47533, 32768), (24571, 16384), (12241, 8192), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w536 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s536 :=
  closeAt C s536 [s534, s535] 17 (by decide) (by decide +kernel) (closedCons (w534 C) (closedCons (w535 C) closedNil))

def s537 : WindowState := (2157512343822898412406645951548137724312912695118925586082150833282976761264505, 131073, 4314924074340908577790838899389712205788553291868390813595004002951828875509760, 131072, 3, [398581], [(47533, 32768), (24571, 16384), (12241, 8192), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w537 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s537 :=
  closeAt C s537 [] 19 (by decide) (by decide +kernel) closedNil

def s538 : WindowState := (8725777283482717365157018905150761055927858698350397667366876231462805456135705951944739658837917115, 1048577, 17451523663218211670387442525087236504994990654860117095942546156696965588265243124495332551614791680, 1048576, 3, [], [(1048447, 524288), (290701, 262144), (131071, 65536), (97927, 65536), (49141, 32768), (23767, 16384), (283, 256)])
theorem w538 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s538 :=
  closeAt C s538 [] 29 (by decide) (by decide +kernel) closedNil

def s539 : WindowState := (16501573500645124382714907262089884995058923352057820664739109226655805481148484501161752520225983160493365, 1048577, 33003069451910693712111330384693680735358408965876591376284763950061120646157572892905976379083679942574080, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (131071, 65536), (97927, 65536), (49141, 32768), (23767, 16384), (761, 512), (283, 256), (191, 128)])
theorem w539 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s539 :=
  closeAt C s539 [] 31 (by decide) (by decide +kernel) closedNil

def s540 : WindowState := (2018790055511521667977929851269802612024497319083201954960862711803145774988951019442272231253088483867323015410631878337698595, 33554433, 4037577389590926914876584731969891948498015855018473530812209938314874612317644738188174371253170234429536582424523380652769280, 33554432, 4, [], [(33554167, 16777216), (1572511, 1048576), (579583, 524288), (1048573, 524288), (97927, 65536), (23767, 16384), (8191, 4096), (761, 512), (191, 128)])
theorem w540 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s540 :=
  closeAt C s540 [] 31 (by decide) (by decide +kernel) closedNil

def s541 : WindowState := (19125755336138572462017528568693622776070056232096796016672730529552027714733924711656245760567290654519191579595, 2097153, 38251468551129280545594214881422733641470323488318461374720507638817361733721743053976570983709512640997170872320, 2097152, 3, [], [(2096893, 1048576), (579583, 524288), (524287, 262144), (131071, 65536), (97927, 65536), (49141, 32768), (23767, 16384), (761, 512), (191, 128)])
theorem w541 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s541 :=
  closeAt C s541 [] 36 (by decide) (by decide +kernel) closedNil

def s542 : WindowState := (2018547471020986005005332598468843599033398857972526319171723501942041973567735130964836967994223446193296235491692768121556705, 33554433, 4037092221399565640621001006189710286178035815462150059445494438548308138038145128969357473284330744370143424088168016180674560, 33554432, 4, [], [(33554167, 16777216), (1572511, 1048576), (579583, 524288), (1048447, 524288), (524287, 262144), (97927, 65536), (23767, 16384), (761, 512), (191, 128)])
theorem w542 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s542 :=
  closeAt C s542 [] 40 (by decide) (by decide +kernel) closedNil

def s543 : WindowState := (1115733804522384090693018345354777437085177453594567439922491127064529720789702951816476153892265059191378975003030069576316385, 33554433, 2231466120975346328619485328221972483696156115240853717804162470876904726458336631439725664319681702127538924342222137967247360, 33554432, 4, [], [(16777183, 8388608), (4636663, 4194304), (1572511, 1048576), (1048447, 524288), (131071, 65536), (97927, 65536), (23767, 16384), (761, 512), (191, 128)])
theorem w543 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s543 :=
  closeAt C s543 [] 35 (by decide) (by decide +kernel) closedNil

def s544 : WindowState := (15737171852265053918720878052448313083646940510634758538260196692701228699526389198617313739936068505, 1048577, 31474239731207042814442595739255103345456218603433416598432503523891609601380134251760940457310289920, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (97927, 65536), (49141, 32768), (23767, 16384), (761, 512), (283, 256), (191, 128)])
theorem w544 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s544 :=
  closeAt C s544 [] 50 (by decide) (by decide +kernel) closedNil

def s545 : WindowState := (15009983196351416827670714926408595840940877803679879419999481798031973671083411177310168029415, 524289, 30019838591143330727363298646432730421972495158017771599957750431010035406028848595028976599040, 524288, 3, [], [(524287, 262144), (131071, 65536), (97927, 65536), (49141, 32768), (23767, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w545 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s545 :=
  closeAt C s545 [s539, s540, s541, s542, s543, s544] 47 (by decide) (by decide +kernel) (closedCons (w539 C) (closedCons (w540 C) (closedCons (w541 C) (closedCons (w542 C) (closedCons (w543 C) (closedCons (w544 C) closedNil))))))

def s546 : WindowState := (28629325534204389633293816032838113172634220958520580178412743016767483594068537227339545, 262145, 57258298094069158034063908856263600200600614849124472808757305967350073635156342687662080, 262144, 3, [398581], [(131071, 65536), (97927, 65536), (49141, 32768), (23767, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w546 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s546 :=
  closeAt C s546 [s538, s545] 37 (by decide) (by decide +kernel) (closedCons (w538 C) (closedCons (w545 C) closedNil))

def s547 : WindowState := (28629325534204389633293816032838113172634220958520580178412743016767483594068537227339545, 131073, 57258298094069158034063908856263600200600614849124472808757305967350073635156342687662080, 131072, 3, [398581], [(131071, 65536), (97927, 65536), (49141, 32768), (23767, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w547 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s547 :=
  closeAt C s547 [s546] 44 (by decide) (by decide +kernel) (closedCons (w546 C) closedNil)

def s548 : WindowState := (218426086122821902886937736286730956295704015064511449355026993131718561650315761895, 131073, 436846146347573532364379187440975953678898733895297796697672317255783642846346608640, 131072, 3, [398581], [(97927, 65536), (49141, 32768), (23767, 16384), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w548 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s548 :=
  closeAt C s548 [] 33 (by decide) (by decide +kernel) closedNil

def s549 : WindowState := (3402565986637519987288683646203139415683084716000370352679035269028473788899828558305095701489230322682995, 524289, 6805108320763737140996262509975824404527779936685545869580288451907652695133601586841736458155972404183040, 524288, 3, [], [(524287, 262144), (391711, 262144), (216211, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (23767, 16384), (761, 512)])
theorem w549 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s549 :=
  closeAt C s549 [] 38 (by decide) (by decide +kernel) closedNil

def s550 : WindowState := (16568061558531540088452917372899920235900222531430720507225003815043681359394841050704855758035, 262145, 33135860151717797110395772512904221265632998215303702023614848694820285121643339644156080291840, 262144, 3, [398581], [(216211, 131072), (262111, 131072), (131071, 65536), (49141, 32768), (23767, 16384), (12241, 8192), (761, 512)])
theorem w550 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s550 :=
  closeAt C s550 [s549] 47 (by decide) (by decide +kernel) (closedCons (w549 C) closedNil)

def s551 : WindowState := (18516706322523921550907739814355458519711457721586933453316430363032717601471119099444486592925980268507808287288921770122715350765, 33554433, 37033387413641102482189056539027590389692708868478828218957741501563509938261854251578898310514808343653806971727363236017691688960, 33554432, 4, [], [(6267367, 4194304), (1572511, 1048576), (524287, 262144), (290701, 262144), (524221, 262144), (131071, 65536), (23767, 16384), (283, 256)])
theorem w551 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s551 :=
  closeAt C s551 [] 35 (by decide) (by decide +kernel) closedNil

def s552 : WindowState := (7880275620783229711327456408512840735223821362736011557304724688930218254240777122169509355646494224446333300067714837329995, 4194305, 15760531724082556860717384713553323485654830318499554087176354837263612762969876347737914096150866723259554080284412812984320, 4194304, 3, [], [(4194271, 2097152), (783421, 524288), (524287, 262144), (290701, 262144), (524221, 262144), (49141, 32768), (23767, 16384), (283, 256)])
theorem w552 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s552 :=
  closeAt C s552 [] 31 (by decide) (by decide +kernel) closedNil

def s553 : WindowState := (1878818898631783618971558206065569138289781791099338015427406738603733105047522471049083227012869274409386827905901845, 1048577, 3757632247999785626854287159619911032392470092187524816506024129399240860623697353852567047666643156013619069121986560, 1048576, 3, [], [(783421, 524288), (524287, 262144), (290701, 262144), (524221, 262144), (131071, 65536), (49141, 32768), (23767, 16384), (283, 256)])
theorem w553 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s553 :=
  closeAt C s553 [s551, s552] 31 (by decide) (by decide +kernel) (closedCons (w551 C) (closedCons (w552 C) closedNil))

def s554 : WindowState := (2398223814056278321581318609107451980850375201965913621702005356766965788570286565013043085407296044412119189945, 524289, 4796434422316179054014678116800282647656652598711198838564686885738772795024517251050604971096858597299564052480, 524288, 3, [], [(524287, 262144), (290701, 262144), (391711, 262144), (524221, 262144), (131071, 65536), (49141, 32768), (23767, 16384), (283, 256)])
theorem w554 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s554 :=
  closeAt C s554 [s553] 43 (by decide) (by decide +kernel) (closedCons (w553 C) closedNil)

def s555 : WindowState := (3266067539592059628384033883864296938261979659435418631988281254434672017200834171993486168222316756321516599335006649030155, 2097153, 6532128397825620341682095832872452449513992437806620679155259560401836365291284825173040779112047838286908384153720282152960, 2097152, 3, [], [(1572511, 1048576), (579583, 524288), (783421, 524288), (290701, 262144), (524221, 262144), (131071, 65536), (23767, 16384)])
theorem w555 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s555 :=
  closeAt C s555 [] 48 (by decide) (by decide +kernel) closedNil

def s556 : WindowState := (8249795542692589023021312651512901506532055968042468452815798214546787897428239204588367722874348710228445, 524289, 16499488900372818398272726423623788785961749828729072516063483862301507368454696737726623728412114802442240, 524288, 3, [], [(524287, 262144), (391711, 262144), (524221, 262144), (131071, 65536), (49141, 32768), (23767, 16384), (761, 512), (283, 256), (191, 128)])
theorem w556 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s556 :=
  closeAt C s556 [] 41 (by decide) (by decide +kernel) closedNil

def s557 : WindowState := (2077237450856995513789780683616453285689445100121375574415108665582201865668788957973909484667344140486580365682004935, 1048577, 4154468009401947558009231144669904192876600726238910963770745006912585917728986969519185039458137405402667943272120320, 1048576, 3, [], [(579583, 524288), (783421, 524288), (524287, 262144), (290701, 262144), (262111, 131072), (131071, 65536), (49141, 32768), (23767, 16384)])
theorem w557 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s557 :=
  closeAt C s557 [] 38 (by decide) (by decide +kernel) closedNil

def s558 : WindowState := (76629133386051311396982195045117594553007120504649257009240990583474852618020549605269185, 262145, 153256341700357968615968459257137537535534559669693180876245762005902933794809444638392320, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (49141, 32768), (23767, 16384), (12241, 8192), (761, 512), (283, 256), (191, 128)])
theorem w558 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s558 :=
  closeAt C s558 [s554, s555, s556, s557] 29 (by decide) (by decide +kernel) (closedCons (w554 C) (closedCons (w555 C) (closedCons (w556 C) (closedCons (w557 C) closedNil))))

def s559 : WindowState := (63210096327630431719587950802903808828703192660478654109232362682389069361434052942092685, 262145, 126418707085970108619200084364333648461852178516449845957509952595914285197332970806968320, 262144, 3, [398581], [(216211, 131072), (131071, 65536), (49141, 32768), (23767, 16384), (12241, 8192), (8191, 4096), (761, 512)])
theorem w559 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s559 :=
  closeAt C s559 [] 20 (by decide) (by decide +kernel) closedNil

def s560 : WindowState := (292353748549474502775473730767184874167841565232475008714784921592282859620620842335, 262145, 584697921882088453088635618579605426441881942336456098447403255119578400816480911360, 262144, 3, [398581], [(131071, 65536), (49141, 32768), (23767, 16384), (12241, 8192), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w560 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s560 :=
  closeAt C s560 [] 22 (by decide) (by decide +kernel) closedNil

def s561 : WindowState := (2230499107731492876192855252246376957281485341780218421426440033205536385780385, 131073, 4460891127640445351323208759915202533278518236819886005000330010372760015994880, 131072, 3, [398581], [(49141, 32768), (23767, 16384), (12241, 8192), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w561 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s561 :=
  closeAt C s561 [] 18 (by decide) (by decide +kernel) closedNil

def s562 : WindowState := (45389778550120935190428669588457234433191944441102509542468407912039567485, 65537, 90775530658915903938040958038240253414157304074312929978436571779186032640, 65536, 3, [398581], [(23767, 16384), (24571, 16384), (12241, 8192), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w562 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s562 :=
  closeAt C s562 [] 19 (by decide) (by decide +kernel) closedNil

def s563 : WindowState := (45389778550120935190428669588457234433191944441102509542468407912039567485, 32769, 90775530658915903938040958038240253414157304074312929978436571779186032640, 32768, 3, [398581], [(23767, 16384), (24571, 16384), (12241, 8192), (8191, 4096), (761, 512), (283, 256), (191, 128)])
theorem w563 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s563 :=
  closeAt C s563 [s526, s527, s529, s532, s533, s536, s537, s547, s548, s550, s558, s559, s560, s561, s562] 43 (by decide) (by decide +kernel) (closedCons (w526 C) (closedCons (w527 C) (closedCons (w529 C) (closedCons (w532 C) (closedCons (w533 C) (closedCons (w536 C) (closedCons (w537 C) (closedCons (w547 C) (closedCons (w548 C) (closedCons (w550 C) (closedCons (w558 C) (closedCons (w559 C) (closedCons (w560 C) (closedCons (w561 C) (closedCons (w562 C) closedNil)))))))))))))))

def s564 : WindowState := (93848576081604446341265420635603019198110209188379619700695924315459939655, 65537, 187684749564138562408415043752743290696672763245535425992945557487914844160, 65536, 3, [398581], [(49141, 32768), (12241, 8192), (8191, 4096), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w564 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s564 :=
  closeAt C s564 [] 18 (by decide) (by decide +kernel) closedNil

def s565 : WindowState := (77725024174323005940826510960149604214577794180865509409902261105, 16385, 155430287729078854454845477013869319926713329635731494951284899840, 16384, 2, [398581], [(12241, 8192), (8191, 4096), (6143, 4096), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w565 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s565 :=
  closeAt C s565 [s412, s519, s521, s523, s563, s564] 49 (by decide) (by decide +kernel) (closedCons (w412 C) (closedCons (w519 C) (closedCons (w521 C) (closedCons (w523 C) (closedCons (w563 C) (closedCons (w564 C) closedNil))))))

def s566 : WindowState := (6349564919068949100631199326864602909450028117054612320063905, 8193, 12696478331079795332040963650863365457173119558546928194027520, 8192, 2, [398581], [(8191, 4096), (6121, 4096), (6143, 4096), (2971, 2048), (761, 512), (283, 256), (191, 128)])
theorem w566 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s566 :=
  closeAt C s566 [s411, s565] 27 (by decide) (by decide +kernel) (closedCons (w411 C) (closedCons (w565 C) closedNil))

def s567 : WindowState := (20615987731897350368209279145217975520095957108985, 4097, 41204893870328629249378354525208348119455938641920, 4096, 2, [398581], [(2971, 2048), (3061, 2048), (761, 512), (283, 256), (191, 128)])
theorem w567 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s567 :=
  closeAt C s567 [s349, s362, s566] 23 (by decide) (by decide +kernel) (closedCons (w349 C) (closedCons (w362 C) (closedCons (w566 C) closedNil)))

def s568 : WindowState := (1480686016662891931472528138825239489885, 1025, 2955534567345991399438271778258985943040, 1024, 2, [398581], [(743, 512), (761, 512), (283, 256), (383, 256), (191, 128)])
theorem w568 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s568 :=
  closeAt C s568 [s348, s567] 36 (by decide) (by decide +kernel) (closedCons (w348 C) (closedCons (w567 C) closedNil))

def s569 : WindowState := (107097238657775293105056384405394537986384985722762531174951618895, 65537, 214187329540525722886884135636036944737501494455968485051476213760, 65536, 3, [398581], [(12241, 8192), (16381, 8192), (1151, 1024), (991, 512), (761, 512), (283, 256), (191, 128)])
theorem w569 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s569 :=
  closeAt C s569 [] 21 (by decide) (by decide +kernel) closedNil

def s570 : WindowState := (2768918494013635115464663158589670282121104457136747126853298814194843090026850367673925386574873117859523987088485, 33554433, 5537833391863951677459271691124360953044048020698507599346903410310072464994319221063827146275144026164960763576320, 33554432, 4, [], [(18771967, 16777216), (1048573, 524288), (434431, 262144), (524221, 262144), (131071, 65536), (97927, 65536), (7927, 4096), (761, 512)])
theorem w570 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s570 :=
  closeAt C s570 [] 39 (by decide) (by decide +kernel) closedNil

def s571 : WindowState := (350189481446010070125530890374450805023958365506164089441568086816965, 65537, 700358351491951566787443868262903957339220044274814329250705456496640, 65536, 3, [398581], [(12241, 8192), (8191, 4096), (7927, 4096), (4583, 4096), (1697, 1024), (761, 512)])
theorem w571 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s571 :=
  closeAt C s571 [s570] 40 (by decide) (by decide +kernel) (closedCons (w570 C) closedNil)

def s572 : WindowState := (98692290516085693815483354965508787535851492495487491327834897522236571182686181905, 262145, 197383407771969871479436256328550938306322620160325394958653968003204486532043898880, 262144, 3, [398581], [(131071, 65536), (97927, 65536), (16381, 8192), (7927, 4096), (6143, 4096), (1697, 1024), (761, 512), (191, 128)])
theorem w572 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s572 :=
  closeAt C s572 [] 32 (by decide) (by decide +kernel) closedNil

def s573 : WindowState := (2217188652019693115408760392139390429250120336298831764541510473583208097739394113844162608077196585, 1048577, 4434370440431154926148071481919017745370216366217069554738764446884381311969724592092415557747343360, 1048576, 3, [], [(1048447, 524288), (290701, 262144), (131071, 65536), (97927, 65536), (49141, 32768), (7927, 4096), (1697, 1024)])
theorem w573 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s573 :=
  closeAt C s573 [] 35 (by decide) (by decide +kernel) closedNil

def s574 : WindowState := (3998758816796119877118801654323805525196878719911887504123394490089540194012038905146574938858033395, 1048577, 7997492997890517966578558458876643351902154089793723341135861928463232139063312144185276908794019840, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (97927, 65536), (49141, 32768), (7927, 4096), (1697, 1024), (761, 512), (191, 128)])
theorem w574 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s574 :=
  closeAt C s574 [] 30 (by decide) (by decide +kernel) closedNil

def s575 : WindowState := (3813982792450281108266609236636478072040721867592627480572117131423467465701212274103101958285, 524289, 7627934812113254988877424973748477131819750802895063313713090137482480904215862059143874478080, 524288, 3, [], [(524287, 262144), (131071, 65536), (97927, 65536), (49141, 32768), (8191, 4096), (7927, 4096), (1697, 1024), (761, 512), (191, 128)])
theorem w575 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s575 :=
  closeAt C s575 [s574] 34 (by decide) (by decide +kernel) (closedCons (w574 C) closedNil)

def s576 : WindowState := (7274608739965479037753385524791722991492678375761038287373360642975064164667848476317555, 262145, 14549131035067090966944551417824701560630323034086348178316288256611787613326763265884160, 262144, 3, [398581], [(131071, 65536), (97927, 65536), (49141, 32768), (8191, 4096), (7927, 4096), (1697, 1024), (761, 512), (191, 128)])
theorem w576 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s576 :=
  closeAt C s576 [s573, s575] 34 (by decide) (by decide +kernel) (closedCons (w573 C) (closedCons (w575 C) closedNil))

def s577 : WindowState := (297628131017026701916818028749714724508615431281002152668442750403915900812383350254023003236640661131504382531537762704039811512937126939471310217075905, 268435457, 595255885375844191285774413414370261037955586315294424052475812093731055498817261523439772200710964805486028848099703559471351505497532863384893584834560, 268435456, 4, [], [(201281407, 134217728), (200555743, 134217728), (1048573, 524288), (434431, 262144), (524221, 262144), (131071, 65536), (7927, 4096), (761, 512), (191, 128)])
theorem w577 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s577 :=
  closeAt C s577 [] 28 (by decide) (by decide +kernel) closedNil

def s578 : WindowState := (1176386652634054803009533477907519340159487137114871023728434310148580341141448419649439038296166027989792046348947999709334540215, 4194305, 2352771417691505565474502064074979093760142145092326032683496665546586464937207687446836223378909632532592140998420857202105384960, 4194304, 3, [], [(1572511, 1048576), (783421, 524288), (1048573, 524288), (434431, 262144), (524221, 262144), (131071, 65536), (7927, 4096), (761, 512), (191, 128)])
theorem w578 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s578 :=
  closeAt C s578 [s577] 44 (by decide) (by decide +kernel) (closedCons (w577 C) closedNil)

def s579 : WindowState := (910673117419992642019928103265965791691545385014226516612915373433823897299820049365299249091242739001378662305, 524289, 1821339553550145739975766883305575999457736750867957086146754485435202727898027215151849705257995847821804175360, 524288, 3, [], [(524287, 262144), (434431, 262144), (391711, 262144), (524221, 262144), (131071, 65536), (49141, 32768), (7927, 4096), (761, 512), (191, 128)])
theorem w579 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s579 :=
  closeAt C s579 [s578] 51 (by decide) (by decide +kernel) (closedCons (w578 C) closedNil)

def s580 : WindowState := (477401130685732510000685073558372425401590290880174611202630154921438222975007505881380638491932385617065544863629255, 2097153, 954801064256664924153008373702074661401683673232696594096059109899422816326778231726803683901086974928560208341893120, 2097152, 3, [], [(783421, 524288), (524287, 262144), (290701, 262144), (524221, 262144), (131071, 65536), (49141, 32768), (7927, 4096), (1697, 1024)])
theorem w580 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s580 :=
  closeAt C s580 [] 31 (by decide) (by decide +kernel) closedNil

def s581 : WindowState := (19471187429831320024759031046480371144047478445669748961386736359643786118897285038611115, 262145, 38941894390404229102276879556703579930764798945249988703076126822941639519895275847024640, 262144, 3, [398581], [(262111, 131072), (131071, 65536), (49141, 32768), (12241, 8192), (7927, 4096), (1697, 1024), (761, 512), (191, 128)])
theorem w581 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s581 :=
  closeAt C s581 [s579, s580] 41 (by decide) (by decide +kernel) (closedCons (w579 C) (closedCons (w580 C) closedNil))

def s582 : WindowState := (74286036945535746400414446728601131368189348961584019600042487189182392646234934965, 262145, 148569673995865237388127516316321190677133435116476882794668412064085732510893342720, 262144, 3, [398581], [(131071, 65536), (49141, 32768), (12241, 8192), (8191, 4096), (7927, 4096), (1697, 1024), (761, 512), (191, 128)])
theorem w582 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s582 :=
  closeAt C s582 [] 23 (by decide) (by decide +kernel) closedNil

def s583 : WindowState := (566761808069944887888353996907028491185611988628941715559067125368558969155915, 131073, 1133496658293649577240963106661386037270610314304175436360690399658857212149760, 131072, 3, [398581], [(49141, 32768), (12241, 8192), (8191, 4096), (7927, 4096), (1697, 1024), (761, 512), (191, 128)])
theorem w583 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s583 :=
  closeAt C s583 [] 17 (by decide) (by decide +kernel) closedNil

def s584 : WindowState := (566761808069944887888353996907028491185611988628941715559067125368558969155915, 65537, 1133496658293649577240963106661386037270610314304175436360690399658857212149760, 65536, 3, [398581], [(49141, 32768), (12241, 8192), (8191, 4096), (7927, 4096), (1697, 1024), (761, 512), (191, 128)])
theorem w584 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s584 :=
  closeAt C s584 [s576, s581, s582, s583] 37 (by decide) (by decide +kernel) (closedCons (w576 C) (closedCons (w581 C) (closedCons (w582 C) (closedCons (w583 C) closedNil))))

def s585 : WindowState := (11533379623327667078170041246759904991465619108869207292465906785953866815, 65537, 23065741286346700932826566005888772074205573934804758381032322649848545280, 65536, 3, [398581], [(24571, 16384), (12241, 8192), (8191, 4096), (7927, 4096), (1697, 1024), (761, 512), (191, 128)])
theorem w585 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s585 :=
  closeAt C s585 [] 18 (by decide) (by decide +kernel) closedNil

def s586 : WindowState := (38345716517423023119438630694100038555129821907378727093401511165, 8193, 76678663523796970988035195236082550364696051672746415134311710720, 8192, 2, [398581], [(8191, 4096), (7927, 4096), (6121, 4096), (6143, 4096), (1697, 1024), (761, 512), (191, 128)])
theorem w586 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s586 :=
  closeAt C s586 [s572, s584, s585] 40 (by decide) (by decide +kernel) (closedCons (w572 C) (closedCons (w584 C) (closedCons (w585 C) closedNil)))

def s587 : WindowState := (15706093493451745220703447089949362599106034720115, 4097, 31388923190586815821195354860387516871617848279040, 4096, 2, [398581], [(3061, 2048), (1697, 1024), (991, 512), (761, 512), (191, 128)])
theorem w587 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s587 :=
  closeAt C s587 [s571, s586] 24 (by decide) (by decide +kernel) (closedCons (w571 C) (closedCons (w586 C) closedNil))

def s588 : WindowState := (1974912304862618982623520034422358458245, 1025, 3940712756461321865917695704345314590720, 1024, 2, [398581], [(991, 512), (761, 512), (283, 256), (383, 256), (191, 128)])
theorem w588 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s588 :=
  closeAt C s588 [s569, s587] 29 (by decide) (by decide +kernel) (closedCons (w569 C) (closedCons (w587 C) closedNil))

def s589 : WindowState := (1992847936289221980447547966117415195, 1025, 3972492698045687364836386798735196160, 1024, 2, [398581], [(761, 512), (283, 256), (383, 256), (191, 128), (31, 16)])
theorem w589 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s589 :=
  closeAt C s589 [] 22 (by decide) (by decide +kernel) closedNil

def s590 : WindowState := (4536839466453458257831278586287274174347205, 2049, 9055757914348117647878864728585532929474560, 2048, 2, [398581], [(1531, 1024), (1523, 1024), (743, 512), (283, 256), (191, 128)])
theorem w590 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s590 :=
  closeAt C s590 [] 21 (by decide) (by decide +kernel) closedNil

def s591 : WindowState := (1945710928597755494707658526708593285, 1025, 3878654287855631757793007583017041920, 1024, 2, [398581], [(743, 512), (283, 256), (383, 256), (191, 128), (127, 64)])
theorem w591 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s591 :=
  closeAt C s591 [s590] 31 (by decide) (by decide +kernel) (closedCons (w590 C) closedNil)

def s592 : WindowState := (6051154658486375684402149500687333387319085, 2049, 12074343885797490197171819638114043905966080, 2048, 2, [398581], [(1531, 1024), (1523, 1024), (991, 512), (283, 256), (191, 128)])
theorem w592 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s592 :=
  closeAt C s592 [] 17 (by decide) (by decide +kernel) closedNil

def s593 : WindowState := (2595154145680182631568357469674584045, 1025, 5171539050474175677057343444022722560, 1024, 2, [398581], [(991, 512), (283, 256), (383, 256), (191, 128), (127, 64)])
theorem w593 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s593 :=
  closeAt C s593 [s592] 25 (by decide) (by decide +kernel) (closedCons (w592 C) closedNil)

def s594 : WindowState := (2618722649525915874438302189378995, 1025, 5213245010558644835743289762119680, 1024, 2, [398581], [(283, 256), (383, 256), (191, 128), (127, 64), (31, 16)])
theorem w594 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s594 :=
  closeAt C s594 [] 23 (by decide) (by decide +kernel) closedNil

def s595 : WindowState := (24160409723550506734431558455, 257, 47803376343884287299582689280, 256, 2, [617, 257, 398581], [(191, 128), (127, 64), (71, 64), (31, 16)])
theorem w595 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s595 :=
  closeAt C s595 [s345, s568, s588, s589, s591, s593, s594] 30 (by decide) (by decide +kernel) (closedCons (w345 C) (closedCons (w568 C) (closedCons (w588 C) (closedCons (w589 C) (closedCons (w591 C) (closedCons (w593 C) (closedCons (w594 C) closedNil)))))))

def s596 : WindowState := (126494291746337731593882505, 257, 248975918457730663018659840, 256, 2, [617, 257, 398581], [(127, 64), (71, 64), (31, 16)])
theorem w596 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s596 :=
  closeAt C s596 [] 23 (by decide) (by decide +kernel) closedNil

def s597 : WindowState := (996018045246753792077815, 3, 1945124362951020804833280, 2, 1, [71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581], [(71, 64), (31, 16)])
theorem w597 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ClosedAt P s597 :=
  closeAt C s597 [s317, s595, s596] 29 (by decide) (by decide +kernel) (closedCons (w317 C) (closedCons (w595 C) (closedCons (w596 C) closedNil)))

theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  exact w597 C

theorem step_from_certificate
    (root_false : ∀ {m : ℕ} {P : Finset ℕ} (_C : Ctx P m), ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False) :
    ∀ n : ℕ, (¬ 47 ∣ n) → (¬ 53 ∣ n) → (¬ 61 ∣ n) → (71 ∣ n) →  Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    31 ∣ n → ¬ 23 ∣ n →
    padicValNat 2 n ≤ 63 := by
  intro n absent47 absent53 absent61 present71 h hS he hcls _ _ _ cTarget cForbidden
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have hTargetP : 31 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, cTarget, h.2.ne'⟩⟩, by decide⟩
  have hForbiddenP : 23 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun hq => cForbidden (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
  generalize hOrigSet : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P hTargetP hForbiddenP
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 13) (by norm_num)) E
  have hqm : 257 ∣ 2 ^ m + 1 := dvd257 hcls
  have hK398581 : 398581 ∣ 1 + 3 ^ 13 := by norm_num
  have h398581P := S7 398581 (by norm_num) (by norm_num) (hn3 (by norm_num)) hK398581
  have h257P := S2 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h17P := S1 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) 398581 h398581P (by norm_num)
  have h19P := S1 19 (by norm_num) (by norm_num) (hn3 (by norm_num)) 398581 h398581P (by norm_num)
  have h617P := S1 617 (by norm_num) (by norm_num) (hn3 (by norm_num)) 398581 h398581P (by norm_num)
  have h43P := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 257 h257P (by norm_num)
  have h5P := S1 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) 19 h19P (by norm_num)
  have h103P := S1 103 (by norm_num) (by norm_num) (hn3 (by norm_num)) 617 h617P (by norm_num)
  have h11P := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 h43P (by norm_num)
  have h13P := S1 13 (by norm_num) (by norm_num) (hn3 (by norm_num)) 103 h103P (by norm_num)
  have h7P := S1 7 (by norm_num) (by norm_num) (hn3 (by norm_num)) 13 h13P (by norm_num)
  have hled : ¬ 3 ^ 14 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 13 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) := by
      have e8 : (3 : ℕ) ^ 13 * 3 = 3 ^ 14 := by norm_num
      rw [e8]
      exact Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 13 * 3 ∣ 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 13 : ℕ) = 1594324 := by norm_num
  have e2 : (3 ^ 13 : ℕ) = 1594323 := by norm_num
  have hEqSet : P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := hOrigSet.symm
  have hAbsent47 : 47 ∉ P := fun hp => absent47 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hEqSet ▸ hp)).1))
  have hAbsent53 : 53 ∉ P := fun hp => absent53 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hEqSet ▸ hp)).1))
  have hAbsent61 : 61 ∉ P := fun hp => absent61 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hEqSet ▸ hp)).1))
  have h71P : 71 ∈ P := by
    rw [hEqSet]
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, present71, hn0⟩⟩, by decide⟩
  have C : Ctx P m :=
    { hP := hP
      hz := h3P
      forbidden23 := hForbiddenP
      forbidden47 := hAbsent47
      forbidden53 := hAbsent53
      forbidden61 := hAbsent61
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc398581 := S8 398581 (by norm_num) (by norm_num) (hn3 (by norm_num)) hK398581
      hc257 := S4 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num : 1 ≤ 3) (by decide +kernel))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_low_even_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H4 := by
  refine ⟨63, ?_⟩
  intro n hu ho h13 h8 h262 hs hc h31 h23 h47 h53 h61 h71
  exact OMA.P_Erdos1052_low_even_H2.step_from_certificate OMA.P_Erdos1052_low_even_H2.root_false n
    h47 h53 h61 h71 hu ho h13 h8 h262 hs hc h31 h23
