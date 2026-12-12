import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1

There is no unitary perfect number `n = 2 ^ a * 5 ^ 4 * (simple odd primes)` with `a ≥ 64` and `a = 2 mod 4`. Of the
hypotheses of the step only `a = 2 mod 4` and `128 ≤ a` are used; the sieve conditions are not needed.

Credit: @aroth01. The base lemmas (`facts`, `path_bound`, `tail_bound`, `exists_child`, `kernel_balance_one`, ...)
are those of reductions `...R1.H2.R1.H1.R1` and `...R1.H2.R1.H1.R1.H2.R1`.

Setting. `P` is the set of simple odd primes (5 is not one of them). `313 ∣ 1 + 5 ^ 4` is a simple prime that
divides no `p + 1` ("closed"); `157 ∣ 313 + 1` and `79 ∣ 157 + 1` are simple primes too. Every simple prime `p` has
`p + 1 = 2 ^ i * 5 ^ j * d` with `d` a product of distinct simple primes, each dividing only this `p + 1`. Ledger:
`5 ∣ 2 ^ a + 1` because `a = 2 mod 4`, so `5 ^ 4` does not divide the product of the `p + 1`. Balance: the product of
the `1 + 1 / p` times `(1 + 1 / 2 ^ a) * (626 / 625)` is `2`.

Proof. A search over lists `X` of known simple primes, window by window: at the start of the window of `N` every
simple prime below `N` is in `X` (`Inv`); inside it every simple prime below `2 * N - 1` is in `X` or among the
candidates still to be decided (`Win`).
* `cand_mem`: a simple prime `p` of the window `[N, 2 * N - 1)` outside `X` has all the odd prime factors of `p + 1`
  below `N`, hence in `X` and open (dividing no `x + 1` with `x` in `X`), so `p` is one of the finitely many
  candidates `2 ^ i * 5 ^ j * d - 1` listed by `genZ`.
* A candidate is skipped (`dead`) when it has a prime factor up to 47 or fails Fermat's test to the base 3 (a
  prime passes: `not_comp`), or is 5, or is a known member.
* `up_kill`: the weight of `X` alone is at least `2`.
* `low_kill`: the unknown simple primes are at least `N` and lie on disjoint paths (`path_bound`) that start at a
  parent of an open member of `X`, at a prime `q` with `5 ∣ q + 1` (the ledger bounds their number) or at a
  Mersenne prime (`tail_bound`); so their weight is at most
  `((N + 1) / (N - 1)) ^ (opens + ledger) * (N + 1) / (N - 3)`, which is too small.
* `search` runs this as a program: it splits on the first live candidate `y` of the window (`incl_win`: `y` is a
  simple prime and joins `X`; `excl_win`: it is not), and when no candidate is left it moves to the window of
  `2 * N - 1` (`adv_inv`). `sound` proves that `search ... = true` refutes the state.
The functions that the kernel evaluates are written with its own arithmetic on numerals (`Nat.mul`, `Nat.beq`,
`Nat.gcd`, ...), and the powers of two needed for the candidates are carried along instead of being recomputed
(`PN` for the window, one for each open member); Section 2 restates them in the usual notation.
The kernel evaluates the search (`decide +kernel`). To keep each evaluation small the search is cut into 203
pieces (Section 8): a piece stops at the window starts (`holes`) where other pieces begin. The cut was computed by
a script; nothing about it is trusted. All the pieces are steps of one theorem (`root_false`), because Lean reuses
memory between the steps of one proof but not between declarations.
-/

namespace OMA.P_Erdos1052_z5_e4_a2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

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

/-- The same for `w`, `5 * w`, `5 ^ 2 * w`, ... as long as the ledger allows the power of `5`. -/
def genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 5 4)) 0)))
      (genZ N OQ S k (Nat.mul 5 w) (stepP N (Nat.mul 5 w) 4 pw) (gen N OQ w pw acc))
      acc

/-- The numbers known not to be simple primes of `n`. -/
def isBad (v : ℕ) : Bool := Nat.beq v 5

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
def isClosed (y : ℕ) : Bool := Nat.beq y 313

/-- The new member `y` of the window of `N` joins the open members, with its power of two, unless it is closed. -/
def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

/-- The candidates that remain possible once `y` is a member: not `y`, sharing no member with `y + 1` (`D` is
`gcd (y + 1) Pi`), and within the ledger. -/
def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 5 4)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

/-- The members that are at least `N`. -/
def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

/-- The weight of the known members alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 625) Pi) (Nat.mul 626 S)

/-- `ledgerGo S k r`: the first `t ≥ r` with `5 ^ (4)` dividing `5 ^ (t + 1) * S`, at most `r + k`. -/
def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 5 (Nat.succ r)) S) (Nat.pow 5 4)) 0) r (ledgerGo S k (Nat.succ r))

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 3 0

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
def lowOkA (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 64) 1) 626) S)
        (Nat.pow (Nat.succ N) (Nat.succ (Nat.add (List.length OQ) (ledgerLeftA S)))))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 64)) 625) Pi)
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
            (genZ (advN N) OQ S 4 1 (Nat.mul 2 (advP PN (advN N))) []))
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
    cond (Nat.ble w N && !(Nat.beq (w * S % 5 ^ 4) 0))
      (genZ N OQ S k (5 * w) (stepP N (5 * w) 4 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl
theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 5 ^ 4) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (2 * 625 * Pi) (626 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (5 ^ (r + 1) * S % 5 ^ 4) 0) r (ledgerGo S k (r + 1)) := rfl
theorem lowOkA_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : lowOkA OQ S Pi N =
    (Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * 626 * S * (N + 1) ^ (OQ.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 625 * Pi * (N - 1) ^ (OQ.length + ledgerLeftA S) * (N - 3))) := rfl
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
  hz : 5 ∉ P
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc313 : ∀ p ∈ P, ¬ 313 ∣ p + 1
  led : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1)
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
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 5 ^ 4 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 5 ^ 4) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 5 ^ 4 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 5 ^ 4) 0))) = true := by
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
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 5 ^ 4 ∣ (a + 1) * S2 :=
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

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 313 := by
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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 4 ∣ 5 ^ a * s) :
    5 ^ 4 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 5 ^ 4 ∣ 5 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by
    have h0 : ledgerGo S 0 r = r := rfl
    rw [h0]
    omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (5 ^ (r + 1) * S % 5 ^ 4) 0
    · rw [cond_false]
      exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]
      by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 5 ^ 4 ∣ 5 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 3 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 5 (by omega)) S)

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
    cases (Nat.ble w N && !(Nat.beq (w * S % 5 ^ 4) 0))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 5 ^ 4) 0))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N OQ S k _ _ _ v h with h | h
      · exact gen_bounds N OQ w pw acc v h
      · exact Or.inr h

theorem mem_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 5 ^ j * w * d ≤ N →
    ¬ 5 ^ 4 ∣ 5 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (5 ^ j * w * d) → N < T → T < 2 * N → T - 1 ∈ genZ N OQ S k w pw acc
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
    have hzj : 0 < 5 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 5 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 5 ^ 4) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 5 ^ j * w * S = 5 ^ j * (w * S) := by ring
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
    · have hZw : 5 * w ≤ N := by
        have h3 : 5 * w ≤ 5 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 5)
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 5) (pc := 4) (k := 2) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 5 ^ j * (5 * w) = 5 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N OQ S hOQ k (5 * w) (stepP N (5 * w) 4 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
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
    p ∈ genZ N OQ S 4 1 (2 * PN) [] := by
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
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr fun e => C.hc313 p hp (e ▸ hcp), fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (5 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 5 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * 1 * d) ≤ 2 ^ i * (5 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 5 ^ 4 ∣ 5 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 4 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN'
  rwa [Nat.add_sub_cancel] at hmem

theorem bad_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p : ℕ} (hp : p ∈ P) : isBad p = false := by
  unfold isBad
  simp only [Bool.or_eq_false_iff, beq_false_iff]
  exact fun e => C.hz (e ▸ hp)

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
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 625 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : (2 ^ 64 + 1) * 626 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 625 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (626 / 625) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (626 / 625) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 626 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 625 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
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
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr fun e => C.hc313 q hqP (e ▸ (hg q).1),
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
  have hledB : ¬ 5 ^ 4 ∣
      5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      ledgerLeftA (succProd X) := ledger_spec hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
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
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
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
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (626 / 625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ) *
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
    Win P X N PN fu F OQ S Pi (genZ N OQ S 4 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 4 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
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
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 4 1 (2 * PN) []) = true) :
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

-- Section 8. The pieces of the search (written by a script; each `c` step is one kernel evaluation).

def x0 : List ℕ := [79, 157, 313]
def x7 : List ℕ := [11, 13, 7, 3] ++ x0
def q7 : List (ℕ × ℕ) := [(11, 8), (13, 8)]
def x27 : List ℕ := [31, 19] ++ x7
def q27 : List (ℕ × ℕ) := [(31, 16), (19, 16), (11, 8), (13, 8)]
def x1531 : List ℕ := [131071, 8191, 607, 439] ++ x27
def q1531 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (607, 512), (439, 256), (31, 16), (13, 8)]
def x9139 : List ℕ := [8191, 1663, 607, 619] ++ x27
def q9139 : List (ℕ × ℕ) := [(8191, 4096), (1663, 1024), (607, 512), (619, 512), (11, 8)]
def x21184 : List ℕ := [607, 991] ++ x27
def q21184 : List (ℕ × ℕ) := [(607, 512), (991, 512), (11, 8), (13, 8)]
def x35536 : List ℕ := [571, 991] ++ x27
def q35536 : List (ℕ × ℕ) := [(571, 512), (991, 512), (19, 16)]
def x42308 : List ℕ := [3967, 571, 607] ++ x27
def q42308 : List (ℕ × ℕ) := [(3967, 2048), (571, 512), (607, 512)]
def x54553 : List ℕ := [571, 607] ++ x27
def q54553 : List (ℕ × ℕ) := [(571, 512), (607, 512), (31, 16)]
def x62279 : List ℕ := [607] ++ x27
def q62279 : List (ℕ × ℕ) := [(607, 512), (31, 16), (11, 8), (13, 8)]
def x70956 : List ℕ := [3967, 2557, 1213, 1279] ++ x62279
def q70956 : List (ℕ × ℕ) := [(3967, 2048), (2557, 2048), (1213, 1024), (11, 8), (13, 8)]
def x77946 : List ℕ := [40903, 16381, 8191, 5113, 2557, 1213, 1279] ++ x62279
def q77946 : List (ℕ × ℕ) := [(40903, 32768), (16381, 8192), (1213, 1024), (31, 16), (11, 8), (13, 8)]
def x90224 : List ℕ := [1663, 1279] ++ x62279
def q90224 : List (ℕ × ℕ) := [(1663, 1024), (1279, 1024), (607, 512), (31, 16), (11, 8)]
def x90245 : List ℕ := [131071, 19423, 5113, 7933, 3967, 2557] ++ x90224
def q90245 : List (ℕ × ℕ) := [(131071, 65536), (19423, 16384), (5113, 4096), (7933, 4096), (1663, 1024), (11,
    8)]
def x100341 : List ℕ := [131071, 19423, 8191, 5113, 3967, 2557] ++ x90224
def q100341 : List (ℕ × ℕ) := [(131071, 65536), (19423, 16384), (8191, 4096), (5113, 4096), (3967, 2048),
    (1663, 1024), (11, 8)]
def x115266 : List ℕ := [127, 37, 19] ++ x7
def q115266 : List (ℕ × ℕ) := [(127, 64), (37, 32), (11, 8), (13, 8)]
def x130515 : List ℕ := [103, 43, 19] ++ x7
def q130515 : List (ℕ × ℕ) := [(103, 64), (43, 32), (19, 16)]
def x147793 : List ℕ := [199, 127, 43, 61, 31] ++ x7
def q147793 : List (ℕ × ℕ) := [(199, 128), (127, 64), (43, 32), (61, 32), (13, 8)]
def x147913 : List ℕ := [8191, 1951, 397] ++ x147793
def q147913 : List (ℕ × ℕ) := [(8191, 4096), (1951, 1024), (397, 256), (127, 64), (43, 32), (13, 8)]
def x156076 : List ℕ := [8191, 1663, 397] ++ x147793
def q156076 : List (ℕ × ℕ) := [(8191, 4096), (1663, 1024), (397, 256), (127, 64), (43, 32), (61, 32)]
def x169229 : List ℕ := [13, 7, 3] ++ x0
def q169229 : List (ℕ × ℕ) := [(13, 8), (3, 2)]
def x174810 : List ℕ := [37, 61, 31, 23, 19] ++ x169229
def q174810 : List (ℕ × ℕ) := [(37, 32), (61, 32), (23, 16), (13, 8)]
def x175574 : List ℕ := [1663, 367, 487] ++ x174810
def q175574 : List (ℕ × ℕ) := [(1663, 1024), (367, 256), (487, 256), (37, 32)]
def x179798 : List ℕ := [15583, 8191] ++ x175574
def q179798 : List (ℕ × ℕ) := [(15583, 8192), (8191, 4096), (1663, 1024), (367, 256), (37, 32)]
def x196321 : List ℕ := [733, 367] ++ x174810
def q196321 : List (ℕ × ℕ) := [(733, 512), (37, 32), (61, 32), (13, 8)]
def x196804 : List ℕ := [8191, 1951, 1279] ++ x196321
def q196804 : List (ℕ × ℕ) := [(8191, 4096), (1951, 1024), (1279, 1024), (733, 512), (37, 32), (13, 8)]
def x198616 : List ℕ := [131071, 15607] ++ x196804
def q198616 : List (ℕ × ℕ) := [(131071, 65536), (15607, 8192), (8191, 4096), (1279, 1024), (733, 512), (37,
    32), (13, 8)]
def x207046 : List ℕ := x198616
def q207046 : List (ℕ × ℕ) := [(131071, 65536), (15607, 8192), (8191, 4096), (1279, 1024), (733, 512), (37,
    32), (13, 8)]
def x211953 : List ℕ := [524287, 499423] ++ x207046
def q211953 : List (ℕ × ℕ) := [(524287, 262144), (499423, 262144), (131071, 65536), (8191, 4096), (1279,
    1024), (733, 512), (37, 32), (13, 8)]
def x237001 : List ℕ := [8191, 5113, 2557, 1279] ++ x196321
def q237001 : List (ℕ × ℕ) := [(8191, 4096), (5113, 4096), (733, 512), (37, 32), (61, 32), (13, 8)]
def x253328 : List ℕ := [127, 103, 61, 31, 23, 19] ++ x169229
def q253328 : List (ℕ × ℕ) := [(127, 64), (103, 64), (61, 32), (23, 16), (19, 16)]
def x253354 : List ℕ := [31231, 8191, 4831, 823, 457, 151, 229] ++ x253328
def q253354 : List (ℕ × ℕ) := [(31231, 16384), (8191, 4096), (4831, 4096), (823, 512), (457, 256), (127,
    64)]
def x264607 : List ℕ := [367, 487, 151] ++ x253328
def q264607 : List (ℕ × ℕ) := [(367, 256), (487, 256), (151, 128), (127, 64), (103, 64)]
def x267953 : List ℕ := [823, 733] ++ x264607
def q267953 : List (ℕ × ℕ) := [(823, 512), (733, 512), (487, 256), (151, 128), (127, 64)]
def x283387 : List ℕ := [37, 31, 23, 19] ++ x169229
def q283387 : List (ℕ × ℕ) := [(37, 32), (31, 16), (23, 16), (13, 8)]
def x283416 : List ℕ := [127, 73] ++ x283387
def q283416 : List (ℕ × ℕ) := [(127, 64), (73, 64), (31, 16), (23, 16), (13, 8)]
def x283436 : List ℕ := [3301] ++ x283416
def q283436 : List (ℕ × ℕ) := [(3301, 2048), (73, 64), (31, 16), (23, 16)]
def x289158 : List ℕ := [52813, 26407] ++ x283436
def q289158 : List (ℕ × ℕ) := [(52813, 32768), (73, 64), (31, 16), (23, 16)]
def x300689 : List ℕ := [7933, 3967] ++ x283416
def q300689 : List (ℕ × ℕ) := [(7933, 4096), (127, 64), (73, 64), (23, 16), (13, 8)]
def x304901 : List ℕ := [524287, 131071] ++ x300689
def q304901 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (7933, 4096), (127, 64), (73, 64), (23,
    16), (13, 8)]
def x321869 : List ℕ := [8191, 3967] ++ x283416
def q321869 : List (ℕ × ℕ) := [(8191, 4096), (3967, 2048), (127, 64), (73, 64), (23, 16), (13, 8)]
def x323976 : List ℕ := [524287, 81919] ++ x321869
def q323976 : List (ℕ × ℕ) := [(524287, 262144), (81919, 65536), (8191, 4096), (3967, 2048), (127, 64), (73,
    64), (23, 16), (13, 8)]
def x336132 : List ℕ := [131071, 126943] ++ x321869
def q336132 : List (ℕ × ℕ) := [(131071, 65536), (126943, 65536), (8191, 4096), (127, 64), (73, 64), (23, 16),
    (13, 8)]
def x343727 : List ℕ := [126943] ++ x321869
def q343727 : List (ℕ × ℕ) := [(126943, 65536), (8191, 4096), (127, 64), (73, 64), (23, 16), (13, 8)]
def x363120 : List ℕ := [524287, 262111, 94207] ++ x321869
def q363120 : List (ℕ × ℕ) := [(524287, 262144), (262111, 131072), (94207, 65536), (3967, 2048), (127, 64),
    (73, 64), (13, 8)]
def x374292 : List ℕ := [131071] ++ x321869
def q374292 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (3967, 2048), (127, 64), (73, 64), (23, 16),
    (13, 8)]
def x383219 : List ℕ := [262111] ++ x374292
def q383219 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (3967, 2048), (127, 64), (73, 64), (23,
    16), (13, 8)]
def x391936 : List ℕ := [1048573, 524287, 524221] ++ x383219
def q391936 : List (ℕ × ℕ) := [(1048573, 524288), (524221, 262144), (131071, 65536), (3967, 2048), (127, 64),
    (73, 64), (23, 16), (13, 8)]
def x400467 : List ℕ := [524287, 524221] ++ x383219
def q400467 : List (ℕ × ℕ) := [(524287, 262144), (524221, 262144), (131071, 65536), (3967, 2048), (127, 64),
    (73, 64), (23, 16), (13, 8)]
def x400975 : List ℕ := [4194271, 1310719] ++ x400467
def q400975 : List (ℕ × ℕ) := [(4194271, 2097152), (1310719, 1048576), (524287, 262144), (524221, 262144),
    (3967, 2048), (127, 64), (73, 64), (23, 16), (13, 8)]
def x432371 : List ℕ := [524287] ++ x383219
def q432371 : List (ℕ × ℕ) := [(524287, 262144), (262111, 131072), (131071, 65536), (3967, 2048), (127, 64),
    (73, 64), (23, 16), (13, 8)]
def x439422 : List ℕ := [524287, 149503] ++ x374292
def q439422 : List (ℕ × ℕ) := [(524287, 262144), (149503, 131072), (131071, 65536), (8191, 4096), (3967,
    2048), (127, 64), (23, 16), (13, 8)]
def x452317 : List ℕ := [149503] ++ x374292
def q452317 : List (ℕ × ℕ) := [(149503, 131072), (131071, 65536), (8191, 4096), (3967, 2048), (127, 64), (23,
    16), (13, 8)]
def x455743 : List ℕ := [1048447] ++ x452317
def q455743 : List (ℕ × ℕ) := [(1048447, 524288), (149503, 131072), (131071, 65536), (3967, 2048), (127, 64),
    (23, 16), (13, 8)]
def x471415 : List ℕ := x374292
def q471415 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (3967, 2048), (127, 64), (73, 64), (23, 16),
    (13, 8)]
def x489646 : List ℕ := x321869
def q489646 : List (ℕ × ℕ) := [(8191, 4096), (3967, 2048), (127, 64), (73, 64), (23, 16), (13, 8)]
def x501577 : List ℕ := [9343, 3967] ++ x283416
def q501577 : List (ℕ × ℕ) := [(9343, 8192), (3967, 2048), (127, 64), (23, 16), (13, 8)]
def x503620 : List ℕ := [655351, 524287, 131071, 126943, 81919] ++ x501577
def q503620 : List (ℕ × ℕ) := [(655351, 524288), (524287, 262144), (131071, 65536), (126943, 65536), (9343,
    8192), (127, 64), (23, 16), (13, 8)]
def x529831 : List ℕ := x283416
def q529831 : List (ℕ × ℕ) := [(127, 64), (73, 64), (31, 16), (23, 16), (13, 8)]
def x535017 : List ℕ := [11677, 8191, 5839] ++ x529831
def q535017 : List (ℕ × ℕ) := [(11677, 8192), (8191, 4096), (127, 64), (31, 16), (23, 16), (13, 8)]
def x537839 : List ℕ := [524287, 131071] ++ x535017
def q537839 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (11677, 8192), (8191, 4096), (127, 64),
    (31, 16), (23, 16), (13, 8)]
def x552689 : List ℕ := [8191, 4159] ++ x529831
def q552689 : List (ℕ × ℕ) := [(8191, 4096), (4159, 4096), (127, 64), (73, 64), (31, 16), (23, 16)]
def x558890 : List ℕ := x552689
def q558890 : List (ℕ × ℕ) := [(8191, 4096), (4159, 4096), (127, 64), (73, 64), (31, 16), (23, 16)]
def x559447 : List ℕ := [131071, 74167] ++ x558890
def q559447 : List (ℕ × ℕ) := [(131071, 65536), (74167, 65536), (8191, 4096), (4159, 4096), (31, 16), (23,
    16)]
def x567724 : List ℕ := [131071, 94207] ++ x558890
def q567724 : List (ℕ × ℕ) := [(131071, 65536), (94207, 65536), (8191, 4096), (4159, 4096), (127, 64), (73,
    64), (31, 16)]
def x588318 : List ℕ := [131071] ++ x558890
def q588318 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (4159, 4096), (127, 64), (73, 64), (31, 16),
    (23, 16)]
def x612570 : List ℕ := [253951, 131071, 16381, 8191, 5119] ++ x529831
def q612570 : List (ℕ × ℕ) := [(253951, 131072), (131071, 65536), (16381, 8192), (5119, 4096), (127, 64),
    (73, 64), (23, 16), (13, 8)]
def x612576 : List ℕ := [4194271] ++ x612570
def q612576 : List (ℕ × ℕ) := [(4194271, 2097152), (253951, 131072), (16381, 8192), (5119, 4096), (127, 64),
    (73, 64), (23, 16), (13, 8)]
def x635327 : List ℕ := [131071, 16381, 8191, 5119] ++ x529831
def q635327 : List (ℕ × ℕ) := [(131071, 65536), (16381, 8192), (5119, 4096), (127, 64), (73, 64), (31, 16),
    (23, 16), (13, 8)]
def x643730 : List ℕ := [524287] ++ x635327
def q643730 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (16381, 8192), (5119, 4096), (127, 64),
    (73, 64), (31, 16), (23, 16), (13, 8)]
def x655802 : List ℕ := [8191, 5119] ++ x529831
def q655802 : List (ℕ × ℕ) := [(8191, 4096), (5119, 4096), (127, 64), (73, 64), (31, 16), (23, 16), (13, 8)]
def x657042 : List ℕ := [18541] ++ x655802
def q657042 : List (ℕ × ℕ) := [(18541, 16384), (8191, 4096), (5119, 4096), (31, 16), (23, 16), (13, 8)]
def x662767 : List ℕ := [131071] ++ x657042
def q662767 : List (ℕ × ℕ) := [(131071, 65536), (18541, 16384), (8191, 4096), (5119, 4096), (31, 16), (23,
    16), (13, 8)]
def x665615 : List ℕ := [524287, 253951, 262111] ++ x662767
def q665615 : List (ℕ × ℕ) := [(524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (18541,
    16384), (5119, 4096), (23, 16), (13, 8)]
def x679250 : List ℕ := [253951] ++ x662767
def q679250 : List (ℕ × ℕ) := [(253951, 131072), (131071, 65536), (18541, 16384), (8191, 4096), (5119, 4096),
    (23, 16), (13, 8)]
def x691485 : List ℕ := [60733, 30367] ++ x655802
def q691485 : List (ℕ × ℕ) := [(60733, 32768), (8191, 4096), (5119, 4096), (127, 64), (31, 16), (23, 16)]
def x707169 : List ℕ := [8191, 7873] ++ x529831
def q707169 : List (ℕ × ℕ) := [(8191, 4096), (7873, 4096), (73, 64), (23, 16), (13, 8)]
def x712022 : List ℕ := [62983, 9343] ++ x707169
def q712022 : List (ℕ × ℕ) := [(62983, 32768), (9343, 8192), (8191, 4096), (23, 16), (13, 8)]
def x719013 : List ℕ := [9343] ++ x707169
def q719013 : List (ℕ × ℕ) := [(9343, 8192), (8191, 4096), (7873, 4096), (23, 16), (13, 8)]
def x728661 : List ℕ := [8191, 7591] ++ x529831
def q728661 : List (ℕ × ℕ) := [(8191, 4096), (7591, 4096), (127, 64), (31, 16), (23, 16)]
def x728666 : List ℕ := [10159] ++ x728661
def q728666 : List (ℕ × ℕ) := [(10159, 8192), (8191, 4096), (7591, 4096), (31, 16), (23, 16)]
def x742066 : List ℕ := [16381] ++ x728661
def q742066 : List (ℕ × ℕ) := [(16381, 8192), (7591, 4096), (127, 64), (31, 16), (23, 16)]
def x752339 : List ℕ := [8191, 4783] ++ x529831
def q752339 : List (ℕ × ℕ) := [(8191, 4096), (4783, 4096), (127, 64), (73, 64), (31, 16)]
def x761437 : List ℕ := x752339
def q761437 : List (ℕ × ℕ) := [(8191, 4096), (4783, 4096), (127, 64), (73, 64), (31, 16)]
def x773054 : List ℕ := [8191] ++ x529831
def q773054 : List (ℕ × ℕ) := [(8191, 4096), (127, 64), (73, 64), (31, 16), (23, 16), (13, 8)]
def x784296 : List ℕ := [739, 367, 127, 103] ++ x283387
def q784296 : List (ℕ × ℕ) := [(739, 512), (367, 256), (127, 64), (103, 64), (31, 16)]
def x790993 : List ℕ := [733, 367, 127, 103] ++ x283387
def q790993 : List (ℕ × ℕ) := [(733, 512), (127, 64), (103, 64), (37, 32), (31, 16)]
def x791006 : List ℕ := [5119] ++ x790993
def q791006 : List (ℕ × ℕ) := [(5119, 4096), (733, 512), (127, 64), (103, 64), (37, 32), (31, 16)]
def x795804 : List ℕ := [524287, 253951, 131071, 75181, 37591] ++ x791006
def q795804 : List (ℕ × ℕ) := [(524287, 262144), (253951, 131072), (131071, 65536), (75181, 65536), (5119,
    4096), (733, 512), (103, 64)]
def x807352 : List ℕ := [10159, 8191] ++ x790993
def q807352 : List (ℕ × ℕ) := [(10159, 8192), (8191, 4096), (733, 512), (103, 64), (37, 32), (31, 16)]
def x816944 : List ℕ := [16381, 8191] ++ x790993
def q816944 : List (ℕ × ℕ) := [(16381, 8192), (733, 512), (127, 64), (103, 64), (37, 32), (31, 16)]
def x817552 : List ℕ := [20479] ++ x816944
def q817552 : List (ℕ × ℕ) := [(20479, 16384), (16381, 8192), (733, 512), (127, 64), (103, 64), (37, 32),
    (31, 16)]
def x826869 : List ℕ := [131071, 52321, 26161] ++ x816944
def q826869 : List (ℕ × ℕ) := [(131071, 65536), (52321, 32768), (16381, 8192), (733, 512), (37, 32), (31,
    16)]
def x833216 : List ℕ := [52321, 26161] ++ x816944
def q833216 : List (ℕ × ℕ) := [(52321, 32768), (16381, 8192), (733, 512), (37, 32), (31, 16)]
def x844487 : List ℕ := [131071, 81919, 26161] ++ x816944
def q844487 : List (ℕ × ℕ) := [(131071, 65536), (81919, 65536), (26161, 16384), (16381, 8192), (733, 512),
    (37, 32), (31, 16)]
def x848224 : List ℕ := [655351, 1048573, 524287, 253951] ++ x844487
def q848224 : List (ℕ × ℕ) := [(655351, 524288), (1048573, 524288), (253951, 131072), (131071, 65536),
    (26161, 16384), (16381, 8192), (733, 512), (37, 32)]
def x861284 : List ℕ := x816944
def q861284 : List (ℕ × ℕ) := [(16381, 8192), (733, 512), (127, 64), (103, 64), (37, 32), (31, 16)]
def x865485 : List ℕ := [524287, 131071, 75181, 63487, 37591] ++ x861284
def q865485 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (75181, 65536), (63487, 32768), (16381,
    8192), (733, 512), (103, 64)]
def x873810 : List ℕ := [37591] ++ x861284
def q873810 : List (ℕ × ℕ) := [(37591, 32768), (16381, 8192), (733, 512), (103, 64), (31, 16)]
def x873814 : List ℕ := [131071, 75181, 81919] ++ x873810
def q873814 : List (ℕ × ℕ) := [(131071, 65536), (75181, 65536), (81919, 65536), (16381, 8192), (733, 512),
    (103, 64), (31, 16)]
def x878877 : List ℕ := [524287, 253951] ++ x873814
def q878877 : List (ℕ × ℕ) := [(524287, 262144), (253951, 131072), (131071, 65536), (75181, 65536), (81919,
    65536), (16381, 8192), (733, 512), (103, 64)]
def x883470 : List ℕ := [8126431, 4811581, 2405791, 4194271] ++ x878877
def q883470 : List (ℕ × ℕ) := [(8126431, 4194304), (4811581, 4194304), (4194271, 2097152), (524287, 262144),
    (81919, 65536), (16381, 8192), (733, 512), (103, 64)]
def x908959 : List ℕ := [9397, 8191] ++ x790993
def q908959 : List (ℕ × ℕ) := [(9397, 8192), (8191, 4096), (733, 512), (103, 64), (31, 16)]
def x916516 : List ℕ := [131071] ++ x908959
def q916516 : List (ℕ × ℕ) := [(131071, 65536), (9397, 8192), (8191, 4096), (733, 512), (103, 64), (31, 16)]
def x929863 : List ℕ := [253951, 210943] ++ x916516
def q929863 : List (ℕ × ℕ) := [(253951, 131072), (210943, 131072), (131071, 65536), (9397, 8192), (8191,
    4096), (733, 512)]
def x944177 : List ℕ := [13183, 8191] ++ x790993
def q944177 : List (ℕ × ℕ) := [(13183, 8192), (8191, 4096), (733, 512), (127, 64), (37, 32), (31, 16)]
def x946874 : List ℕ := [39679] ++ x944177
def q946874 : List (ℕ × ℕ) := [(39679, 32768), (13183, 8192), (8191, 4096), (733, 512), (127, 64), (37, 32)]
def x957895 : List ℕ := [37591] ++ x944177
def q957895 : List (ℕ × ℕ) := [(37591, 32768), (13183, 8192), (8191, 4096), (733, 512), (31, 16)]
def x967693 : List ℕ := [524287, 131071, 75181] ++ x957895
def q967693 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (75181, 65536), (13183, 8192), (8191,
    4096), (733, 512), (31, 16)]
def x972034 : List ℕ := [1048447] ++ x967693
def q972034 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (131071, 65536), (75181, 65536), (13183,
    8192), (733, 512), (31, 16)]
def x998718 : List ℕ := [8191] ++ x790993
def q998718 : List (ℕ × ℕ) := [(8191, 4096), (733, 512), (127, 64), (103, 64), (37, 32), (31, 16)]
def x999561 : List ℕ := [131071, 52321, 26161, 20479] ++ x998718
def q999561 : List (ℕ × ℕ) := [(131071, 65536), (52321, 32768), (20479, 16384), (8191, 4096), (733, 512),
    (37, 32), (31, 16)]
def x1016484 : List ℕ := x790993
def q1016484 : List (ℕ × ℕ) := [(733, 512), (127, 64), (103, 64), (37, 32), (31, 16)]
def x1023176 : List ℕ := [823, 367, 127, 103] ++ x283387
def q1023176 : List (ℕ × ℕ) := [(823, 512), (367, 256), (127, 64), (37, 32), (31, 16)]
def x1024077 : List ℕ := [3967] ++ x1023176
def q1024077 : List (ℕ × ℕ) := [(3967, 2048), (823, 512), (367, 256), (127, 64), (37, 32)]
def x1025969 : List ℕ := [7933] ++ x1024077
def q1025969 : List (ℕ × ℕ) := [(7933, 4096), (823, 512), (367, 256), (127, 64), (37, 32)]
def x1039748 : List ℕ := [8191] ++ x1024077
def q1039748 : List (ℕ × ℕ) := [(8191, 4096), (3967, 2048), (823, 512), (367, 256), (127, 64), (37, 32)]
def x1047735 : List ℕ := [126943, 81919] ++ x1039748
def q1047735 : List (ℕ × ℕ) := [(126943, 65536), (81919, 65536), (8191, 4096), (823, 512), (367, 256), (127,
    64), (37, 32)]
def x1052782 : List ℕ := [1048447, 655351, 524287] ++ x1047735
def q1052782 : List (ℕ × ℕ) := [(1048447, 524288), (655351, 524288), (524287, 262144), (126943, 65536), (823,
    512), (367, 256), (127, 64), (37, 32)]
def x1065783 : List ℕ := [524287, 131071, 81919] ++ x1039748
def q1065783 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (81919, 65536), (8191, 4096), (3967,
    2048), (823, 512), (367, 256), (127, 64), (37, 32)]
def x1065790 : List ℕ := [655351, 1048573] ++ x1065783
def q1065790 : List (ℕ × ℕ) := [(655351, 524288), (1048573, 524288), (131071, 65536), (8191, 4096), (3967,
    2048), (823, 512), (367, 256), (127, 64), (37, 32)]
def x1073810 : List ℕ := [1685503, 2096893, 1048447, 1048573] ++ x1065783
def q1073810 : List (ℕ × ℕ) := [(1685503, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536),
    (81919, 65536), (3967, 2048), (367, 256), (127, 64), (37, 32)]
def x1083250 : List ℕ := [1048447, 655351] ++ x1065783
def q1083250 : List (ℕ × ℕ) := [(1048447, 524288), (655351, 524288), (524287, 262144), (131071, 65536),
    (3967, 2048), (823, 512), (367, 256), (127, 64), (37, 32)]
def x1094244 : List ℕ := [655351] ++ x1065783
def q1094244 : List (ℕ × ℕ) := [(655351, 524288), (524287, 262144), (131071, 65536), (8191, 4096), (3967,
    2048), (823, 512), (367, 256), (127, 64), (37, 32)]
def x1106226 : List ℕ := [131071, 81919] ++ x1039748
def q1106226 : List (ℕ × ℕ) := [(131071, 65536), (81919, 65536), (8191, 4096), (3967, 2048), (823, 512),
    (367, 256), (127, 64), (37, 32)]
def x1112870 : List ℕ := [262111, 81919] ++ x1039748
def q1112870 : List (ℕ × ℕ) := [(262111, 131072), (81919, 65536), (3967, 2048), (823, 512), (367, 256), (127,
    64), (37, 32)]
def x1127317 : List ℕ := [131071, 126943] ++ x1039748
def q1127317 : List (ℕ × ℕ) := [(131071, 65536), (126943, 65536), (8191, 4096), (823, 512), (367, 256), (127,
    64), (37, 32)]
def x1131975 : List ℕ := [262111] ++ x1127317
def q1131975 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (126943, 65536), (823, 512), (367, 256),
    (127, 64), (37, 32)]
def x1132529 : List ℕ := [524287, 524221] ++ x1131975
def q1132529 : List (ℕ × ℕ) := [(524287, 262144), (524221, 262144), (131071, 65536), (126943, 65536), (823,
    512), (367, 256), (127, 64), (37, 32)]
def x1133893 : List ℕ := [1685503, 1048573] ++ x1132529
def q1133893 : List (ℕ × ℕ) := [(1685503, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536),
    (126943, 65536), (367, 256), (127, 64), (37, 32)]
def x1134467 : List ℕ := [67420117, 33710059] ++ x1133893
def q1134467 : List (ℕ × ℕ) := [(67420117, 67108864), (1048573, 524288), (524221, 262144), (131071, 65536),
    (126943, 65536), (367, 256), (127, 64), (37, 32)]
def x1166783 : List ℕ := [524287, 372871] ++ x1127317
def q1166783 : List (ℕ × ℕ) := [(524287, 262144), (372871, 262144), (131071, 65536), (126943, 65536), (8191,
    4096), (823, 512), (37, 32)]
def x1167803 : List ℕ := [1048447, 745741, 1048573] ++ x1166783
def q1167803 : List (ℕ × ℕ) := [(1048447, 524288), (745741, 524288), (1048573, 524288), (131071, 65536),
    (126943, 65536), (823, 512), (37, 32)]
def x1186314 : List ℕ := [974431, 1048447, 745741] ++ x1166783
def q1186314 : List (ℕ × ℕ) := [(974431, 524288), (1048447, 524288), (745741, 524288), (524287, 262144),
    (131071, 65536), (126943, 65536)]
def x1209315 : List ℕ := [131071] ++ x1039748
def q1209315 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (3967, 2048), (823, 512), (367, 256), (127,
    64), (37, 32)]
def x1221330 : List ℕ := [11743] ++ x1024077
def q1221330 : List (ℕ × ℕ) := [(11743, 8192), (3967, 2048), (823, 512), (127, 64), (37, 32)]
def x1230800 : List ℕ := [16381, 8191, 5119] ++ x1023176
def q1230800 : List (ℕ × ℕ) := [(16381, 8192), (5119, 4096), (823, 512), (367, 256), (127, 64), (37, 32),
    (31, 16)]
def x1236217 : List ℕ := [524287, 372871, 253951, 131071] ++ x1230800
def q1236217 : List (ℕ × ℕ) := [(524287, 262144), (372871, 262144), (253951, 131072), (131071, 65536),
    (16381, 8192), (5119, 4096), (823, 512), (37, 32)]
def x1250420 : List ℕ := [8191, 7873] ++ x1023176
def q1250420 : List (ℕ × ℕ) := [(8191, 4096), (7873, 4096), (823, 512), (367, 256), (37, 32)]
def x1259602 : List ℕ := [8191] ++ x1023176
def q1259602 : List (ℕ × ℕ) := [(8191, 4096), (823, 512), (367, 256), (127, 64), (37, 32), (31, 16)]
def x1263597 : List ℕ := [131071, 81919, 9397, 11743, 16381] ++ x1259602
def q1263597 : List (ℕ × ℕ) := [(131071, 65536), (81919, 65536), (9397, 8192), (11743, 8192), (16381, 8192),
    (823, 512), (31, 16)]
def x1276056 : List ℕ := [63487, 18793, 9397, 11743] ++ x1259602
def q1276056 : List (ℕ × ℕ) := [(63487, 32768), (18793, 16384), (11743, 8192), (8191, 4096), (823, 512)]
def x1282391 : List ℕ := [18793, 9397, 11743] ++ x1259602
def q1282391 : List (ℕ × ℕ) := [(18793, 16384), (11743, 8192), (8191, 4096), (823, 512), (31, 16)]
def x1285620 : List ℕ := [131071, 81919] ++ x1282391
def q1285620 : List (ℕ × ℕ) := [(131071, 65536), (81919, 65536), (18793, 16384), (11743, 8192), (8191, 4096),
    (823, 512), (31, 16)]
def x1287364 : List ℕ := [524287, 150343] ++ x1285620
def q1287364 : List (ℕ × ℕ) := [(524287, 262144), (150343, 131072), (131071, 65536), (81919, 65536), (11743,
    8192), (8191, 4096), (823, 512), (31, 16)]
def x1316437 : List ℕ := [13183, 8191, 2539, 991, 367, 127, 103] ++ x283387
def q1316437 : List (ℕ × ℕ) := [(13183, 8192), (8191, 4096), (2539, 2048), (991, 512), (367, 256), (37, 32)]
def x1323600 : List ℕ := [991, 367, 127, 103] ++ x283387
def q1323600 : List (ℕ × ℕ) := [(991, 512), (367, 256), (127, 64), (103, 64), (37, 32)]
def x1334962 : List ℕ := [8191, 7927] ++ x1323600
def q1334962 : List (ℕ × ℕ) := [(8191, 4096), (7927, 4096), (367, 256), (127, 64), (103, 64), (37, 32)]
def x1343692 : List ℕ := [1279, 367, 127, 103] ++ x283387
def q1343692 : List (ℕ × ℕ) := [(1279, 1024), (367, 256), (127, 64), (103, 64), (37, 32), (31, 16)]
def x1347078 : List ℕ := [8191, 3967, 2557] ++ x1343692
def q1347078 : List (ℕ × ℕ) := [(8191, 4096), (3967, 2048), (2557, 2048), (367, 256), (127, 64), (103, 64),
    (37, 32)]
def x1357483 : List ℕ := [2557] ++ x1343692
def q1357483 : List (ℕ × ℕ) := [(2557, 2048), (367, 256), (127, 64), (103, 64), (37, 32), (31, 16)]
def x1360167 : List ℕ := [8191, 5113] ++ x1357483
def q1360167 : List (ℕ × ℕ) := [(8191, 4096), (5113, 4096), (367, 256), (127, 64), (103, 64), (37, 32), (31,
    16)]
def x1362891 : List ℕ := [16381] ++ x1360167
def q1362891 : List (ℕ × ℕ) := [(16381, 8192), (5113, 4096), (367, 256), (127, 64), (103, 64), (37, 32), (31,
    16)]
def x1372412 : List ℕ := [11743] ++ x1360167
def q1372412 : List (ℕ × ℕ) := [(11743, 8192), (8191, 4096), (5113, 4096), (127, 64), (103, 64), (37, 32),
    (31, 16)]
def x1372801 : List ℕ := [131071, 40903] ++ x1372412
def q1372801 : List (ℕ × ℕ) := [(131071, 65536), (40903, 32768), (11743, 8192), (8191, 4096), (127, 64),
    (103, 64), (37, 32), (31, 16)]
def x1372807 : List ℕ := [262111] ++ x1372801
def q1372807 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (40903, 32768), (11743, 8192), (127, 64),
    (103, 64), (37, 32), (31, 16)]
def x1392657 : List ℕ := [524287, 131071, 37591] ++ x1372412
def q1392657 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (37591, 32768), (11743, 8192), (8191,
    4096), (5113, 4096), (103, 64), (31, 16)]
def x1408264 : List ℕ := [131071, 9397] ++ x1360167
def q1408264 : List (ℕ × ℕ) := [(131071, 65536), (9397, 8192), (8191, 4096), (5113, 4096), (367, 256), (103,
    64), (31, 16)]
def x1417253 : List ℕ := [253951] ++ x1408264
def q1417253 : List (ℕ × ℕ) := [(253951, 131072), (131071, 65536), (9397, 8192), (8191, 4096), (5113, 4096),
    (367, 256), (103, 64)]
def x1419849 : List ℕ := [1048447, 1048573, 524287] ++ x1417253
def q1419849 : List (ℕ × ℕ) := [(1048447, 524288), (1048573, 524288), (253951, 131072), (131071, 65536),
    (9397, 8192), (5113, 4096), (367, 256), (103, 64)]
def x1433376 : List ℕ := [13183] ++ x1360167
def q1433376 : List (ℕ × ℕ) := [(13183, 8192), (8191, 4096), (5113, 4096), (367, 256), (127, 64), (37, 32),
    (31, 16)]
def x1437251 : List ℕ := [131071, 40903] ++ x1433376
def q1437251 : List (ℕ × ℕ) := [(131071, 65536), (40903, 32768), (13183, 8192), (8191, 4096), (367, 256),
    (127, 64), (37, 32), (31, 16)]
def x1446079 : List ℕ := [37591] ++ x1433376
def q1446079 : List (ℕ × ℕ) := [(37591, 32768), (13183, 8192), (8191, 4096), (5113, 4096), (367, 256), (31,
    16)]
def x1467147 : List ℕ := [8191] ++ x1357483
def q1467147 : List (ℕ × ℕ) := [(8191, 4096), (2557, 2048), (367, 256), (127, 64), (103, 64), (37, 32), (31,
    16)]
def x1476833 : List ℕ := [3967] ++ x1343692
def q1476833 : List (ℕ × ℕ) := [(3967, 2048), (1279, 1024), (367, 256), (127, 64), (103, 64), (37, 32)]
def x1482085 : List ℕ := [8191, 7933] ++ x1476833
def q1482085 : List (ℕ × ℕ) := [(8191, 4096), (7933, 4096), (1279, 1024), (367, 256), (127, 64), (103, 64),
    (37, 32)]
def x1501095 : List ℕ := [127, 103] ++ x283387
def q1501095 : List (ℕ × ℕ) := [(127, 64), (103, 64), (37, 32), (31, 16), (23, 16)]
def x1505758 : List ℕ := [524287, 131071, 8191, 7927, 2557, 1471, 1279, 991, 823] ++ x1501095
def q1505758 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (8191, 4096), (7927, 4096), (2557, 2048),
    (1471, 1024), (823, 512), (127, 64), (37, 32)]
def x1507362 : List ℕ := [1048573] ++ x1505758
def q1507362 : List (ℕ × ℕ) := [(1048573, 524288), (131071, 65536), (8191, 4096), (7927, 4096), (2557, 2048),
    (1471, 1024), (823, 512), (127, 64), (37, 32)]
def x1516984 : List ℕ := [1048447] ++ x1505758
def q1516984 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (131071, 65536), (7927, 4096), (2557,
    2048), (1471, 1024), (823, 512), (127, 64), (37, 32)]
def x1531652 : List ℕ := [131071, 8191, 7927, 2557, 1471, 1279, 991, 823] ++ x1501095
def q1531652 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (7927, 4096), (2557, 2048), (1471, 1024),
    (823, 512), (127, 64), (37, 32)]
def x1546406 : List ℕ := [8191, 127, 103, 73, 37, 61, 59, 31, 19] ++ x169229
def q1546406 : List (ℕ × ℕ) := [(8191, 4096), (127, 64), (103, 64), (73, 64), (61, 32), (59, 32)]
def x1551950 : List ℕ := [131071, 13183] ++ x1546406
def q1551950 : List (ℕ × ℕ) := [(131071, 65536), (13183, 8192), (8191, 4096), (127, 64), (73, 64), (61, 32),
    (59, 32)]
def x1564645 : List ℕ := x1546406
def q1564645 : List (ℕ × ℕ) := [(8191, 4096), (127, 64), (103, 64), (73, 64), (61, 32), (59, 32)]
def x1574172 : List ℕ := [47, 37, 61, 31, 19] ++ x169229
def q1574172 : List (ℕ × ℕ) := [(47, 32), (37, 32), (61, 32), (13, 8)]
def x1574178 : List ℕ := [103, 73] ++ x1574172
def q1574178 : List (ℕ × ℕ) := [(103, 64), (73, 64), (47, 32), (61, 32)]
def x1575872 : List ℕ := [751, 487] ++ x1574178
def q1575872 : List (ℕ × ℕ) := [(751, 512), (487, 256), (103, 64), (73, 64)]
def x1582455 : List ℕ := [524287, 131071, 9343, 8191, 5119] ++ x1575872
def q1582455 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (9343, 8192), (8191, 4096), (5119, 4096),
    (751, 512), (487, 256), (103, 64)]
def x1596769 : List ℕ := [8191, 6007] ++ x1575872
def q1596769 : List (ℕ × ℕ) := [(8191, 4096), (6007, 4096), (487, 256), (103, 64), (73, 64)]
def x1597105 : List ℕ := [15583, 16381] ++ x1596769
def q1597105 : List (ℕ × ℕ) := [(15583, 8192), (16381, 8192), (6007, 4096), (103, 64), (73, 64)]
def x1630983 : List ℕ := [751, 823] ++ x1574178
def q1630983 : List (ℕ × ℕ) := [(751, 512), (823, 512), (73, 64), (61, 32)]
def x1642166 : List ℕ := [2557, 1663, 1279, 751, 487, 127, 73] ++ x1574172
def q1642166 : List (ℕ × ℕ) := [(2557, 2048), (1663, 1024), (751, 512), (487, 256), (127, 64), (73, 64)]
def x1657214 : List ℕ := [31, 19, 11, 7, 3] ++ x0
def q1657214 : List (ℕ × ℕ) := [(31, 16), (19, 16), (11, 8), (7, 4)]
def x1657218 : List ℕ := [43, 37, 61] ++ x1657214
def q1657218 : List (ℕ × ℕ) := [(43, 32), (37, 32), (61, 32), (7, 4)]
def x1662794 : List ℕ := [487, 127] ++ x1657218
def q1662794 : List (ℕ × ℕ) := [(487, 256), (127, 64), (43, 32), (37, 32), (7, 4)]
def x1665351 : List ℕ := [3583, 3181, 2557, 1279] ++ x1662794
def q1665351 : List (ℕ × ℕ) := [(3583, 2048), (3181, 2048), (2557, 2048), (487, 256), (127, 64)]
def x1676699 : List ℕ := [127] ++ x1657218
def q1676699 : List (ℕ × ℕ) := [(127, 64), (43, 32), (37, 32), (61, 32), (7, 4)]
def x1690055 : List ℕ := [223, 127, 73, 43, 37] ++ x1657214
def q1690055 : List (ℕ × ℕ) := [(223, 128), (127, 64), (73, 64), (43, 32), (31, 16)]
def x1690062 : List ℕ := [991, 859] ++ x1690055
def q1690062 : List (ℕ × ℕ) := [(991, 512), (859, 512), (223, 128), (127, 64), (73, 64)]
def x1700512 : List ℕ := [1783, 619] ++ x1690055
def q1700512 : List (ℕ × ℕ) := [(1783, 1024), (619, 512), (127, 64), (73, 64), (43, 32)]
def x1708195 : List ℕ := [991] ++ x1690055
def q1708195 : List (ℕ × ℕ) := [(991, 512), (223, 128), (127, 64), (73, 64), (43, 32)]
def x1711133 : List ℕ := [1783, 1279] ++ x1708195
def q1711133 : List (ℕ × ℕ) := [(1783, 1024), (1279, 1024), (991, 512), (127, 64), (73, 64), (43, 32)]
def x1718687 : List ℕ := [16381, 8191] ++ x1711133
def q1718687 : List (ℕ × ℕ) := [(16381, 8192), (1783, 1024), (1279, 1024), (991, 512), (127, 64), (73, 64),
    (43, 32)]
def x1720339 : List ℕ := [131071, 81853, 40927] ++ x1718687
def q1720339 : List (ℕ × ℕ) := [(131071, 65536), (81853, 65536), (16381, 8192), (1783, 1024), (991, 512),
    (127, 64), (73, 64), (43, 32)]
def x1735298 : List ℕ := [9343, 8191] ++ x1711133
def q1735298 : List (ℕ × ℕ) := [(9343, 8192), (8191, 4096), (1783, 1024), (1279, 1024), (991, 512), (127,
    64), (43, 32)]
def x1741440 : List ℕ := [131071, 81853, 40927, 18541, 8191] ++ x1711133
def q1741440 : List (ℕ × ℕ) := [(131071, 65536), (81853, 65536), (18541, 16384), (8191, 4096), (1783, 1024),
    (991, 512), (43, 32)]
def x1761464 : List ℕ := [8191, 5113, 2557, 1279] ++ x1708195
def q1761464 : List (ℕ × ℕ) := [(8191, 4096), (5113, 4096), (991, 512), (223, 128), (127, 64), (73, 64), (43,
    32)]
def x1775441 : List ℕ := [3967, 2557, 1783, 1279] ++ x1690055
def q1775441 : List (ℕ × ℕ) := [(3967, 2048), (2557, 2048), (1783, 1024), (127, 64), (73, 64), (43, 32)]
def x1778227 : List ℕ := [8191, 5113, 7933] ++ x1775441
def q1778227 : List (ℕ × ℕ) := [(8191, 4096), (5113, 4096), (7933, 4096), (1783, 1024), (127, 64), (73, 64),
    (43, 32)]
def x1783920 : List ℕ := [40903, 9343] ++ x1778227
def q1783920 : List (ℕ × ℕ) := [(40903, 32768), (9343, 8192), (8191, 4096), (7933, 4096), (1783, 1024), (127,
    64), (43, 32)]
def x1796850 : List ℕ := [131071, 40903, 12553, 8191, 6277, 5113] ++ x1775441
def q1796850 : List (ℕ × ℕ) := [(131071, 65536), (40903, 32768), (12553, 8192), (8191, 4096), (3967, 2048),
    (1783, 1024), (127, 64)]
def x1807752 : List ℕ := [40903, 16381, 8191, 5503, 5113] ++ x1775441
def q1807752 : List (ℕ × ℕ) := [(40903, 32768), (16381, 8192), (5503, 4096), (3967, 2048), (1783, 1024),
    (127, 64), (73, 64)]
def x1815209 : List ℕ := [8191, 5503, 5113] ++ x1775441
def q1815209 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (5113, 4096), (3967, 2048), (1783, 1024), (127,
    64), (73, 64)]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have c1815209 : search []
      100000 16385 16384 2 [] q1815209 (succProd x1815209) x1815209.prod
      (genZ 16385 q1815209 (succProd x1815209) 4 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1815209 : ∀ X, Inv P X 16385 16384 2 [] q1815209 (succProd x1815209) x1815209.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1815209
  have c1807752 : search []
      100000 65537 65536 3 [] q1807752 (succProd x1807752) x1807752.prod
      (genZ 65537 q1807752 (succProd x1807752) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1807752 : ∀ X, Inv P X 65537 65536 3 [] q1807752 (succProd x1807752) x1807752.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1807752
  have c1796850 : search []
      100000 131073 131072 3 [] q1796850 (succProd x1796850) x1796850.prod
      (genZ 131073 q1796850 (succProd x1796850) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1796850 : ∀ X, Inv P X 131073 131072 3 [] q1796850 (succProd x1796850) x1796850.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1796850
  have c1783920 : search []
      100000 65537 65536 3 [] q1783920 (succProd x1783920) x1783920.prod
      (genZ 65537 q1783920 (succProd x1783920) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1783920 : ∀ X, Inv P X 65537 65536 3 [] q1783920 (succProd x1783920) x1783920.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1783920
  have c1778227 : search [(x1783920.prod, 65537, succProd x1783920, 65536, 3, [], q1783920)]
      100000 8193 8192 2 [] q1778227 (succProd x1778227) x1778227.prod
      (genZ 8193 q1778227 (succProd x1778227) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1778227 : ∀ X, Inv P X 8193 8192 2 [] q1778227 (succProd x1778227) x1778227.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1783920) _ _ _ _ _ _ _ _ (by norm_num) c1778227
  have c1775441 : search [(x1778227.prod, 8193, succProd x1778227, 8192, 2, [], q1778227),
      (x1796850.prod, 131073, succProd x1796850, 131072, 3, [], q1796850),
      (x1807752.prod, 65537, succProd x1807752, 65536, 3, [], q1807752),
      (x1815209.prod, 16385, succProd x1815209, 16384, 2, [], q1815209)]
      100000 4097 4096 2 [] q1775441 (succProd x1775441) x1775441.prod
      (genZ 4097 q1775441 (succProd x1775441) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1775441 : ∀ X, Inv P X 4097 4096 2 [] q1775441 (succProd x1775441) x1775441.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1778227
      · exact d1796850
      · exact d1807752
      · exact d1815209) _ _ _ _ _ _ _ _ (by norm_num) c1775441
  have c1761464 : search []
      100000 8193 8192 2 [] q1761464 (succProd x1761464) x1761464.prod
      (genZ 8193 q1761464 (succProd x1761464) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1761464 : ∀ X, Inv P X 8193 8192 2 [] q1761464 (succProd x1761464) x1761464.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1761464
  have c1741440 : search []
      100000 131073 131072 3 [] q1741440 (succProd x1741440) x1741440.prod
      (genZ 131073 q1741440 (succProd x1741440) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1741440 : ∀ X, Inv P X 131073 131072 3 [] q1741440 (succProd x1741440) x1741440.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1741440
  have c1735298 : search []
      100000 262145 262144 3 [] q1735298 (succProd x1735298) x1735298.prod
      (genZ 262145 q1735298 (succProd x1735298) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1735298 : ∀ X, Inv P X 262145 262144 3 [] q1735298 (succProd x1735298) x1735298.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1735298
  have c1720339 : search []
      100000 131073 131072 3 [] q1720339 (succProd x1720339) x1720339.prod
      (genZ 131073 q1720339 (succProd x1720339) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1720339 : ∀ X, Inv P X 131073 131072 3 [] q1720339 (succProd x1720339) x1720339.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1720339
  have c1718687 : search [(x1720339.prod, 131073, succProd x1720339, 131072, 3, [], q1720339)]
      100000 16385 16384 2 [] q1718687 (succProd x1718687) x1718687.prod
      (genZ 16385 q1718687 (succProd x1718687) 4 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1718687 : ∀ X, Inv P X 16385 16384 2 [] q1718687 (succProd x1718687) x1718687.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1720339) _ _ _ _ _ _ _ _ (by norm_num) c1718687
  have c1711133 : search [(x1718687.prod, 16385, succProd x1718687, 16384, 2, [], q1718687),
      (x1735298.prod, 262145, succProd x1735298, 262144, 3, [], q1735298),
      (x1741440.prod, 131073, succProd x1741440, 131072, 3, [], q1741440)]
      100000 4097 4096 2 [] q1711133 (succProd x1711133) x1711133.prod
      (genZ 4097 q1711133 (succProd x1711133) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1711133 : ∀ X, Inv P X 4097 4096 2 [] q1711133 (succProd x1711133) x1711133.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1718687
      · exact d1735298
      · exact d1741440) _ _ _ _ _ _ _ _ (by norm_num) c1711133
  have c1708195 : search [(x1711133.prod, 4097, succProd x1711133, 4096, 2, [], q1711133),
      (x1761464.prod, 8193, succProd x1761464, 8192, 2, [], q1761464)]
      100000 1025 1024 2 [] q1708195 (succProd x1708195) x1708195.prod
      (genZ 1025 q1708195 (succProd x1708195) 4 1 (2 * 1024) []) = true := by
    decide +kernel
  have d1708195 : ∀ X, Inv P X 1025 1024 2 [] q1708195 (succProd x1708195) x1708195.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1711133
      · exact d1761464) _ _ _ _ _ _ _ _ (by norm_num) c1708195
  have c1700512 : search []
      100000 4097 4096 2 [] q1700512 (succProd x1700512) x1700512.prod
      (genZ 4097 q1700512 (succProd x1700512) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1700512 : ∀ X, Inv P X 4097 4096 2 [] q1700512 (succProd x1700512) x1700512.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1700512
  have c1690062 : search []
      100000 4097 4096 2 [] q1690062 (succProd x1690062) x1690062.prod
      (genZ 4097 q1690062 (succProd x1690062) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1690062 : ∀ X, Inv P X 4097 4096 2 [] q1690062 (succProd x1690062) x1690062.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1690062
  have c1690055 : search [(x1690062.prod, 4097, succProd x1690062, 4096, 2, [], q1690062),
      (x1700512.prod, 4097, succProd x1700512, 4096, 2, [], q1700512),
      (x1708195.prod, 1025, succProd x1708195, 1024, 2, [], q1708195),
      (x1775441.prod, 4097, succProd x1775441, 4096, 2, [], q1775441)]
      100000 513 512 2 [] q1690055 (succProd x1690055) x1690055.prod
      (genZ 513 q1690055 (succProd x1690055) 4 1 (2 * 512) []) = true := by
    decide +kernel
  have d1690055 : ∀ X, Inv P X 513 512 2 [] q1690055 (succProd x1690055) x1690055.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1690062
      · exact d1700512
      · exact d1708195
      · exact d1775441) _ _ _ _ _ _ _ _ (by norm_num) c1690055
  have c1676699 : search []
      100000 513 512 2 [] q1676699 (succProd x1676699) x1676699.prod
      (genZ 513 q1676699 (succProd x1676699) 4 1 (2 * 512) []) = true := by
    decide +kernel
  have d1676699 : ∀ X, Inv P X 513 512 2 [] q1676699 (succProd x1676699) x1676699.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1676699
  have c1665351 : search []
      100000 4097 4096 2 [] q1665351 (succProd x1665351) x1665351.prod
      (genZ 4097 q1665351 (succProd x1665351) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1665351 : ∀ X, Inv P X 4097 4096 2 [] q1665351 (succProd x1665351) x1665351.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1665351
  have c1662794 : search [(x1665351.prod, 4097, succProd x1665351, 4096, 2, [], q1665351)]
      100000 1025 1024 2 [] q1662794 (succProd x1662794) x1662794.prod
      (genZ 1025 q1662794 (succProd x1662794) 4 1 (2 * 1024) []) = true := by
    decide +kernel
  have d1662794 : ∀ X, Inv P X 1025 1024 2 [] q1662794 (succProd x1662794) x1662794.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1665351) _ _ _ _ _ _ _ _ (by norm_num) c1662794
  have c1657218 : search [(x1662794.prod, 1025, succProd x1662794, 1024, 2, [], q1662794),
      (x1676699.prod, 513, succProd x1676699, 512, 2, [], q1676699)]
      100000 65 64 1 [79, 157, 313] q1657218 (succProd x1657218) x1657218.prod
      (genZ 65 q1657218 (succProd x1657218) 4 1 (2 * 64) []) = true := by
    decide +kernel
  have d1657218 : ∀ X, Inv P X 65 64 1 [79, 157, 313] q1657218 (succProd x1657218) x1657218.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1662794
      · exact d1676699) _ _ _ _ _ _ _ _ (by norm_num) c1657218
  have c1657214 : search [(x1657218.prod, 65, succProd x1657218, 64, 1, [79, 157, 313], q1657218),
      (x1690055.prod, 513, succProd x1690055, 512, 2, [], q1690055)]
      100000 33 32 1 [79, 157, 313] q1657214 (succProd x1657214) x1657214.prod
      (genZ 33 q1657214 (succProd x1657214) 4 1 (2 * 32) []) = true := by
    decide +kernel
  have d1657214 : ∀ X, Inv P X 33 32 1 [79, 157, 313] q1657214 (succProd x1657214) x1657214.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1657218
      · exact d1690055) _ _ _ _ _ _ _ _ (by norm_num) c1657214
  have c1642166 : search []
      100000 4097 4096 2 [] q1642166 (succProd x1642166) x1642166.prod
      (genZ 4097 q1642166 (succProd x1642166) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1642166 : ∀ X, Inv P X 4097 4096 2 [] q1642166 (succProd x1642166) x1642166.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1642166
  have c1630983 : search []
      100000 1025 1024 2 [] q1630983 (succProd x1630983) x1630983.prod
      (genZ 1025 q1630983 (succProd x1630983) 4 1 (2 * 1024) []) = true := by
    decide +kernel
  have d1630983 : ∀ X, Inv P X 1025 1024 2 [] q1630983 (succProd x1630983) x1630983.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1630983
  have c1597105 : search []
      100000 65537 65536 3 [] q1597105 (succProd x1597105) x1597105.prod
      (genZ 65537 q1597105 (succProd x1597105) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1597105 : ∀ X, Inv P X 65537 65536 3 [] q1597105 (succProd x1597105) x1597105.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1597105
  have c1596769 : search [(x1597105.prod, 65537, succProd x1597105, 65536, 3, [], q1597105)]
      100000 8193 8192 2 [] q1596769 (succProd x1596769) x1596769.prod
      (genZ 8193 q1596769 (succProd x1596769) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1596769 : ∀ X, Inv P X 8193 8192 2 [] q1596769 (succProd x1596769) x1596769.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1597105) _ _ _ _ _ _ _ _ (by norm_num) c1596769
  have c1582455 : search []
      100000 524289 524288 3 [] q1582455 (succProd x1582455) x1582455.prod
      (genZ 524289 q1582455 (succProd x1582455) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1582455 : ∀ X, Inv P X 524289 524288 3 [] q1582455 (succProd x1582455) x1582455.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1582455
  have c1575872 : search [(x1582455.prod, 524289, succProd x1582455, 524288, 3, [], q1582455),
      (x1596769.prod, 8193, succProd x1596769, 8192, 2, [], q1596769)]
      100000 4097 4096 2 [] q1575872 (succProd x1575872) x1575872.prod
      (genZ 4097 q1575872 (succProd x1575872) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1575872 : ∀ X, Inv P X 4097 4096 2 [] q1575872 (succProd x1575872) x1575872.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1582455
      · exact d1596769) _ _ _ _ _ _ _ _ (by norm_num) c1575872
  have c1574178 : search [(x1575872.prod, 4097, succProd x1575872, 4096, 2, [], q1575872),
      (x1630983.prod, 1025, succProd x1630983, 1024, 2, [], q1630983)]
      100000 257 256 2 [313] q1574178 (succProd x1574178) x1574178.prod
      (genZ 257 q1574178 (succProd x1574178) 4 1 (2 * 256) []) = true := by
    decide +kernel
  have d1574178 : ∀ X, Inv P X 257 256 2 [313] q1574178 (succProd x1574178) x1574178.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1575872
      · exact d1630983) _ _ _ _ _ _ _ _ (by norm_num) c1574178
  have c1574172 : search [(x1574178.prod, 257, succProd x1574178, 256, 2, [313], q1574178),
      (x1642166.prod, 4097, succProd x1642166, 4096, 2, [], q1642166)]
      100000 65 64 1 [79, 157, 313] q1574172 (succProd x1574172) x1574172.prod
      (genZ 65 q1574172 (succProd x1574172) 4 1 (2 * 64) []) = true := by
    decide +kernel
  have d1574172 : ∀ X, Inv P X 65 64 1 [79, 157, 313] q1574172 (succProd x1574172) x1574172.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1574178
      · exact d1642166) _ _ _ _ _ _ _ _ (by norm_num) c1574172
  have c1564645 : search []
      100000 16385 16384 2 [] q1564645 (succProd x1564645) x1564645.prod
      (genZ 16385 q1564645 (succProd x1564645) 4 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1564645 : ∀ X, Inv P X 16385 16384 2 [] q1564645 (succProd x1564645) x1564645.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1564645
  have c1551950 : search []
      100000 131073 131072 3 [] q1551950 (succProd x1551950) x1551950.prod
      (genZ 131073 q1551950 (succProd x1551950) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1551950 : ∀ X, Inv P X 131073 131072 3 [] q1551950 (succProd x1551950) x1551950.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1551950
  have c1546406 : search [(x1551950.prod, 131073, succProd x1551950, 131072, 3, [], q1551950),
      (x1564645.prod, 16385, succProd x1564645, 16384, 2, [], q1564645)]
      100000 8193 8192 2 [] q1546406 (succProd x1546406) x1546406.prod
      (genZ 8193 q1546406 (succProd x1546406) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1546406 : ∀ X, Inv P X 8193 8192 2 [] q1546406 (succProd x1546406) x1546406.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1551950
      · exact d1564645) _ _ _ _ _ _ _ _ (by norm_num) c1546406
  have c1531652 : search []
      100000 524289 524288 3 [] q1531652 (succProd x1531652) x1531652.prod
      (genZ 524289 q1531652 (succProd x1531652) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1531652 : ∀ X, Inv P X 524289 524288 3 [] q1531652 (succProd x1531652) x1531652.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1531652
  have c1516984 : search []
      100000 2097153 2097152 3 [] q1516984 (succProd x1516984) x1516984.prod
      (genZ 2097153 q1516984 (succProd x1516984) 4 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d1516984 : ∀ X, Inv P X 2097153 2097152 3 [] q1516984 (succProd x1516984) x1516984.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1516984
  have c1507362 : search []
      100000 2097153 2097152 3 [] q1507362 (succProd x1507362) x1507362.prod
      (genZ 2097153 q1507362 (succProd x1507362) 4 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d1507362 : ∀ X, Inv P X 2097153 2097152 3 [] q1507362 (succProd x1507362) x1507362.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1507362
  have c1505758 : search [(x1507362.prod, 2097153, succProd x1507362, 2097152, 3, [], q1507362),
      (x1516984.prod, 2097153, succProd x1516984, 2097152, 3, [], q1516984)]
      100000 524289 524288 3 [] q1505758 (succProd x1505758) x1505758.prod
      (genZ 524289 q1505758 (succProd x1505758) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1505758 : ∀ X, Inv P X 524289 524288 3 [] q1505758 (succProd x1505758) x1505758.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1507362
      · exact d1516984) _ _ _ _ _ _ _ _ (by norm_num) c1505758
  have c1501095 : search [(x1505758.prod, 524289, succProd x1505758, 524288, 3, [], q1505758),
      (x1531652.prod, 524289, succProd x1531652, 524288, 3, [], q1531652)]
      100000 513 512 2 [] q1501095 (succProd x1501095) x1501095.prod
      (genZ 513 q1501095 (succProd x1501095) 4 1 (2 * 512) []) = true := by
    decide +kernel
  have d1501095 : ∀ X, Inv P X 513 512 2 [] q1501095 (succProd x1501095) x1501095.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1505758
      · exact d1531652) _ _ _ _ _ _ _ _ (by norm_num) c1501095
  have c1482085 : search []
      100000 8193 8192 2 [] q1482085 (succProd x1482085) x1482085.prod
      (genZ 8193 q1482085 (succProd x1482085) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1482085 : ∀ X, Inv P X 8193 8192 2 [] q1482085 (succProd x1482085) x1482085.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1482085
  have c1476833 : search [(x1482085.prod, 8193, succProd x1482085, 8192, 2, [], q1482085)]
      100000 4097 4096 2 [] q1476833 (succProd x1476833) x1476833.prod
      (genZ 4097 q1476833 (succProd x1476833) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1476833 : ∀ X, Inv P X 4097 4096 2 [] q1476833 (succProd x1476833) x1476833.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1482085) _ _ _ _ _ _ _ _ (by norm_num) c1476833
  have c1467147 : search []
      100000 8193 8192 2 [] q1467147 (succProd x1467147) x1467147.prod
      (genZ 8193 q1467147 (succProd x1467147) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1467147 : ∀ X, Inv P X 8193 8192 2 [] q1467147 (succProd x1467147) x1467147.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1467147
  have c1446079 : search []
      100000 65537 65536 3 [] q1446079 (succProd x1446079) x1446079.prod
      (genZ 65537 q1446079 (succProd x1446079) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1446079 : ∀ X, Inv P X 65537 65536 3 [] q1446079 (succProd x1446079) x1446079.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1446079
  have c1437251 : search []
      100000 131073 131072 3 [] q1437251 (succProd x1437251) x1437251.prod
      (genZ 131073 q1437251 (succProd x1437251) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1437251 : ∀ X, Inv P X 131073 131072 3 [] q1437251 (succProd x1437251) x1437251.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1437251
  have c1433376 : search [(x1437251.prod, 131073, succProd x1437251, 131072, 3, [], q1437251),
      (x1446079.prod, 65537, succProd x1446079, 65536, 3, [], q1446079)]
      100000 32769 32768 3 [] q1433376 (succProd x1433376) x1433376.prod
      (genZ 32769 q1433376 (succProd x1433376) 4 1 (2 * 32768) []) = true := by
    decide +kernel
  have d1433376 : ∀ X, Inv P X 32769 32768 3 [] q1433376 (succProd x1433376) x1433376.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1437251
      · exact d1446079) _ _ _ _ _ _ _ _ (by norm_num) c1433376
  have c1419849 : search []
      100000 1048577 1048576 3 [] q1419849 (succProd x1419849) x1419849.prod
      (genZ 1048577 q1419849 (succProd x1419849) 4 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d1419849 : ∀ X, Inv P X 1048577 1048576 3 [] q1419849 (succProd x1419849) x1419849.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1419849
  have c1417253 : search [(x1419849.prod, 1048577, succProd x1419849, 1048576, 3, [], q1419849)]
      100000 262145 262144 3 [] q1417253 (succProd x1417253) x1417253.prod
      (genZ 262145 q1417253 (succProd x1417253) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1417253 : ∀ X, Inv P X 262145 262144 3 [] q1417253 (succProd x1417253) x1417253.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1419849) _ _ _ _ _ _ _ _ (by norm_num) c1417253
  have c1408264 : search [(x1417253.prod, 262145, succProd x1417253, 262144, 3, [], q1417253)]
      100000 131073 131072 3 [] q1408264 (succProd x1408264) x1408264.prod
      (genZ 131073 q1408264 (succProd x1408264) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1408264 : ∀ X, Inv P X 131073 131072 3 [] q1408264 (succProd x1408264) x1408264.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1417253) _ _ _ _ _ _ _ _ (by norm_num) c1408264
  have c1392657 : search []
      100000 524289 524288 3 [] q1392657 (succProd x1392657) x1392657.prod
      (genZ 524289 q1392657 (succProd x1392657) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1392657 : ∀ X, Inv P X 524289 524288 3 [] q1392657 (succProd x1392657) x1392657.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1392657
  have c1372807 : search []
      100000 262145 262144 3 [] q1372807 (succProd x1372807) x1372807.prod
      (genZ 262145 q1372807 (succProd x1372807) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1372807 : ∀ X, Inv P X 262145 262144 3 [] q1372807 (succProd x1372807) x1372807.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1372807
  have c1372801 : search [(x1372807.prod, 262145, succProd x1372807, 262144, 3, [], q1372807)]
      100000 131073 131072 3 [] q1372801 (succProd x1372801) x1372801.prod
      (genZ 131073 q1372801 (succProd x1372801) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1372801 : ∀ X, Inv P X 131073 131072 3 [] q1372801 (succProd x1372801) x1372801.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1372807) _ _ _ _ _ _ _ _ (by norm_num) c1372801
  have c1372412 : search [(x1372801.prod, 131073, succProd x1372801, 131072, 3, [], q1372801),
      (x1392657.prod, 524289, succProd x1392657, 524288, 3, [], q1392657)]
      100000 32769 32768 3 [] q1372412 (succProd x1372412) x1372412.prod
      (genZ 32769 q1372412 (succProd x1372412) 4 1 (2 * 32768) []) = true := by
    decide +kernel
  have d1372412 : ∀ X, Inv P X 32769 32768 3 [] q1372412 (succProd x1372412) x1372412.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1372801
      · exact d1392657) _ _ _ _ _ _ _ _ (by norm_num) c1372412
  have c1362891 : search []
      100000 32769 32768 3 [] q1362891 (succProd x1362891) x1362891.prod
      (genZ 32769 q1362891 (succProd x1362891) 4 1 (2 * 32768) []) = true := by
    decide +kernel
  have d1362891 : ∀ X, Inv P X 32769 32768 3 [] q1362891 (succProd x1362891) x1362891.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1362891
  have c1360167 : search [(x1362891.prod, 32769, succProd x1362891, 32768, 3, [], q1362891),
      (x1372412.prod, 32769, succProd x1372412, 32768, 3, [], q1372412),
      (x1408264.prod, 131073, succProd x1408264, 131072, 3, [], q1408264),
      (x1433376.prod, 32769, succProd x1433376, 32768, 3, [], q1433376)]
      100000 8193 8192 2 [] q1360167 (succProd x1360167) x1360167.prod
      (genZ 8193 q1360167 (succProd x1360167) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1360167 : ∀ X, Inv P X 8193 8192 2 [] q1360167 (succProd x1360167) x1360167.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1362891
      · exact d1372412
      · exact d1408264
      · exact d1433376) _ _ _ _ _ _ _ _ (by norm_num) c1360167
  have c1357483 : search [(x1360167.prod, 8193, succProd x1360167, 8192, 2, [], q1360167),
      (x1467147.prod, 8193, succProd x1467147, 8192, 2, [], q1467147)]
      100000 4097 4096 2 [] q1357483 (succProd x1357483) x1357483.prod
      (genZ 4097 q1357483 (succProd x1357483) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1357483 : ∀ X, Inv P X 4097 4096 2 [] q1357483 (succProd x1357483) x1357483.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1360167
      · exact d1467147) _ _ _ _ _ _ _ _ (by norm_num) c1357483
  have c1347078 : search []
      100000 16385 16384 2 [] q1347078 (succProd x1347078) x1347078.prod
      (genZ 16385 q1347078 (succProd x1347078) 4 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1347078 : ∀ X, Inv P X 16385 16384 2 [] q1347078 (succProd x1347078) x1347078.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1347078
  have c1343692 : search [(x1347078.prod, 16385, succProd x1347078, 16384, 2, [], q1347078),
      (x1357483.prod, 4097, succProd x1357483, 4096, 2, [], q1357483),
      (x1476833.prod, 4097, succProd x1476833, 4096, 2, [], q1476833)]
      100000 2049 2048 2 [] q1343692 (succProd x1343692) x1343692.prod
      (genZ 2049 q1343692 (succProd x1343692) 4 1 (2 * 2048) []) = true := by
    decide +kernel
  have d1343692 : ∀ X, Inv P X 2049 2048 2 [] q1343692 (succProd x1343692) x1343692.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1347078
      · exact d1357483
      · exact d1476833) _ _ _ _ _ _ _ _ (by norm_num) c1343692
  have c1334962 : search []
      100000 8193 8192 2 [] q1334962 (succProd x1334962) x1334962.prod
      (genZ 8193 q1334962 (succProd x1334962) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1334962 : ∀ X, Inv P X 8193 8192 2 [] q1334962 (succProd x1334962) x1334962.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1334962
  have c1323600 : search [(x1334962.prod, 8193, succProd x1334962, 8192, 2, [], q1334962)]
      100000 4097 4096 2 [] q1323600 (succProd x1323600) x1323600.prod
      (genZ 4097 q1323600 (succProd x1323600) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1323600 : ∀ X, Inv P X 4097 4096 2 [] q1323600 (succProd x1323600) x1323600.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1334962) _ _ _ _ _ _ _ _ (by norm_num) c1323600
  have c1316437 : search []
      100000 65537 65536 3 [] q1316437 (succProd x1316437) x1316437.prod
      (genZ 65537 q1316437 (succProd x1316437) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1316437 : ∀ X, Inv P X 65537 65536 3 [] q1316437 (succProd x1316437) x1316437.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1316437
  have c1287364 : search []
      100000 524289 524288 3 [] q1287364 (succProd x1287364) x1287364.prod
      (genZ 524289 q1287364 (succProd x1287364) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1287364 : ∀ X, Inv P X 524289 524288 3 [] q1287364 (succProd x1287364) x1287364.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1287364
  have c1285620 : search [(x1287364.prod, 524289, succProd x1287364, 524288, 3, [], q1287364)]
      100000 131073 131072 3 [] q1285620 (succProd x1285620) x1285620.prod
      (genZ 131073 q1285620 (succProd x1285620) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1285620 : ∀ X, Inv P X 131073 131072 3 [] q1285620 (succProd x1285620) x1285620.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1287364) _ _ _ _ _ _ _ _ (by norm_num) c1285620
  have c1282391 : search [(x1285620.prod, 131073, succProd x1285620, 131072, 3, [], q1285620)]
      100000 65537 65536 3 [] q1282391 (succProd x1282391) x1282391.prod
      (genZ 65537 q1282391 (succProd x1282391) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1282391 : ∀ X, Inv P X 65537 65536 3 [] q1282391 (succProd x1282391) x1282391.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1285620) _ _ _ _ _ _ _ _ (by norm_num) c1282391
  have c1276056 : search []
      100000 65537 65536 3 [] q1276056 (succProd x1276056) x1276056.prod
      (genZ 65537 q1276056 (succProd x1276056) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1276056 : ∀ X, Inv P X 65537 65536 3 [] q1276056 (succProd x1276056) x1276056.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1276056
  have c1263597 : search []
      100000 131073 131072 3 [] q1263597 (succProd x1263597) x1263597.prod
      (genZ 131073 q1263597 (succProd x1263597) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1263597 : ∀ X, Inv P X 131073 131072 3 [] q1263597 (succProd x1263597) x1263597.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1263597
  have c1259602 : search [(x1263597.prod, 131073, succProd x1263597, 131072, 3, [], q1263597),
      (x1276056.prod, 65537, succProd x1276056, 65536, 3, [], q1276056),
      (x1282391.prod, 65537, succProd x1282391, 65536, 3, [], q1282391)]
      100000 8193 8192 2 [] q1259602 (succProd x1259602) x1259602.prod
      (genZ 8193 q1259602 (succProd x1259602) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1259602 : ∀ X, Inv P X 8193 8192 2 [] q1259602 (succProd x1259602) x1259602.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1263597
      · exact d1276056
      · exact d1282391) _ _ _ _ _ _ _ _ (by norm_num) c1259602
  have c1250420 : search []
      100000 8193 8192 2 [] q1250420 (succProd x1250420) x1250420.prod
      (genZ 8193 q1250420 (succProd x1250420) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1250420 : ∀ X, Inv P X 8193 8192 2 [] q1250420 (succProd x1250420) x1250420.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1250420
  have c1236217 : search []
      100000 524289 524288 3 [] q1236217 (succProd x1236217) x1236217.prod
      (genZ 524289 q1236217 (succProd x1236217) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1236217 : ∀ X, Inv P X 524289 524288 3 [] q1236217 (succProd x1236217) x1236217.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1236217
  have c1230800 : search [(x1236217.prod, 524289, succProd x1236217, 524288, 3, [], q1236217)]
      100000 65537 65536 3 [] q1230800 (succProd x1230800) x1230800.prod
      (genZ 65537 q1230800 (succProd x1230800) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1230800 : ∀ X, Inv P X 65537 65536 3 [] q1230800 (succProd x1230800) x1230800.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1236217) _ _ _ _ _ _ _ _ (by norm_num) c1230800
  have c1221330 : search []
      100000 16385 16384 2 [] q1221330 (succProd x1221330) x1221330.prod
      (genZ 16385 q1221330 (succProd x1221330) 4 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1221330 : ∀ X, Inv P X 16385 16384 2 [] q1221330 (succProd x1221330) x1221330.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1221330
  have c1209315 : search []
      100000 131073 131072 3 [] q1209315 (succProd x1209315) x1209315.prod
      (genZ 131073 q1209315 (succProd x1209315) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1209315 : ∀ X, Inv P X 131073 131072 3 [] q1209315 (succProd x1209315) x1209315.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1209315
  have c1186314 : search []
      100000 1048577 1048576 3 [] q1186314 (succProd x1186314) x1186314.prod
      (genZ 1048577 q1186314 (succProd x1186314) 4 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d1186314 : ∀ X, Inv P X 1048577 1048576 3 [] q1186314 (succProd x1186314) x1186314.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1186314
  have c1167803 : search []
      100000 1048577 1048576 3 [] q1167803 (succProd x1167803) x1167803.prod
      (genZ 1048577 q1167803 (succProd x1167803) 4 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d1167803 : ∀ X, Inv P X 1048577 1048576 3 [] q1167803 (succProd x1167803) x1167803.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1167803
  have c1166783 : search [(x1167803.prod, 1048577, succProd x1167803, 1048576, 3, [], q1167803),
      (x1186314.prod, 1048577, succProd x1186314, 1048576, 3, [], q1186314)]
      100000 524289 524288 3 [] q1166783 (succProd x1166783) x1166783.prod
      (genZ 524289 q1166783 (succProd x1166783) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1166783 : ∀ X, Inv P X 524289 524288 3 [] q1166783 (succProd x1166783) x1166783.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1167803
      · exact d1186314) _ _ _ _ _ _ _ _ (by norm_num) c1166783
  have c1134467 : search []
      100000 1073741825 1073741824 4 [] q1134467 (succProd x1134467) x1134467.prod
      (genZ 1073741825 q1134467 (succProd x1134467) 4 1 (2 * 1073741824) []) = true := by
    decide +kernel
  have d1134467 : ∀ X, Inv P X 1073741825 1073741824 4 [] q1134467 (succProd x1134467) x1134467.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1134467
  have c1133893 : search [(x1134467.prod, 1073741825, succProd x1134467, 1073741824, 4, [], q1134467)]
      100000 33554433 33554432 4 [] q1133893 (succProd x1133893) x1133893.prod
      (genZ 33554433 q1133893 (succProd x1133893) 4 1 (2 * 33554432) []) = true := by
    decide +kernel
  have d1133893 : ∀ X, Inv P X 33554433 33554432 4 [] q1133893 (succProd x1133893) x1133893.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1134467) _ _ _ _ _ _ _ _ (by norm_num) c1133893
  have c1132529 : search [(x1133893.prod, 33554433, succProd x1133893, 33554432, 4, [], q1133893)]
      100000 524289 524288 3 [] q1132529 (succProd x1132529) x1132529.prod
      (genZ 524289 q1132529 (succProd x1132529) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1132529 : ∀ X, Inv P X 524289 524288 3 [] q1132529 (succProd x1132529) x1132529.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1133893) _ _ _ _ _ _ _ _ (by norm_num) c1132529
  have c1131975 : search [(x1132529.prod, 524289, succProd x1132529, 524288, 3, [], q1132529)]
      100000 262145 262144 3 [] q1131975 (succProd x1131975) x1131975.prod
      (genZ 262145 q1131975 (succProd x1131975) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1131975 : ∀ X, Inv P X 262145 262144 3 [] q1131975 (succProd x1131975) x1131975.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1132529) _ _ _ _ _ _ _ _ (by norm_num) c1131975
  have c1127317 : search [(x1131975.prod, 262145, succProd x1131975, 262144, 3, [], q1131975),
      (x1166783.prod, 524289, succProd x1166783, 524288, 3, [], q1166783)]
      100000 131073 131072 3 [] q1127317 (succProd x1127317) x1127317.prod
      (genZ 131073 q1127317 (succProd x1127317) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1127317 : ∀ X, Inv P X 131073 131072 3 [] q1127317 (succProd x1127317) x1127317.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1131975
      · exact d1166783) _ _ _ _ _ _ _ _ (by norm_num) c1127317
  have c1112870 : search []
      100000 262145 262144 3 [] q1112870 (succProd x1112870) x1112870.prod
      (genZ 262145 q1112870 (succProd x1112870) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1112870 : ∀ X, Inv P X 262145 262144 3 [] q1112870 (succProd x1112870) x1112870.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1112870
  have c1106226 : search []
      100000 524289 524288 3 [] q1106226 (succProd x1106226) x1106226.prod
      (genZ 524289 q1106226 (succProd x1106226) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1106226 : ∀ X, Inv P X 524289 524288 3 [] q1106226 (succProd x1106226) x1106226.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1106226
  have c1094244 : search []
      100000 1048577 1048576 3 [] q1094244 (succProd x1094244) x1094244.prod
      (genZ 1048577 q1094244 (succProd x1094244) 4 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d1094244 : ∀ X, Inv P X 1048577 1048576 3 [] q1094244 (succProd x1094244) x1094244.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1094244
  have c1083250 : search []
      100000 1048577 1048576 3 [] q1083250 (succProd x1083250) x1083250.prod
      (genZ 1048577 q1083250 (succProd x1083250) 4 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d1083250 : ∀ X, Inv P X 1048577 1048576 3 [] q1083250 (succProd x1083250) x1083250.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1083250
  have c1073810 : search []
      100000 134217729 134217728 4 [] q1073810 (succProd x1073810) x1073810.prod
      (genZ 134217729 q1073810 (succProd x1073810) 4 1 (2 * 134217728) []) = true := by
    decide +kernel
  have d1073810 : ∀ X, Inv P X 134217729 134217728 4 [] q1073810 (succProd x1073810) x1073810.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1073810
  have c1065790 : search []
      100000 1048577 1048576 3 [] q1065790 (succProd x1065790) x1065790.prod
      (genZ 1048577 q1065790 (succProd x1065790) 4 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d1065790 : ∀ X, Inv P X 1048577 1048576 3 [] q1065790 (succProd x1065790) x1065790.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1065790
  have c1065783 : search [(x1065790.prod, 1048577, succProd x1065790, 1048576, 3, [], q1065790),
      (x1073810.prod, 134217729, succProd x1073810, 134217728, 4, [], q1073810),
      (x1083250.prod, 1048577, succProd x1083250, 1048576, 3, [], q1083250),
      (x1094244.prod, 1048577, succProd x1094244, 1048576, 3, [], q1094244)]
      100000 524289 524288 3 [] q1065783 (succProd x1065783) x1065783.prod
      (genZ 524289 q1065783 (succProd x1065783) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1065783 : ∀ X, Inv P X 524289 524288 3 [] q1065783 (succProd x1065783) x1065783.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1065790
      · exact d1073810
      · exact d1083250
      · exact d1094244) _ _ _ _ _ _ _ _ (by norm_num) c1065783
  have c1052782 : search []
      100000 4194305 4194304 3 [] q1052782 (succProd x1052782) x1052782.prod
      (genZ 4194305 q1052782 (succProd x1052782) 4 1 (2 * 4194304) []) = true := by
    decide +kernel
  have d1052782 : ∀ X, Inv P X 4194305 4194304 3 [] q1052782 (succProd x1052782) x1052782.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1052782
  have c1047735 : search [(x1052782.prod, 4194305, succProd x1052782, 4194304, 3, [], q1052782)]
      100000 262145 262144 3 [] q1047735 (succProd x1047735) x1047735.prod
      (genZ 262145 q1047735 (succProd x1047735) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1047735 : ∀ X, Inv P X 262145 262144 3 [] q1047735 (succProd x1047735) x1047735.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1052782) _ _ _ _ _ _ _ _ (by norm_num) c1047735
  have c1039748 : search [(x1047735.prod, 262145, succProd x1047735, 262144, 3, [], q1047735),
      (x1065783.prod, 524289, succProd x1065783, 524288, 3, [], q1065783),
      (x1106226.prod, 524289, succProd x1106226, 524288, 3, [], q1106226),
      (x1112870.prod, 262145, succProd x1112870, 262144, 3, [], q1112870),
      (x1127317.prod, 131073, succProd x1127317, 131072, 3, [], q1127317),
      (x1209315.prod, 131073, succProd x1209315, 131072, 3, [], q1209315)]
      100000 65537 65536 3 [] q1039748 (succProd x1039748) x1039748.prod
      (genZ 65537 q1039748 (succProd x1039748) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1039748 : ∀ X, Inv P X 65537 65536 3 [] q1039748 (succProd x1039748) x1039748.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1047735
      · exact d1065783
      · exact d1106226
      · exact d1112870
      · exact d1127317
      · exact d1209315) _ _ _ _ _ _ _ _ (by norm_num) c1039748
  have c1025969 : search []
      100000 65537 65536 3 [] q1025969 (succProd x1025969) x1025969.prod
      (genZ 65537 q1025969 (succProd x1025969) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1025969 : ∀ X, Inv P X 65537 65536 3 [] q1025969 (succProd x1025969) x1025969.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1025969
  have c1024077 : search [(x1025969.prod, 65537, succProd x1025969, 65536, 3, [], q1025969),
      (x1039748.prod, 65537, succProd x1039748, 65536, 3, [], q1039748),
      (x1221330.prod, 16385, succProd x1221330, 16384, 2, [], q1221330)]
      100000 4097 4096 2 [] q1024077 (succProd x1024077) x1024077.prod
      (genZ 4097 q1024077 (succProd x1024077) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1024077 : ∀ X, Inv P X 4097 4096 2 [] q1024077 (succProd x1024077) x1024077.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1025969
      · exact d1039748
      · exact d1221330) _ _ _ _ _ _ _ _ (by norm_num) c1024077
  have c1023176 : search [(x1024077.prod, 4097, succProd x1024077, 4096, 2, [], q1024077),
      (x1230800.prod, 65537, succProd x1230800, 65536, 3, [], q1230800),
      (x1250420.prod, 8193, succProd x1250420, 8192, 2, [], q1250420),
      (x1259602.prod, 8193, succProd x1259602, 8192, 2, [], q1259602)]
      100000 2049 2048 2 [] q1023176 (succProd x1023176) x1023176.prod
      (genZ 2049 q1023176 (succProd x1023176) 4 1 (2 * 2048) []) = true := by
    decide +kernel
  have d1023176 : ∀ X, Inv P X 2049 2048 2 [] q1023176 (succProd x1023176) x1023176.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1024077
      · exact d1230800
      · exact d1250420
      · exact d1259602) _ _ _ _ _ _ _ _ (by norm_num) c1023176
  have c1016484 : search []
      100000 8193 8192 2 [] q1016484 (succProd x1016484) x1016484.prod
      (genZ 8193 q1016484 (succProd x1016484) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1016484 : ∀ X, Inv P X 8193 8192 2 [] q1016484 (succProd x1016484) x1016484.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1016484
  have c999561 : search []
      100000 131073 131072 3 [] q999561 (succProd x999561) x999561.prod
      (genZ 131073 q999561 (succProd x999561) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d999561 : ∀ X, Inv P X 131073 131072 3 [] q999561 (succProd x999561) x999561.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c999561
  have c998718 : search [(x999561.prod, 131073, succProd x999561, 131072, 3, [], q999561)]
      100000 16385 16384 2 [] q998718 (succProd x998718) x998718.prod
      (genZ 16385 q998718 (succProd x998718) 4 1 (2 * 16384) []) = true := by
    decide +kernel
  have d998718 : ∀ X, Inv P X 16385 16384 2 [] q998718 (succProd x998718) x998718.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d999561) _ _ _ _ _ _ _ _ (by norm_num) c998718
  have c972034 : search []
      100000 1048577 1048576 3 [] q972034 (succProd x972034) x972034.prod
      (genZ 1048577 q972034 (succProd x972034) 4 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d972034 : ∀ X, Inv P X 1048577 1048576 3 [] q972034 (succProd x972034) x972034.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c972034
  have c967693 : search [(x972034.prod, 1048577, succProd x972034, 1048576, 3, [], q972034)]
      100000 524289 524288 3 [] q967693 (succProd x967693) x967693.prod
      (genZ 524289 q967693 (succProd x967693) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d967693 : ∀ X, Inv P X 524289 524288 3 [] q967693 (succProd x967693) x967693.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d972034) _ _ _ _ _ _ _ _ (by norm_num) c967693
  have c957895 : search [(x967693.prod, 524289, succProd x967693, 524288, 3, [], q967693)]
      100000 65537 65536 3 [] q957895 (succProd x957895) x957895.prod
      (genZ 65537 q957895 (succProd x957895) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d957895 : ∀ X, Inv P X 65537 65536 3 [] q957895 (succProd x957895) x957895.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d967693) _ _ _ _ _ _ _ _ (by norm_num) c957895
  have c946874 : search []
      100000 65537 65536 3 [] q946874 (succProd x946874) x946874.prod
      (genZ 65537 q946874 (succProd x946874) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d946874 : ∀ X, Inv P X 65537 65536 3 [] q946874 (succProd x946874) x946874.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c946874
  have c944177 : search [(x946874.prod, 65537, succProd x946874, 65536, 3, [], q946874),
      (x957895.prod, 65537, succProd x957895, 65536, 3, [], q957895)]
      100000 32769 32768 3 [] q944177 (succProd x944177) x944177.prod
      (genZ 32769 q944177 (succProd x944177) 4 1 (2 * 32768) []) = true := by
    decide +kernel
  have d944177 : ∀ X, Inv P X 32769 32768 3 [] q944177 (succProd x944177) x944177.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d946874
      · exact d957895) _ _ _ _ _ _ _ _ (by norm_num) c944177
  have c929863 : search []
      100000 262145 262144 3 [] q929863 (succProd x929863) x929863.prod
      (genZ 262145 q929863 (succProd x929863) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d929863 : ∀ X, Inv P X 262145 262144 3 [] q929863 (succProd x929863) x929863.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c929863
  have c916516 : search [(x929863.prod, 262145, succProd x929863, 262144, 3, [], q929863)]
      100000 131073 131072 3 [] q916516 (succProd x916516) x916516.prod
      (genZ 131073 q916516 (succProd x916516) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d916516 : ∀ X, Inv P X 131073 131072 3 [] q916516 (succProd x916516) x916516.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d929863) _ _ _ _ _ _ _ _ (by norm_num) c916516
  have c908959 : search [(x916516.prod, 131073, succProd x916516, 131072, 3, [], q916516)]
      100000 65537 65536 3 [] q908959 (succProd x908959) x908959.prod
      (genZ 65537 q908959 (succProd x908959) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d908959 : ∀ X, Inv P X 65537 65536 3 [] q908959 (succProd x908959) x908959.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d916516) _ _ _ _ _ _ _ _ (by norm_num) c908959
  have c883470 : search []
      100000 8388609 8388608 4 [] q883470 (succProd x883470) x883470.prod
      (genZ 8388609 q883470 (succProd x883470) 4 1 (2 * 8388608) []) = true := by
    decide +kernel
  have d883470 : ∀ X, Inv P X 8388609 8388608 4 [] q883470 (succProd x883470) x883470.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c883470
  have c878877 : search [(x883470.prod, 8388609, succProd x883470, 8388608, 4, [], q883470)]
      100000 524289 524288 3 [] q878877 (succProd x878877) x878877.prod
      (genZ 524289 q878877 (succProd x878877) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d878877 : ∀ X, Inv P X 524289 524288 3 [] q878877 (succProd x878877) x878877.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d883470) _ _ _ _ _ _ _ _ (by norm_num) c878877
  have c873814 : search [(x878877.prod, 524289, succProd x878877, 524288, 3, [], q878877)]
      100000 131073 131072 3 [] q873814 (succProd x873814) x873814.prod
      (genZ 131073 q873814 (succProd x873814) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d873814 : ∀ X, Inv P X 131073 131072 3 [] q873814 (succProd x873814) x873814.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d878877) _ _ _ _ _ _ _ _ (by norm_num) c873814
  have c873810 : search [(x873814.prod, 131073, succProd x873814, 131072, 3, [], q873814)]
      100000 65537 65536 3 [] q873810 (succProd x873810) x873810.prod
      (genZ 65537 q873810 (succProd x873810) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d873810 : ∀ X, Inv P X 65537 65536 3 [] q873810 (succProd x873810) x873810.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d873814) _ _ _ _ _ _ _ _ (by norm_num) c873810
  have c865485 : search []
      100000 524289 524288 3 [] q865485 (succProd x865485) x865485.prod
      (genZ 524289 q865485 (succProd x865485) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d865485 : ∀ X, Inv P X 524289 524288 3 [] q865485 (succProd x865485) x865485.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c865485
  have c861284 : search [(x865485.prod, 524289, succProd x865485, 524288, 3, [], q865485),
      (x873810.prod, 65537, succProd x873810, 65536, 3, [], q873810)]
      100000 32769 32768 3 [] q861284 (succProd x861284) x861284.prod
      (genZ 32769 q861284 (succProd x861284) 4 1 (2 * 32768) []) = true := by
    decide +kernel
  have d861284 : ∀ X, Inv P X 32769 32768 3 [] q861284 (succProd x861284) x861284.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d865485
      · exact d873810) _ _ _ _ _ _ _ _ (by norm_num) c861284
  have c848224 : search []
      100000 2097153 2097152 3 [] q848224 (succProd x848224) x848224.prod
      (genZ 2097153 q848224 (succProd x848224) 4 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d848224 : ∀ X, Inv P X 2097153 2097152 3 [] q848224 (succProd x848224) x848224.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c848224
  have c844487 : search [(x848224.prod, 2097153, succProd x848224, 2097152, 3, [], q848224)]
      100000 131073 131072 3 [] q844487 (succProd x844487) x844487.prod
      (genZ 131073 q844487 (succProd x844487) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d844487 : ∀ X, Inv P X 131073 131072 3 [] q844487 (succProd x844487) x844487.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d848224) _ _ _ _ _ _ _ _ (by norm_num) c844487
  have c833216 : search []
      100000 131073 131072 3 [] q833216 (succProd x833216) x833216.prod
      (genZ 131073 q833216 (succProd x833216) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d833216 : ∀ X, Inv P X 131073 131072 3 [] q833216 (succProd x833216) x833216.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c833216
  have c826869 : search []
      100000 524289 524288 3 [] q826869 (succProd x826869) x826869.prod
      (genZ 524289 q826869 (succProd x826869) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d826869 : ∀ X, Inv P X 524289 524288 3 [] q826869 (succProd x826869) x826869.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c826869
  have c817552 : search []
      100000 65537 65536 3 [] q817552 (succProd x817552) x817552.prod
      (genZ 65537 q817552 (succProd x817552) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d817552 : ∀ X, Inv P X 65537 65536 3 [] q817552 (succProd x817552) x817552.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c817552
  have c816944 : search [(x817552.prod, 65537, succProd x817552, 65536, 3, [], q817552),
      (x826869.prod, 524289, succProd x826869, 524288, 3, [], q826869),
      (x833216.prod, 131073, succProd x833216, 131072, 3, [], q833216),
      (x844487.prod, 131073, succProd x844487, 131072, 3, [], q844487),
      (x861284.prod, 32769, succProd x861284, 32768, 3, [], q861284)]
      100000 16385 16384 2 [] q816944 (succProd x816944) x816944.prod
      (genZ 16385 q816944 (succProd x816944) 4 1 (2 * 16384) []) = true := by
    decide +kernel
  have d816944 : ∀ X, Inv P X 16385 16384 2 [] q816944 (succProd x816944) x816944.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d817552
      · exact d826869
      · exact d833216
      · exact d844487
      · exact d861284) _ _ _ _ _ _ _ _ (by norm_num) c816944
  have c807352 : search []
      100000 32769 32768 3 [] q807352 (succProd x807352) x807352.prod
      (genZ 32769 q807352 (succProd x807352) 4 1 (2 * 32768) []) = true := by
    decide +kernel
  have d807352 : ∀ X, Inv P X 32769 32768 3 [] q807352 (succProd x807352) x807352.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c807352
  have c795804 : search []
      100000 2097153 2097152 3 [] q795804 (succProd x795804) x795804.prod
      (genZ 2097153 q795804 (succProd x795804) 4 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d795804 : ∀ X, Inv P X 2097153 2097152 3 [] q795804 (succProd x795804) x795804.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c795804
  have c791006 : search [(x795804.prod, 2097153, succProd x795804, 2097152, 3, [], q795804)]
      100000 16385 16384 2 [] q791006 (succProd x791006) x791006.prod
      (genZ 16385 q791006 (succProd x791006) 4 1 (2 * 16384) []) = true := by
    decide +kernel
  have d791006 : ∀ X, Inv P X 16385 16384 2 [] q791006 (succProd x791006) x791006.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d795804) _ _ _ _ _ _ _ _ (by norm_num) c791006
  have c790993 : search [(x791006.prod, 16385, succProd x791006, 16384, 2, [], q791006),
      (x807352.prod, 32769, succProd x807352, 32768, 3, [], q807352),
      (x816944.prod, 16385, succProd x816944, 16384, 2, [], q816944),
      (x908959.prod, 65537, succProd x908959, 65536, 3, [], q908959),
      (x944177.prod, 32769, succProd x944177, 32768, 3, [], q944177),
      (x998718.prod, 16385, succProd x998718, 16384, 2, [], q998718),
      (x1016484.prod, 8193, succProd x1016484, 8192, 2, [], q1016484)]
      100000 4097 4096 2 [] q790993 (succProd x790993) x790993.prod
      (genZ 4097 q790993 (succProd x790993) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d790993 : ∀ X, Inv P X 4097 4096 2 [] q790993 (succProd x790993) x790993.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d791006
      · exact d807352
      · exact d816944
      · exact d908959
      · exact d944177
      · exact d998718
      · exact d1016484) _ _ _ _ _ _ _ _ (by norm_num) c790993
  have c784296 : search []
      100000 2049 2048 2 [] q784296 (succProd x784296) x784296.prod
      (genZ 2049 q784296 (succProd x784296) 4 1 (2 * 2048) []) = true := by
    decide +kernel
  have d784296 : ∀ X, Inv P X 2049 2048 2 [] q784296 (succProd x784296) x784296.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c784296
  have c773054 : search []
      100000 8193 8192 2 [] q773054 (succProd x773054) x773054.prod
      (genZ 8193 q773054 (succProd x773054) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d773054 : ∀ X, Inv P X 8193 8192 2 [] q773054 (succProd x773054) x773054.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c773054
  have c761437 : search []
      100000 32769 32768 3 [] q761437 (succProd x761437) x761437.prod
      (genZ 32769 q761437 (succProd x761437) 4 1 (2 * 32768) []) = true := by
    decide +kernel
  have d761437 : ∀ X, Inv P X 32769 32768 3 [] q761437 (succProd x761437) x761437.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c761437
  have c752339 : search [(x761437.prod, 32769, succProd x761437, 32768, 3, [], q761437)]
      100000 16385 16384 2 [] q752339 (succProd x752339) x752339.prod
      (genZ 16385 q752339 (succProd x752339) 4 1 (2 * 16384) []) = true := by
    decide +kernel
  have d752339 : ∀ X, Inv P X 16385 16384 2 [] q752339 (succProd x752339) x752339.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d761437) _ _ _ _ _ _ _ _ (by norm_num) c752339
  have c742066 : search []
      100000 32769 32768 3 [] q742066 (succProd x742066) x742066.prod
      (genZ 32769 q742066 (succProd x742066) 4 1 (2 * 32768) []) = true := by
    decide +kernel
  have d742066 : ∀ X, Inv P X 32769 32768 3 [] q742066 (succProd x742066) x742066.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c742066
  have c728666 : search []
      100000 32769 32768 3 [] q728666 (succProd x728666) x728666.prod
      (genZ 32769 q728666 (succProd x728666) 4 1 (2 * 32768) []) = true := by
    decide +kernel
  have d728666 : ∀ X, Inv P X 32769 32768 3 [] q728666 (succProd x728666) x728666.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c728666
  have c728661 : search [(x728666.prod, 32769, succProd x728666, 32768, 3, [], q728666),
      (x742066.prod, 32769, succProd x742066, 32768, 3, [], q742066)]
      100000 8193 8192 2 [] q728661 (succProd x728661) x728661.prod
      (genZ 8193 q728661 (succProd x728661) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d728661 : ∀ X, Inv P X 8193 8192 2 [] q728661 (succProd x728661) x728661.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d728666
      · exact d742066) _ _ _ _ _ _ _ _ (by norm_num) c728661
  have c719013 : search []
      100000 65537 65536 3 [] q719013 (succProd x719013) x719013.prod
      (genZ 65537 q719013 (succProd x719013) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d719013 : ∀ X, Inv P X 65537 65536 3 [] q719013 (succProd x719013) x719013.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c719013
  have c712022 : search []
      100000 65537 65536 3 [] q712022 (succProd x712022) x712022.prod
      (genZ 65537 q712022 (succProd x712022) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d712022 : ∀ X, Inv P X 65537 65536 3 [] q712022 (succProd x712022) x712022.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c712022
  have c707169 : search [(x712022.prod, 65537, succProd x712022, 65536, 3, [], q712022),
      (x719013.prod, 65537, succProd x719013, 65536, 3, [], q719013)]
      100000 8193 8192 2 [] q707169 (succProd x707169) x707169.prod
      (genZ 8193 q707169 (succProd x707169) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d707169 : ∀ X, Inv P X 8193 8192 2 [] q707169 (succProd x707169) x707169.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d712022
      · exact d719013) _ _ _ _ _ _ _ _ (by norm_num) c707169
  have c691485 : search []
      100000 65537 65536 3 [] q691485 (succProd x691485) x691485.prod
      (genZ 65537 q691485 (succProd x691485) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d691485 : ∀ X, Inv P X 65537 65536 3 [] q691485 (succProd x691485) x691485.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c691485
  have c679250 : search []
      100000 262145 262144 3 [] q679250 (succProd x679250) x679250.prod
      (genZ 262145 q679250 (succProd x679250) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d679250 : ∀ X, Inv P X 262145 262144 3 [] q679250 (succProd x679250) x679250.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c679250
  have c665615 : search []
      100000 524289 524288 3 [] q665615 (succProd x665615) x665615.prod
      (genZ 524289 q665615 (succProd x665615) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d665615 : ∀ X, Inv P X 524289 524288 3 [] q665615 (succProd x665615) x665615.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c665615
  have c662767 : search [(x665615.prod, 524289, succProd x665615, 524288, 3, [], q665615),
      (x679250.prod, 262145, succProd x679250, 262144, 3, [], q679250)]
      100000 131073 131072 3 [] q662767 (succProd x662767) x662767.prod
      (genZ 131073 q662767 (succProd x662767) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d662767 : ∀ X, Inv P X 131073 131072 3 [] q662767 (succProd x662767) x662767.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d665615
      · exact d679250) _ _ _ _ _ _ _ _ (by norm_num) c662767
  have c657042 : search [(x662767.prod, 131073, succProd x662767, 131072, 3, [], q662767)]
      100000 65537 65536 3 [] q657042 (succProd x657042) x657042.prod
      (genZ 65537 q657042 (succProd x657042) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d657042 : ∀ X, Inv P X 65537 65536 3 [] q657042 (succProd x657042) x657042.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d662767) _ _ _ _ _ _ _ _ (by norm_num) c657042
  have c655802 : search [(x657042.prod, 65537, succProd x657042, 65536, 3, [], q657042),
      (x691485.prod, 65537, succProd x691485, 65536, 3, [], q691485)]
      100000 16385 16384 2 [] q655802 (succProd x655802) x655802.prod
      (genZ 16385 q655802 (succProd x655802) 4 1 (2 * 16384) []) = true := by
    decide +kernel
  have d655802 : ∀ X, Inv P X 16385 16384 2 [] q655802 (succProd x655802) x655802.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d657042
      · exact d691485) _ _ _ _ _ _ _ _ (by norm_num) c655802
  have c643730 : search []
      100000 524289 524288 3 [] q643730 (succProd x643730) x643730.prod
      (genZ 524289 q643730 (succProd x643730) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d643730 : ∀ X, Inv P X 524289 524288 3 [] q643730 (succProd x643730) x643730.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c643730
  have c635327 : search [(x643730.prod, 524289, succProd x643730, 524288, 3, [], q643730)]
      100000 262145 262144 3 [] q635327 (succProd x635327) x635327.prod
      (genZ 262145 q635327 (succProd x635327) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d635327 : ∀ X, Inv P X 262145 262144 3 [] q635327 (succProd x635327) x635327.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d643730) _ _ _ _ _ _ _ _ (by norm_num) c635327
  have c612576 : search []
      100000 4194305 4194304 3 [] q612576 (succProd x612576) x612576.prod
      (genZ 4194305 q612576 (succProd x612576) 4 1 (2 * 4194304) []) = true := by
    decide +kernel
  have d612576 : ∀ X, Inv P X 4194305 4194304 3 [] q612576 (succProd x612576) x612576.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c612576
  have c612570 : search [(x612576.prod, 4194305, succProd x612576, 4194304, 3, [], q612576)]
      100000 2097153 2097152 3 [] q612570 (succProd x612570) x612570.prod
      (genZ 2097153 q612570 (succProd x612570) 4 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d612570 : ∀ X, Inv P X 2097153 2097152 3 [] q612570 (succProd x612570) x612570.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d612576) _ _ _ _ _ _ _ _ (by norm_num) c612570
  have c588318 : search []
      100000 131073 131072 3 [] q588318 (succProd x588318) x588318.prod
      (genZ 131073 q588318 (succProd x588318) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d588318 : ∀ X, Inv P X 131073 131072 3 [] q588318 (succProd x588318) x588318.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c588318
  have c567724 : search []
      100000 131073 131072 3 [] q567724 (succProd x567724) x567724.prod
      (genZ 131073 q567724 (succProd x567724) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d567724 : ∀ X, Inv P X 131073 131072 3 [] q567724 (succProd x567724) x567724.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c567724
  have c559447 : search []
      100000 131073 131072 3 [] q559447 (succProd x559447) x559447.prod
      (genZ 131073 q559447 (succProd x559447) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d559447 : ∀ X, Inv P X 131073 131072 3 [] q559447 (succProd x559447) x559447.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c559447
  have c558890 : search [(x559447.prod, 131073, succProd x559447, 131072, 3, [], q559447),
      (x567724.prod, 131073, succProd x567724, 131072, 3, [], q567724),
      (x588318.prod, 131073, succProd x588318, 131072, 3, [], q588318)]
      100000 65537 65536 3 [] q558890 (succProd x558890) x558890.prod
      (genZ 65537 q558890 (succProd x558890) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d558890 : ∀ X, Inv P X 65537 65536 3 [] q558890 (succProd x558890) x558890.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d559447
      · exact d567724
      · exact d588318) _ _ _ _ _ _ _ _ (by norm_num) c558890
  have c552689 : search [(x558890.prod, 65537, succProd x558890, 65536, 3, [], q558890)]
      100000 32769 32768 3 [] q552689 (succProd x552689) x552689.prod
      (genZ 32769 q552689 (succProd x552689) 4 1 (2 * 32768) []) = true := by
    decide +kernel
  have d552689 : ∀ X, Inv P X 32769 32768 3 [] q552689 (succProd x552689) x552689.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d558890) _ _ _ _ _ _ _ _ (by norm_num) c552689
  have c537839 : search []
      100000 524289 524288 3 [] q537839 (succProd x537839) x537839.prod
      (genZ 524289 q537839 (succProd x537839) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d537839 : ∀ X, Inv P X 524289 524288 3 [] q537839 (succProd x537839) x537839.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c537839
  have c535017 : search [(x537839.prod, 524289, succProd x537839, 524288, 3, [], q537839)]
      100000 65537 65536 3 [] q535017 (succProd x535017) x535017.prod
      (genZ 65537 q535017 (succProd x535017) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d535017 : ∀ X, Inv P X 65537 65536 3 [] q535017 (succProd x535017) x535017.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d537839) _ _ _ _ _ _ _ _ (by norm_num) c535017
  have c529831 : search [(x535017.prod, 65537, succProd x535017, 65536, 3, [], q535017),
      (x552689.prod, 32769, succProd x552689, 32768, 3, [], q552689),
      (x612570.prod, 2097153, succProd x612570, 2097152, 3, [], q612570),
      (x635327.prod, 262145, succProd x635327, 262144, 3, [], q635327),
      (x655802.prod, 16385, succProd x655802, 16384, 2, [], q655802),
      (x707169.prod, 8193, succProd x707169, 8192, 2, [], q707169),
      (x728661.prod, 8193, succProd x728661, 8192, 2, [], q728661),
      (x752339.prod, 16385, succProd x752339, 16384, 2, [], q752339),
      (x773054.prod, 8193, succProd x773054, 8192, 2, [], q773054)]
      100000 4097 4096 2 [] q529831 (succProd x529831) x529831.prod
      (genZ 4097 q529831 (succProd x529831) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d529831 : ∀ X, Inv P X 4097 4096 2 [] q529831 (succProd x529831) x529831.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d535017
      · exact d552689
      · exact d612570
      · exact d635327
      · exact d655802
      · exact d707169
      · exact d728661
      · exact d752339
      · exact d773054) _ _ _ _ _ _ _ _ (by norm_num) c529831
  have c503620 : search []
      100000 2097153 2097152 3 [] q503620 (succProd x503620) x503620.prod
      (genZ 2097153 q503620 (succProd x503620) 4 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d503620 : ∀ X, Inv P X 2097153 2097152 3 [] q503620 (succProd x503620) x503620.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c503620
  have c501577 : search [(x503620.prod, 2097153, succProd x503620, 2097152, 3, [], q503620)]
      100000 65537 65536 3 [] q501577 (succProd x501577) x501577.prod
      (genZ 65537 q501577 (succProd x501577) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d501577 : ∀ X, Inv P X 65537 65536 3 [] q501577 (succProd x501577) x501577.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d503620) _ _ _ _ _ _ _ _ (by norm_num) c501577
  have c489646 : search []
      100000 131073 131072 3 [] q489646 (succProd x489646) x489646.prod
      (genZ 131073 q489646 (succProd x489646) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d489646 : ∀ X, Inv P X 131073 131072 3 [] q489646 (succProd x489646) x489646.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c489646
  have c471415 : search []
      100000 262145 262144 3 [] q471415 (succProd x471415) x471415.prod
      (genZ 262145 q471415 (succProd x471415) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d471415 : ∀ X, Inv P X 262145 262144 3 [] q471415 (succProd x471415) x471415.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c471415
  have c455743 : search []
      100000 1048577 1048576 3 [] q455743 (succProd x455743) x455743.prod
      (genZ 1048577 q455743 (succProd x455743) 4 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d455743 : ∀ X, Inv P X 1048577 1048576 3 [] q455743 (succProd x455743) x455743.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c455743
  have c452317 : search [(x455743.prod, 1048577, succProd x455743, 1048576, 3, [], q455743)]
      100000 524289 524288 3 [] q452317 (succProd x452317) x452317.prod
      (genZ 524289 q452317 (succProd x452317) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d452317 : ∀ X, Inv P X 524289 524288 3 [] q452317 (succProd x452317) x452317.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d455743) _ _ _ _ _ _ _ _ (by norm_num) c452317
  have c439422 : search []
      100000 8388609 8388608 4 [] q439422 (succProd x439422) x439422.prod
      (genZ 8388609 q439422 (succProd x439422) 4 1 (2 * 8388608) []) = true := by
    decide +kernel
  have d439422 : ∀ X, Inv P X 8388609 8388608 4 [] q439422 (succProd x439422) x439422.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c439422
  have c432371 : search []
      100000 524289 524288 3 [] q432371 (succProd x432371) x432371.prod
      (genZ 524289 q432371 (succProd x432371) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d432371 : ∀ X, Inv P X 524289 524288 3 [] q432371 (succProd x432371) x432371.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c432371
  have c400975 : search []
      100000 8388609 8388608 4 [] q400975 (succProd x400975) x400975.prod
      (genZ 8388609 q400975 (succProd x400975) 4 1 (2 * 8388608) []) = true := by
    decide +kernel
  have d400975 : ∀ X, Inv P X 8388609 8388608 4 [] q400975 (succProd x400975) x400975.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c400975
  have c400467 : search [(x400975.prod, 8388609, succProd x400975, 8388608, 4, [], q400975)]
      100000 1048577 1048576 3 [] q400467 (succProd x400467) x400467.prod
      (genZ 1048577 q400467 (succProd x400467) 4 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d400467 : ∀ X, Inv P X 1048577 1048576 3 [] q400467 (succProd x400467) x400467.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d400975) _ _ _ _ _ _ _ _ (by norm_num) c400467
  have c391936 : search []
      100000 8388609 8388608 4 [] q391936 (succProd x391936) x391936.prod
      (genZ 8388609 q391936 (succProd x391936) 4 1 (2 * 8388608) []) = true := by
    decide +kernel
  have d391936 : ∀ X, Inv P X 8388609 8388608 4 [] q391936 (succProd x391936) x391936.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c391936
  have c383219 : search [(x391936.prod, 8388609, succProd x391936, 8388608, 4, [], q391936),
      (x400467.prod, 1048577, succProd x400467, 1048576, 3, [], q400467),
      (x432371.prod, 524289, succProd x432371, 524288, 3, [], q432371)]
      100000 262145 262144 3 [] q383219 (succProd x383219) x383219.prod
      (genZ 262145 q383219 (succProd x383219) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d383219 : ∀ X, Inv P X 262145 262144 3 [] q383219 (succProd x383219) x383219.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d391936
      · exact d400467
      · exact d432371) _ _ _ _ _ _ _ _ (by norm_num) c383219
  have c374292 : search [(x383219.prod, 262145, succProd x383219, 262144, 3, [], q383219),
      (x439422.prod, 8388609, succProd x439422, 8388608, 4, [], q439422),
      (x452317.prod, 524289, succProd x452317, 524288, 3, [], q452317),
      (x471415.prod, 262145, succProd x471415, 262144, 3, [], q471415)]
      100000 131073 131072 3 [] q374292 (succProd x374292) x374292.prod
      (genZ 131073 q374292 (succProd x374292) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d374292 : ∀ X, Inv P X 131073 131072 3 [] q374292 (succProd x374292) x374292.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d383219
      · exact d439422
      · exact d452317
      · exact d471415) _ _ _ _ _ _ _ _ (by norm_num) c374292
  have c363120 : search []
      100000 8388609 8388608 4 [] q363120 (succProd x363120) x363120.prod
      (genZ 8388609 q363120 (succProd x363120) 4 1 (2 * 8388608) []) = true := by
    decide +kernel
  have d363120 : ∀ X, Inv P X 8388609 8388608 4 [] q363120 (succProd x363120) x363120.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c363120
  have c343727 : search []
      100000 131073 131072 3 [] q343727 (succProd x343727) x343727.prod
      (genZ 131073 q343727 (succProd x343727) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d343727 : ∀ X, Inv P X 131073 131072 3 [] q343727 (succProd x343727) x343727.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c343727
  have c336132 : search []
      100000 1048577 1048576 3 [] q336132 (succProd x336132) x336132.prod
      (genZ 1048577 q336132 (succProd x336132) 4 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d336132 : ∀ X, Inv P X 1048577 1048576 3 [] q336132 (succProd x336132) x336132.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c336132
  have c323976 : search []
      100000 524289 524288 3 [] q323976 (succProd x323976) x323976.prod
      (genZ 524289 q323976 (succProd x323976) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d323976 : ∀ X, Inv P X 524289 524288 3 [] q323976 (succProd x323976) x323976.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c323976
  have c321869 : search [(x323976.prod, 524289, succProd x323976, 524288, 3, [], q323976),
      (x336132.prod, 1048577, succProd x336132, 1048576, 3, [], q336132),
      (x343727.prod, 131073, succProd x343727, 131072, 3, [], q343727),
      (x363120.prod, 8388609, succProd x363120, 8388608, 4, [], q363120),
      (x374292.prod, 131073, succProd x374292, 131072, 3, [], q374292),
      (x489646.prod, 131073, succProd x489646, 131072, 3, [], q489646)]
      100000 65537 65536 3 [] q321869 (succProd x321869) x321869.prod
      (genZ 65537 q321869 (succProd x321869) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d321869 : ∀ X, Inv P X 65537 65536 3 [] q321869 (succProd x321869) x321869.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d323976
      · exact d336132
      · exact d343727
      · exact d363120
      · exact d374292
      · exact d489646) _ _ _ _ _ _ _ _ (by norm_num) c321869
  have c304901 : search []
      100000 524289 524288 3 [] q304901 (succProd x304901) x304901.prod
      (genZ 524289 q304901 (succProd x304901) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d304901 : ∀ X, Inv P X 524289 524288 3 [] q304901 (succProd x304901) x304901.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c304901
  have c300689 : search [(x304901.prod, 524289, succProd x304901, 524288, 3, [], q304901)]
      100000 65537 65536 3 [] q300689 (succProd x300689) x300689.prod
      (genZ 65537 q300689 (succProd x300689) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d300689 : ∀ X, Inv P X 65537 65536 3 [] q300689 (succProd x300689) x300689.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d304901) _ _ _ _ _ _ _ _ (by norm_num) c300689
  have c289158 : search []
      100000 65537 65536 3 [] q289158 (succProd x289158) x289158.prod
      (genZ 65537 q289158 (succProd x289158) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d289158 : ∀ X, Inv P X 65537 65536 3 [] q289158 (succProd x289158) x289158.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c289158
  have c283436 : search [(x289158.prod, 65537, succProd x289158, 65536, 3, [], q289158)]
      100000 16385 16384 2 [] q283436 (succProd x283436) x283436.prod
      (genZ 16385 q283436 (succProd x283436) 4 1 (2 * 16384) []) = true := by
    decide +kernel
  have d283436 : ∀ X, Inv P X 16385 16384 2 [] q283436 (succProd x283436) x283436.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d289158) _ _ _ _ _ _ _ _ (by norm_num) c283436
  have c283416 : search [(x283436.prod, 16385, succProd x283436, 16384, 2, [], q283436),
      (x300689.prod, 65537, succProd x300689, 65536, 3, [], q300689),
      (x321869.prod, 65537, succProd x321869, 65536, 3, [], q321869),
      (x501577.prod, 65537, succProd x501577, 65536, 3, [], q501577),
      (x529831.prod, 4097, succProd x529831, 4096, 2, [], q529831)]
      100000 2049 2048 2 [] q283416 (succProd x283416) x283416.prod
      (genZ 2049 q283416 (succProd x283416) 4 1 (2 * 2048) []) = true := by
    decide +kernel
  have d283416 : ∀ X, Inv P X 2049 2048 2 [] q283416 (succProd x283416) x283416.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d283436
      · exact d300689
      · exact d321869
      · exact d501577
      · exact d529831) _ _ _ _ _ _ _ _ (by norm_num) c283416
  have c283387 : search [(x283416.prod, 2049, succProd x283416, 2048, 2, [], q283416),
      (x784296.prod, 2049, succProd x784296, 2048, 2, [], q784296),
      (x790993.prod, 4097, succProd x790993, 4096, 2, [], q790993),
      (x1023176.prod, 2049, succProd x1023176, 2048, 2, [], q1023176),
      (x1316437.prod, 65537, succProd x1316437, 65536, 3, [], q1316437),
      (x1323600.prod, 4097, succProd x1323600, 4096, 2, [], q1323600),
      (x1343692.prod, 2049, succProd x1343692, 2048, 2, [], q1343692),
      (x1501095.prod, 513, succProd x1501095, 512, 2, [], q1501095)]
      100000 65 64 1 [79, 157, 313] q283387 (succProd x283387) x283387.prod
      (genZ 65 q283387 (succProd x283387) 4 1 (2 * 64) []) = true := by
    decide +kernel
  have d283387 : ∀ X, Inv P X 65 64 1 [79, 157, 313] q283387 (succProd x283387) x283387.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d283416
      · exact d784296
      · exact d790993
      · exact d1023176
      · exact d1316437
      · exact d1323600
      · exact d1343692
      · exact d1501095) _ _ _ _ _ _ _ _ (by norm_num) c283387
  have c267953 : search []
      100000 2049 2048 2 [] q267953 (succProd x267953) x267953.prod
      (genZ 2049 q267953 (succProd x267953) 4 1 (2 * 2048) []) = true := by
    decide +kernel
  have d267953 : ∀ X, Inv P X 2049 2048 2 [] q267953 (succProd x267953) x267953.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c267953
  have c264607 : search [(x267953.prod, 2049, succProd x267953, 2048, 2, [], q267953)]
      100000 513 512 2 [] q264607 (succProd x264607) x264607.prod
      (genZ 513 q264607 (succProd x264607) 4 1 (2 * 512) []) = true := by
    decide +kernel
  have d264607 : ∀ X, Inv P X 513 512 2 [] q264607 (succProd x264607) x264607.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d267953) _ _ _ _ _ _ _ _ (by norm_num) c264607
  have c253354 : search []
      100000 65537 65536 3 [] q253354 (succProd x253354) x253354.prod
      (genZ 65537 q253354 (succProd x253354) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d253354 : ∀ X, Inv P X 65537 65536 3 [] q253354 (succProd x253354) x253354.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c253354
  have c253328 : search [(x253354.prod, 65537, succProd x253354, 65536, 3, [], q253354),
      (x264607.prod, 513, succProd x264607, 512, 2, [], q264607)]
      100000 129 128 2 [157, 313] q253328 (succProd x253328) x253328.prod
      (genZ 129 q253328 (succProd x253328) 4 1 (2 * 128) []) = true := by
    decide +kernel
  have d253328 : ∀ X, Inv P X 129 128 2 [157, 313] q253328 (succProd x253328) x253328.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d253354
      · exact d264607) _ _ _ _ _ _ _ _ (by norm_num) c253328
  have c237001 : search []
      100000 262145 262144 3 [] q237001 (succProd x237001) x237001.prod
      (genZ 262145 q237001 (succProd x237001) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d237001 : ∀ X, Inv P X 262145 262144 3 [] q237001 (succProd x237001) x237001.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c237001
  have c211953 : search []
      100000 524289 524288 3 [] q211953 (succProd x211953) x211953.prod
      (genZ 524289 q211953 (succProd x211953) 4 1 (2 * 524288) []) = true := by
    decide +kernel
  have d211953 : ∀ X, Inv P X 524289 524288 3 [] q211953 (succProd x211953) x211953.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c211953
  have c207046 : search [(x211953.prod, 524289, succProd x211953, 524288, 3, [], q211953)]
      100000 262145 262144 3 [] q207046 (succProd x207046) x207046.prod
      (genZ 262145 q207046 (succProd x207046) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d207046 : ∀ X, Inv P X 262145 262144 3 [] q207046 (succProd x207046) x207046.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d211953) _ _ _ _ _ _ _ _ (by norm_num) c207046
  have c198616 : search [(x207046.prod, 262145, succProd x207046, 262144, 3, [], q207046)]
      100000 131073 131072 3 [] q198616 (succProd x198616) x198616.prod
      (genZ 131073 q198616 (succProd x198616) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d198616 : ∀ X, Inv P X 131073 131072 3 [] q198616 (succProd x198616) x198616.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d207046) _ _ _ _ _ _ _ _ (by norm_num) c198616
  have c196804 : search [(x198616.prod, 131073, succProd x198616, 131072, 3, [], q198616)]
      100000 8193 8192 2 [] q196804 (succProd x196804) x196804.prod
      (genZ 8193 q196804 (succProd x196804) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d196804 : ∀ X, Inv P X 8193 8192 2 [] q196804 (succProd x196804) x196804.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d198616) _ _ _ _ _ _ _ _ (by norm_num) c196804
  have c196321 : search [(x196804.prod, 8193, succProd x196804, 8192, 2, [], q196804),
      (x237001.prod, 262145, succProd x237001, 262144, 3, [], q237001)]
      100000 1025 1024 2 [] q196321 (succProd x196321) x196321.prod
      (genZ 1025 q196321 (succProd x196321) 4 1 (2 * 1024) []) = true := by
    decide +kernel
  have d196321 : ∀ X, Inv P X 1025 1024 2 [] q196321 (succProd x196321) x196321.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d196804
      · exact d237001) _ _ _ _ _ _ _ _ (by norm_num) c196321
  have c179798 : search []
      100000 65537 65536 3 [] q179798 (succProd x179798) x179798.prod
      (genZ 65537 q179798 (succProd x179798) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d179798 : ∀ X, Inv P X 65537 65536 3 [] q179798 (succProd x179798) x179798.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c179798
  have c175574 : search [(x179798.prod, 65537, succProd x179798, 65536, 3, [], q179798)]
      100000 4097 4096 2 [] q175574 (succProd x175574) x175574.prod
      (genZ 4097 q175574 (succProd x175574) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d175574 : ∀ X, Inv P X 4097 4096 2 [] q175574 (succProd x175574) x175574.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d179798) _ _ _ _ _ _ _ _ (by norm_num) c175574
  have c174810 : search [(x175574.prod, 4097, succProd x175574, 4096, 2, [], q175574),
      (x196321.prod, 1025, succProd x196321, 1024, 2, [], q196321)]
      100000 257 256 2 [313] q174810 (succProd x174810) x174810.prod
      (genZ 257 q174810 (succProd x174810) 4 1 (2 * 256) []) = true := by
    decide +kernel
  have d174810 : ∀ X, Inv P X 257 256 2 [313] q174810 (succProd x174810) x174810.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d175574
      · exact d196321) _ _ _ _ _ _ _ _ (by norm_num) c174810
  have c169229 : search [(x174810.prod, 257, succProd x174810, 256, 2, [313], q174810),
      (x253328.prod, 129, succProd x253328, 128, 2, [157, 313], q253328),
      (x283387.prod, 65, succProd x283387, 64, 1, [79, 157, 313], q283387),
      (x1546406.prod, 8193, succProd x1546406, 8192, 2, [], q1546406),
      (x1574172.prod, 65, succProd x1574172, 64, 1, [79, 157, 313], q1574172)]
      100000 17 16 1 [79, 157, 313] q169229 (succProd x169229) x169229.prod
      (genZ 17 q169229 (succProd x169229) 4 1 (2 * 16) []) = true := by
    decide +kernel
  have d169229 : ∀ X, Inv P X 17 16 1 [79, 157, 313] q169229 (succProd x169229) x169229.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d174810
      · exact d253328
      · exact d283387
      · exact d1546406
      · exact d1574172) _ _ _ _ _ _ _ _ (by norm_num) c169229
  have c156076 : search []
      100000 131073 131072 3 [] q156076 (succProd x156076) x156076.prod
      (genZ 131073 q156076 (succProd x156076) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d156076 : ∀ X, Inv P X 131073 131072 3 [] q156076 (succProd x156076) x156076.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c156076
  have c147913 : search []
      100000 8193 8192 2 [] q147913 (succProd x147913) x147913.prod
      (genZ 8193 q147913 (succProd x147913) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d147913 : ∀ X, Inv P X 8193 8192 2 [] q147913 (succProd x147913) x147913.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c147913
  have c147793 : search [(x147913.prod, 8193, succProd x147913, 8192, 2, [], q147913),
      (x156076.prod, 131073, succProd x156076, 131072, 3, [], q156076)]
      100000 257 256 2 [313] q147793 (succProd x147793) x147793.prod
      (genZ 257 q147793 (succProd x147793) 4 1 (2 * 256) []) = true := by
    decide +kernel
  have d147793 : ∀ X, Inv P X 257 256 2 [313] q147793 (succProd x147793) x147793.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d147913
      · exact d156076) _ _ _ _ _ _ _ _ (by norm_num) c147793
  have c130515 : search []
      100000 513 512 2 [] q130515 (succProd x130515) x130515.prod
      (genZ 513 q130515 (succProd x130515) 4 1 (2 * 512) []) = true := by
    decide +kernel
  have d130515 : ∀ X, Inv P X 513 512 2 [] q130515 (succProd x130515) x130515.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c130515
  have c115266 : search []
      100000 1025 1024 2 [] q115266 (succProd x115266) x115266.prod
      (genZ 1025 q115266 (succProd x115266) 4 1 (2 * 1024) []) = true := by
    decide +kernel
  have d115266 : ∀ X, Inv P X 1025 1024 2 [] q115266 (succProd x115266) x115266.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c115266
  have c100341 : search []
      100000 131073 131072 3 [] q100341 (succProd x100341) x100341.prod
      (genZ 131073 q100341 (succProd x100341) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d100341 : ∀ X, Inv P X 131073 131072 3 [] q100341 (succProd x100341) x100341.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c100341
  have c90245 : search []
      100000 262145 262144 3 [] q90245 (succProd x90245) x90245.prod
      (genZ 262145 q90245 (succProd x90245) 4 1 (2 * 262144) []) = true := by
    decide +kernel
  have d90245 : ∀ X, Inv P X 262145 262144 3 [] q90245 (succProd x90245) x90245.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c90245
  have c90224 : search [(x90245.prod, 262145, succProd x90245, 262144, 3, [], q90245),
      (x100341.prod, 131073, succProd x100341, 131072, 3, [], q100341)]
      100000 2049 2048 2 [] q90224 (succProd x90224) x90224.prod
      (genZ 2049 q90224 (succProd x90224) 4 1 (2 * 2048) []) = true := by
    decide +kernel
  have d90224 : ∀ X, Inv P X 2049 2048 2 [] q90224 (succProd x90224) x90224.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d90245
      · exact d100341) _ _ _ _ _ _ _ _ (by norm_num) c90224
  have c77946 : search []
      100000 65537 65536 3 [] q77946 (succProd x77946) x77946.prod
      (genZ 65537 q77946 (succProd x77946) 4 1 (2 * 65536) []) = true := by
    decide +kernel
  have d77946 : ∀ X, Inv P X 65537 65536 3 [] q77946 (succProd x77946) x77946.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c77946
  have c70956 : search []
      100000 4097 4096 2 [] q70956 (succProd x70956) x70956.prod
      (genZ 4097 q70956 (succProd x70956) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d70956 : ∀ X, Inv P X 4097 4096 2 [] q70956 (succProd x70956) x70956.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c70956
  have c62279 : search [(x70956.prod, 4097, succProd x70956, 4096, 2, [], q70956),
      (x77946.prod, 65537, succProd x77946, 65536, 3, [], q77946),
      (x90224.prod, 2049, succProd x90224, 2048, 2, [], q90224)]
      100000 1025 1024 2 [] q62279 (succProd x62279) x62279.prod
      (genZ 1025 q62279 (succProd x62279) 4 1 (2 * 1024) []) = true := by
    decide +kernel
  have d62279 : ∀ X, Inv P X 1025 1024 2 [] q62279 (succProd x62279) x62279.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d70956
      · exact d77946
      · exact d90224) _ _ _ _ _ _ _ _ (by norm_num) c62279
  have c54553 : search []
      100000 4097 4096 2 [] q54553 (succProd x54553) x54553.prod
      (genZ 4097 q54553 (succProd x54553) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d54553 : ∀ X, Inv P X 4097 4096 2 [] q54553 (succProd x54553) x54553.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c54553
  have c42308 : search []
      100000 4097 4096 2 [] q42308 (succProd x42308) x42308.prod
      (genZ 4097 q42308 (succProd x42308) 4 1 (2 * 4096) []) = true := by
    decide +kernel
  have d42308 : ∀ X, Inv P X 4097 4096 2 [] q42308 (succProd x42308) x42308.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c42308
  have c35536 : search []
      100000 1025 1024 2 [] q35536 (succProd x35536) x35536.prod
      (genZ 1025 q35536 (succProd x35536) 4 1 (2 * 1024) []) = true := by
    decide +kernel
  have d35536 : ∀ X, Inv P X 1025 1024 2 [] q35536 (succProd x35536) x35536.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c35536
  have c21184 : search []
      100000 1025 1024 2 [] q21184 (succProd x21184) x21184.prod
      (genZ 1025 q21184 (succProd x21184) 4 1 (2 * 1024) []) = true := by
    decide +kernel
  have d21184 : ∀ X, Inv P X 1025 1024 2 [] q21184 (succProd x21184) x21184.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c21184
  have c9139 : search []
      100000 8193 8192 2 [] q9139 (succProd x9139) x9139.prod
      (genZ 8193 q9139 (succProd x9139) 4 1 (2 * 8192) []) = true := by
    decide +kernel
  have d9139 : ∀ X, Inv P X 8193 8192 2 [] q9139 (succProd x9139) x9139.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c9139
  have c1531 : search []
      100000 131073 131072 3 [] q1531 (succProd x1531) x1531.prod
      (genZ 131073 q1531 (succProd x1531) 4 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1531 : ∀ X, Inv P X 131073 131072 3 [] q1531 (succProd x1531) x1531.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1531
  have c27 : search [(x1531.prod, 131073, succProd x1531, 131072, 3, [], q1531),
      (x9139.prod, 8193, succProd x9139, 8192, 2, [], q9139),
      (x21184.prod, 1025, succProd x21184, 1024, 2, [], q21184),
      (x35536.prod, 1025, succProd x35536, 1024, 2, [], q35536),
      (x42308.prod, 4097, succProd x42308, 4096, 2, [], q42308),
      (x54553.prod, 4097, succProd x54553, 4096, 2, [], q54553),
      (x62279.prod, 1025, succProd x62279, 1024, 2, [], q62279)]
      100000 257 256 2 [313] q27 (succProd x27) x27.prod
      (genZ 257 q27 (succProd x27) 4 1 (2 * 256) []) = true := by
    decide +kernel
  have d27 : ∀ X, Inv P X 257 256 2 [313] q27 (succProd x27) x27.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1531
      · exact d9139
      · exact d21184
      · exact d35536
      · exact d42308
      · exact d54553
      · exact d62279) _ _ _ _ _ _ _ _ (by norm_num) c27
  have c7 : search [(x27.prod, 257, succProd x27, 256, 2, [313], q27),
      (x115266.prod, 1025, succProd x115266, 1024, 2, [], q115266),
      (x130515.prod, 513, succProd x130515, 512, 2, [], q130515),
      (x147793.prod, 257, succProd x147793, 256, 2, [313], q147793)]
      100000 17 16 1 [79, 157, 313] q7 (succProd x7) x7.prod
      (genZ 17 q7 (succProd x7) 4 1 (2 * 16) []) = true := by
    decide +kernel
  have d7 : ∀ X, Inv P X 17 16 1 [79, 157, 313] q7 (succProd x7) x7.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d27
      · exact d115266
      · exact d130515
      · exact d147793) _ _ _ _ _ _ _ _ (by norm_num) c7
  have c0 : search [(x7.prod, 17, succProd x7, 16, 1, [79, 157, 313], q7),
      (x169229.prod, 17, succProd x169229, 16, 1, [79, 157, 313], q169229),
      (x1657214.prod, 33, succProd x1657214, 32, 1, [79, 157, 313], q1657214)]
      100000 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod
      (genZ 3 (mkOQ x0) (succProd x0) 4 1 (2 * 2 ^ Nat.log2 3) []) = true := by
    decide +kernel
  have d0 : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d7
      · exact d169229
      · exact d1657214) _ _ _ _ _ _ _ _ (by norm_num) c0
  exact d0

-- Section 9. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hS he hcls h128 _ _ _ _ => False.elim ?_⟩
  have hm : 64 ≤ padicValNat 2 n := by omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h5P : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 5)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P at hP E h5P
  generalize padicValNat 2 n = m at E hm hcls
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 5) (e := 4) (by norm_num)) E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hcls
  have hKd : 313 ∣ 1 + 5 ^ 4 := by norm_num
  have h313P := S7 313 (by norm_num) (by norm_num) (hn5 (by norm_num)) hKd
  have h157P := S1 157 (by norm_num) (by norm_num) (hn5 (by norm_num)) 313 h313P (by norm_num)
  have h79P := S1 79 (by norm_num) (by norm_num) (hn5 (by norm_num)) 157 h157P (by norm_num)
  have hled : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 5 * 5 ^ 4 ∣ (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) := by
      have e : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
          (2 ^ m + 1) * (∏ p ∈ P, (p + 1)) * (1 + 5 ^ 4) := by ring
      rw [e]
      exact (Nat.mul_dvd_mul h5m hd).mul_right _
    rw [E] at h1
    have h2 : 5 ^ 4 * 5 ∣ 5 ^ 4 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 5 ^ 4 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p := by ring
      rw [e, mul_comm (5 ^ 4) 5]
      exact h1
    have h3 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h5P (h5 ▸ hp)
  have e1 : (1 + 5 ^ 4 : ℕ) = 626 := by norm_num
  have e2 : (5 ^ 4 : ℕ) = 625 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      hz := h5P
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn5 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn5 hcz) p hp
      hc313 := S8 313 (by norm_num) (by norm_num) (hn5 (by norm_num)) hKd
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num) (by norm_num))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z5_e4_a2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_z5_e4_a2.step_proof
