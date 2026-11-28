import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2

There is no unitary perfect number `n = 2 ^ a * 3 ^ 7 * (simple odd primes)` with `a ≥ 64` and
`a = 4 mod 8`.

Credit: @aroth01. The base lemmas (`facts`, `path_bound`, `tail_bound`, `exists_child`, `kernel_balance_one`, ...)
are those of reduction `...R1.H2.R1.H1.R1`.

Setting. `P` is the set of simple odd primes (3 is not one of them). `547 ∣ 1 + 3 ^ 7` and `17 ∣ 2 ^ a + 1` are
simple primes that divide no `p + 1` ("closed"). Every simple prime `p` has `p + 1 = 2 ^ i * 3 ^ j * d` with `d` a
product of distinct simple primes, each dividing only this `p + 1`. Ledger: `3 ^ 8` does not divide the product of
the `p + 1`, because `3 ^ 7` exactly divides `n`. Balance: the product of the `1 + 1 / p` times
`(1 + 1 / 2 ^ a) * (2188 / 2187)` is `2`.

Proof. A search over lists `X` of known simple primes, window by window: at the start of the window of `N` every
simple prime below `N` is in `X` (`Inv`); inside it every simple prime below `2 * N - 1` is in `X` or among the
candidates still to be decided (`Win`).
* `cand_mem`: a simple prime `p` of the window `[N, 2 * N - 1)` outside `X` has all the odd prime factors of `p + 1`
  below `N`, hence in `X` and open (dividing no `x + 1` with `x` in `X`), so `p` is one of the finitely many
  candidates `2 ^ i * 3 ^ j * d - 1` listed by `genZ`.
* A candidate is skipped (`dead`) when it has a prime factor up to 47 or fails Fermat's test to the base 3 (a
  prime passes: `not_comp`), or is 3, or is a known member.
* `up_kill`: the weight of `X` alone is at least `2`.
* `low_kill`: the unknown simple primes are at least `N` and lie on disjoint paths (`path_bound`) that start at a
  parent of an open member of `X`, at a prime `q` with `3 ∣ q + 1` (the ledger bounds their number) or at a
  Mersenne prime (`tail_bound`); so their weight is at most
  `((N + 1) / (N - 1)) ^ (opens + ledger) * (N + 1) / (N - 3)`, which is too small.
* `search` runs this as a program: it splits on the first live candidate `y` of the window (`incl_win`: `y` is a
  simple prime and joins `X`; `excl_win`: it is not), and when no candidate is left it moves to the window of
  `2 * N - 1` (`adv_inv`). `sound` proves that `search ... = true` refutes the state.
The functions that the kernel evaluates are written with its own arithmetic on numerals (`Nat.mul`, `Nat.beq`,
`Nat.gcd`, ...), and the powers of two needed for the candidates are carried along instead of being recomputed
(`PN` for the window, one for each open member); Section 2 restates them in the usual notation.
The kernel evaluates the search (`decide +kernel`). To keep each evaluation small the search is cut into 226
pieces (Section 8): a piece stops at the window starts (`holes`) where other pieces begin. The cut was computed by
a script; nothing about it is trusted. All the pieces are steps of one theorem (`root_false`), because Lean reuses
memory between the steps of one proof but not between declarations.
-/

namespace OMA.P_Erdos1052_z3_e7_even

theorem dvd17 {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

end OMA.P_Erdos1052_z3_e7_even

namespace OMA.P_Erdos1052_z3_e7_even_c2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.P_Erdos1052_z3_e7_even (dvd17 dvd257)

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
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 8)) 0)))
      (genZ N OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc

/-- The numbers known not to be simple primes of `n`. -/
def isBad (v : ℕ) : Bool := Nat.beq v 3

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
def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 17)

/-- The new member `y` of the window of `N` joins the open members, with its power of two, unless it is closed. -/
def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

/-- The candidates that remain possible once `y` is a member: not `y`, sharing no member with `y + 1` (`D` is
`gcd (y + 1) Pi`), and within the ledger. -/
def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 8)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

/-- The members that are at least `N`. -/
def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

/-- The weight of the known members alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 2187) Pi) (Nat.mul 2188 S)

/-- `ledgerGo S k r`: the first `t ≥ r` with `3 ^ (8)` dividing `3 ^ (t + 1) * S`, at most `r + k`. -/
def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 8)) 0) r (ledgerGo S k (Nat.succ r))

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 7 0

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
def lowOkA (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 64) 1) 2188) S)
        (Nat.pow (Nat.succ N) (Nat.succ (Nat.add (List.length OQ) (ledgerLeftA S)))))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 64)) 2187) Pi)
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
            (genZ (advN N) OQ S 8 1 (Nat.mul 2 (advP PN (advN N))) []))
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
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl
theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 8) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (2 * 2187 * Pi) (2188 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 8) 0) r (ledgerGo S k (r + 1)) := rfl
theorem lowOkA_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : lowOkA OQ S Pi N =
    (Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (OQ.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ (OQ.length + ledgerLeftA S) * (N - 3))) := rfl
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
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc17 : ∀ p ∈ P, ¬ 17 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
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
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 8) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 8) 0))) = true := by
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
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (a + 1) * S2 :=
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

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 17 := by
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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 8 ∣ 3 ^ a * s) :
    3 ^ 8 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 8 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by
    have h0 : ledgerGo S 0 r = r := rfl
    rw [h0]
    omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 8) 0
    · rw [cond_false]
      exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]
      by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 8 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 7 0 c h ?_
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
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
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
    ¬ 3 ^ 8 ∣ 3 ^ j * w * S →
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
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0)) = true := by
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
    p ∈ genZ N OQ S 8 1 (2 * PN) [] := by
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
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc17 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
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
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 8 1 (2 * PN) []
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
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : (2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 2188 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 2187 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc17 q hqP (e ▸ (hg q).1)⟩,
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
  have hledB : ¬ 3 ^ 8 ∣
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
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ) *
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
    Win P X N PN fu F OQ S Pi (genZ N OQ S 8 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 8 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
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
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 8 1 (2 * PN) []) = true) :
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

def x0 : List ℕ := [17, 23, 137, 547]
def x4 : List ℕ := [7, 5] ++ x0
def q4 : List (ℕ × ℕ) := [(7, 4), (5, 4)]
def x524 : List ℕ := [3967, 127, 103, 43, 31, 29, 13, 11] ++ x4
def q524 : List (ℕ × ℕ) := [(3967, 2048), (127, 64), (103, 64), (43, 32), (29, 16)]
def x1964 : List ℕ := [8191, 5503, 7933] ++ x524
def q1964 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)]
def x1980 : List ℕ := [131071, 16381] ++ x1964
def q1980 : List (ℕ × ℕ) := [(131071, 65536), (16381, 8192), (5503, 4096), (7933, 4096), (127, 64), (103,
    64), (29, 16)]
def x21307 : List ℕ := [31, 19, 13, 11] ++ x4
def q21307 : List (ℕ × ℕ) := [(31, 16), (19, 16), (13, 8), (11, 8)]
def x21324 : List ℕ := [47] ++ x21307
def q21324 : List (ℕ × ℕ) := [(47, 32), (31, 16), (19, 16), (13, 8), (11, 8)]
def x27801 : List ℕ := [607, 991] ++ x21324
def q27801 : List (ℕ × ℕ) := [(607, 512), (991, 512), (47, 32), (13, 8), (11, 8)]
def x34751 : List ℕ := [607] ++ x21324
def q34751 : List (ℕ × ℕ) := [(607, 512), (47, 32), (31, 16), (13, 8), (11, 8)]
def x38644 : List ℕ := [19423, 8191, 1033] ++ x34751
def q38644 : List (ℕ × ℕ) := [(19423, 16384), (8191, 4096), (1033, 1024), (31, 16), (13, 8)]
def x60404 : List ℕ := [191, 61] ++ x21307
def q60404 : List (ℕ × ℕ) := [(191, 128), (61, 32), (19, 16), (13, 8), (11, 8)]
def x65716 : List ℕ := [15607, 8191, 1951, 607] ++ x60404
def q65716 : List (ℕ × ℕ) := [(15607, 8192), (8191, 4096), (607, 512), (191, 128), (13, 8), (11, 8)]
def x68765 : List ℕ := [131071, 67231] ++ x65716
def q68765 : List (ℕ × ℕ) := [(131071, 65536), (67231, 65536), (15607, 8192), (8191, 4096), (607, 512), (13,
    8)]
def x78898 : List ℕ := [19423, 8191, 1951, 607] ++ x60404
def q78898 : List (ℕ × ℕ) := [(19423, 16384), (8191, 4096), (1951, 1024), (191, 128), (13, 8), (11, 8)]
def x87657 : List ℕ := [8191, 1663, 607] ++ x60404
def q87657 : List (ℕ × ℕ) := [(8191, 4096), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)]
def x99845 : List ℕ := [151, 61] ++ x21307
def q99845 : List (ℕ × ℕ) := [(151, 128), (61, 32), (13, 8), (11, 8)]
def x104256 : List ℕ := [15607, 8191, 3623, 1951] ++ x99845
def q104256 : List (ℕ × ℕ) := [(15607, 8192), (8191, 4096), (3623, 2048), (13, 8), (11, 8)]
def x112365 : List ℕ := [1951] ++ x99845
def q112365 : List (ℕ × ℕ) := [(1951, 1024), (151, 128), (13, 8), (11, 8)]
def x122343 : List ℕ := [131071, 49141, 24571, 15607, 16381, 8191, 6143] ++ x112365
def q122343 : List (ℕ × ℕ) := [(131071, 65536), (49141, 32768), (15607, 8192), (16381, 8192), (151, 128),
    (13, 8), (11, 8)]
def x132649 : List ℕ := [8191, 4831] ++ x112365
def q132649 : List (ℕ × ℕ) := [(8191, 4096), (4831, 4096), (1951, 1024), (13, 8), (11, 8)]
def x143219 : List ℕ := [8191, 6143, 1663] ++ x99845
def q143219 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (1663, 1024), (151, 128), (61, 32), (11, 8)]
def x152275 : List ℕ := [8191, 4831, 1663] ++ x99845
def q152275 : List (ℕ × ℕ) := [(8191, 4096), (4831, 4096), (1663, 1024), (61, 32), (11, 8)]
def x159605 : List ℕ := x99845
def q159605 : List (ℕ × ℕ) := [(151, 128), (61, 32), (13, 8), (11, 8)]
def x173945 : List ℕ := [61] ++ x21307
def q173945 : List (ℕ × ℕ) := [(61, 32), (19, 16), (13, 8), (11, 8)]
def x179323 : List ℕ := [3061, 1531, 607, 487, 383] ++ x173945
def q179323 : List (ℕ × ℕ) := [(3061, 2048), (607, 512), (487, 256), (13, 8), (11, 8)]
def x185387 : List ℕ := [12241, 6121] ++ x179323
def q185387 : List (ℕ × ℕ) := [(12241, 8192), (607, 512), (487, 256), (13, 8), (11, 8)]
def x200058 : List ℕ := [1531, 571, 487, 383] ++ x173945
def q200058 : List (ℕ × ℕ) := [(1531, 1024), (571, 512), (487, 256), (19, 16)]
def x207660 : List ℕ := [571, 607, 383] ++ x173945
def q207660 : List (ℕ × ℕ) := [(571, 512), (607, 512), (383, 256), (61, 32)]
def x229719 : List ℕ := [131071, 8191, 5503, 1823, 43] ++ x21307
def q229719 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (5503, 4096), (1823, 1024), (31, 16), (13, 8)]
def x236041 : List ℕ := [524287, 253951] ++ x229719
def q236041 : List (ℕ × ℕ) := [(524287, 262144), (253951, 131072), (131071, 65536), (8191, 4096), (5503,
    4096), (1823, 1024), (13, 8)]
def x248376 : List ℕ := [1663, 43] ++ x21307
def q248376 : List (ℕ × ℕ) := [(1663, 1024), (43, 32), (31, 16), (19, 16)]
def x257728 : List ℕ := [43] ++ x21307
def q257728 : List (ℕ × ℕ) := [(43, 32), (31, 16), (19, 16), (13, 8)]
def x265269 : List ℕ := [3967] ++ x257728
def q265269 : List (ℕ × ℕ) := [(3967, 2048), (43, 32), (19, 16), (13, 8)]
def x275093 : List ℕ := x21307
def q275093 : List (ℕ × ℕ) := [(31, 16), (19, 16), (13, 8), (11, 8)]
def x275183 : List ℕ := [127, 103] ++ x275093
def q275183 : List (ℕ × ℕ) := [(127, 64), (103, 64), (31, 16), (19, 16), (11, 8)]
def x282443 : List ℕ := x275183
def q282443 : List (ℕ × ℕ) := [(127, 64), (103, 64), (31, 16), (19, 16), (11, 8)]
def x283973 : List ℕ := [8191, 3967, 1051, 823, 263] ++ x282443
def q283973 : List (ℕ × ℕ) := [(8191, 4096), (3967, 2048), (1051, 1024), (823, 512), (127, 64), (19, 16)]
def x297247 : List ℕ := [12241, 8191, 7927, 6121, 3061, 1531, 991, 823, 383] ++ x282443
def q297247 : List (ℕ × ℕ) := [(12241, 8192), (8191, 4096), (7927, 4096), (823, 512), (127, 64), (19, 16),
    (11, 8)]
def x297264 : List ℕ := [131071, 24481] ++ x297247
def q297264 : List (ℕ × ℕ) := [(131071, 65536), (24481, 16384), (8191, 4096), (7927, 4096), (823, 512), (127,
    64), (19, 16), (11, 8)]
def x315460 : List ℕ := [8191, 1531, 607, 823, 383] ++ x282443
def q315460 : List (ℕ × ℕ) := [(8191, 4096), (1531, 1024), (607, 512), (823, 512), (127, 64), (31, 16), (11,
    8)]
def x318576 : List ℕ := [131071, 63487, 48991, 19423] ++ x315460
def q318576 : List (ℕ × ℕ) := [(131071, 65536), (63487, 32768), (48991, 32768), (19423, 16384), (8191, 4096),
    (823, 512), (127, 64), (11, 8)]
def x330284 : List ℕ := [607, 991, 383] ++ x282443
def q330284 : List (ℕ × ℕ) := [(607, 512), (991, 512), (383, 256), (127, 64), (103, 64), (11, 8)]
def x330305 : List ℕ := [8191, 7927, 1213] ++ x330284
def q330305 : List (ℕ × ℕ) := [(8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64),
    (11, 8)]
def x337920 : List ℕ := [131071] ++ x330305
def q337920 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127,
    64), (103, 64), (11, 8)]
def x343140 : List ℕ := [262111] ++ x337920
def q343140 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (383, 256),
    (127, 64), (103, 64), (11, 8)]
def x370018 : List ℕ := [607, 383] ++ x282443
def q370018 : List (ℕ × ℕ) := [(607, 512), (383, 256), (127, 64), (103, 64), (31, 16), (11, 8)]
def x370845 : List ℕ := [131071, 8191, 6121, 3061, 1531, 1213] ++ x370018
def q370845 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103,
    64), (31, 16), (11, 8)]
def x373729 : List ℕ := [1048573, 524287] ++ x370845
def q373729 : List (ℕ × ℕ) := [(1048573, 524288), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024),
    (127, 64), (103, 64), (31, 16), (11, 8)]
def x382158 : List ℕ := [12535807] ++ x373729
def q382158 : List (ℕ × ℕ) := [(12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213,
    1024), (127, 64), (103, 64), (31, 16), (11, 8)]
def x394161 : List ℕ := [1048447, 524287] ++ x370845
def q394161 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (131071, 65536), (6121, 4096), (1213,
    1024), (127, 64), (103, 64), (31, 16), (11, 8)]
def x406368 : List ℕ := [12535807] ++ x394161
def q406368 : List (ℕ × ℕ) := [(12535807, 8388608), (1048447, 524288), (524287, 262144), (131071, 65536),
    (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]
def x414174 : List ℕ := [524287] ++ x370845
def q414174 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024),
    (127, 64), (103, 64), (31, 16), (11, 8)]
def x426852 : List ℕ := [4194271, 2096893, 783487, 1048447] ++ x370845
def q426852 : List (ℕ × ℕ) := [(4194271, 2097152), (2096893, 1048576), (783487, 524288), (1213, 1024), (127,
    64), (103, 64), (31, 16), (11, 8)]
def x438293 : List ℕ := [8191, 6121, 3061, 1531, 1213] ++ x370018
def q438293 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11,
    8)]
def x451887 : List ℕ := [253951] ++ x438293
def q451887 : List (ℕ × ℕ) := [(253951, 131072), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103,
    64), (11, 8)]
def x465614 : List ℕ := [12241, 6121, 3061, 1531, 1213] ++ x370018
def q465614 : List (ℕ × ℕ) := [(12241, 8192), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]
def x465630 : List ℕ := [131071, 24481] ++ x465614
def q465630 : List (ℕ × ℕ) := [(131071, 65536), (24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16),
    (11, 8)]
def x486413 : List ℕ := [8191, 7933, 3967, 1531, 1213] ++ x370018
def q486413 : List (ℕ × ℕ) := [(8191, 4096), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (103, 64),
    (11, 8)]
def x505148 : List ℕ := [8191, 991, 823, 151, 191, 103] ++ x275093
def q505148 : List (ℕ × ℕ) := [(8191, 4096), (991, 512), (823, 512), (151, 128), (191, 128), (11, 8)]
def x522209 : List ℕ := [19, 13, 11] ++ x4
def q522209 : List (ℕ × ℕ) := [(19, 16), (13, 8), (11, 8)]
def x523347 : List ℕ := [43, 47] ++ x522209
def q523347 : List (ℕ × ℕ) := [(43, 32), (47, 32), (19, 16), (13, 8)]
def x539313 : List ℕ := [31, 13, 11] ++ x4
def q539313 : List (ℕ × ℕ) := [(31, 16), (13, 8), (11, 8), (5, 4)]
def x540181 : List ℕ := [524287, 131071, 16381, 8191, 5503, 823, 127, 103, 43, 61, 59] ++ x539313
def q540181 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (823, 512),
    (127, 64), (61, 32), (59, 32)]
def x551830 : List ℕ := [43, 61, 47] ++ x539313
def q551830 : List (ℕ × ℕ) := [(43, 32), (61, 32), (47, 32), (13, 8), (5, 4)]
def x551839 : List ℕ := [487, 103] ++ x551830
def q551839 : List (ℕ × ℕ) := [(487, 256), (103, 64), (43, 32), (47, 32), (5, 4)]
def x566906 : List ℕ := [15583, 8191, 487, 79] ++ x551830
def q566906 : List (ℕ × ℕ) := [(15583, 8192), (8191, 4096), (79, 64), (43, 32), (47, 32), (13, 8)]
def x576585 : List ℕ := [751, 79] ++ x551830
def q576585 : List (ℕ × ℕ) := [(751, 512), (79, 64), (43, 32), (61, 32), (13, 8)]
def x577585 : List ℕ := [1951] ++ x576585
def q577585 : List (ℕ × ℕ) := [(1951, 1024), (751, 512), (79, 64), (43, 32), (13, 8)]
def x580172 : List ℕ := [4194271, 1048573, 524287, 499423, 131071, 15607, 16381, 8191, 6007] ++ x577585
def q580172 : List (ℕ × ℕ) := [(4194271, 2097152), (1048573, 524288), (499423, 262144), (16381, 8192), (6007,
    4096), (79, 64), (43, 32), (13, 8)]
def x599936 : List ℕ := [61, 47] ++ x539313
def q599936 : List (ℕ × ℕ) := [(61, 32), (47, 32), (13, 8), (11, 8), (5, 4)]
def x600743 : List ℕ := [16381, 8191, 823, 157, 127, 79, 103] ++ x599936
def q600743 : List (ℕ × ℕ) := [(16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11,
    8)]
def x610883 : List ℕ := [8191, 823, 157, 127, 79, 103] ++ x599936
def q610883 : List (ℕ × ℕ) := [(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)]
def x610928 : List ℕ := [131071, 55261, 27631] ++ x610883
def q610928 : List (ℕ × ℕ) := [(131071, 65536), (55261, 32768), (8191, 4096), (823, 512), (127, 64), (61,
    32), (47, 32)]
def x634190 : List ℕ := [751, 157, 127, 79, 103] ++ x599936
def q634190 : List (ℕ × ℕ) := [(751, 512), (157, 128), (127, 64), (103, 64), (61, 32), (11, 8)]
def x643490 : List ℕ := [1033, 157, 127, 79, 103] ++ x599936
def q643490 : List (ℕ × ℕ) := [(1033, 1024), (157, 128), (127, 64), (103, 64), (61, 32)]
def x651689 : List ℕ := [43, 47] ++ x539313
def q651689 : List (ℕ × ℕ) := [(43, 32), (47, 32), (31, 16), (13, 8), (5, 4)]
def x652075 : List ℕ := [131071, 991, 127, 79, 103] ++ x651689
def q652075 : List (ℕ × ℕ) := [(131071, 65536), (991, 512), (127, 64), (79, 64), (103, 64), (43, 32), (47,
    32)]
def x655135 : List ℕ := [524287, 210943] ++ x652075
def q655135 : List (ℕ × ℕ) := [(524287, 262144), (210943, 131072), (131071, 65536), (991, 512), (127, 64),
    (79, 64), (43, 32), (47, 32)]
def x673163 : List ℕ := [157, 79, 103] ++ x651689
def q673163 : List (ℕ × ℕ) := [(157, 128), (103, 64), (43, 32), (47, 32), (31, 16)]
def x681430 : List ℕ := [131071, 7927, 991, 313, 157, 127, 79] ++ x651689
def q681430 : List (ℕ × ℕ) := [(131071, 65536), (7927, 4096), (313, 256), (127, 64), (43, 32), (47, 32), (13,
    8)]
def x688943 : List ℕ := [8191, 991, 313, 157, 127, 79] ++ x651689
def q688943 : List (ℕ × ℕ) := [(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)]
def x693505 : List ℕ := [262111, 131071] ++ x688943
def q693505 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43,
    32), (47, 32), (13, 8)]
def x694241 : List ℕ := [524287, 524221] ++ x693505
def q694241 : List (ℕ × ℕ) := [(524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (313, 256),
    (127, 64), (43, 32), (47, 32), (13, 8)]
def x711210 : List ℕ := [770047] ++ x694241
def q711210 : List (ℕ × ℕ) := [(770047, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (991,
    512), (313, 256), (127, 64), (43, 32), (13, 8)]
def x723987 : List ℕ := [524287] ++ x693505
def q723987 : List (ℕ × ℕ) := [(524287, 262144), (262111, 131072), (131071, 65536), (991, 512), (313, 256),
    (127, 64), (43, 32), (47, 32), (13, 8)]
def x733400 : List ℕ := [131071] ++ x688943
def q733400 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32),
    (47, 32), (13, 8)]
def x754359 : List ℕ := [313, 157, 127, 79] ++ x651689
def q754359 : List (ℕ × ℕ) := [(313, 256), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)]
def x756446 : List ℕ := [1663] ++ x754359
def q756446 : List (ℕ × ℕ) := [(1663, 1024), (313, 256), (127, 64), (43, 32), (47, 32), (31, 16)]
def x757214 : List ℕ := [63487, 8191, 2503] ++ x756446
def q757214 : List (ℕ × ℕ) := [(63487, 32768), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32),
    (47, 32)]
def x766637 : List ℕ := [131071, 8191, 2503] ++ x756446
def q766637 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43,
    32), (47, 32), (31, 16)]
def x766640 : List ℕ := [253951, 262111] ++ x766637
def q766640 : List (ℕ × ℕ) := [(253951, 131072), (262111, 131072), (131071, 65536), (2503, 2048), (1663,
    1024), (127, 64), (43, 32), (47, 32)]
def x783495 : List ℕ := [8191, 7933, 3967] ++ x756446
def q783495 : List (ℕ × ℕ) := [(8191, 4096), (7933, 4096), (1663, 1024), (313, 256), (127, 64), (43, 32),
    (47, 32)]
def x790741 : List ℕ := [262111, 131071, 40063] ++ x783495
def q790741 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (40063, 32768), (7933, 4096), (1663, 1024),
    (127, 64), (43, 32), (47, 32)]
def x807801 : List ℕ := [3967, 3301, 2503] ++ x754359
def q807801 : List (ℕ × ℕ) := [(3967, 2048), (3301, 2048), (2503, 2048), (43, 32), (47, 32)]
def x818477 : List ℕ := [52813, 26407, 8191] ++ x807801
def q818477 : List (ℕ × ℕ) := [(52813, 32768), (8191, 4096), (3967, 2048), (2503, 2048), (43, 32), (47, 32)]
def x820347 : List ℕ := [4194271, 1048573, 524287, 262111, 131071] ++ x818477
def q820347 : List (ℕ × ℕ) := [(4194271, 2097152), (1048573, 524288), (262111, 131072), (52813, 32768),
    (3967, 2048), (2503, 2048), (43, 32), (47, 32)]
def x832213 : List ℕ := [20023, 8191] ++ x807801
def q832213 : List (ℕ × ℕ) := [(20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)]
def x842843 : List ℕ := [8191, 5503, 3301, 2503] ++ x754359
def q842843 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (3301, 2048), (2503, 2048), (47, 32), (31, 16)]
def x851346 : List ℕ := [3967, 2503] ++ x754359
def q851346 : List (ℕ × ℕ) := [(3967, 2048), (2503, 2048), (127, 64), (43, 32), (47, 32), (13, 8)]
def x856691 : List ℕ := [8191, 5503, 7933] ++ x851346
def q856691 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (7933, 4096), (2503, 2048), (127, 64), (47, 32),
    (13, 8)]
def x857162 : List ℕ := [524287, 160183, 131071, 20023] ++ x856691
def q857162 : List (ℕ × ℕ) := [(524287, 262144), (160183, 131072), (131071, 65536), (8191, 4096), (5503,
    4096), (7933, 4096), (127, 64), (47, 32), (13, 8)]
def x865082 : List ℕ := [160183, 131071, 20023] ++ x856691
def q865082 : List (ℕ × ℕ) := [(160183, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (7933, 4096),
    (127, 64), (47, 32), (13, 8)]
def x877350 : List ℕ := [524287, 524221, 262111, 131071, 20023] ++ x856691
def q877350 : List (ℕ × ℕ) := [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503,
    4096), (7933, 4096), (127, 64), (47, 32), (13, 8)]
def x887222 : List ℕ := x877350
def q887222 : List (ℕ × ℕ) := [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503,
    4096), (7933, 4096), (127, 64), (47, 32), (13, 8)]
def x893225 : List ℕ := [524221, 262111, 131071, 20023] ++ x856691
def q893225 : List (ℕ × ℕ) := [(524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096),
    (127, 64), (47, 32), (13, 8)]
def x899247 : List ℕ := [524287, 262111, 131071, 20023] ++ x856691
def q899247 : List (ℕ × ℕ) := [(524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503,
    4096), (7933, 4096), (127, 64), (47, 32), (13, 8)]
def x921811 : List ℕ := [524287, 131071, 20023] ++ x856691
def q921811 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096),
    (7933, 4096), (127, 64), (47, 32), (13, 8)]
def x940329 : List ℕ := [20023] ++ x856691
def q940329 : List (ℕ × ℕ) := [(20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32),
    (13, 8)]
def x940332 : List ℕ := [262111, 160183] ++ x940329
def q940332 : List (ℕ × ℕ) := [(262111, 131072), (160183, 131072), (5503, 4096), (7933, 4096), (127, 64),
    (47, 32), (13, 8)]
def x959888 : List ℕ := [43, 61] ++ x539313
def q959888 : List (ℕ × ℕ) := [(43, 32), (61, 32), (13, 8), (5, 4)]
def x959914 : List ℕ := [1951, 191, 127, 79, 103] ++ x959888
def q959914 : List (ℕ × ℕ) := [(1951, 1024), (191, 128), (127, 64), (79, 64), (103, 64), (43, 32)]
def x969893 : List ℕ := [127, 79, 103] ++ x959888
def q969893 : List (ℕ × ℕ) := [(127, 64), (79, 64), (103, 64), (43, 32), (61, 32)]
def x971868 : List ℕ := [8191, 1951, 823, 257] ++ x969893
def q971868 : List (ℕ × ℕ) := [(8191, 4096), (1951, 1024), (823, 512), (257, 256), (127, 64), (79, 64)]
def x983233 : List ℕ := [3061, 1531, 487, 383] ++ x969893
def q983233 : List (ℕ × ℕ) := [(3061, 2048), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)]
def x991837 : List ℕ := [8191, 5503, 1531, 487, 383] ++ x969893
def q991837 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (1531, 1024), (487, 256), (127, 64), (79, 64),
    (103, 64)]
def x1006081 : List ℕ := [383] ++ x969893
def q1006081 : List (ℕ × ℕ) := [(383, 256), (127, 64), (79, 64), (103, 64), (43, 32), (61, 32)]
def x1007308 : List ℕ := [1951, 1531, 631] ++ x1006081
def q1007308 : List (ℕ × ℕ) := [(1951, 1024), (1531, 1024), (631, 512), (127, 64), (103, 64), (43, 32)]
def x1008295 : List ℕ := [210943, 131071, 8191, 3061] ++ x1007308
def q1008295 : List (ℕ × ℕ) := [(210943, 131072), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024),
    (631, 512), (127, 64), (43, 32)]
def x1016919 : List ℕ := [524287, 131071, 8191, 3061] ++ x1007308
def q1016919 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024),
    (631, 512), (127, 64), (103, 64), (43, 32)]
def x1028216 : List ℕ := [8191, 5503] ++ x1007308
def q1028216 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127,
    64), (103, 64)]
def x1028453 : List ℕ := [4194271, 524287, 499423, 131071, 48991, 15607, 16381] ++ x1028216
def q1028453 : List (ℕ × ℕ) := [(4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768),
    (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)]
def x1043365 : List ℕ := [131071, 13183, 15607] ++ x1028216
def q1043365 : List (ℕ × ℕ) := [(131071, 65536), (13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096),
    (1531, 1024), (631, 512), (127, 64)]
def x1043647 : List ℕ := [524287, 499423, 524221, 262111] ++ x1043365
def q1043647 : List (ℕ × ℕ) := [(524287, 262144), (499423, 262144), (524221, 262144), (131071, 65536),
    (13183, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)]
def x1068927 : List ℕ := [8191, 5503, 6121, 3061, 1531, 631] ++ x1006081
def q1068927 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (6121, 4096), (631, 512), (127, 64), (103, 64),
    (61, 32)]
def x1077544 : List ℕ := [131071, 97927, 13183, 12241] ++ x1068927
def q1077544 : List (ℕ × ℕ) := [(131071, 65536), (97927, 65536), (13183, 8192), (8191, 4096), (5503, 4096),
    (631, 512), (127, 64), (61, 32)]
def x1084425 : List ℕ := [1048447, 524287] ++ x1077544
def q1084425 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (131071, 65536), (97927, 65536), (13183,
    8192), (5503, 4096), (631, 512), (127, 64), (61, 32)]
def x1091888 : List ℕ := [262111, 131071, 13183, 12241] ++ x1068927
def q1091888 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (13183, 8192), (12241, 8192), (5503,
    4096), (631, 512), (127, 64), (61, 32)]
def x1110237 : List ℕ := [3061, 1951, 1531, 823] ++ x1006081
def q1110237 : List (ℕ × ℕ) := [(3061, 2048), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)]
def x1117872 : List ℕ := [15607, 12241, 5503, 6121] ++ x1110237
def q1117872 : List (ℕ × ℕ) := [(15607, 8192), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)]
def x1118906 : List ℕ := [524287, 499423, 131071] ++ x1117872
def q1118906 : List (ℕ × ℕ) := [(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (5503,
    4096), (823, 512), (127, 64), (79, 64)]
def x1134868 : List ℕ := [8191, 6121] ++ x1110237
def q1134868 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64), (79, 64),
    (43, 32)]
def x1135277 : List ℕ := [131071, 15607, 12241, 16381] ++ x1134868
def q1135277 : List (ℕ × ℕ) := [(131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512),
    (127, 64), (79, 64), (43, 32)]
def x1148449 : List ℕ := [524287] ++ x1135277
def q1148449 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (15607, 8192), (12241, 8192), (16381,
    8192), (823, 512), (127, 64), (79, 64), (43, 32)]
def x1180565 : List ℕ := [157, 79, 103] ++ x959888
def q1180565 : List (ℕ × ℕ) := [(157, 128), (103, 64), (43, 32), (61, 32)]
def x1180583 : List ℕ := [8191, 313, 257] ++ x1180565
def q1180583 : List (ℕ × ℕ) := [(8191, 4096), (313, 256), (257, 256), (103, 64), (61, 32)]
def x1189675 : List ℕ := [1951, 1531, 313, 383] ++ x1180565
def q1189675 : List (ℕ × ℕ) := [(1951, 1024), (1531, 1024), (313, 256), (103, 64), (43, 32)]
def x1191586 : List ℕ := [131071, 40063, 8191, 5503] ++ x1189675
def q1191586 : List (ℕ × ℕ) := [(131071, 65536), (40063, 32768), (8191, 4096), (5503, 4096), (1951, 1024),
    (1531, 1024), (103, 64)]
def x1204774 : List ℕ := [2503, 3061, 1531, 313, 383] ++ x1180565
def q1204774 : List (ℕ × ℕ) := [(2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)]
def x1206970 : List ℕ := [131071, 8191] ++ x1204774
def q1206970 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43,
    32), (61, 32)]
def x1219098 : List ℕ := [8191, 5503, 6121, 3061, 1531, 313, 383] ++ x1180565
def q1219098 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (6121, 4096), (313, 256), (103, 64), (61, 32)]
def x1227658 : List ℕ := [8191, 6121, 3061, 1531, 313, 383] ++ x1180565
def q1227658 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (313, 256), (103, 64), (43, 32), (61, 32)]
def x1232871 : List ℕ := [13183, 12241] ++ x1227658
def q1232871 : List (ℕ × ℕ) := [(13183, 8192), (12241, 8192), (8191, 4096), (313, 256), (43, 32), (61, 32)]
def x1240779 : List ℕ := [8191, 5503, 2503, 1531, 313, 383] ++ x1180565
def q1240779 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)]
def x1245778 : List ℕ := [20023, 13183] ++ x1240779
def q1245778 : List (ℕ × ℕ) := [(20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (61,
    32)]
def x1255548 : List ℕ := [3061, 1531, 823, 487, 383] ++ x1180565
def q1255548 : List (ℕ × ℕ) := [(3061, 2048), (823, 512), (487, 256), (157, 128), (43, 32)]
def x1260501 : List ℕ := [15583, 12241, 8191, 6121] ++ x1255548
def q1260501 : List (ℕ × ℕ) := [(15583, 8192), (12241, 8192), (8191, 4096), (823, 512), (157, 128), (43,
    32)]
def x1274365 : List ℕ := [2503, 823, 487, 313] ++ x1180565
def q1274365 : List (ℕ × ℕ) := [(2503, 2048), (823, 512), (487, 256), (43, 32)]
def x1284127 : List ℕ := [8191, 6143] ++ x1274365
def q1284127 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (2503, 2048), (823, 512), (487, 256), (43, 32)]
def x1286634 : List ℕ := [131071, 20023, 24571, 15583] ++ x1284127
def q1286634 : List (ℕ × ℕ) := [(131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096),
    (823, 512), (43, 32)]
def x1299594 : List ℕ := [8191, 5503] ++ x1274365
def q1299594 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (2503, 2048), (823, 512), (487, 256)]
def x1312065 : List ℕ := [8191, 1951, 313, 157, 191, 127, 79] ++ x959888
def q1312065 : List (ℕ × ℕ) := [(8191, 4096), (1951, 1024), (313, 256), (191, 128), (127, 64), (43, 32), (13,
    8)]
def x1314996 : List ℕ := [524287, 388111, 131071, 107671, 16381] ++ x1312065
def q1314996 : List (ℕ × ℕ) := [(524287, 262144), (388111, 262144), (131071, 65536), (107671, 65536), (16381,
    8192), (1951, 1024), (13, 8)]
def x1323785 : List ℕ := [15607] ++ x1312065
def q1323785 : List (ℕ × ℕ) := [(15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32),
    (13, 8)]
def x1331661 : List ℕ := [262111, 131071] ++ x1323785
def q1331661 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (15607, 8192), (313, 256), (191, 128),
    (127, 64), (43, 32), (13, 8)]
def x1346372 : List ℕ := [776221, 1048573, 524287, 388111, 499423] ++ x1331661
def q1346372 : List (ℕ × ℕ) := [(776221, 524288), (1048573, 524288), (499423, 262144), (262111, 131072),
    (131071, 65536), (313, 256), (43, 32), (13, 8)]
def x1357408 : List ℕ := [131071] ++ x1323785
def q1357408 : List (ℕ × ℕ) := [(131071, 65536), (15607, 8192), (8191, 4096), (313, 256), (191, 128), (127,
    64), (43, 32), (13, 8)]
def x1370023 : List ℕ := [2503, 313, 157, 191, 127, 79] ++ x959888
def q1370023 : List (ℕ × ℕ) := [(2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)]
def x1371440 : List ℕ := [262111, 131071, 8191, 5503] ++ x1370023
def q1371440 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128),
    (127, 64), (61, 32), (13, 8)]
def x1372096 : List ℕ := [524287, 524221] ++ x1371440
def q1372096 : List (ℕ × ℕ) := [(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503,
    2048), (191, 128), (127, 64), (61, 32), (13, 8)]
def x1374003 : List ℕ := [16777183, 4194271] ++ x1372096
def q1374003 : List (ℕ × ℕ) := [(16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096),
    (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]
def x1381761 : List ℕ := [4194271] ++ x1372096
def q1381761 : List (ℕ × ℕ) := [(4194271, 2097152), (524287, 262144), (524221, 262144), (5503, 4096), (2503,
    2048), (191, 128), (127, 64), (61, 32), (13, 8)]
def x1407366 : List ℕ := [524287] ++ x1371440
def q1407366 : List (ℕ × ℕ) := [(524287, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503,
    2048), (191, 128), (127, 64), (61, 32), (13, 8)]
def x1407801 : List ℕ := [2795521, 1397761, 1048573] ++ x1407366
def q1407801 : List (ℕ × ℕ) := [(2795521, 2097152), (1048573, 524288), (262111, 131072), (131071, 65536),
    (2503, 2048), (191, 128), (61, 32), (13, 8)]
def x1423330 : List ℕ := [131071, 8191, 5503] ++ x1370023
def q1423330 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127,
    64), (61, 32), (13, 8)]
def x1423334 : List ℕ := [524287, 499711, 388111] ++ x1423330
def q1423334 : List (ℕ × ℕ) := [(524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (8191,
    4096), (5503, 4096), (2503, 2048), (13, 8)]
def x1423345 : List ℕ := [1048573] ++ x1423334
def q1423345 : List (ℕ × ℕ) := [(1048573, 524288), (499711, 262144), (388111, 262144), (131071, 65536),
    (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)]
def x1434010 : List ℕ := [2096893, 1048447] ++ x1423334
def q1434010 : List (ℕ × ℕ) := [(2096893, 1048576), (524287, 262144), (499711, 262144), (388111, 262144),
    (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)]
def x1449777 : List ℕ := [524287, 388111] ++ x1423330
def q1449777 : List (ℕ × ℕ) := [(524287, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503,
    4096), (2503, 2048), (61, 32), (13, 8)]
def x1452469 : List ℕ := [4194271, 1048447, 776221, 1048573] ++ x1449777
def q1452469 : List (ℕ × ℕ) := [(4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288),
    (5503, 4096), (2503, 2048), (61, 32), (13, 8)]
def x1452659 : List ℕ := [397425151, 33554167] ++ x1452469
def q1452659 : List (ℕ × ℕ) := [(397425151, 268435456), (33554167, 16777216), (1048447, 524288), (1048573,
    524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]
def x1512431 : List ℕ := [9931, 8191] ++ x1370023
def q1512431 : List (ℕ × ℕ) := [(9931, 8192), (8191, 4096), (2503, 2048), (127, 64), (43, 32), (61, 32)]
def x1524565 : List ℕ := [157, 127, 79] ++ x959888
def q1524565 : List (ℕ × ℕ) := [(157, 128), (127, 64), (43, 32), (61, 32), (13, 8)]
def x1525679 : List ℕ := [20023, 8221, 8191, 4111, 2503, 1663, 1951, 313, 257] ++ x1524565
def q1525679 : List (ℕ × ℕ) := [(20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (1951, 1024), (127,
    64)]
def x1532768 : List ℕ := x1525679
def q1532768 : List (ℕ × ℕ) := [(20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (1951, 1024), (127,
    64)]
def x1543473 : List ℕ := [487, 313, 383] ++ x1524565
def q1543473 : List (ℕ × ℕ) := [(487, 256), (313, 256), (383, 256), (127, 64), (43, 32), (13, 8)]
def x1545163 : List ℕ := [3061, 1531] ++ x1543473
def q1545163 : List (ℕ × ℕ) := [(3061, 2048), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]
def x1547461 : List ℕ := [131071, 8191, 6121] ++ x1545163
def q1547461 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127,
    64), (43, 32), (13, 8)]
def x1548521 : List ℕ := [524287, 524221, 262111] ++ x1547461
def q1548521 : List (ℕ × ℕ) := [(524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (487,
    256), (313, 256), (127, 64), (43, 32), (13, 8)]
def x1548531 : List ℕ := [1048573] ++ x1548521
def q1548531 : List (ℕ × ℕ) := [(1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487,
    256), (313, 256), (127, 64), (43, 32), (13, 8)]
def x1561468 : List ℕ := [783487] ++ x1548521
def q1561468 : List (ℕ × ℕ) := [(783487, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (487,
    256), (313, 256), (127, 64), (43, 32), (13, 8)]
def x1577840 : List ℕ := [524287, 262111] ++ x1547461
def q1577840 : List (ℕ × ℕ) := [(524287, 262144), (262111, 131072), (131071, 65536), (6121, 4096), (487,
    256), (313, 256), (127, 64), (43, 32), (13, 8)]
def x1589752 : List ℕ := x1547461
def q1589752 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127,
    64), (43, 32), (13, 8)]
def x1599624 : List ℕ := [12241, 6121] ++ x1545163
def q1599624 : List (ℕ × ℕ) := [(12241, 8192), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]
def x1608871 : List ℕ := [8191, 2503, 1531] ++ x1543473
def q1608871 : List (ℕ × ℕ) := [(8191, 4096), (2503, 2048), (1531, 1024), (487, 256), (127, 64), (43, 32),
    (13, 8)]
def x1614952 : List ℕ := [20023] ++ x1608871
def q1614952 : List (ℕ × ℕ) := [(20023, 16384), (8191, 4096), (1531, 1024), (487, 256), (127, 64), (43, 32),
    (13, 8)]
def x1622847 : List ℕ := [50647] ++ x1614952
def q1622847 : List (ℕ × ℕ) := [(50647, 32768), (20023, 16384), (8191, 4096), (1531, 1024), (127, 64), (43,
    32)]
def x1630622 : List ℕ := [3301, 1531] ++ x1543473
def q1630622 : List (ℕ × ℕ) := [(3301, 2048), (1531, 1024), (487, 256), (313, 256), (43, 32)]
def x1641421 : List ℕ := [313, 383] ++ x1524565
def q1641421 : List (ℕ × ℕ) := [(313, 256), (383, 256), (127, 64), (43, 32), (61, 32), (13, 8)]
def x1641435 : List ℕ := [15607, 12241, 16381, 8191, 6121, 2503, 3061, 1951, 1117, 1531] ++ x1641421
def q1641435 : List (ℕ × ℕ) := [(15607, 8192), (12241, 8192), (16381, 8192), (2503, 2048), (1117, 1024),
    (127, 64)]
def x1662629 : List ℕ := [31, 19, 11] ++ x4
def q1662629 : List (ℕ × ℕ) := [(31, 16), (19, 16), (11, 8), (7, 4)]
def x1669158 : List ℕ := [127, 43, 37, 61, 47] ++ x1662629
def q1669158 : List (ℕ × ℕ) := [(127, 64), (43, 32), (37, 32), (61, 32), (47, 32), (7, 4)]
def x1669180 : List ℕ := [8191, 751, 601] ++ x1669158
def q1669180 : List (ℕ × ℕ) := [(8191, 4096), (751, 512), (601, 512), (127, 64), (37, 32), (61, 32)]
def x1670827 : List ℕ := [131071, 37591] ++ x1669180
def q1670827 : List (ℕ × ℕ) := [(131071, 65536), (37591, 32768), (8191, 4096), (751, 512), (601, 512), (61,
    32)]
def x1683936 : List ℕ := [601] ++ x1669158
def q1683936 : List (ℕ × ℕ) := [(601, 512), (127, 64), (37, 32), (61, 32), (47, 32)]
def x1693750 : List ℕ := [751, 853] ++ x1669158
def q1693750 : List (ℕ × ℕ) := [(751, 512), (853, 512), (127, 64), (43, 32), (37, 32)]
def x1708442 : List ℕ := [127, 73, 43, 37, 47] ++ x1662629
def q1708442 : List (ℕ × ℕ) := [(127, 64), (73, 64), (43, 32), (47, 32), (31, 16), (7, 4)]
def x1708873 : List ℕ := [991, 223] ++ x1708442
def q1708873 : List (ℕ × ℕ) := [(991, 512), (223, 128), (127, 64), (73, 64), (43, 32), (47, 32)]
def x1711121 : List ℕ := [131071, 16381, 8191, 7927] ++ x1708873
def q1711121 : List (ℕ × ℕ) := [(131071, 65536), (16381, 8192), (7927, 4096), (223, 128), (127, 64), (73,
    64), (43, 32), (47, 32)]
def x1719197 : List ℕ := [8191, 7927] ++ x1708873
def q1719197 : List (ℕ × ℕ) := [(8191, 4096), (7927, 4096), (223, 128), (127, 64), (73, 64), (43, 32), (47,
    32)]
def x1726982 : List ℕ := [131071, 8191, 5503] ++ x1708873
def q1726982 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (5503, 4096), (991, 512), (223, 128), (127,
    64), (73, 64), (47, 32)]
def x1732042 : List ℕ := [524287, 149503] ++ x1726982
def q1732042 : List (ℕ × ℕ) := [(524287, 262144), (149503, 131072), (131071, 65536), (8191, 4096), (5503,
    4096), (991, 512), (223, 128), (127, 64), (47, 32)]
def x1752832 : List ℕ := [12553, 8191, 6277, 7933, 3967, 1783, 223] ++ x1708442
def q1752832 : List (ℕ × ℕ) := [(12553, 8192), (8191, 4096), (7933, 4096), (1783, 1024), (127, 64), (47,
    32)]
def x1759735 : List ℕ := [16381, 8191, 5503, 7933, 3967, 1783, 223] ++ x1708442
def q1759735 : List (ℕ × ℕ) := [(16381, 8192), (5503, 4096), (7933, 4096), (1783, 1024), (127, 64), (73, 64),
    (47, 32)]
def x1769066 : List ℕ := [13723, 8191, 5503, 7933, 3967, 1783, 223] ++ x1708442
def q1769066 : List (ℕ × ℕ) := [(13723, 8192), (8191, 4096), (5503, 4096), (7933, 4096), (1783, 1024), (127,
    64)]
def x1781820 : List ℕ := [43, 37, 61] ++ x1662629
def q1781820 : List (ℕ × ℕ) := [(43, 32), (37, 32), (61, 32), (7, 4)]
def x1783113 : List ℕ := [223, 191, 127, 73] ++ x1781820
def q1783113 : List (ℕ × ℕ) := [(223, 128), (191, 128), (127, 64), (73, 64), (43, 32), (61, 32)]
def x1784234 : List ℕ := [8191, 5503, 1783] ++ x1783113
def q1784234 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (1783, 1024), (191, 128), (127, 64), (73, 64),
    (61, 32)]
def x1801444 : List ℕ := [8191, 5503, 1951] ++ x1783113
def q1801444 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (1951, 1024), (223, 128), (191, 128), (127, 64),
    (73, 64)]
def x1808105 : List ℕ := [131071, 15607] ++ x1801444
def q1808105 : List (ℕ × ℕ) := [(131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (223, 128), (191,
    128), (127, 64), (73, 64)]
def x1824855 : List ℕ := [149503] ++ x1808105
def q1824855 : List (ℕ × ℕ) := [(149503, 131072), (131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096),
    (223, 128), (191, 128), (127, 64)]
def x1839531 : List ℕ := [8191, 487, 257, 223, 127, 73] ++ x1781820
def q1839531 : List (ℕ × ℕ) := [(8191, 4096), (487, 256), (257, 256), (223, 128), (127, 64), (73, 64)]
def x1847236 : List ℕ := [1783, 1531, 487, 383, 223, 127, 73] ++ x1781820
def q1847236 : List (ℕ × ℕ) := [(1783, 1024), (1531, 1024), (487, 256), (127, 64), (73, 64), (43, 32)]
def x1853691 : List ℕ := [16381, 8191] ++ x1847236
def q1853691 : List (ℕ × ℕ) := [(16381, 8192), (1783, 1024), (1531, 1024), (487, 256), (127, 64), (73, 64),
    (43, 32)]
def x1861877 : List ℕ := [15583, 8191] ++ x1847236
def q1861877 : List (ℕ × ℕ) := [(15583, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (127, 64), (73, 64),
    (43, 32)]
def x1861884 : List ℕ := [131071, 18541] ++ x1861877
def q1861884 : List (ℕ × ℕ) := [(131071, 65536), (18541, 16384), (15583, 8192), (8191, 4096), (1783, 1024),
    (1531, 1024), (43, 32)]
def x1880161 : List ℕ := [9343, 8191] ++ x1847236
def q1880161 : List (ℕ × ℕ) := [(9343, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (487, 256), (127,
    64), (43, 32)]
def x1889954 : List ℕ := [3061, 1531, 487, 383, 223, 127, 73] ++ x1781820
def q1889954 : List (ℕ × ℕ) := [(3061, 2048), (487, 256), (223, 128), (127, 64), (73, 64), (43, 32)]
def x1892461 : List ℕ := [131071, 8191, 5503, 6121] ++ x1889954
def q1892461 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (223,
    128), (127, 64), (73, 64)]
def x1914138 : List ℕ := [8191, 6121] ++ x1889954
def q1914138 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (487, 256), (223, 128), (127, 64), (73, 64), (43,
    32)]
def x1914152 : List ℕ := [24481, 12241, 16381] ++ x1914138
def q1914152 : List (ℕ × ℕ) := [(24481, 16384), (16381, 8192), (487, 256), (223, 128), (127, 64), (73, 64),
    (43, 32)]
def x1925132 : List ℕ := [24481, 15583, 12241] ++ x1914138
def q1925132 : List (ℕ × ℕ) := [(24481, 16384), (15583, 8192), (8191, 4096), (223, 128), (127, 64), (73, 64),
    (43, 32)]
def x1926689 : List ℕ := [524287, 262111, 131071] ++ x1925132
def q1926689 : List (ℕ × ℕ) := [(524287, 262144), (262111, 131072), (131071, 65536), (24481, 16384), (15583,
    8192), (223, 128), (127, 64), (73, 64), (43, 32)]
def x1941215 : List ℕ := [25111, 15583, 12241] ++ x1914138
def q1941215 : List (ℕ × ℕ) := [(25111, 16384), (15583, 8192), (12241, 8192), (8191, 4096), (223, 128), (127,
    64)]
def x1949988 : List ℕ := [131071, 9343, 12241] ++ x1914138
def q1949988 : List (ℕ × ℕ) := [(131071, 65536), (9343, 8192), (12241, 8192), (8191, 4096), (487, 256), (223,
    128), (127, 64), (43, 32)]
def x1955809 : List ℕ := [524287] ++ x1949988
def q1955809 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (9343, 8192), (12241, 8192), (8191, 4096),
    (487, 256), (223, 128), (127, 64), (43, 32)]
def x1973506 : List ℕ := [131071, 9343, 15583, 8191, 5503] ++ x1889954
def q1973506 : List (ℕ × ℕ) := [(131071, 65536), (9343, 8192), (15583, 8192), (8191, 4096), (5503, 4096),
    (3061, 2048), (223, 128), (127, 64)]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have c1973506 : search []
      100000 262145 262144 3 [] q1973506 (succProd x1973506) x1973506.prod
      (genZ 262145 q1973506 (succProd x1973506) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1973506 : ∀ X, Inv P X 262145 262144 3 [] q1973506 (succProd x1973506) x1973506.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1973506
  have c1955809 : search []
      100000 524289 524288 3 [] q1955809 (succProd x1955809) x1955809.prod
      (genZ 524289 q1955809 (succProd x1955809) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1955809 : ∀ X, Inv P X 524289 524288 3 [] q1955809 (succProd x1955809) x1955809.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1955809
  have c1949988 : search [(x1955809.prod, 524289, succProd x1955809, 524288, 3, [], q1955809)]
      100000 131073 131072 3 [] q1949988 (succProd x1949988) x1949988.prod
      (genZ 131073 q1949988 (succProd x1949988) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1949988 : ∀ X, Inv P X 131073 131072 3 [] q1949988 (succProd x1949988) x1949988.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1955809) _ _ _ _ _ _ _ _ (by norm_num) c1949988
  have c1941215 : search []
      100000 65537 65536 3 [] q1941215 (succProd x1941215) x1941215.prod
      (genZ 65537 q1941215 (succProd x1941215) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1941215 : ∀ X, Inv P X 65537 65536 3 [] q1941215 (succProd x1941215) x1941215.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1941215
  have c1926689 : search []
      100000 524289 524288 3 [] q1926689 (succProd x1926689) x1926689.prod
      (genZ 524289 q1926689 (succProd x1926689) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1926689 : ∀ X, Inv P X 524289 524288 3 [] q1926689 (succProd x1926689) x1926689.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1926689
  have c1925132 : search [(x1926689.prod, 524289, succProd x1926689, 524288, 3, [], q1926689)]
      100000 65537 65536 3 [] q1925132 (succProd x1925132) x1925132.prod
      (genZ 65537 q1925132 (succProd x1925132) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1925132 : ∀ X, Inv P X 65537 65536 3 [] q1925132 (succProd x1925132) x1925132.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1926689) _ _ _ _ _ _ _ _ (by norm_num) c1925132
  have c1914152 : search []
      100000 65537 65536 3 [] q1914152 (succProd x1914152) x1914152.prod
      (genZ 65537 q1914152 (succProd x1914152) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1914152 : ∀ X, Inv P X 65537 65536 3 [] q1914152 (succProd x1914152) x1914152.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1914152
  have c1914138 : search [(x1914152.prod, 65537, succProd x1914152, 65536, 3, [], q1914152),
      (x1925132.prod, 65537, succProd x1925132, 65536, 3, [], q1925132),
      (x1941215.prod, 65537, succProd x1941215, 65536, 3, [], q1941215),
      (x1949988.prod, 131073, succProd x1949988, 131072, 3, [], q1949988)]
      100000 8193 8192 2 [] q1914138 (succProd x1914138) x1914138.prod
      (genZ 8193 q1914138 (succProd x1914138) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1914138 : ∀ X, Inv P X 8193 8192 2 [] q1914138 (succProd x1914138) x1914138.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1914152
      · exact d1925132
      · exact d1941215
      · exact d1949988) _ _ _ _ _ _ _ _ (by norm_num) c1914138
  have c1892461 : search []
      100000 131073 131072 3 [] q1892461 (succProd x1892461) x1892461.prod
      (genZ 131073 q1892461 (succProd x1892461) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1892461 : ∀ X, Inv P X 131073 131072 3 [] q1892461 (succProd x1892461) x1892461.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1892461
  have c1889954 : search [(x1892461.prod, 131073, succProd x1892461, 131072, 3, [], q1892461),
      (x1914138.prod, 8193, succProd x1914138, 8192, 2, [], q1914138),
      (x1973506.prod, 262145, succProd x1973506, 262144, 3, [], q1973506)]
      100000 4097 4096 2 [] q1889954 (succProd x1889954) x1889954.prod
      (genZ 4097 q1889954 (succProd x1889954) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1889954 : ∀ X, Inv P X 4097 4096 2 [] q1889954 (succProd x1889954) x1889954.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1892461
      · exact d1914138
      · exact d1973506) _ _ _ _ _ _ _ _ (by norm_num) c1889954
  have c1880161 : search []
      100000 32769 32768 3 [] q1880161 (succProd x1880161) x1880161.prod
      (genZ 32769 q1880161 (succProd x1880161) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d1880161 : ∀ X, Inv P X 32769 32768 3 [] q1880161 (succProd x1880161) x1880161.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1880161
  have c1861884 : search []
      100000 131073 131072 3 [] q1861884 (succProd x1861884) x1861884.prod
      (genZ 131073 q1861884 (succProd x1861884) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1861884 : ∀ X, Inv P X 131073 131072 3 [] q1861884 (succProd x1861884) x1861884.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1861884
  have c1861877 : search [(x1861884.prod, 131073, succProd x1861884, 131072, 3, [], q1861884)]
      100000 16385 16384 2 [] q1861877 (succProd x1861877) x1861877.prod
      (genZ 16385 q1861877 (succProd x1861877) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1861877 : ∀ X, Inv P X 16385 16384 2 [] q1861877 (succProd x1861877) x1861877.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1861884) _ _ _ _ _ _ _ _ (by norm_num) c1861877
  have c1853691 : search []
      100000 16385 16384 2 [] q1853691 (succProd x1853691) x1853691.prod
      (genZ 16385 q1853691 (succProd x1853691) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1853691 : ∀ X, Inv P X 16385 16384 2 [] q1853691 (succProd x1853691) x1853691.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1853691
  have c1847236 : search [(x1853691.prod, 16385, succProd x1853691, 16384, 2, [], q1853691),
      (x1861877.prod, 16385, succProd x1861877, 16384, 2, [], q1861877),
      (x1880161.prod, 32769, succProd x1880161, 32768, 3, [], q1880161)]
      100000 4097 4096 2 [] q1847236 (succProd x1847236) x1847236.prod
      (genZ 4097 q1847236 (succProd x1847236) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1847236 : ∀ X, Inv P X 4097 4096 2 [] q1847236 (succProd x1847236) x1847236.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1853691
      · exact d1861877
      · exact d1880161) _ _ _ _ _ _ _ _ (by norm_num) c1847236
  have c1839531 : search []
      100000 8193 8192 2 [] q1839531 (succProd x1839531) x1839531.prod
      (genZ 8193 q1839531 (succProd x1839531) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1839531 : ∀ X, Inv P X 8193 8192 2 [] q1839531 (succProd x1839531) x1839531.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1839531
  have c1824855 : search []
      100000 262145 262144 3 [] q1824855 (succProd x1824855) x1824855.prod
      (genZ 262145 q1824855 (succProd x1824855) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1824855 : ∀ X, Inv P X 262145 262144 3 [] q1824855 (succProd x1824855) x1824855.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1824855
  have c1808105 : search [(x1824855.prod, 262145, succProd x1824855, 262144, 3, [], q1824855)]
      100000 131073 131072 3 [] q1808105 (succProd x1808105) x1808105.prod
      (genZ 131073 q1808105 (succProd x1808105) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1808105 : ∀ X, Inv P X 131073 131072 3 [] q1808105 (succProd x1808105) x1808105.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1824855) _ _ _ _ _ _ _ _ (by norm_num) c1808105
  have c1801444 : search [(x1808105.prod, 131073, succProd x1808105, 131072, 3, [], q1808105)]
      100000 8193 8192 2 [] q1801444 (succProd x1801444) x1801444.prod
      (genZ 8193 q1801444 (succProd x1801444) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1801444 : ∀ X, Inv P X 8193 8192 2 [] q1801444 (succProd x1801444) x1801444.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1808105) _ _ _ _ _ _ _ _ (by norm_num) c1801444
  have c1784234 : search []
      100000 16385 16384 2 [] q1784234 (succProd x1784234) x1784234.prod
      (genZ 16385 q1784234 (succProd x1784234) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1784234 : ∀ X, Inv P X 16385 16384 2 [] q1784234 (succProd x1784234) x1784234.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1784234
  have c1783113 : search [(x1784234.prod, 16385, succProd x1784234, 16384, 2, [], q1784234),
      (x1801444.prod, 8193, succProd x1801444, 8192, 2, [], q1801444)]
      100000 1025 1024 2 [] q1783113 (succProd x1783113) x1783113.prod
      (genZ 1025 q1783113 (succProd x1783113) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d1783113 : ∀ X, Inv P X 1025 1024 2 [] q1783113 (succProd x1783113) x1783113.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1784234
      · exact d1801444) _ _ _ _ _ _ _ _ (by norm_num) c1783113
  have c1781820 : search [(x1783113.prod, 1025, succProd x1783113, 1024, 2, [], q1783113),
      (x1839531.prod, 8193, succProd x1839531, 8192, 2, [], q1839531),
      (x1847236.prod, 4097, succProd x1847236, 4096, 2, [], q1847236),
      (x1889954.prod, 4097, succProd x1889954, 4096, 2, [], q1889954)]
      100000 65 64 1 [137, 547] q1781820 (succProd x1781820) x1781820.prod
      (genZ 65 q1781820 (succProd x1781820) 8 1 (2 * 64) []) = true := by
    decide +kernel
  have d1781820 : ∀ X, Inv P X 65 64 1 [137, 547] q1781820 (succProd x1781820) x1781820.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1783113
      · exact d1839531
      · exact d1847236
      · exact d1889954) _ _ _ _ _ _ _ _ (by norm_num) c1781820
  have c1769066 : search []
      100000 32769 32768 3 [] q1769066 (succProd x1769066) x1769066.prod
      (genZ 32769 q1769066 (succProd x1769066) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d1769066 : ∀ X, Inv P X 32769 32768 3 [] q1769066 (succProd x1769066) x1769066.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1769066
  have c1759735 : search []
      100000 32769 32768 3 [] q1759735 (succProd x1759735) x1759735.prod
      (genZ 32769 q1759735 (succProd x1759735) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d1759735 : ∀ X, Inv P X 32769 32768 3 [] q1759735 (succProd x1759735) x1759735.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1759735
  have c1752832 : search []
      100000 32769 32768 3 [] q1752832 (succProd x1752832) x1752832.prod
      (genZ 32769 q1752832 (succProd x1752832) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d1752832 : ∀ X, Inv P X 32769 32768 3 [] q1752832 (succProd x1752832) x1752832.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1752832
  have c1732042 : search []
      100000 524289 524288 3 [] q1732042 (succProd x1732042) x1732042.prod
      (genZ 524289 q1732042 (succProd x1732042) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1732042 : ∀ X, Inv P X 524289 524288 3 [] q1732042 (succProd x1732042) x1732042.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1732042
  have c1726982 : search [(x1732042.prod, 524289, succProd x1732042, 524288, 3, [], q1732042)]
      100000 131073 131072 3 [] q1726982 (succProd x1726982) x1726982.prod
      (genZ 131073 q1726982 (succProd x1726982) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1726982 : ∀ X, Inv P X 131073 131072 3 [] q1726982 (succProd x1726982) x1726982.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1732042) _ _ _ _ _ _ _ _ (by norm_num) c1726982
  have c1719197 : search []
      100000 16385 16384 2 [] q1719197 (succProd x1719197) x1719197.prod
      (genZ 16385 q1719197 (succProd x1719197) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1719197 : ∀ X, Inv P X 16385 16384 2 [] q1719197 (succProd x1719197) x1719197.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1719197
  have c1711121 : search []
      100000 131073 131072 3 [] q1711121 (succProd x1711121) x1711121.prod
      (genZ 131073 q1711121 (succProd x1711121) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1711121 : ∀ X, Inv P X 131073 131072 3 [] q1711121 (succProd x1711121) x1711121.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1711121
  have c1708873 : search [(x1711121.prod, 131073, succProd x1711121, 131072, 3, [], q1711121),
      (x1719197.prod, 16385, succProd x1719197, 16384, 2, [], q1719197),
      (x1726982.prod, 131073, succProd x1726982, 131072, 3, [], q1726982)]
      100000 4097 4096 2 [] q1708873 (succProd x1708873) x1708873.prod
      (genZ 4097 q1708873 (succProd x1708873) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1708873 : ∀ X, Inv P X 4097 4096 2 [] q1708873 (succProd x1708873) x1708873.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1711121
      · exact d1719197
      · exact d1726982) _ _ _ _ _ _ _ _ (by norm_num) c1708873
  have c1708442 : search [(x1708873.prod, 4097, succProd x1708873, 4096, 2, [], q1708873),
      (x1752832.prod, 32769, succProd x1752832, 32768, 3, [], q1752832),
      (x1759735.prod, 32769, succProd x1759735, 32768, 3, [], q1759735),
      (x1769066.prod, 32769, succProd x1769066, 32768, 3, [], q1769066)]
      100000 129 128 2 [137, 547] q1708442 (succProd x1708442) x1708442.prod
      (genZ 129 q1708442 (succProd x1708442) 8 1 (2 * 128) []) = true := by
    decide +kernel
  have d1708442 : ∀ X, Inv P X 129 128 2 [137, 547] q1708442 (succProd x1708442) x1708442.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1708873
      · exact d1752832
      · exact d1759735
      · exact d1769066) _ _ _ _ _ _ _ _ (by norm_num) c1708442
  have c1693750 : search []
      100000 4097 4096 2 [] q1693750 (succProd x1693750) x1693750.prod
      (genZ 4097 q1693750 (succProd x1693750) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1693750 : ∀ X, Inv P X 4097 4096 2 [] q1693750 (succProd x1693750) x1693750.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1693750
  have c1683936 : search []
      100000 1025 1024 2 [] q1683936 (succProd x1683936) x1683936.prod
      (genZ 1025 q1683936 (succProd x1683936) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d1683936 : ∀ X, Inv P X 1025 1024 2 [] q1683936 (succProd x1683936) x1683936.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1683936
  have c1670827 : search []
      100000 262145 262144 3 [] q1670827 (succProd x1670827) x1670827.prod
      (genZ 262145 q1670827 (succProd x1670827) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1670827 : ∀ X, Inv P X 262145 262144 3 [] q1670827 (succProd x1670827) x1670827.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1670827
  have c1669180 : search [(x1670827.prod, 262145, succProd x1670827, 262144, 3, [], q1670827)]
      100000 16385 16384 2 [] q1669180 (succProd x1669180) x1669180.prod
      (genZ 16385 q1669180 (succProd x1669180) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1669180 : ∀ X, Inv P X 16385 16384 2 [] q1669180 (succProd x1669180) x1669180.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1670827) _ _ _ _ _ _ _ _ (by norm_num) c1669180
  have c1669158 : search [(x1669180.prod, 16385, succProd x1669180, 16384, 2, [], q1669180),
      (x1683936.prod, 1025, succProd x1683936, 1024, 2, [], q1683936),
      (x1693750.prod, 4097, succProd x1693750, 4096, 2, [], q1693750)]
      100000 513 512 2 [547] q1669158 (succProd x1669158) x1669158.prod
      (genZ 513 q1669158 (succProd x1669158) 8 1 (2 * 512) []) = true := by
    decide +kernel
  have d1669158 : ∀ X, Inv P X 513 512 2 [547] q1669158 (succProd x1669158) x1669158.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1669180
      · exact d1683936
      · exact d1693750) _ _ _ _ _ _ _ _ (by norm_num) c1669158
  have c1662629 : search [(x1669158.prod, 513, succProd x1669158, 512, 2, [547], q1669158),
      (x1708442.prod, 129, succProd x1708442, 128, 2, [137, 547], q1708442),
      (x1781820.prod, 65, succProd x1781820, 64, 1, [137, 547], q1781820)]
      100000 33 32 1 [137, 547] q1662629 (succProd x1662629) x1662629.prod
      (genZ 33 q1662629 (succProd x1662629) 8 1 (2 * 32) []) = true := by
    decide +kernel
  have d1662629 : ∀ X, Inv P X 33 32 1 [137, 547] q1662629 (succProd x1662629) x1662629.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1669158
      · exact d1708442
      · exact d1781820) _ _ _ _ _ _ _ _ (by norm_num) c1662629
  have c1641435 : search []
      100000 16385 16384 2 [] q1641435 (succProd x1641435) x1641435.prod
      (genZ 16385 q1641435 (succProd x1641435) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1641435 : ∀ X, Inv P X 16385 16384 2 [] q1641435 (succProd x1641435) x1641435.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1641435
  have c1641421 : search [(x1641435.prod, 16385, succProd x1641435, 16384, 2, [], q1641435)]
      100000 1025 1024 2 [] q1641421 (succProd x1641421) x1641421.prod
      (genZ 1025 q1641421 (succProd x1641421) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d1641421 : ∀ X, Inv P X 1025 1024 2 [] q1641421 (succProd x1641421) x1641421.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1641435) _ _ _ _ _ _ _ _ (by norm_num) c1641421
  have c1630622 : search []
      100000 4097 4096 2 [] q1630622 (succProd x1630622) x1630622.prod
      (genZ 4097 q1630622 (succProd x1630622) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1630622 : ∀ X, Inv P X 4097 4096 2 [] q1630622 (succProd x1630622) x1630622.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1630622
  have c1622847 : search []
      100000 65537 65536 3 [] q1622847 (succProd x1622847) x1622847.prod
      (genZ 65537 q1622847 (succProd x1622847) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1622847 : ∀ X, Inv P X 65537 65536 3 [] q1622847 (succProd x1622847) x1622847.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1622847
  have c1614952 : search [(x1622847.prod, 65537, succProd x1622847, 65536, 3, [], q1622847)]
      100000 32769 32768 3 [] q1614952 (succProd x1614952) x1614952.prod
      (genZ 32769 q1614952 (succProd x1614952) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d1614952 : ∀ X, Inv P X 32769 32768 3 [] q1614952 (succProd x1614952) x1614952.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1622847) _ _ _ _ _ _ _ _ (by norm_num) c1614952
  have c1608871 : search [(x1614952.prod, 32769, succProd x1614952, 32768, 3, [], q1614952)]
      100000 8193 8192 2 [] q1608871 (succProd x1608871) x1608871.prod
      (genZ 8193 q1608871 (succProd x1608871) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1608871 : ∀ X, Inv P X 8193 8192 2 [] q1608871 (succProd x1608871) x1608871.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1614952) _ _ _ _ _ _ _ _ (by norm_num) c1608871
  have c1599624 : search []
      100000 16385 16384 2 [] q1599624 (succProd x1599624) x1599624.prod
      (genZ 16385 q1599624 (succProd x1599624) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1599624 : ∀ X, Inv P X 16385 16384 2 [] q1599624 (succProd x1599624) x1599624.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1599624
  have c1589752 : search []
      100000 262145 262144 3 [] q1589752 (succProd x1589752) x1589752.prod
      (genZ 262145 q1589752 (succProd x1589752) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1589752 : ∀ X, Inv P X 262145 262144 3 [] q1589752 (succProd x1589752) x1589752.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1589752
  have c1577840 : search []
      100000 524289 524288 3 [] q1577840 (succProd x1577840) x1577840.prod
      (genZ 524289 q1577840 (succProd x1577840) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1577840 : ∀ X, Inv P X 524289 524288 3 [] q1577840 (succProd x1577840) x1577840.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1577840
  have c1561468 : search []
      100000 2097153 2097152 3 [] q1561468 (succProd x1561468) x1561468.prod
      (genZ 2097153 q1561468 (succProd x1561468) 8 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d1561468 : ∀ X, Inv P X 2097153 2097152 3 [] q1561468 (succProd x1561468) x1561468.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1561468
  have c1548531 : search []
      100000 1048577 1048576 3 [] q1548531 (succProd x1548531) x1548531.prod
      (genZ 1048577 q1548531 (succProd x1548531) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d1548531 : ∀ X, Inv P X 1048577 1048576 3 [] q1548531 (succProd x1548531) x1548531.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1548531
  have c1548521 : search [(x1548531.prod, 1048577, succProd x1548531, 1048576, 3, [], q1548531),
      (x1561468.prod, 2097153, succProd x1561468, 2097152, 3, [], q1561468)]
      100000 524289 524288 3 [] q1548521 (succProd x1548521) x1548521.prod
      (genZ 524289 q1548521 (succProd x1548521) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1548521 : ∀ X, Inv P X 524289 524288 3 [] q1548521 (succProd x1548521) x1548521.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1548531
      · exact d1561468) _ _ _ _ _ _ _ _ (by norm_num) c1548521
  have c1547461 : search [(x1548521.prod, 524289, succProd x1548521, 524288, 3, [], q1548521),
      (x1577840.prod, 524289, succProd x1577840, 524288, 3, [], q1577840),
      (x1589752.prod, 262145, succProd x1589752, 262144, 3, [], q1589752)]
      100000 131073 131072 3 [] q1547461 (succProd x1547461) x1547461.prod
      (genZ 131073 q1547461 (succProd x1547461) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1547461 : ∀ X, Inv P X 131073 131072 3 [] q1547461 (succProd x1547461) x1547461.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1548521
      · exact d1577840
      · exact d1589752) _ _ _ _ _ _ _ _ (by norm_num) c1547461
  have c1545163 : search [(x1547461.prod, 131073, succProd x1547461, 131072, 3, [], q1547461),
      (x1599624.prod, 16385, succProd x1599624, 16384, 2, [], q1599624)]
      100000 4097 4096 2 [] q1545163 (succProd x1545163) x1545163.prod
      (genZ 4097 q1545163 (succProd x1545163) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1545163 : ∀ X, Inv P X 4097 4096 2 [] q1545163 (succProd x1545163) x1545163.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1547461
      · exact d1599624) _ _ _ _ _ _ _ _ (by norm_num) c1545163
  have c1543473 : search [(x1545163.prod, 4097, succProd x1545163, 4096, 2, [], q1545163),
      (x1608871.prod, 8193, succProd x1608871, 8192, 2, [], q1608871),
      (x1630622.prod, 4097, succProd x1630622, 4096, 2, [], q1630622)]
      100000 1025 1024 2 [] q1543473 (succProd x1543473) x1543473.prod
      (genZ 1025 q1543473 (succProd x1543473) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d1543473 : ∀ X, Inv P X 1025 1024 2 [] q1543473 (succProd x1543473) x1543473.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1545163
      · exact d1608871
      · exact d1630622) _ _ _ _ _ _ _ _ (by norm_num) c1543473
  have c1532768 : search []
      100000 262145 262144 3 [] q1532768 (succProd x1532768) x1532768.prod
      (genZ 262145 q1532768 (succProd x1532768) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1532768 : ∀ X, Inv P X 262145 262144 3 [] q1532768 (succProd x1532768) x1532768.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1532768
  have c1525679 : search [(x1532768.prod, 262145, succProd x1532768, 262144, 3, [], q1532768)]
      100000 131073 131072 3 [] q1525679 (succProd x1525679) x1525679.prod
      (genZ 131073 q1525679 (succProd x1525679) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1525679 : ∀ X, Inv P X 131073 131072 3 [] q1525679 (succProd x1525679) x1525679.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1532768) _ _ _ _ _ _ _ _ (by norm_num) c1525679
  have c1524565 : search [(x1525679.prod, 131073, succProd x1525679, 131072, 3, [], q1525679),
      (x1543473.prod, 1025, succProd x1543473, 1024, 2, [], q1543473),
      (x1641421.prod, 1025, succProd x1641421, 1024, 2, [], q1641421)]
      100000 257 256 2 [547] q1524565 (succProd x1524565) x1524565.prod
      (genZ 257 q1524565 (succProd x1524565) 8 1 (2 * 256) []) = true := by
    decide +kernel
  have d1524565 : ∀ X, Inv P X 257 256 2 [547] q1524565 (succProd x1524565) x1524565.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1525679
      · exact d1543473
      · exact d1641421) _ _ _ _ _ _ _ _ (by norm_num) c1524565
  have c1512431 : search []
      100000 16385 16384 2 [] q1512431 (succProd x1512431) x1512431.prod
      (genZ 16385 q1512431 (succProd x1512431) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1512431 : ∀ X, Inv P X 16385 16384 2 [] q1512431 (succProd x1512431) x1512431.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1512431
  have c1452659 : search []
      100000 536870913 536870912 4 [] q1452659 (succProd x1452659) x1452659.prod
      (genZ 536870913 q1452659 (succProd x1452659) 8 1 (2 * 536870912) []) = true := by
    decide +kernel
  have d1452659 : ∀ X, Inv P X 536870913 536870912 4 [] q1452659 (succProd x1452659) x1452659.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1452659
  have c1452469 : search [(x1452659.prod, 536870913, succProd x1452659, 536870912, 4, [], q1452659)]
      100000 16777217 16777216 4 [] q1452469 (succProd x1452469) x1452469.prod
      (genZ 16777217 q1452469 (succProd x1452469) 8 1 (2 * 16777216) []) = true := by
    decide +kernel
  have d1452469 : ∀ X, Inv P X 16777217 16777216 4 [] q1452469 (succProd x1452469) x1452469.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1452659) _ _ _ _ _ _ _ _ (by norm_num) c1452469
  have c1449777 : search [(x1452469.prod, 16777217, succProd x1452469, 16777216, 4, [], q1452469)]
      100000 524289 524288 3 [] q1449777 (succProd x1449777) x1449777.prod
      (genZ 524289 q1449777 (succProd x1449777) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1449777 : ∀ X, Inv P X 524289 524288 3 [] q1449777 (succProd x1449777) x1449777.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1452469) _ _ _ _ _ _ _ _ (by norm_num) c1449777
  have c1434010 : search []
      100000 33554433 33554432 4 [] q1434010 (succProd x1434010) x1434010.prod
      (genZ 33554433 q1434010 (succProd x1434010) 8 1 (2 * 33554432) []) = true := by
    decide +kernel
  have d1434010 : ∀ X, Inv P X 33554433 33554432 4 [] q1434010 (succProd x1434010) x1434010.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1434010
  have c1423345 : search []
      100000 2097153 2097152 3 [] q1423345 (succProd x1423345) x1423345.prod
      (genZ 2097153 q1423345 (succProd x1423345) 8 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d1423345 : ∀ X, Inv P X 2097153 2097152 3 [] q1423345 (succProd x1423345) x1423345.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1423345
  have c1423334 : search [(x1423345.prod, 2097153, succProd x1423345, 2097152, 3, [], q1423345),
      (x1434010.prod, 33554433, succProd x1434010, 33554432, 4, [], q1434010)]
      100000 524289 524288 3 [] q1423334 (succProd x1423334) x1423334.prod
      (genZ 524289 q1423334 (succProd x1423334) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1423334 : ∀ X, Inv P X 524289 524288 3 [] q1423334 (succProd x1423334) x1423334.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1423345
      · exact d1434010) _ _ _ _ _ _ _ _ (by norm_num) c1423334
  have c1423330 : search [(x1423334.prod, 524289, succProd x1423334, 524288, 3, [], q1423334),
      (x1449777.prod, 524289, succProd x1449777, 524288, 3, [], q1449777)]
      100000 262145 262144 3 [] q1423330 (succProd x1423330) x1423330.prod
      (genZ 262145 q1423330 (succProd x1423330) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1423330 : ∀ X, Inv P X 262145 262144 3 [] q1423330 (succProd x1423330) x1423330.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1423334
      · exact d1449777) _ _ _ _ _ _ _ _ (by norm_num) c1423330
  have c1407801 : search []
      100000 4194305 4194304 3 [] q1407801 (succProd x1407801) x1407801.prod
      (genZ 4194305 q1407801 (succProd x1407801) 8 1 (2 * 4194304) []) = true := by
    decide +kernel
  have d1407801 : ∀ X, Inv P X 4194305 4194304 3 [] q1407801 (succProd x1407801) x1407801.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1407801
  have c1407366 : search [(x1407801.prod, 4194305, succProd x1407801, 4194304, 3, [], q1407801)]
      100000 524289 524288 3 [] q1407366 (succProd x1407366) x1407366.prod
      (genZ 524289 q1407366 (succProd x1407366) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1407366 : ∀ X, Inv P X 524289 524288 3 [] q1407366 (succProd x1407366) x1407366.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1407801) _ _ _ _ _ _ _ _ (by norm_num) c1407366
  have c1381761 : search []
      100000 16777217 16777216 4 [] q1381761 (succProd x1381761) x1381761.prod
      (genZ 16777217 q1381761 (succProd x1381761) 8 1 (2 * 16777216) []) = true := by
    decide +kernel
  have d1381761 : ∀ X, Inv P X 16777217 16777216 4 [] q1381761 (succProd x1381761) x1381761.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1381761
  have c1374003 : search []
      100000 67108865 67108864 4 [] q1374003 (succProd x1374003) x1374003.prod
      (genZ 67108865 q1374003 (succProd x1374003) 8 1 (2 * 67108864) []) = true := by
    decide +kernel
  have d1374003 : ∀ X, Inv P X 67108865 67108864 4 [] q1374003 (succProd x1374003) x1374003.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1374003
  have c1372096 : search [(x1374003.prod, 67108865, succProd x1374003, 67108864, 4, [], q1374003),
      (x1381761.prod, 16777217, succProd x1381761, 16777216, 4, [], q1381761)]
      100000 2097153 2097152 3 [] q1372096 (succProd x1372096) x1372096.prod
      (genZ 2097153 q1372096 (succProd x1372096) 8 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d1372096 : ∀ X, Inv P X 2097153 2097152 3 [] q1372096 (succProd x1372096) x1372096.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1374003
      · exact d1381761) _ _ _ _ _ _ _ _ (by norm_num) c1372096
  have c1371440 : search [(x1372096.prod, 2097153, succProd x1372096, 2097152, 3, [], q1372096),
      (x1407366.prod, 524289, succProd x1407366, 524288, 3, [], q1407366)]
      100000 262145 262144 3 [] q1371440 (succProd x1371440) x1371440.prod
      (genZ 262145 q1371440 (succProd x1371440) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1371440 : ∀ X, Inv P X 262145 262144 3 [] q1371440 (succProd x1371440) x1371440.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1372096
      · exact d1407366) _ _ _ _ _ _ _ _ (by norm_num) c1371440
  have c1370023 : search [(x1371440.prod, 262145, succProd x1371440, 262144, 3, [], q1371440),
      (x1423330.prod, 262145, succProd x1423330, 262144, 3, [], q1423330),
      (x1512431.prod, 16385, succProd x1512431, 16384, 2, [], q1512431)]
      100000 4097 4096 2 [] q1370023 (succProd x1370023) x1370023.prod
      (genZ 4097 q1370023 (succProd x1370023) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1370023 : ∀ X, Inv P X 4097 4096 2 [] q1370023 (succProd x1370023) x1370023.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1371440
      · exact d1423330
      · exact d1512431) _ _ _ _ _ _ _ _ (by norm_num) c1370023
  have c1357408 : search []
      100000 262145 262144 3 [] q1357408 (succProd x1357408) x1357408.prod
      (genZ 262145 q1357408 (succProd x1357408) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1357408 : ∀ X, Inv P X 262145 262144 3 [] q1357408 (succProd x1357408) x1357408.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1357408
  have c1346372 : search []
      100000 33554433 33554432 4 [] q1346372 (succProd x1346372) x1346372.prod
      (genZ 33554433 q1346372 (succProd x1346372) 8 1 (2 * 33554432) []) = true := by
    decide +kernel
  have d1346372 : ∀ X, Inv P X 33554433 33554432 4 [] q1346372 (succProd x1346372) x1346372.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1346372
  have c1331661 : search [(x1346372.prod, 33554433, succProd x1346372, 33554432, 4, [], q1346372)]
      100000 262145 262144 3 [] q1331661 (succProd x1331661) x1331661.prod
      (genZ 262145 q1331661 (succProd x1331661) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1331661 : ∀ X, Inv P X 262145 262144 3 [] q1331661 (succProd x1331661) x1331661.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1346372) _ _ _ _ _ _ _ _ (by norm_num) c1331661
  have c1323785 : search [(x1331661.prod, 262145, succProd x1331661, 262144, 3, [], q1331661),
      (x1357408.prod, 262145, succProd x1357408, 262144, 3, [], q1357408)]
      100000 65537 65536 3 [] q1323785 (succProd x1323785) x1323785.prod
      (genZ 65537 q1323785 (succProd x1323785) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1323785 : ∀ X, Inv P X 65537 65536 3 [] q1323785 (succProd x1323785) x1323785.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1331661
      · exact d1357408) _ _ _ _ _ _ _ _ (by norm_num) c1323785
  have c1314996 : search []
      100000 524289 524288 3 [] q1314996 (succProd x1314996) x1314996.prod
      (genZ 524289 q1314996 (succProd x1314996) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1314996 : ∀ X, Inv P X 524289 524288 3 [] q1314996 (succProd x1314996) x1314996.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1314996
  have c1312065 : search [(x1314996.prod, 524289, succProd x1314996, 524288, 3, [], q1314996),
      (x1323785.prod, 65537, succProd x1323785, 65536, 3, [], q1323785)]
      100000 8193 8192 2 [] q1312065 (succProd x1312065) x1312065.prod
      (genZ 8193 q1312065 (succProd x1312065) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1312065 : ∀ X, Inv P X 8193 8192 2 [] q1312065 (succProd x1312065) x1312065.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1314996
      · exact d1323785) _ _ _ _ _ _ _ _ (by norm_num) c1312065
  have c1299594 : search []
      100000 8193 8192 2 [] q1299594 (succProd x1299594) x1299594.prod
      (genZ 8193 q1299594 (succProd x1299594) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1299594 : ∀ X, Inv P X 8193 8192 2 [] q1299594 (succProd x1299594) x1299594.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1299594
  have c1286634 : search []
      100000 131073 131072 3 [] q1286634 (succProd x1286634) x1286634.prod
      (genZ 131073 q1286634 (succProd x1286634) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1286634 : ∀ X, Inv P X 131073 131072 3 [] q1286634 (succProd x1286634) x1286634.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1286634
  have c1284127 : search [(x1286634.prod, 131073, succProd x1286634, 131072, 3, [], q1286634)]
      100000 8193 8192 2 [] q1284127 (succProd x1284127) x1284127.prod
      (genZ 8193 q1284127 (succProd x1284127) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1284127 : ∀ X, Inv P X 8193 8192 2 [] q1284127 (succProd x1284127) x1284127.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1286634) _ _ _ _ _ _ _ _ (by norm_num) c1284127
  have c1274365 : search [(x1284127.prod, 8193, succProd x1284127, 8192, 2, [], q1284127),
      (x1299594.prod, 8193, succProd x1299594, 8192, 2, [], q1299594)]
      100000 4097 4096 2 [] q1274365 (succProd x1274365) x1274365.prod
      (genZ 4097 q1274365 (succProd x1274365) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1274365 : ∀ X, Inv P X 4097 4096 2 [] q1274365 (succProd x1274365) x1274365.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1284127
      · exact d1299594) _ _ _ _ _ _ _ _ (by norm_num) c1274365
  have c1260501 : search []
      100000 65537 65536 3 [] q1260501 (succProd x1260501) x1260501.prod
      (genZ 65537 q1260501 (succProd x1260501) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1260501 : ∀ X, Inv P X 65537 65536 3 [] q1260501 (succProd x1260501) x1260501.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1260501
  have c1255548 : search [(x1260501.prod, 65537, succProd x1260501, 65536, 3, [], q1260501)]
      100000 4097 4096 2 [] q1255548 (succProd x1255548) x1255548.prod
      (genZ 4097 q1255548 (succProd x1255548) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1255548 : ∀ X, Inv P X 4097 4096 2 [] q1255548 (succProd x1255548) x1255548.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1260501) _ _ _ _ _ _ _ _ (by norm_num) c1255548
  have c1245778 : search []
      100000 32769 32768 3 [] q1245778 (succProd x1245778) x1245778.prod
      (genZ 32769 q1245778 (succProd x1245778) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d1245778 : ∀ X, Inv P X 32769 32768 3 [] q1245778 (succProd x1245778) x1245778.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1245778
  have c1240779 : search [(x1245778.prod, 32769, succProd x1245778, 32768, 3, [], q1245778)]
      100000 8193 8192 2 [] q1240779 (succProd x1240779) x1240779.prod
      (genZ 8193 q1240779 (succProd x1240779) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1240779 : ∀ X, Inv P X 8193 8192 2 [] q1240779 (succProd x1240779) x1240779.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1245778) _ _ _ _ _ _ _ _ (by norm_num) c1240779
  have c1232871 : search []
      100000 16385 16384 2 [] q1232871 (succProd x1232871) x1232871.prod
      (genZ 16385 q1232871 (succProd x1232871) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d1232871 : ∀ X, Inv P X 16385 16384 2 [] q1232871 (succProd x1232871) x1232871.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1232871
  have c1227658 : search [(x1232871.prod, 16385, succProd x1232871, 16384, 2, [], q1232871)]
      100000 8193 8192 2 [] q1227658 (succProd x1227658) x1227658.prod
      (genZ 8193 q1227658 (succProd x1227658) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1227658 : ∀ X, Inv P X 8193 8192 2 [] q1227658 (succProd x1227658) x1227658.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1232871) _ _ _ _ _ _ _ _ (by norm_num) c1227658
  have c1219098 : search []
      100000 8193 8192 2 [] q1219098 (succProd x1219098) x1219098.prod
      (genZ 8193 q1219098 (succProd x1219098) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1219098 : ∀ X, Inv P X 8193 8192 2 [] q1219098 (succProd x1219098) x1219098.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1219098
  have c1206970 : search []
      100000 262145 262144 3 [] q1206970 (succProd x1206970) x1206970.prod
      (genZ 262145 q1206970 (succProd x1206970) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1206970 : ∀ X, Inv P X 262145 262144 3 [] q1206970 (succProd x1206970) x1206970.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1206970
  have c1204774 : search [(x1206970.prod, 262145, succProd x1206970, 262144, 3, [], q1206970)]
      100000 4097 4096 2 [] q1204774 (succProd x1204774) x1204774.prod
      (genZ 4097 q1204774 (succProd x1204774) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1204774 : ∀ X, Inv P X 4097 4096 2 [] q1204774 (succProd x1204774) x1204774.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1206970) _ _ _ _ _ _ _ _ (by norm_num) c1204774
  have c1191586 : search []
      100000 131073 131072 3 [] q1191586 (succProd x1191586) x1191586.prod
      (genZ 131073 q1191586 (succProd x1191586) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1191586 : ∀ X, Inv P X 131073 131072 3 [] q1191586 (succProd x1191586) x1191586.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1191586
  have c1189675 : search [(x1191586.prod, 131073, succProd x1191586, 131072, 3, [], q1191586)]
      100000 2049 2048 2 [] q1189675 (succProd x1189675) x1189675.prod
      (genZ 2049 q1189675 (succProd x1189675) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d1189675 : ∀ X, Inv P X 2049 2048 2 [] q1189675 (succProd x1189675) x1189675.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1191586) _ _ _ _ _ _ _ _ (by norm_num) c1189675
  have c1180583 : search []
      100000 8193 8192 2 [] q1180583 (succProd x1180583) x1180583.prod
      (genZ 8193 q1180583 (succProd x1180583) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1180583 : ∀ X, Inv P X 8193 8192 2 [] q1180583 (succProd x1180583) x1180583.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1180583
  have c1180565 : search [(x1180583.prod, 8193, succProd x1180583, 8192, 2, [], q1180583),
      (x1189675.prod, 2049, succProd x1189675, 2048, 2, [], q1189675),
      (x1204774.prod, 4097, succProd x1204774, 4096, 2, [], q1204774),
      (x1219098.prod, 8193, succProd x1219098, 8192, 2, [], q1219098),
      (x1227658.prod, 8193, succProd x1227658, 8192, 2, [], q1227658),
      (x1240779.prod, 8193, succProd x1240779, 8192, 2, [], q1240779),
      (x1255548.prod, 4097, succProd x1255548, 4096, 2, [], q1255548),
      (x1274365.prod, 4097, succProd x1274365, 4096, 2, [], q1274365)]
      100000 257 256 2 [547] q1180565 (succProd x1180565) x1180565.prod
      (genZ 257 q1180565 (succProd x1180565) 8 1 (2 * 256) []) = true := by
    decide +kernel
  have d1180565 : ∀ X, Inv P X 257 256 2 [547] q1180565 (succProd x1180565) x1180565.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1180583
      · exact d1189675
      · exact d1204774
      · exact d1219098
      · exact d1227658
      · exact d1240779
      · exact d1255548
      · exact d1274365) _ _ _ _ _ _ _ _ (by norm_num) c1180565
  have c1148449 : search []
      100000 524289 524288 3 [] q1148449 (succProd x1148449) x1148449.prod
      (genZ 524289 q1148449 (succProd x1148449) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1148449 : ∀ X, Inv P X 524289 524288 3 [] q1148449 (succProd x1148449) x1148449.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1148449
  have c1135277 : search [(x1148449.prod, 524289, succProd x1148449, 524288, 3, [], q1148449)]
      100000 262145 262144 3 [] q1135277 (succProd x1135277) x1135277.prod
      (genZ 262145 q1135277 (succProd x1135277) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1135277 : ∀ X, Inv P X 262145 262144 3 [] q1135277 (succProd x1135277) x1135277.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1148449) _ _ _ _ _ _ _ _ (by norm_num) c1135277
  have c1134868 : search [(x1135277.prod, 262145, succProd x1135277, 262144, 3, [], q1135277)]
      100000 8193 8192 2 [] q1134868 (succProd x1134868) x1134868.prod
      (genZ 8193 q1134868 (succProd x1134868) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1134868 : ∀ X, Inv P X 8193 8192 2 [] q1134868 (succProd x1134868) x1134868.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1135277) _ _ _ _ _ _ _ _ (by norm_num) c1134868
  have c1118906 : search []
      100000 524289 524288 3 [] q1118906 (succProd x1118906) x1118906.prod
      (genZ 524289 q1118906 (succProd x1118906) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1118906 : ∀ X, Inv P X 524289 524288 3 [] q1118906 (succProd x1118906) x1118906.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1118906
  have c1117872 : search [(x1118906.prod, 524289, succProd x1118906, 524288, 3, [], q1118906)]
      100000 65537 65536 3 [] q1117872 (succProd x1117872) x1117872.prod
      (genZ 65537 q1117872 (succProd x1117872) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d1117872 : ∀ X, Inv P X 65537 65536 3 [] q1117872 (succProd x1117872) x1117872.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1118906) _ _ _ _ _ _ _ _ (by norm_num) c1117872
  have c1110237 : search [(x1117872.prod, 65537, succProd x1117872, 65536, 3, [], q1117872),
      (x1134868.prod, 8193, succProd x1134868, 8192, 2, [], q1134868)]
      100000 4097 4096 2 [] q1110237 (succProd x1110237) x1110237.prod
      (genZ 4097 q1110237 (succProd x1110237) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d1110237 : ∀ X, Inv P X 4097 4096 2 [] q1110237 (succProd x1110237) x1110237.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1117872
      · exact d1134868) _ _ _ _ _ _ _ _ (by norm_num) c1110237
  have c1091888 : search []
      100000 262145 262144 3 [] q1091888 (succProd x1091888) x1091888.prod
      (genZ 262145 q1091888 (succProd x1091888) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1091888 : ∀ X, Inv P X 262145 262144 3 [] q1091888 (succProd x1091888) x1091888.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1091888
  have c1084425 : search []
      100000 1048577 1048576 3 [] q1084425 (succProd x1084425) x1084425.prod
      (genZ 1048577 q1084425 (succProd x1084425) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d1084425 : ∀ X, Inv P X 1048577 1048576 3 [] q1084425 (succProd x1084425) x1084425.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1084425
  have c1077544 : search [(x1084425.prod, 1048577, succProd x1084425, 1048576, 3, [], q1084425)]
      100000 262145 262144 3 [] q1077544 (succProd x1077544) x1077544.prod
      (genZ 262145 q1077544 (succProd x1077544) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d1077544 : ∀ X, Inv P X 262145 262144 3 [] q1077544 (succProd x1077544) x1077544.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1084425) _ _ _ _ _ _ _ _ (by norm_num) c1077544
  have c1068927 : search [(x1077544.prod, 262145, succProd x1077544, 262144, 3, [], q1077544),
      (x1091888.prod, 262145, succProd x1091888, 262144, 3, [], q1091888)]
      100000 8193 8192 2 [] q1068927 (succProd x1068927) x1068927.prod
      (genZ 8193 q1068927 (succProd x1068927) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1068927 : ∀ X, Inv P X 8193 8192 2 [] q1068927 (succProd x1068927) x1068927.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1077544
      · exact d1091888) _ _ _ _ _ _ _ _ (by norm_num) c1068927
  have c1043647 : search []
      100000 2097153 2097152 3 [] q1043647 (succProd x1043647) x1043647.prod
      (genZ 2097153 q1043647 (succProd x1043647) 8 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d1043647 : ∀ X, Inv P X 2097153 2097152 3 [] q1043647 (succProd x1043647) x1043647.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1043647
  have c1043365 : search [(x1043647.prod, 2097153, succProd x1043647, 2097152, 3, [], q1043647)]
      100000 131073 131072 3 [] q1043365 (succProd x1043365) x1043365.prod
      (genZ 131073 q1043365 (succProd x1043365) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1043365 : ∀ X, Inv P X 131073 131072 3 [] q1043365 (succProd x1043365) x1043365.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1043647) _ _ _ _ _ _ _ _ (by norm_num) c1043365
  have c1028453 : search []
      100000 4194305 4194304 3 [] q1028453 (succProd x1028453) x1028453.prod
      (genZ 4194305 q1028453 (succProd x1028453) 8 1 (2 * 4194304) []) = true := by
    decide +kernel
  have d1028453 : ∀ X, Inv P X 4194305 4194304 3 [] q1028453 (succProd x1028453) x1028453.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1028453
  have c1028216 : search [(x1028453.prod, 4194305, succProd x1028453, 4194304, 3, [], q1028453),
      (x1043365.prod, 131073, succProd x1043365, 131072, 3, [], q1043365)]
      100000 8193 8192 2 [] q1028216 (succProd x1028216) x1028216.prod
      (genZ 8193 q1028216 (succProd x1028216) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1028216 : ∀ X, Inv P X 8193 8192 2 [] q1028216 (succProd x1028216) x1028216.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1028453
      · exact d1043365) _ _ _ _ _ _ _ _ (by norm_num) c1028216
  have c1016919 : search []
      100000 524289 524288 3 [] q1016919 (succProd x1016919) x1016919.prod
      (genZ 524289 q1016919 (succProd x1016919) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d1016919 : ∀ X, Inv P X 524289 524288 3 [] q1016919 (succProd x1016919) x1016919.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1016919
  have c1008295 : search []
      100000 2097153 2097152 3 [] q1008295 (succProd x1008295) x1008295.prod
      (genZ 2097153 q1008295 (succProd x1008295) 8 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d1008295 : ∀ X, Inv P X 2097153 2097152 3 [] q1008295 (succProd x1008295) x1008295.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1008295
  have c1007308 : search [(x1008295.prod, 2097153, succProd x1008295, 2097152, 3, [], q1008295),
      (x1016919.prod, 524289, succProd x1016919, 524288, 3, [], q1016919),
      (x1028216.prod, 8193, succProd x1028216, 8192, 2, [], q1028216)]
      100000 2049 2048 2 [] q1007308 (succProd x1007308) x1007308.prod
      (genZ 2049 q1007308 (succProd x1007308) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d1007308 : ∀ X, Inv P X 2049 2048 2 [] q1007308 (succProd x1007308) x1007308.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1008295
      · exact d1016919
      · exact d1028216) _ _ _ _ _ _ _ _ (by norm_num) c1007308
  have c1006081 : search [(x1007308.prod, 2049, succProd x1007308, 2048, 2, [], q1007308),
      (x1068927.prod, 8193, succProd x1068927, 8192, 2, [], q1068927),
      (x1110237.prod, 4097, succProd x1110237, 4096, 2, [], q1110237)]
      100000 513 512 2 [547] q1006081 (succProd x1006081) x1006081.prod
      (genZ 513 q1006081 (succProd x1006081) 8 1 (2 * 512) []) = true := by
    decide +kernel
  have d1006081 : ∀ X, Inv P X 513 512 2 [547] q1006081 (succProd x1006081) x1006081.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1007308
      · exact d1068927
      · exact d1110237) _ _ _ _ _ _ _ _ (by norm_num) c1006081
  have c991837 : search []
      100000 8193 8192 2 [] q991837 (succProd x991837) x991837.prod
      (genZ 8193 q991837 (succProd x991837) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d991837 : ∀ X, Inv P X 8193 8192 2 [] q991837 (succProd x991837) x991837.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c991837
  have c983233 : search []
      100000 4097 4096 2 [] q983233 (succProd x983233) x983233.prod
      (genZ 4097 q983233 (succProd x983233) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d983233 : ∀ X, Inv P X 4097 4096 2 [] q983233 (succProd x983233) x983233.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c983233
  have c971868 : search []
      100000 8193 8192 2 [] q971868 (succProd x971868) x971868.prod
      (genZ 8193 q971868 (succProd x971868) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d971868 : ∀ X, Inv P X 8193 8192 2 [] q971868 (succProd x971868) x971868.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c971868
  have c969893 : search [(x971868.prod, 8193, succProd x971868, 8192, 2, [], q971868),
      (x983233.prod, 4097, succProd x983233, 4096, 2, [], q983233),
      (x991837.prod, 8193, succProd x991837, 8192, 2, [], q991837),
      (x1006081.prod, 513, succProd x1006081, 512, 2, [547], q1006081)]
      100000 257 256 2 [547] q969893 (succProd x969893) x969893.prod
      (genZ 257 q969893 (succProd x969893) 8 1 (2 * 256) []) = true := by
    decide +kernel
  have d969893 : ∀ X, Inv P X 257 256 2 [547] q969893 (succProd x969893) x969893.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d971868
      · exact d983233
      · exact d991837
      · exact d1006081) _ _ _ _ _ _ _ _ (by norm_num) c969893
  have c959914 : search []
      100000 8193 8192 2 [] q959914 (succProd x959914) x959914.prod
      (genZ 8193 q959914 (succProd x959914) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d959914 : ∀ X, Inv P X 8193 8192 2 [] q959914 (succProd x959914) x959914.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c959914
  have c959888 : search [(x959914.prod, 8193, succProd x959914, 8192, 2, [], q959914),
      (x969893.prod, 257, succProd x969893, 256, 2, [547], q969893),
      (x1180565.prod, 257, succProd x1180565, 256, 2, [547], q1180565),
      (x1312065.prod, 8193, succProd x1312065, 8192, 2, [], q1312065),
      (x1370023.prod, 4097, succProd x1370023, 4096, 2, [], q1370023),
      (x1524565.prod, 257, succProd x1524565, 256, 2, [547], q1524565)]
      100000 65 64 1 [137, 547] q959888 (succProd x959888) x959888.prod
      (genZ 65 q959888 (succProd x959888) 8 1 (2 * 64) []) = true := by
    decide +kernel
  have d959888 : ∀ X, Inv P X 65 64 1 [137, 547] q959888 (succProd x959888) x959888.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d959914
      · exact d969893
      · exact d1180565
      · exact d1312065
      · exact d1370023
      · exact d1524565) _ _ _ _ _ _ _ _ (by norm_num) c959888
  have c940332 : search []
      100000 262145 262144 3 [] q940332 (succProd x940332) x940332.prod
      (genZ 262145 q940332 (succProd x940332) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d940332 : ∀ X, Inv P X 262145 262144 3 [] q940332 (succProd x940332) x940332.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c940332
  have c940329 : search [(x940332.prod, 262145, succProd x940332, 262144, 3, [], q940332)]
      100000 131073 131072 3 [] q940329 (succProd x940329) x940329.prod
      (genZ 131073 q940329 (succProd x940329) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d940329 : ∀ X, Inv P X 131073 131072 3 [] q940329 (succProd x940329) x940329.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d940332) _ _ _ _ _ _ _ _ (by norm_num) c940329
  have c921811 : search []
      100000 524289 524288 3 [] q921811 (succProd x921811) x921811.prod
      (genZ 524289 q921811 (succProd x921811) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d921811 : ∀ X, Inv P X 524289 524288 3 [] q921811 (succProd x921811) x921811.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c921811
  have c899247 : search []
      100000 524289 524288 3 [] q899247 (succProd x899247) x899247.prod
      (genZ 524289 q899247 (succProd x899247) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d899247 : ∀ X, Inv P X 524289 524288 3 [] q899247 (succProd x899247) x899247.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c899247
  have c893225 : search []
      100000 524289 524288 3 [] q893225 (succProd x893225) x893225.prod
      (genZ 524289 q893225 (succProd x893225) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d893225 : ∀ X, Inv P X 524289 524288 3 [] q893225 (succProd x893225) x893225.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c893225
  have c887222 : search []
      100000 1048577 1048576 3 [] q887222 (succProd x887222) x887222.prod
      (genZ 1048577 q887222 (succProd x887222) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d887222 : ∀ X, Inv P X 1048577 1048576 3 [] q887222 (succProd x887222) x887222.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c887222
  have c877350 : search [(x887222.prod, 1048577, succProd x887222, 1048576, 3, [], q887222)]
      100000 524289 524288 3 [] q877350 (succProd x877350) x877350.prod
      (genZ 524289 q877350 (succProd x877350) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d877350 : ∀ X, Inv P X 524289 524288 3 [] q877350 (succProd x877350) x877350.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d887222) _ _ _ _ _ _ _ _ (by norm_num) c877350
  have c865082 : search []
      100000 524289 524288 3 [] q865082 (succProd x865082) x865082.prod
      (genZ 524289 q865082 (succProd x865082) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d865082 : ∀ X, Inv P X 524289 524288 3 [] q865082 (succProd x865082) x865082.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c865082
  have c857162 : search []
      100000 1048577 1048576 3 [] q857162 (succProd x857162) x857162.prod
      (genZ 1048577 q857162 (succProd x857162) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d857162 : ∀ X, Inv P X 1048577 1048576 3 [] q857162 (succProd x857162) x857162.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c857162
  have c856691 : search [(x857162.prod, 1048577, succProd x857162, 1048576, 3, [], q857162),
      (x865082.prod, 524289, succProd x865082, 524288, 3, [], q865082),
      (x877350.prod, 524289, succProd x877350, 524288, 3, [], q877350),
      (x893225.prod, 524289, succProd x893225, 524288, 3, [], q893225),
      (x899247.prod, 524289, succProd x899247, 524288, 3, [], q899247),
      (x921811.prod, 524289, succProd x921811, 524288, 3, [], q921811),
      (x940329.prod, 131073, succProd x940329, 131072, 3, [], q940329)]
      100000 16385 16384 2 [] q856691 (succProd x856691) x856691.prod
      (genZ 16385 q856691 (succProd x856691) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d856691 : ∀ X, Inv P X 16385 16384 2 [] q856691 (succProd x856691) x856691.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d857162
      · exact d865082
      · exact d877350
      · exact d893225
      · exact d899247
      · exact d921811
      · exact d940329) _ _ _ _ _ _ _ _ (by norm_num) c856691
  have c851346 : search [(x856691.prod, 16385, succProd x856691, 16384, 2, [], q856691)]
      100000 4097 4096 2 [] q851346 (succProd x851346) x851346.prod
      (genZ 4097 q851346 (succProd x851346) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d851346 : ∀ X, Inv P X 4097 4096 2 [] q851346 (succProd x851346) x851346.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d856691) _ _ _ _ _ _ _ _ (by norm_num) c851346
  have c842843 : search []
      100000 16385 16384 2 [] q842843 (succProd x842843) x842843.prod
      (genZ 16385 q842843 (succProd x842843) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d842843 : ∀ X, Inv P X 16385 16384 2 [] q842843 (succProd x842843) x842843.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c842843
  have c832213 : search []
      100000 65537 65536 3 [] q832213 (succProd x832213) x832213.prod
      (genZ 65537 q832213 (succProd x832213) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d832213 : ∀ X, Inv P X 65537 65536 3 [] q832213 (succProd x832213) x832213.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c832213
  have c820347 : search []
      100000 16777217 16777216 4 [] q820347 (succProd x820347) x820347.prod
      (genZ 16777217 q820347 (succProd x820347) 8 1 (2 * 16777216) []) = true := by
    decide +kernel
  have d820347 : ∀ X, Inv P X 16777217 16777216 4 [] q820347 (succProd x820347) x820347.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c820347
  have c818477 : search [(x820347.prod, 16777217, succProd x820347, 16777216, 4, [], q820347)]
      100000 65537 65536 3 [] q818477 (succProd x818477) x818477.prod
      (genZ 65537 q818477 (succProd x818477) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d818477 : ∀ X, Inv P X 65537 65536 3 [] q818477 (succProd x818477) x818477.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d820347) _ _ _ _ _ _ _ _ (by norm_num) c818477
  have c807801 : search [(x818477.prod, 65537, succProd x818477, 65536, 3, [], q818477),
      (x832213.prod, 65537, succProd x832213, 65536, 3, [], q832213)]
      100000 4097 4096 2 [] q807801 (succProd x807801) x807801.prod
      (genZ 4097 q807801 (succProd x807801) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d807801 : ∀ X, Inv P X 4097 4096 2 [] q807801 (succProd x807801) x807801.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d818477
      · exact d832213) _ _ _ _ _ _ _ _ (by norm_num) c807801
  have c790741 : search []
      100000 262145 262144 3 [] q790741 (succProd x790741) x790741.prod
      (genZ 262145 q790741 (succProd x790741) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d790741 : ∀ X, Inv P X 262145 262144 3 [] q790741 (succProd x790741) x790741.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c790741
  have c783495 : search [(x790741.prod, 262145, succProd x790741, 262144, 3, [], q790741)]
      100000 32769 32768 3 [] q783495 (succProd x783495) x783495.prod
      (genZ 32769 q783495 (succProd x783495) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d783495 : ∀ X, Inv P X 32769 32768 3 [] q783495 (succProd x783495) x783495.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d790741) _ _ _ _ _ _ _ _ (by norm_num) c783495
  have c766640 : search []
      100000 262145 262144 3 [] q766640 (succProd x766640) x766640.prod
      (genZ 262145 q766640 (succProd x766640) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d766640 : ∀ X, Inv P X 262145 262144 3 [] q766640 (succProd x766640) x766640.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c766640
  have c766637 : search [(x766640.prod, 262145, succProd x766640, 262144, 3, [], q766640)]
      100000 131073 131072 3 [] q766637 (succProd x766637) x766637.prod
      (genZ 131073 q766637 (succProd x766637) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d766637 : ∀ X, Inv P X 131073 131072 3 [] q766637 (succProd x766637) x766637.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d766640) _ _ _ _ _ _ _ _ (by norm_num) c766637
  have c757214 : search []
      100000 65537 65536 3 [] q757214 (succProd x757214) x757214.prod
      (genZ 65537 q757214 (succProd x757214) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d757214 : ∀ X, Inv P X 65537 65536 3 [] q757214 (succProd x757214) x757214.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c757214
  have c756446 : search [(x757214.prod, 65537, succProd x757214, 65536, 3, [], q757214),
      (x766637.prod, 131073, succProd x766637, 131072, 3, [], q766637),
      (x783495.prod, 32769, succProd x783495, 32768, 3, [], q783495)]
      100000 2049 2048 2 [] q756446 (succProd x756446) x756446.prod
      (genZ 2049 q756446 (succProd x756446) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d756446 : ∀ X, Inv P X 2049 2048 2 [] q756446 (succProd x756446) x756446.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d757214
      · exact d766637
      · exact d783495) _ _ _ _ _ _ _ _ (by norm_num) c756446
  have c754359 : search [(x756446.prod, 2049, succProd x756446, 2048, 2, [], q756446),
      (x807801.prod, 4097, succProd x807801, 4096, 2, [], q807801),
      (x842843.prod, 16385, succProd x842843, 16384, 2, [], q842843),
      (x851346.prod, 4097, succProd x851346, 4096, 2, [], q851346)]
      100000 1025 1024 2 [] q754359 (succProd x754359) x754359.prod
      (genZ 1025 q754359 (succProd x754359) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d754359 : ∀ X, Inv P X 1025 1024 2 [] q754359 (succProd x754359) x754359.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d756446
      · exact d807801
      · exact d842843
      · exact d851346) _ _ _ _ _ _ _ _ (by norm_num) c754359
  have c733400 : search []
      100000 262145 262144 3 [] q733400 (succProd x733400) x733400.prod
      (genZ 262145 q733400 (succProd x733400) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d733400 : ∀ X, Inv P X 262145 262144 3 [] q733400 (succProd x733400) x733400.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c733400
  have c723987 : search []
      100000 524289 524288 3 [] q723987 (succProd x723987) x723987.prod
      (genZ 524289 q723987 (succProd x723987) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d723987 : ∀ X, Inv P X 524289 524288 3 [] q723987 (succProd x723987) x723987.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c723987
  have c711210 : search []
      100000 1048577 1048576 3 [] q711210 (succProd x711210) x711210.prod
      (genZ 1048577 q711210 (succProd x711210) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d711210 : ∀ X, Inv P X 1048577 1048576 3 [] q711210 (succProd x711210) x711210.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c711210
  have c694241 : search [(x711210.prod, 1048577, succProd x711210, 1048576, 3, [], q711210)]
      100000 524289 524288 3 [] q694241 (succProd x694241) x694241.prod
      (genZ 524289 q694241 (succProd x694241) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d694241 : ∀ X, Inv P X 524289 524288 3 [] q694241 (succProd x694241) x694241.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d711210) _ _ _ _ _ _ _ _ (by norm_num) c694241
  have c693505 : search [(x694241.prod, 524289, succProd x694241, 524288, 3, [], q694241),
      (x723987.prod, 524289, succProd x723987, 524288, 3, [], q723987)]
      100000 262145 262144 3 [] q693505 (succProd x693505) x693505.prod
      (genZ 262145 q693505 (succProd x693505) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d693505 : ∀ X, Inv P X 262145 262144 3 [] q693505 (succProd x693505) x693505.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d694241
      · exact d723987) _ _ _ _ _ _ _ _ (by norm_num) c693505
  have c688943 : search [(x693505.prod, 262145, succProd x693505, 262144, 3, [], q693505),
      (x733400.prod, 262145, succProd x733400, 262144, 3, [], q733400)]
      100000 65537 65536 3 [] q688943 (succProd x688943) x688943.prod
      (genZ 65537 q688943 (succProd x688943) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d688943 : ∀ X, Inv P X 65537 65536 3 [] q688943 (succProd x688943) x688943.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d693505
      · exact d733400) _ _ _ _ _ _ _ _ (by norm_num) c688943
  have c681430 : search []
      100000 262145 262144 3 [] q681430 (succProd x681430) x681430.prod
      (genZ 262145 q681430 (succProd x681430) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d681430 : ∀ X, Inv P X 262145 262144 3 [] q681430 (succProd x681430) x681430.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c681430
  have c673163 : search []
      100000 513 512 2 [547] q673163 (succProd x673163) x673163.prod
      (genZ 513 q673163 (succProd x673163) 8 1 (2 * 512) []) = true := by
    decide +kernel
  have d673163 : ∀ X, Inv P X 513 512 2 [547] q673163 (succProd x673163) x673163.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c673163
  have c655135 : search []
      100000 524289 524288 3 [] q655135 (succProd x655135) x655135.prod
      (genZ 524289 q655135 (succProd x655135) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d655135 : ∀ X, Inv P X 524289 524288 3 [] q655135 (succProd x655135) x655135.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c655135
  have c652075 : search [(x655135.prod, 524289, succProd x655135, 524288, 3, [], q655135)]
      100000 131073 131072 3 [] q652075 (succProd x652075) x652075.prod
      (genZ 131073 q652075 (succProd x652075) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d652075 : ∀ X, Inv P X 131073 131072 3 [] q652075 (succProd x652075) x652075.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d655135) _ _ _ _ _ _ _ _ (by norm_num) c652075
  have c651689 : search [(x652075.prod, 131073, succProd x652075, 131072, 3, [], q652075),
      (x673163.prod, 513, succProd x673163, 512, 2, [547], q673163),
      (x681430.prod, 262145, succProd x681430, 262144, 3, [], q681430),
      (x688943.prod, 65537, succProd x688943, 65536, 3, [], q688943),
      (x754359.prod, 1025, succProd x754359, 1024, 2, [], q754359)]
      100000 65 64 1 [137, 547] q651689 (succProd x651689) x651689.prod
      (genZ 65 q651689 (succProd x651689) 8 1 (2 * 64) []) = true := by
    decide +kernel
  have d651689 : ∀ X, Inv P X 65 64 1 [137, 547] q651689 (succProd x651689) x651689.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d652075
      · exact d673163
      · exact d681430
      · exact d688943
      · exact d754359) _ _ _ _ _ _ _ _ (by norm_num) c651689
  have c643490 : search []
      100000 4097 4096 2 [] q643490 (succProd x643490) x643490.prod
      (genZ 4097 q643490 (succProd x643490) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d643490 : ∀ X, Inv P X 4097 4096 2 [] q643490 (succProd x643490) x643490.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c643490
  have c634190 : search []
      100000 16385 16384 2 [] q634190 (succProd x634190) x634190.prod
      (genZ 16385 q634190 (succProd x634190) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d634190 : ∀ X, Inv P X 16385 16384 2 [] q634190 (succProd x634190) x634190.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c634190
  have c610928 : search []
      100000 131073 131072 3 [] q610928 (succProd x610928) x610928.prod
      (genZ 131073 q610928 (succProd x610928) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d610928 : ∀ X, Inv P X 131073 131072 3 [] q610928 (succProd x610928) x610928.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c610928
  have c610883 : search [(x610928.prod, 131073, succProd x610928, 131072, 3, [], q610928)]
      100000 16385 16384 2 [] q610883 (succProd x610883) x610883.prod
      (genZ 16385 q610883 (succProd x610883) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d610883 : ∀ X, Inv P X 16385 16384 2 [] q610883 (succProd x610883) x610883.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d610928) _ _ _ _ _ _ _ _ (by norm_num) c610883
  have c600743 : search []
      100000 131073 131072 3 [] q600743 (succProd x600743) x600743.prod
      (genZ 131073 q600743 (succProd x600743) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d600743 : ∀ X, Inv P X 131073 131072 3 [] q600743 (succProd x600743) x600743.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c600743
  have c599936 : search [(x600743.prod, 131073, succProd x600743, 131072, 3, [], q600743),
      (x610883.prod, 16385, succProd x610883, 16384, 2, [], q610883),
      (x634190.prod, 16385, succProd x634190, 16384, 2, [], q634190),
      (x643490.prod, 4097, succProd x643490, 4096, 2, [], q643490)]
      100000 65 64 1 [137, 547] q599936 (succProd x599936) x599936.prod
      (genZ 65 q599936 (succProd x599936) 8 1 (2 * 64) []) = true := by
    decide +kernel
  have d599936 : ∀ X, Inv P X 65 64 1 [137, 547] q599936 (succProd x599936) x599936.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d600743
      · exact d610883
      · exact d634190
      · exact d643490) _ _ _ _ _ _ _ _ (by norm_num) c599936
  have c580172 : search []
      100000 16777217 16777216 4 [] q580172 (succProd x580172) x580172.prod
      (genZ 16777217 q580172 (succProd x580172) 8 1 (2 * 16777216) []) = true := by
    decide +kernel
  have d580172 : ∀ X, Inv P X 16777217 16777216 4 [] q580172 (succProd x580172) x580172.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c580172
  have c577585 : search [(x580172.prod, 16777217, succProd x580172, 16777216, 4, [], q580172)]
      100000 4097 4096 2 [] q577585 (succProd x577585) x577585.prod
      (genZ 4097 q577585 (succProd x577585) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d577585 : ∀ X, Inv P X 4097 4096 2 [] q577585 (succProd x577585) x577585.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d580172) _ _ _ _ _ _ _ _ (by norm_num) c577585
  have c576585 : search [(x577585.prod, 4097, succProd x577585, 4096, 2, [], q577585)]
      100000 1025 1024 2 [] q576585 (succProd x576585) x576585.prod
      (genZ 1025 q576585 (succProd x576585) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d576585 : ∀ X, Inv P X 1025 1024 2 [] q576585 (succProd x576585) x576585.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d577585) _ _ _ _ _ _ _ _ (by norm_num) c576585
  have c566906 : search []
      100000 32769 32768 3 [] q566906 (succProd x566906) x566906.prod
      (genZ 32769 q566906 (succProd x566906) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d566906 : ∀ X, Inv P X 32769 32768 3 [] q566906 (succProd x566906) x566906.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c566906
  have c551839 : search []
      100000 513 512 2 [547] q551839 (succProd x551839) x551839.prod
      (genZ 513 q551839 (succProd x551839) 8 1 (2 * 512) []) = true := by
    decide +kernel
  have d551839 : ∀ X, Inv P X 513 512 2 [547] q551839 (succProd x551839) x551839.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c551839
  have c551830 : search [(x551839.prod, 513, succProd x551839, 512, 2, [547], q551839),
      (x566906.prod, 32769, succProd x566906, 32768, 3, [], q566906),
      (x576585.prod, 1025, succProd x576585, 1024, 2, [], q576585)]
      100000 65 64 1 [137, 547] q551830 (succProd x551830) x551830.prod
      (genZ 65 q551830 (succProd x551830) 8 1 (2 * 64) []) = true := by
    decide +kernel
  have d551830 : ∀ X, Inv P X 65 64 1 [137, 547] q551830 (succProd x551830) x551830.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d551839
      · exact d566906
      · exact d576585) _ _ _ _ _ _ _ _ (by norm_num) c551830
  have c540181 : search []
      100000 1048577 1048576 3 [] q540181 (succProd x540181) x540181.prod
      (genZ 1048577 q540181 (succProd x540181) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d540181 : ∀ X, Inv P X 1048577 1048576 3 [] q540181 (succProd x540181) x540181.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c540181
  have c539313 : search [(x540181.prod, 1048577, succProd x540181, 1048576, 3, [], q540181),
      (x551830.prod, 65, succProd x551830, 64, 1, [137, 547], q551830),
      (x599936.prod, 65, succProd x599936, 64, 1, [137, 547], q599936),
      (x651689.prod, 65, succProd x651689, 64, 1, [137, 547], q651689),
      (x959888.prod, 65, succProd x959888, 64, 1, [137, 547], q959888)]
      100000 33 32 1 [137, 547] q539313 (succProd x539313) x539313.prod
      (genZ 33 q539313 (succProd x539313) 8 1 (2 * 32) []) = true := by
    decide +kernel
  have d539313 : ∀ X, Inv P X 33 32 1 [137, 547] q539313 (succProd x539313) x539313.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d540181
      · exact d551830
      · exact d599936
      · exact d651689
      · exact d959888) _ _ _ _ _ _ _ _ (by norm_num) c539313
  have c523347 : search []
      100000 65 64 1 [137, 547] q523347 (succProd x523347) x523347.prod
      (genZ 65 q523347 (succProd x523347) 8 1 (2 * 64) []) = true := by
    decide +kernel
  have d523347 : ∀ X, Inv P X 65 64 1 [137, 547] q523347 (succProd x523347) x523347.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c523347
  have c522209 : search [(x523347.prod, 65, succProd x523347, 64, 1, [137, 547], q523347)]
      100000 33 32 1 [137, 547] q522209 (succProd x522209) x522209.prod
      (genZ 33 q522209 (succProd x522209) 8 1 (2 * 32) []) = true := by
    decide +kernel
  have d522209 : ∀ X, Inv P X 33 32 1 [137, 547] q522209 (succProd x522209) x522209.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d523347) _ _ _ _ _ _ _ _ (by norm_num) c522209
  have c505148 : search []
      100000 65537 65536 3 [] q505148 (succProd x505148) x505148.prod
      (genZ 65537 q505148 (succProd x505148) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d505148 : ∀ X, Inv P X 65537 65536 3 [] q505148 (succProd x505148) x505148.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c505148
  have c486413 : search []
      100000 8193 8192 2 [] q486413 (succProd x486413) x486413.prod
      (genZ 8193 q486413 (succProd x486413) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d486413 : ∀ X, Inv P X 8193 8192 2 [] q486413 (succProd x486413) x486413.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c486413
  have c465630 : search []
      100000 262145 262144 3 [] q465630 (succProd x465630) x465630.prod
      (genZ 262145 q465630 (succProd x465630) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d465630 : ∀ X, Inv P X 262145 262144 3 [] q465630 (succProd x465630) x465630.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c465630
  have c465614 : search [(x465630.prod, 262145, succProd x465630, 262144, 3, [], q465630)]
      100000 16385 16384 2 [] q465614 (succProd x465614) x465614.prod
      (genZ 16385 q465614 (succProd x465614) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d465614 : ∀ X, Inv P X 16385 16384 2 [] q465614 (succProd x465614) x465614.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d465630) _ _ _ _ _ _ _ _ (by norm_num) c465614
  have c451887 : search []
      100000 262145 262144 3 [] q451887 (succProd x451887) x451887.prod
      (genZ 262145 q451887 (succProd x451887) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d451887 : ∀ X, Inv P X 262145 262144 3 [] q451887 (succProd x451887) x451887.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c451887
  have c438293 : search [(x451887.prod, 262145, succProd x451887, 262144, 3, [], q451887)]
      100000 131073 131072 3 [] q438293 (succProd x438293) x438293.prod
      (genZ 131073 q438293 (succProd x438293) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d438293 : ∀ X, Inv P X 131073 131072 3 [] q438293 (succProd x438293) x438293.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d451887) _ _ _ _ _ _ _ _ (by norm_num) c438293
  have c426852 : search []
      100000 16777217 16777216 4 [] q426852 (succProd x426852) x426852.prod
      (genZ 16777217 q426852 (succProd x426852) 8 1 (2 * 16777216) []) = true := by
    decide +kernel
  have d426852 : ∀ X, Inv P X 16777217 16777216 4 [] q426852 (succProd x426852) x426852.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c426852
  have c414174 : search []
      100000 1048577 1048576 3 [] q414174 (succProd x414174) x414174.prod
      (genZ 1048577 q414174 (succProd x414174) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d414174 : ∀ X, Inv P X 1048577 1048576 3 [] q414174 (succProd x414174) x414174.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c414174
  have c406368 : search []
      100000 16777217 16777216 4 [] q406368 (succProd x406368) x406368.prod
      (genZ 16777217 q406368 (succProd x406368) 8 1 (2 * 16777216) []) = true := by
    decide +kernel
  have d406368 : ∀ X, Inv P X 16777217 16777216 4 [] q406368 (succProd x406368) x406368.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c406368
  have c394161 : search [(x406368.prod, 16777217, succProd x406368, 16777216, 4, [], q406368)]
      100000 8388609 8388608 4 [] q394161 (succProd x394161) x394161.prod
      (genZ 8388609 q394161 (succProd x394161) 8 1 (2 * 8388608) []) = true := by
    decide +kernel
  have d394161 : ∀ X, Inv P X 8388609 8388608 4 [] q394161 (succProd x394161) x394161.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d406368) _ _ _ _ _ _ _ _ (by norm_num) c394161
  have c382158 : search []
      100000 16777217 16777216 4 [] q382158 (succProd x382158) x382158.prod
      (genZ 16777217 q382158 (succProd x382158) 8 1 (2 * 16777216) []) = true := by
    decide +kernel
  have d382158 : ∀ X, Inv P X 16777217 16777216 4 [] q382158 (succProd x382158) x382158.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c382158
  have c373729 : search [(x382158.prod, 16777217, succProd x382158, 16777216, 4, [], q382158)]
      100000 4194305 4194304 3 [] q373729 (succProd x373729) x373729.prod
      (genZ 4194305 q373729 (succProd x373729) 8 1 (2 * 4194304) []) = true := by
    decide +kernel
  have d373729 : ∀ X, Inv P X 4194305 4194304 3 [] q373729 (succProd x373729) x373729.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d382158) _ _ _ _ _ _ _ _ (by norm_num) c373729
  have c370845 : search [(x373729.prod, 4194305, succProd x373729, 4194304, 3, [], q373729),
      (x394161.prod, 8388609, succProd x394161, 8388608, 4, [], q394161),
      (x414174.prod, 1048577, succProd x414174, 1048576, 3, [], q414174),
      (x426852.prod, 16777217, succProd x426852, 16777216, 4, [], q426852)]
      100000 262145 262144 3 [] q370845 (succProd x370845) x370845.prod
      (genZ 262145 q370845 (succProd x370845) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d370845 : ∀ X, Inv P X 262145 262144 3 [] q370845 (succProd x370845) x370845.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d373729
      · exact d394161
      · exact d414174
      · exact d426852) _ _ _ _ _ _ _ _ (by norm_num) c370845
  have c370018 : search [(x370845.prod, 262145, succProd x370845, 262144, 3, [], q370845),
      (x438293.prod, 131073, succProd x438293, 131072, 3, [], q438293),
      (x465614.prod, 16385, succProd x465614, 16384, 2, [], q465614),
      (x486413.prod, 8193, succProd x486413, 8192, 2, [], q486413)]
      100000 1025 1024 2 [] q370018 (succProd x370018) x370018.prod
      (genZ 1025 q370018 (succProd x370018) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d370018 : ∀ X, Inv P X 1025 1024 2 [] q370018 (succProd x370018) x370018.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d370845
      · exact d438293
      · exact d465614
      · exact d486413) _ _ _ _ _ _ _ _ (by norm_num) c370018
  have c343140 : search []
      100000 262145 262144 3 [] q343140 (succProd x343140) x343140.prod
      (genZ 262145 q343140 (succProd x343140) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d343140 : ∀ X, Inv P X 262145 262144 3 [] q343140 (succProd x343140) x343140.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c343140
  have c337920 : search [(x343140.prod, 262145, succProd x343140, 262144, 3, [], q343140)]
      100000 131073 131072 3 [] q337920 (succProd x337920) x337920.prod
      (genZ 131073 q337920 (succProd x337920) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d337920 : ∀ X, Inv P X 131073 131072 3 [] q337920 (succProd x337920) x337920.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d343140) _ _ _ _ _ _ _ _ (by norm_num) c337920
  have c330305 : search [(x337920.prod, 131073, succProd x337920, 131072, 3, [], q337920)]
      100000 65537 65536 3 [] q330305 (succProd x330305) x330305.prod
      (genZ 65537 q330305 (succProd x330305) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d330305 : ∀ X, Inv P X 65537 65536 3 [] q330305 (succProd x330305) x330305.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d337920) _ _ _ _ _ _ _ _ (by norm_num) c330305
  have c330284 : search [(x330305.prod, 65537, succProd x330305, 65536, 3, [], q330305)]
      100000 1025 1024 2 [] q330284 (succProd x330284) x330284.prod
      (genZ 1025 q330284 (succProd x330284) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d330284 : ∀ X, Inv P X 1025 1024 2 [] q330284 (succProd x330284) x330284.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d330305) _ _ _ _ _ _ _ _ (by norm_num) c330284
  have c318576 : search []
      100000 131073 131072 3 [] q318576 (succProd x318576) x318576.prod
      (genZ 131073 q318576 (succProd x318576) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d318576 : ∀ X, Inv P X 131073 131072 3 [] q318576 (succProd x318576) x318576.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c318576
  have c315460 : search [(x318576.prod, 131073, succProd x318576, 131072, 3, [], q318576)]
      100000 8193 8192 2 [] q315460 (succProd x315460) x315460.prod
      (genZ 8193 q315460 (succProd x315460) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d315460 : ∀ X, Inv P X 8193 8192 2 [] q315460 (succProd x315460) x315460.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d318576) _ _ _ _ _ _ _ _ (by norm_num) c315460
  have c297264 : search []
      100000 524289 524288 3 [] q297264 (succProd x297264) x297264.prod
      (genZ 524289 q297264 (succProd x297264) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d297264 : ∀ X, Inv P X 524289 524288 3 [] q297264 (succProd x297264) x297264.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c297264
  have c297247 : search [(x297264.prod, 524289, succProd x297264, 524288, 3, [], q297264)]
      100000 16385 16384 2 [] q297247 (succProd x297247) x297247.prod
      (genZ 16385 q297247 (succProd x297247) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d297247 : ∀ X, Inv P X 16385 16384 2 [] q297247 (succProd x297247) x297247.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d297264) _ _ _ _ _ _ _ _ (by norm_num) c297247
  have c283973 : search []
      100000 65537 65536 3 [] q283973 (succProd x283973) x283973.prod
      (genZ 65537 q283973 (succProd x283973) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d283973 : ∀ X, Inv P X 65537 65536 3 [] q283973 (succProd x283973) x283973.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c283973
  have c282443 : search [(x283973.prod, 65537, succProd x283973, 65536, 3, [], q283973),
      (x297247.prod, 16385, succProd x297247, 16384, 2, [], q297247),
      (x315460.prod, 8193, succProd x315460, 8192, 2, [], q315460),
      (x330284.prod, 1025, succProd x330284, 1024, 2, [], q330284),
      (x370018.prod, 1025, succProd x370018, 1024, 2, [], q370018)]
      100000 257 256 2 [547] q282443 (succProd x282443) x282443.prod
      (genZ 257 q282443 (succProd x282443) 8 1 (2 * 256) []) = true := by
    decide +kernel
  have d282443 : ∀ X, Inv P X 257 256 2 [547] q282443 (succProd x282443) x282443.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d283973
      · exact d297247
      · exact d315460
      · exact d330284
      · exact d370018) _ _ _ _ _ _ _ _ (by norm_num) c282443
  have c275183 : search [(x282443.prod, 257, succProd x282443, 256, 2, [547], q282443)]
      100000 129 128 2 [137, 547] q275183 (succProd x275183) x275183.prod
      (genZ 129 q275183 (succProd x275183) 8 1 (2 * 128) []) = true := by
    decide +kernel
  have d275183 : ∀ X, Inv P X 129 128 2 [137, 547] q275183 (succProd x275183) x275183.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d282443) _ _ _ _ _ _ _ _ (by norm_num) c275183
  have c275093 : search [(x275183.prod, 129, succProd x275183, 128, 2, [137, 547], q275183),
      (x505148.prod, 65537, succProd x505148, 65536, 3, [], q505148)]
      100000 65 64 1 [137, 547] q275093 (succProd x275093) x275093.prod
      (genZ 65 q275093 (succProd x275093) 8 1 (2 * 64) []) = true := by
    decide +kernel
  have d275093 : ∀ X, Inv P X 65 64 1 [137, 547] q275093 (succProd x275093) x275093.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d275183
      · exact d505148) _ _ _ _ _ _ _ _ (by norm_num) c275093
  have c265269 : search []
      100000 4097 4096 2 [] q265269 (succProd x265269) x265269.prod
      (genZ 4097 q265269 (succProd x265269) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d265269 : ∀ X, Inv P X 4097 4096 2 [] q265269 (succProd x265269) x265269.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c265269
  have c257728 : search [(x265269.prod, 4097, succProd x265269, 4096, 2, [], q265269)]
      100000 2049 2048 2 [] q257728 (succProd x257728) x257728.prod
      (genZ 2049 q257728 (succProd x257728) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d257728 : ∀ X, Inv P X 2049 2048 2 [] q257728 (succProd x257728) x257728.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d265269) _ _ _ _ _ _ _ _ (by norm_num) c257728
  have c248376 : search []
      100000 2049 2048 2 [] q248376 (succProd x248376) x248376.prod
      (genZ 2049 q248376 (succProd x248376) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d248376 : ∀ X, Inv P X 2049 2048 2 [] q248376 (succProd x248376) x248376.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c248376
  have c236041 : search []
      100000 524289 524288 3 [] q236041 (succProd x236041) x236041.prod
      (genZ 524289 q236041 (succProd x236041) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d236041 : ∀ X, Inv P X 524289 524288 3 [] q236041 (succProd x236041) x236041.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c236041
  have c229719 : search [(x236041.prod, 524289, succProd x236041, 524288, 3, [], q236041)]
      100000 131073 131072 3 [] q229719 (succProd x229719) x229719.prod
      (genZ 131073 q229719 (succProd x229719) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d229719 : ∀ X, Inv P X 131073 131072 3 [] q229719 (succProd x229719) x229719.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d236041) _ _ _ _ _ _ _ _ (by norm_num) c229719
  have c207660 : search []
      100000 1025 1024 2 [] q207660 (succProd x207660) x207660.prod
      (genZ 1025 q207660 (succProd x207660) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d207660 : ∀ X, Inv P X 1025 1024 2 [] q207660 (succProd x207660) x207660.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c207660
  have c200058 : search []
      100000 2049 2048 2 [] q200058 (succProd x200058) x200058.prod
      (genZ 2049 q200058 (succProd x200058) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d200058 : ∀ X, Inv P X 2049 2048 2 [] q200058 (succProd x200058) x200058.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c200058
  have c185387 : search []
      100000 16385 16384 2 [] q185387 (succProd x185387) x185387.prod
      (genZ 16385 q185387 (succProd x185387) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d185387 : ∀ X, Inv P X 16385 16384 2 [] q185387 (succProd x185387) x185387.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c185387
  have c179323 : search [(x185387.prod, 16385, succProd x185387, 16384, 2, [], q185387)]
      100000 4097 4096 2 [] q179323 (succProd x179323) x179323.prod
      (genZ 4097 q179323 (succProd x179323) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d179323 : ∀ X, Inv P X 4097 4096 2 [] q179323 (succProd x179323) x179323.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d185387) _ _ _ _ _ _ _ _ (by norm_num) c179323
  have c173945 : search [(x179323.prod, 4097, succProd x179323, 4096, 2, [], q179323),
      (x200058.prod, 2049, succProd x200058, 2048, 2, [], q200058),
      (x207660.prod, 1025, succProd x207660, 1024, 2, [], q207660)]
      100000 257 256 2 [547] q173945 (succProd x173945) x173945.prod
      (genZ 257 q173945 (succProd x173945) 8 1 (2 * 256) []) = true := by
    decide +kernel
  have d173945 : ∀ X, Inv P X 257 256 2 [547] q173945 (succProd x173945) x173945.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d179323
      · exact d200058
      · exact d207660) _ _ _ _ _ _ _ _ (by norm_num) c173945
  have c159605 : search []
      100000 2049 2048 2 [] q159605 (succProd x159605) x159605.prod
      (genZ 2049 q159605 (succProd x159605) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d159605 : ∀ X, Inv P X 2049 2048 2 [] q159605 (succProd x159605) x159605.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c159605
  have c152275 : search []
      100000 8193 8192 2 [] q152275 (succProd x152275) x152275.prod
      (genZ 8193 q152275 (succProd x152275) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d152275 : ∀ X, Inv P X 8193 8192 2 [] q152275 (succProd x152275) x152275.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c152275
  have c143219 : search []
      100000 8193 8192 2 [] q143219 (succProd x143219) x143219.prod
      (genZ 8193 q143219 (succProd x143219) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d143219 : ∀ X, Inv P X 8193 8192 2 [] q143219 (succProd x143219) x143219.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c143219
  have c132649 : search []
      100000 8193 8192 2 [] q132649 (succProd x132649) x132649.prod
      (genZ 8193 q132649 (succProd x132649) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d132649 : ∀ X, Inv P X 8193 8192 2 [] q132649 (succProd x132649) x132649.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c132649
  have c122343 : search []
      100000 262145 262144 3 [] q122343 (succProd x122343) x122343.prod
      (genZ 262145 q122343 (succProd x122343) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d122343 : ∀ X, Inv P X 262145 262144 3 [] q122343 (succProd x122343) x122343.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c122343
  have c112365 : search [(x122343.prod, 262145, succProd x122343, 262144, 3, [], q122343),
      (x132649.prod, 8193, succProd x132649, 8192, 2, [], q132649)]
      100000 4097 4096 2 [] q112365 (succProd x112365) x112365.prod
      (genZ 4097 q112365 (succProd x112365) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d112365 : ∀ X, Inv P X 4097 4096 2 [] q112365 (succProd x112365) x112365.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d122343
      · exact d132649) _ _ _ _ _ _ _ _ (by norm_num) c112365
  have c104256 : search []
      100000 65537 65536 3 [] q104256 (succProd x104256) x104256.prod
      (genZ 65537 q104256 (succProd x104256) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d104256 : ∀ X, Inv P X 65537 65536 3 [] q104256 (succProd x104256) x104256.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c104256
  have c99845 : search [(x104256.prod, 65537, succProd x104256, 65536, 3, [], q104256),
      (x112365.prod, 4097, succProd x112365, 4096, 2, [], q112365),
      (x143219.prod, 8193, succProd x143219, 8192, 2, [], q143219),
      (x152275.prod, 8193, succProd x152275, 8192, 2, [], q152275),
      (x159605.prod, 2049, succProd x159605, 2048, 2, [], q159605)]
      100000 1025 1024 2 [] q99845 (succProd x99845) x99845.prod
      (genZ 1025 q99845 (succProd x99845) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d99845 : ∀ X, Inv P X 1025 1024 2 [] q99845 (succProd x99845) x99845.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d104256
      · exact d112365
      · exact d143219
      · exact d152275
      · exact d159605) _ _ _ _ _ _ _ _ (by norm_num) c99845
  have c87657 : search []
      100000 131073 131072 3 [] q87657 (succProd x87657) x87657.prod
      (genZ 131073 q87657 (succProd x87657) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d87657 : ∀ X, Inv P X 131073 131072 3 [] q87657 (succProd x87657) x87657.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c87657
  have c78898 : search []
      100000 32769 32768 3 [] q78898 (succProd x78898) x78898.prod
      (genZ 32769 q78898 (succProd x78898) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d78898 : ∀ X, Inv P X 32769 32768 3 [] q78898 (succProd x78898) x78898.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c78898
  have c68765 : search []
      100000 131073 131072 3 [] q68765 (succProd x68765) x68765.prod
      (genZ 131073 q68765 (succProd x68765) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d68765 : ∀ X, Inv P X 131073 131072 3 [] q68765 (succProd x68765) x68765.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c68765
  have c65716 : search [(x68765.prod, 131073, succProd x68765, 131072, 3, [], q68765)]
      100000 32769 32768 3 [] q65716 (succProd x65716) x65716.prod
      (genZ 32769 q65716 (succProd x65716) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d65716 : ∀ X, Inv P X 32769 32768 3 [] q65716 (succProd x65716) x65716.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d68765) _ _ _ _ _ _ _ _ (by norm_num) c65716
  have c60404 : search [(x65716.prod, 32769, succProd x65716, 32768, 3, [], q65716),
      (x78898.prod, 32769, succProd x78898, 32768, 3, [], q78898),
      (x87657.prod, 131073, succProd x87657, 131072, 3, [], q87657)]
      100000 257 256 2 [547] q60404 (succProd x60404) x60404.prod
      (genZ 257 q60404 (succProd x60404) 8 1 (2 * 256) []) = true := by
    decide +kernel
  have d60404 : ∀ X, Inv P X 257 256 2 [547] q60404 (succProd x60404) x60404.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d65716
      · exact d78898
      · exact d87657) _ _ _ _ _ _ _ _ (by norm_num) c60404
  have c38644 : search []
      100000 65537 65536 3 [] q38644 (succProd x38644) x38644.prod
      (genZ 65537 q38644 (succProd x38644) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d38644 : ∀ X, Inv P X 65537 65536 3 [] q38644 (succProd x38644) x38644.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c38644
  have c34751 : search [(x38644.prod, 65537, succProd x38644, 65536, 3, [], q38644)]
      100000 1025 1024 2 [] q34751 (succProd x34751) x34751.prod
      (genZ 1025 q34751 (succProd x34751) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d34751 : ∀ X, Inv P X 1025 1024 2 [] q34751 (succProd x34751) x34751.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d38644) _ _ _ _ _ _ _ _ (by norm_num) c34751
  have c27801 : search []
      100000 4097 4096 2 [] q27801 (succProd x27801) x27801.prod
      (genZ 4097 q27801 (succProd x27801) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d27801 : ∀ X, Inv P X 4097 4096 2 [] q27801 (succProd x27801) x27801.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c27801
  have c21324 : search [(x27801.prod, 4097, succProd x27801, 4096, 2, [], q27801),
      (x34751.prod, 1025, succProd x34751, 1024, 2, [], q34751)]
      100000 513 512 2 [547] q21324 (succProd x21324) x21324.prod
      (genZ 513 q21324 (succProd x21324) 8 1 (2 * 512) []) = true := by
    decide +kernel
  have d21324 : ∀ X, Inv P X 513 512 2 [547] q21324 (succProd x21324) x21324.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d27801
      · exact d34751) _ _ _ _ _ _ _ _ (by norm_num) c21324
  have c21307 : search [(x21324.prod, 513, succProd x21324, 512, 2, [547], q21324),
      (x60404.prod, 257, succProd x60404, 256, 2, [547], q60404),
      (x99845.prod, 1025, succProd x99845, 1024, 2, [], q99845),
      (x173945.prod, 257, succProd x173945, 256, 2, [547], q173945),
      (x229719.prod, 131073, succProd x229719, 131072, 3, [], q229719),
      (x248376.prod, 2049, succProd x248376, 2048, 2, [], q248376),
      (x257728.prod, 2049, succProd x257728, 2048, 2, [], q257728),
      (x275093.prod, 65, succProd x275093, 64, 1, [137, 547], q275093)]
      100000 33 32 1 [137, 547] q21307 (succProd x21307) x21307.prod
      (genZ 33 q21307 (succProd x21307) 8 1 (2 * 32) []) = true := by
    decide +kernel
  have d21307 : ∀ X, Inv P X 33 32 1 [137, 547] q21307 (succProd x21307) x21307.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d21324
      · exact d60404
      · exact d99845
      · exact d173945
      · exact d229719
      · exact d248376
      · exact d257728
      · exact d275093) _ _ _ _ _ _ _ _ (by norm_num) c21307
  have c1980 : search []
      100000 131073 131072 3 [] q1980 (succProd x1980) x1980.prod
      (genZ 131073 q1980 (succProd x1980) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d1980 : ∀ X, Inv P X 131073 131072 3 [] q1980 (succProd x1980) x1980.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c1980
  have c1964 : search [(x1980.prod, 131073, succProd x1980, 131072, 3, [], q1980)]
      100000 8193 8192 2 [] q1964 (succProd x1964) x1964.prod
      (genZ 8193 q1964 (succProd x1964) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d1964 : ∀ X, Inv P X 8193 8192 2 [] q1964 (succProd x1964) x1964.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1980) _ _ _ _ _ _ _ _ (by norm_num) c1964
  have c524 : search [(x1964.prod, 8193, succProd x1964, 8192, 2, [], q1964)]
      100000 4097 4096 2 [] q524 (succProd x524) x524.prod
      (genZ 4097 q524 (succProd x524) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d524 : ∀ X, Inv P X 4097 4096 2 [] q524 (succProd x524) x524.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d1964) _ _ _ _ _ _ _ _ (by norm_num) c524
  have c4 : search [(x524.prod, 4097, succProd x524, 4096, 2, [], q524),
      (x21307.prod, 33, succProd x21307, 32, 1, [137, 547], q21307),
      (x522209.prod, 33, succProd x522209, 32, 1, [137, 547], q522209),
      (x539313.prod, 33, succProd x539313, 32, 1, [137, 547], q539313),
      (x1662629.prod, 33, succProd x1662629, 32, 1, [137, 547], q1662629)]
      100000 9 8 1 [17, 23, 137, 547] q4 (succProd x4) x4.prod
      (genZ 9 q4 (succProd x4) 8 1 (2 * 8) []) = true := by
    decide +kernel
  have d4 : ∀ X, Inv P X 9 8 1 [17, 23, 137, 547] q4 (succProd x4) x4.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d524
      · exact d21307
      · exact d522209
      · exact d539313
      · exact d1662629) _ _ _ _ _ _ _ _ (by norm_num) c4
  have c0 : search [(x4.prod, 9, succProd x4, 8, 1, [17, 23, 137, 547], q4)]
      100000 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod
      (genZ 3 (mkOQ x0) (succProd x0) 8 1 (2 * 2 ^ Nat.log2 3) []) = true := by
    decide +kernel
  have d0 : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d4) _ _ _ _ _ _ _ _ (by norm_num) c0
  exact d0

-- Section 9. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨63, fun n h hS he _ hcls _ _ => ?_⟩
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
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 17 ∣ 2 ^ m + 1 := dvd17 hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h17P := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h137P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 7 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) := by
      have e8 : (3 : ℕ) ^ 7 * 3 = 3 ^ 8 := by norm_num
      rw [e8]
      exact Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p := by ring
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
  have e1 : (1 + 3 ^ 7 : ℕ) = 2188 := by norm_num
  have e2 : (3 ^ 7 : ℕ) = 2187 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      hz := h3P
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
      hc17 := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num) (by norm_num))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e7_even_c2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Erdos1052_z3_e7_even_c2.step_proof
