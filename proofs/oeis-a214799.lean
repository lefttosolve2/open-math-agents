import OMAStatements.S_oeis_a214799

-- Problem: A214799: Let S be a set of n positive numbers such that all n choose 2 pairwise GCD's are distinct, and let max(S) denote the largest element of S; a(n) is the minimal value of max(S) over all choices for S.
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a214799.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A214799

def incident (u v : ℕ) : Bool :=
  let r := (u + 13 - v) % 13
  r == 0 || r == 1 || r == 3 || r == 9

def encode (u v : ℕ) : ℕ :=
  2 ^ u * 3 ^ (12 - u) * 5 ^ v * 7 ^ (12 - v)

def entries : List ℕ :=
  (List.range 13).flatMap fun u =>
    ((List.range 13).filter (incident u)).map (encode u)

def witness : Finset ℕ := entries.toFinset

/-- Count factors of p, up to the maximum exponent in the construction. -/
def countFactors (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n % p = 0 then 1 + countFactors p k (n / p) else 0

/-- The four exponents recover the extremes of each coordinate.
Select the incident diagonal and return its encodings in increasing order. -/
def recover (g : ℕ) : ℕ × ℕ :=
  let u := countFactors 2 12 g
  let s := 12 - countFactors 3 12 g
  let v := countFactors 5 12 g
  let t := 12 - countFactors 7 12 g
  let (a, b) := if incident u v && incident s t then
    (encode u v, encode s t) else (encode u t, encode s v)
  (min a b, max a b)

def checkPair (a b : ℕ) : Bool :=
  if a < b then decide (recover (Nat.gcd a b) = (a, b)) else true

set_option maxHeartbeats 4000000 in
theorem checked : (entries.all fun a => entries.all (checkPair a)) = true := by
  decide +kernel

theorem recovers {a b : ℕ} (ha : a ∈ witness) (hb : b ∈ witness) (hab : a < b) :
    recover (Nat.gcd a b) = (a, b) := by
  have ma : a ∈ entries := List.mem_toFinset.mp ha
  have mb : b ∈ entries := List.mem_toFinset.mp hb
  have row := List.all_eq_true.mp checked a ma
  have cell := List.all_eq_true.mp row b mb
  simpa [checkPair, hab] using cell

theorem size_eq : witness.card = 52 := by decide +kernel

theorem positive : ∀ x ∈ witness, 0 < x := by decide +kernel

theorem good : OMA.S_oeis_a214799.Good witness := by
  refine ⟨positive, ?_⟩
  intro a ha b hb c hc d hd hab hcd heq
  have hp : (a, b) = (c, d) :=
    (recovers ha hb hab).symm.trans ((congrArg recover heq).trans (recovers hc hd hcd))
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

theorem maximum_spec :
    21 ^ 12 ∈ witness ∧ ∀ x ∈ witness, x ≤ 21 ^ 12 := by decide +kernel

end A214799

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214799.main) := by
  intro claim
  have lower := (claim 52 (by decide)).2
  have bound : 15 * 2 ^ (52 - 3) ≤ (21 ^ 12 : ℕ) :=
    lower ⟨A214799.witness, A214799.size_eq, A214799.good, A214799.maximum_spec⟩
  exact (by decide : ¬ (15 * 2 ^ (52 - 3) ≤ (21 ^ 12 : ℕ))) bound
