import A24
import A24Branch

/-! Finite exact-rational search for the normalized 73, a=24 branch.
No machine-word arithmetic or floating-point arithmetic is used. -/
namespace Erdos1052.Fifth73.Search

abbrev Exponents := List (ℕ × ℕ)

def get (s : Exponents) (p : ℕ) : ℕ := ((s.lookup p).getD 0)

def bump (s : Exponents) (p : ℕ) : Exponents :=
  (p, get s p + 1) :: s.filter (fun x => x.1 != p)

def supplyFrom (s : Exponents) (m : ℕ) : Exponents :=
  (m.primeFactorsList.filter (· != 2)).foldl bump s

structure Data where
  mandatory : List ℕ
  high : ℕ

structure State where
  fixed : Exponents
  supplied : Exponents
  minima : Exponents
  slots : ℕ
  num : ℕ
  den : ℕ
  after : ℕ

def primes101 : List ℕ := [17,37,41,53,61,89,97,101]

def allowedMod (s : State) (y : ℕ) : Bool :=
  y % 5 != 4 || (get s.supplied 5 == 0 && y % 25 == 14)

def admissible (s : State) (p e : ℕ) : Bool :=
  p^e > s.after && !((p == 17 || p == 37) && e == 2) && allowedMod s (p^e)

def firstEven (ok : ℕ → Bool) (fallback lo : ℕ) : ℕ → ℕ
  | 0 => fallback
  | fuel+1 => if ok lo then lo else firstEven ok fallback (lo+2) fuel

theorem firstEven_le {ok : ℕ → Bool} {e fallback : ℕ} (accepted : ok e = true)
    (even : Even e) (safe : fallback ≤ e) (fuel lo : ℕ) (start : lo ≤ e) (step : Even lo) :
    firstEven ok fallback lo fuel ≤ e := by
  induction fuel generalizing lo with
  | zero => exact safe
  | succ fuel ih =>
    rw [firstEven]
    split_ifs with h
    · exact start
    · have distinct : lo ≠ e := fun eq => h (eq ▸ accepted)
      obtain ⟨k,hk⟩ := even
      obtain ⟨l,hl⟩ := step
      exact ih (lo+2) (by omega) ⟨l+1,by omega⟩

def lowerExp (s : State) (p : ℕ) : ℕ :=
  let raw := max 2 (max (get s.minima p) (get s.supplied p))
  let start := raw + raw % 2
  firstEven (admissible s p) start start (s.after.log2+4)

theorem lowerExp_le {s : State} {p e : ℕ} (even : Even e) (positive : 2 ≤ e)
    (floor : get s.minima p ≤ e) (supply : get s.supplied p ≤ e)
    (accepted : admissible s p e = true) : lowerExp s p ≤ e := by
  unfold lowerExp
  obtain ⟨k,hk⟩ := even
  apply firstEven_le accepted ⟨k,hk⟩
  · omega
  · omega
  · exact ⟨(max 2 (max (get s.minima p) (get s.supplied p))+1)/2,by omega⟩

def setExact (s : State) (p e after : ℕ) : State :=
  let y := p^e
  {s with fixed := (p,e)::s.fixed, supplied := supplyFrom s.supplied (y+1),
          slots := s.slots-1, num := s.num*y, den := s.den*(y+1), after := after}

def owed (d : Data) (s : State) : List ℕ :=
  (d.mandatory ++ s.supplied.map Prod.fst).eraseDups.filter (fun p => get s.fixed p == 0)

def largeLeft (d : Data) (s : State) (must : List ℕ) : ℕ :=
  d.high - ((must ++ s.fixed.map Prod.fst).filter (fun p => p > 1000000 && !labels.contains p)).length

def lowerPowers (s : State) (must : List ℕ) (free large : ℕ) : List ℕ :=
  let power := fun p => p ^ lowerExp s p
  let small := primes101.filter (fun p => get s.fixed p == 0 && !must.contains p)
  let candidates := small.map power ++ List.replicate free (max (s.after+1) (102^2))
  must.map power ++ (candidates.mergeSort (· ≤ ·)).take (free-large) ++
    List.replicate large (max (s.after+1) (1000001^2))

def impossibleProduct (s : State) (bounds : List ℕ) : Bool :=
  (bounds.map (·+1)).prod * s.den < bounds.prod * s.num

def optionalSmall (s : State) (must : List ℕ) :=
  ([17,29,37,41,53,61,73,89,97,101] : List ℕ).filter
    (fun p => get s.fixed p == 0 && !must.contains p)

def tailFloor (s : State) := max (s.after+1) (102^2)
def largeFloor (s : State) := max (s.after+1) (1000001^2)
def leastPower (s : State) (p : ℕ) := p^(lowerExp s p)

def insertFloor (y : ℕ) : List ℕ → List ℕ
  | [] => [y]
  | x::xs => if y ≤ x then y::x::xs else x::insertFloor y xs

def pivotFloor (s : State) (must : List ℕ) (free large : ℕ) : ℕ :=
  let count := free-large
  let tail := tailFloor s
  let all := (optionalSmall s must).map (leastPower s) ++ List.replicate free tail
  if count=0 then 1 else max 1 (min tail ((all.foldr insertFloor [])[count-1]?.getD tail))

def ratio (v : ℕ) : ℚ := 1+1/(v:ℚ)

/-- Charge every optional base one baseline contribution and only charge extra
for a listed small base whose permitted contribution exceeds that baseline. -/
def pivotEnvelope (s : State) (must : List ℕ) (free large : ℕ) : ℚ :=
  let b := ratio (pivotFloor s must free large)
  let f := fun p => ratio (leastPower s p)
  (must.map f).prod * (ratio (largeFloor s))^large *
    (b^(free-large) * ((optionalSmall s must).map (fun p => max 1 (f p / b))).prod)

def primesTo (x : ℕ) : List ℕ :=
  (List.range (x+1)).filter (fun p => decide (17 ≤ p ∧ p%4=1 ∧ p.Prime))

theorem primesTo_complete {p x : ℕ} (lower : 17 ≤ p) (res : p%4=1)
    (prime : p.Prime) (upper : p ≤ x) : p ∈ primesTo x := by
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨lower,res,prime⟩⟩

def visit (d : Data) : ℕ → State → List ℕ → Bool
  | 0, _, _ => false
  | fuel+1, s, small =>
    if s.fixed.any (fun (p,e) => get s.supplied p > e) then true else
    let must := owed d s
    if must.length > s.slots || must.any (fun p => p % 4 != 1) then true else
    let free := s.slots - must.length
    let large := largeLeft d s must
    if free < large then true else
    if s.num ≤ s.den || s.slots == 0 then s.num != s.den || s.slots != 0 else
    if (s.num:ℚ)/s.den > pivotEnvelope s must free large then true else
    match small with
    | p::ps =>
      let start := lowerExp s p
      smallBranches start (fun e => allowedMod s (p^e))
        (fun e => visit d fuel (setExact s p e s.after) ps)
        (visit d fuel {s with minima := (p,max start 6)::s.minima} ps)
    | [] =>
      let diff := s.num-s.den
      let lo := max (s.after+1) ((s.den+diff-1)/diff)
      let hi := s.slots*s.num/diff-1
      if lo > hi then true else
      let onlyMust := free == 0 || (free == large && hi < 1000001^2)
      if !onlyMust && hi.sqrt > 30000 then false else
      let bases := if onlyMust then must else primesTo hi.sqrt
      baseBranches bases (get s.fixed) fun p =>
        powerBranches p (lowerExp s p) lo hi (fun e => allowedMod s (p^e))
          (fun e => visit d fuel (setExact s p e (p^e)) [])

def initial (t : Profile) : State :=
  let coords := List.finRange 5
  {fixed := [(3,1),(5,1),(7,1),(13,1),(73,1),(29,2)],
   supplied := [(3,1),(7,1),(37,1),(421,1),(97,1),(257,1),(673,1)],
   minima := coords.map (fun i => (seed i, 2^((profileAt t i).val+1))),
   slots := 16, num := 2*65*73*2^24*841, den := 128*74*(2^24+1)*842, after := 0}

def profileData (t : Profile) : Data :=
  let coords := List.finRange 5
  ⟨coords.flatMap (fun i => row i (profileAt t i)),
    (coords.filter (fun i => profileAt t i == 4)).length⟩

def checkProfile (t : Profile) : Bool := visit (profileData t) 26 (initial t) primes101

def profiles : List Profile := do
  let a ← List.finRange 5
  let b ← List.finRange 5
  let c ← List.finRange 5
  let d ← List.finRange 5
  let e ← List.finRange 5
  return (a,b,c,d,e)

def pendingProfiles := profiles.filter (fun t => !(violatesFive t || exceedsSlots t))

end Erdos1052.Fifth73.Search
