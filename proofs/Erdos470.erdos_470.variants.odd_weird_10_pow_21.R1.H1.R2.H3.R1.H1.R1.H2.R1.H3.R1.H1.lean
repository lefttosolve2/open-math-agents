import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# The case `p ∈ {29, 31}` with exponent of five equal to one and no factor seven

The prefix `3^a · 5 · p` (free exponents for three and `p`, at least `3^5` when `p = 31`)
is closed by the box certificates of the reduction: exponent splits, prime splits for the
three remaining primes, deficiency jumps, and subset-sum interval certificates once at most
two primes remain. The certificate is found and checked by the kernel.
-/

-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2.R1.H1.lean
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1.Seven

open private Box Box.mk Box.slots Box.next Box.remaining Box.minimum Box.upperNum Box.upperDen
  Box.Matches Box.Closed Slot.mk Slot.prime Slot.exponent Slot.fixed Slot.Fits
  Certificate Certificate.upper Certificate.size Certificate.nondeficient Certificate.bulk
  Certificate.jump Certificate.exponentSplit Certificate.compositeSkip Certificate.primeSplit
  certOk certOk_closes number divisorSum tailNum subsetMask checkBitsRange allSmallCovered
  from OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1

/-- The prefix `3^a · 5 · p` with free exponents for `3` and `p`; three primes remain. -/
private def h3Box (a p : ℕ) : Box :=
  Box.mk [Slot.mk 3 a false, Slot.mk 5 1 true, Slot.mk p 1 false] (p + 2) 3

private def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, a :: as, b :: bs =>
    if a ≤ b then a :: mergeDivisors fuel as (b :: bs)
    else b :: mergeDivisors fuel (a :: as) bs

private def mergeNat (xs ys : List ℕ) : List ℕ := mergeDivisors (xs.length + ys.length) xs ys

/-- Merge a scaled divisor list for each possible exponent of the next prime. -/
private def sortedDivs : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: xs =>
    let tail := sortedDivs xs
    (List.range (e + 1)).foldr (fun i acc => mergeNat (tail.map (p ^ i * ·)) acc) []

/-- The first nine divisors provide the initial subset sums. The other divisors
extend the covered interval by overlapping it with its translates. -/
private def intervalCertificate (b : Box) : Option Certificate :=
  let coordinates := Box.minimum b
  let m := number coordinates
  let sum := divisorSum coordinates
  let deficiency := 2 * m - sum
  let remaining := Box.remaining b
  if remaining = 2 ∧ deficiency * Box.next b < 2 * m then none
  else
    let total := sum - m
    let seed := ((List.range' 1 60).filter fun d => m % d == 0).take 9
    let bits := subsetMask seed
    [8, 12, 23, 27, 36].findSome? fun c =>
      if 2 * m * remaining * c ≤ deficiency * (total - 2 * c) ∧ 2 * c ≤ seed.sum then
        if checkBitsRange bits c (seed.sum - c) &&
            allSmallCovered seed 9 c (Nat.gcd (2 * m) sum) then
          some (Certificate.bulk (sortedDivs coordinates).dropLast 9 c)
        else none
      else none

/-- As in the sibling step, except that the subset-sum certificate is only tried
once at most two primes remain (the bulk check needs that). -/
private def searchCertificate : ℕ → Box → Option Certificate
  | 0, _ => none
  | fuel + 1, b =>
    let slots := Box.slots b
    let next := Box.next b
    let remaining := Box.remaining b
    let m := number (Box.minimum b)
    let sum := divisorSum (Box.minimum b)
    if Box.upperNum b ≤ 2 * Box.upperDen b then some Certificate.upper
    else if 10 ^ 21 ≤ m * tailNum next remaining then some Certificate.size
    else if 0 < remaining ∧ 2 * m ≤ sum then some Certificate.nondeficient
    else
      let free := slots.findIdx? fun s => !Slot.fixed s
      let interval := if free.isNone ∧ remaining ≤ 2 then intervalCertificate b else none
      match interval with
      | some cert => some cert
      | none =>
        let stop := 2 * ((sum / (2 * m - sum) + 1) / 2) + 1
        if 2 ≤ remaining ∧ next + 4 < stop then
          Certificate.jump stop 0 [] [] <$> searchCertificate fuel (Box.mk slots stop remaining)
        else
          match free with
          | some i => do
            let s ← slots[i]?
            let fixed := Slot.mk (Slot.prime s) (Slot.exponent s) true
            let larger := Slot.mk (Slot.prime s) (Slot.exponent s + 1) false
            let equalCase ← searchCertificate fuel (Box.mk (slots.set i fixed) next remaining)
            let largerCase ← searchCertificate fuel (Box.mk (slots.set i larger) next remaining)
            pure (Certificate.exponentSplit i equalCase largerCase)
          | none =>
            match remaining with
            | 0 => none
            | r + 1 =>
              let skip := Box.mk slots (next + 2) (r + 1)
              let d := next.minFac
              if d < next then
                Certificate.compositeSkip d <$> searchCertificate fuel skip
              else do
                let takePrime ← searchCertificate fuel
                  (Box.mk (slots ++ [Slot.mk next 1 false]) (next + 2) r)
                let skipPrime ← searchCertificate fuel skip
                pure (Certificate.primeSplit takePrime skipPrime)

private def checkedBox (a p : ℕ) : Bool :=
  let b := h3Box a p
  match searchCertificate 48 b with
  | none => false
  | some cert => certOk cert b

private theorem checkedBox_closed {a p : ℕ} (hpodd : Odd p) (h : checkedBox a p = true) :
    Box.Closed (h3Box a p) := by
  cases hcert : searchCertificate 48 (h3Box a p) with
  | none => simp [checkedBox, hcert] at h
  | some cert =>
    refine certOk_closes (c := cert) (by change 1 < p + 2; omega) ?_ ?_
    · change Odd (p + 2)
      obtain ⟨k, hk⟩ := hpodd
      exact ⟨k + 1, by omega⟩
    · simpa [checkedBox, hcert] using h

open private PrimeCoordinates primeCoordinates primeCoordinates_prime_pos primeCoordinates_odd
  primeCoordinates_pairwise primeCoordinates_prod primeCoordinates_right TailFits tailFits_of_sorted
  from OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1

/-- A checked box with a lower bound `a₀` for the exponent of three rules out a weird `n`. -/
private theorem close_from_box {n p q r s a₀ : ℕ} (hsize : n < 10 ^ 21) (hodd : Odd n)
    (hab : n.Abundant) (hprimitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsort : n.primeFactors.sort = [3, 5, p, q, r, s]) (hfive : n.factorization 5 = 1)
    (ha₀ : a₀ ≤ n.factorization 3) (hchk : checkedBox a₀ p = true) (hnps : ¬ n.Pseudoperfect) :
    False := by
  let a := n.factorization 3
  let ep := n.factorization p
  let xs : List (ℕ × ℕ) := [(3, a), (5, 1), (p, ep)]
  let ys : List (ℕ × ℕ) :=
    [(q, n.factorization q), (r, n.factorization r), (s, n.factorization s)]
  have hcoords : primeCoordinates n = xs ++ ys := by
    simp [primeCoordinates, hsort, hfive, xs, ys, a, ep]
  have hvalid : PrimeCoordinates (xs ++ ys) := by
    rw [← hcoords]
    exact ⟨fun _ h => (primeCoordinates_prime_pos h).1, primeCoordinates_pairwise n⟩
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs ++ ys) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have hm : x ∈ primeCoordinates n := hcoords.symm ▸ hx
    have hp := primeCoordinates_prime_pos hm
    exact ⟨hp.1, primeCoordinates_odd hodd hm, hp.2⟩
  have hp := hlocal (p, ep) (by simp [xs])
  have hfit : List.Forall₂ Slot.Fits (Box.slots (h3Box a₀ p)) xs :=
    .cons ⟨Nat.prime_three, rfl, ha₀, by simp⟩
      (.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨hp.1, rfl, hp.2.2, by simp⟩ .nil))
  have htail : TailFits (p + 2) ys := by
    have hpmin := hp.1.two_le
    refine tailFits_of_sorted (by omega) ?_ (fun y hy => hlocal y (List.mem_append_right xs hy))
      (primeCoordinates_right hvalid).2
    intro y hy
    have hlt : p < y.1 :=
      (List.pairwise_append.mp hvalid.2).2.2 (p, ep) (by simp [xs]) y hy
    obtain ⟨i, hi⟩ := hp.2.1
    obtain ⟨j, hj⟩ := (hlocal y (List.mem_append_right xs hy)).2.1
    omega
  have hm : Box.Matches (h3Box a₀ p) xs ys := ⟨hfit, htail, rfl⟩
  have hn : number (xs ++ ys) = n := by
    rw [← hcoords]
    exact primeCoordinates_prod hab.pos.ne'
  have hw : n.Weird := ⟨hab, hnps⟩
  rw [← hn] at hw hprimitive hsize
  exact checkedBox_closed hp.2.1 hchk xs ys hm hvalid hw hprimitive hsize

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkedBox 3 29 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkedBox 5 31 = true := by decide +kernel

private theorem h1Case :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro n p q r s hsize hodd hab hprimitive _hseven hsort hthree _hthree32 hfive hp29 hp31 hcap
  by_contra hnps
  have hpprime : p.Prime := by
    have hm : p ∈ n.primeFactors.sort := by rw [hsort]; simp
    exact Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).mp hm)
  interval_cases p
  · exact close_from_box hsize hodd hab hprimitive hsort hfive hthree checked29 hnps
  · norm_num at hpprime
  · have h5 : 5 ≤ n.factorization 3 :=
      Nat.le_of_not_lt fun h => absurd (hcap (by omega)) (by norm_num)
    exact close_from_box hsize hodd hab hprimitive hsort hfive h5 checked31 hnps

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1.Seven

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  exact OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1.Seven.h1Case
