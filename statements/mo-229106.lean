import Mathlib

/-!
# Exact uniform sampling in an integer cross-polytope

Source: https://mathoverflow.net/questions/229106

The ball consists of length-d integer vectors whose sum of absolute values
is at most r. Its elements are in one-to-one correspondence with the ranks
from 0 through count d r - 1. The executable decoder sample returns the
vector and the number of calls to count and pref. The search makes precisely
r.size bisection steps when a nonzero coordinate is requested.

To obtain a uniform rank, draw (count d r - 1).size independent fair bits and
reject the draw when its value is too large. The last bound on powers of two
implies acceptance probability greater than one half. Each count or pref
sums at most d+1 terms. The descending factorial and factorial in binom use
at most d+1 factors each, including when r is much larger than d. This gives
a polynomial-time algorithm in d and the binary length of r.
-/

namespace OMA.S_mo_229106
open Finset

def binom (n k : ℕ) := n.descFactorial k / k.factorial

def count (d r : ℕ) := ∑ k ∈ range (d+1), 2^k * binom d k * binom r k

def pref (d r : ℕ) := ∑ k ∈ range (d+1), 2^(k+1)*binom d k*binom r (k+1)

def locate (f : ℕ → ℕ) (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    let mid := (lo+hi)/2
    if f mid ≤ q then locate f q fuel mid hi else locate f q fuel lo mid

def split (d r q : ℕ) : ℤ × ℕ × ℕ :=
  let z := count d r
  if q < z then (0,q,1) else
    let rem := q-z
    let j := locate (pref d) rem r.size 0 r
    let a := rem-pref d j
    let c := count d j
    if a < c then ((r-j:ℕ), a, r.size+3) else (-((r-j:ℕ):ℤ),a-c,r.size+3)

def encodeStep (d r : ℕ) (x : ℤ) (t : ℕ) : ℕ :=
  if x=0 then t else
    let j := r-x.natAbs
    count d r + pref d j + (if x<0 then count d j else 0) + t

def weight (xs : List ℤ) := (xs.map Int.natAbs).sum

def sample : ℕ → ℕ → ℕ → List ℤ × ℕ
  | 0, _, _ => ([],0)
  | d+1,r,q =>
    let s := split d r q
    let p := sample d (r-s.1.natAbs) s.2.1
    (s.1 :: p.1,s.2.2+p.2)

def rank : ℕ → List ℤ → ℕ
  | _, [] => 0
  | r, x::xs => encodeStep xs.length r x (rank (r-x.natAbs) xs)

theorem main : ∀ d r : ℕ,
    0 < count d r ∧ count d r ≤ (2*r+1)^d ∧
    (count d r ≤ 2^(count d r-1).size ∧ 2^(count d r-1).size < 2*count d r) ∧
    (∀ q : ℕ, (sample d r q).2 ≤ d*(r.size+3)) ∧
    (∀ q : ℕ, q<count d r →
      let xs := (sample d r q).1
      xs.length=d ∧ weight xs≤r ∧ rank r xs=q) ∧
    (∀ xs : List ℤ, xs.length=d → weight xs≤r →
      ∃! q : ℕ, q<count d r ∧ (sample d r q).1=xs) := by
  sorry

end OMA.S_mo_229106
