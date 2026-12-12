import OMAReductions.R_OeisA242775_conjecture_R1_H2_R1_H1_R1

/-!
# Distinct prime divisors required by a finite cover

If every phase has a divisor and the order of ten modulo the suffix is divisible by
ℓ^(a+1), the cover requires at least ℓ distinct primes. Each has multiplicative order
divisible by ℓ^(a+1), and its ℓ-primary part of q−1 annihilates the ratio of 10^d−3p
to 10^d. The associated arithmetic progressions give a lower bound on the sieve cutoff.
For a safe prime p=2ℓ+1 above 99 this bound is 2ℓ²+1.
For suffix 2593 a negative phase forces the specific 107-digit prime (2221·10^104−1)/3.
-/
-- Credit: @rongou
-- uses note #695120

namespace OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H4_R1
open OeisA242775

/-- A covering system must supply distinct prime divisors along a prime-power progression. -/
def H1 : Prop :=
  ∀ (p B d : ℕ),p.Prime →
    (∀ j<B.factorial,∃q,q.Prime ∧ 7≤q ∧ q≤B ∧ (10^j+3*p ≡ 10^d [MOD q])) →
    ∀ (ell a : ℕ),ell.Prime → ell^(a+1)∣orderOf (10 : ZMod p) →
      (∃ f : Fin ell ↪ ℕ, ∀ t, (t.val=0 → f t=p) ∧
        (f t).Prime ∧ 7≤f t ∧ f t≤B ∧ ell^(a+1)∣orderOf (10 : ZMod (f t)) ∧
        ell^(a+1)∣f t-1 ∧
        ((10 : ZMod (f t))^d-3*(p : ZMod (f t)))^(ordProj[ell] (f t-1)) =
          ((10 : ZMod (f t))^d)^(ordProj[ell] (f t-1))) ∧
        ell^(a+2)+1≤B ∧ (ell≠2 → 2*ell^(a+2)+1≤B)

/-- For the first suffix beyond the certified prime table, a virtual negative phase
survives every sieve below the given 107-digit prime. -/
def H2 : Prop :=
  ∀ B : ℕ,B<(2221*10^104-1)/3 →
    ∃j<B.factorial,∀q : ℕ,q.Prime → 7≤q → q≤B → ¬(10^j+3*2593 ≡ 10^4 [MOD q])

/-- The remaining candidate covers meet every prime-power multiplicity and cutoff bound. -/
def H3 : Prop :=
  ∀ (p B : ℕ),p.Prime → 2593≤p → 1000000<B → p≤B → (p=2593 → (2221*10^104-1)/3≤B) →
    let d := max 1 (Nat.digits 10 p).length
    (∀ j≤d,∃q : ℕ,q.Prime ∧ 7≤q ∧ q≤B ∧ (10^j+3*p ≡ 10^d [MOD q])) →
    (∀ (ell a : ℕ),ell.Prime → ell^(a+1)∣orderOf (10 : ZMod p) →
      (∃ f : Fin ell ↪ ℕ, ∀ t, (t.val=0 → f t=p) ∧
        (f t).Prime ∧ 7≤f t ∧ f t≤B ∧ ell^(a+1)∣orderOf (10 : ZMod (f t)) ∧
        ell^(a+1)∣f t-1 ∧
        ((10 : ZMod (f t))^d-3*(p : ZMod (f t)))^(ordProj[ell] (f t-1)) =
          ((10 : ZMod (f t))^d)^(ordProj[ell] (f t-1))) ∧
        ell^(a+2)+1≤B ∧ (ell≠2 → 2*ell^(a+2)+1≤B)) →
    (∃ k : ℕ,0<k ∧ concatThrees k p≤B ∧ (concatThrees k p).Prime) ∨
      ∃ j<B.factorial,∀q : ℕ,q.Prime → 7≤q → q≤B → ¬(10^j+3*p ≡ 10^d [MOD q])

theorem main : H1 → H2 → H3 → OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1.H4 := by
  intro obstruction reverse remaining p B hp lower upper pB cutoff short
  let d := max 1 (Nat.digits 10 p).length
  by_cases clear : ∃ j<B.factorial,∀q : ℕ,q.Prime → 7≤q → q≤B → ¬(10^j+3*p ≡ 10^d [MOD q])
  · exact Or.inr clear
  have cutoff : p=2593 → (2221*10^104-1)/3≤B := by
    intro eq
    subst p
    by_contra! below
    obtain ⟨j,hj,pass⟩ := reverse B below
    apply clear
    exact ⟨j,hj,by simpa only [show d=4 by decide +kernel] using pass⟩
  have allHits (j : ℕ) (hj : j<B.factorial) :
      ∃q,q.Prime ∧ 7≤q ∧ q≤B ∧ (10^j+3*p ≡ 10^d [MOD q]) := by
    by_contra missing
    exact clear ⟨j,hj,fun q hq lo hi hit => missing ⟨q,hq,lo,hi,hit⟩⟩
  exact remaining p B hp lower upper pB cutoff short (obstruction p B d hp allHits)

end OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H4_R1
