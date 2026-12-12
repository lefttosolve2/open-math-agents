import OMAStatements.S_mo_271115
import Mathlib

/-! Separate the prime case, bounded composite sides, the large-side bound and the diameter question.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8
open Finset OMA.S_mo_271115
open scoped Classical

/-- Check the admissible composite sides below one fixed integer. The two components of
`scale h` bound the population denominator and the required side length for a head of size h. -/
def H1 : Prop := let scale (h:ℕ) : ℕ×ℕ :=
    let d:=h-1
    let radius:=2^26*(d+1)^2
    let types:=2^(d+1)+1
    let K:=(2^25*types)^64
    let b:=(4*64^2+4)*K+1
    let B:=8*b
    let it:=32*B^2*(64+3)
    let H:=b*2^it
    let M:=40*B*2^it*H
    let P:=1+8*66^2*H+16*(B*(it+1))*(B+4*(64+1)*M)*(66+8*66^2)*M^2
    let u:=65536*K
    let e:=8*u
    let onset:=(4*H+M)+64*P+(6*(524288*K)^4+524288*K+4*K+1)+1
    let W:=(2*(radius+2)+1)^d
    let Z:=(2*(2*(radius+2))+1)^d
    let C:=1000*((8+8*(d+1)^2)+1)
    let F:=1+(256*types*W^2*C*e*u^2+1)+Z*C*b^2+C*P^2
    (2*(F+1),max onset (16*(4*(64*W*e)^2)^2+1))
  let cut:ℕ→ℕ:=Nat.rec 1 (fun _ h=>max (h+1) ((scale h).1+1))
  let bands:ℕ:=10^22+1
  let N:=max (max (cut bands) ((Finset.range bands).sup (fun j=>
    max (scale (cut j)).2 (scale (cut j)).1))) 1
  ∀ (i : Fin N), 34 < i.val → i.val ≠ 37 → ¬i.val.Prime → hasColumnTransversal i.val

/-- At and above the same integer each board has a one-shuffle transversal. -/
def H2 : Prop := let scale (h:ℕ) : ℕ×ℕ :=
    let d:=h-1
    let radius:=2^26*(d+1)^2
    let types:=2^(d+1)+1
    let K:=(2^25*types)^64
    let b:=(4*64^2+4)*K+1
    let B:=8*b
    let it:=32*B^2*(64+3)
    let H:=b*2^it
    let M:=40*B*2^it*H
    let P:=1+8*66^2*H+16*(B*(it+1))*(B+4*(64+1)*M)*(66+8*66^2)*M^2
    let u:=65536*K
    let e:=8*u
    let onset:=(4*H+M)+64*P+(6*(524288*K)^4+524288*K+4*K+1)+1
    let W:=(2*(radius+2)+1)^d
    let Z:=(2*(2*(radius+2))+1)^d
    let C:=1000*((8+8*(d+1)^2)+1)
    let F:=1+(256*types*W^2*C*e*u^2+1)+Z*C*b^2+C*P^2
    (2*(F+1),max onset (16*(4*(64*W*e)^2)^2+1))
  let cut:ℕ→ℕ:=Nat.rec 1 (fun _ h=>max (h+1) ((scale h).1+1))
  let bands:ℕ:=10^22+1
  let N:=max (max (cut bands) ((Finset.range bands).sup (fun j=>
    max (scale (cut j)).2 (scale (cut j)).1))) 1
  ∀n≥N,hasColumnTransversal n

/-- Balanced colorings are connected by at most 6n−3 whole shuffles. -/
def H3 : Prop := ∀n:ℕ,35≤n → diameterAtMost n (6*n-3)

/-- Every prime side admits a shuffle. -/
def H4 : Prop := ∀ p : ℕ, p.Prime → hasColumnTransversal p

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_271115.main := by
  intro finite tail diameter primes n large n37
  have join {N:ℕ} (early:∀ (i : Fin N), 34 < i.val → i.val ≠ 37 → ¬i.val.Prime → hasColumnTransversal i.val)
      (late:∀j≥N,hasColumnTransversal j) : hasColumnTransversal n := by
    by_cases prime : n.Prime
    · exact primes n prime
    by_cases small : n < N
    · exact early ⟨n,small⟩ large n37 prime
    · exact late n (Nat.le_of_not_gt small)
  refine ⟨join finite tail,?_⟩
  have bound:=diameter n (by omega)
  intro A B hA hB
  obtain ⟨moves,len,ok⟩:=bound A B hA hB
  refine ⟨moves,?_,ok⟩
  split <;> omega
end OMA.R_mo_271115_R8
