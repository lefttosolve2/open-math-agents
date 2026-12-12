import OMAReductions.R_mo_271115_R8
import Mathlib

/-! The finite interval reduces to composite sides and one representative from
each class of boards under column rotations and horizontal translations.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1
open Finset OMA.S_mo_271115
open scoped Classical

/-- The remaining canonical boards at composite sides in the finite interval. -/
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
  ∀ (n : ℕ) [NeZero n], n < N → 34 < n → n ≠ 37 → ¬n.Prime → n ≠ 58 →
  ∀ S : Finset (Cell n), S.card=n →
    (∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) →
    let score (v : Shifts n) (d : Fin n) : ℕ := ∑p∈S, 2^(n*(p.2+d).val+(p.1+v p.2).val)
    (∀ c z : Fin n, score 0 0 ≤ score (Function.update 0 c z) 0) →
    (∀ d : Fin n, score 0 0 ≤ score 0 d) →
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p∈S ∧ (shiftRows h (shiftColumns v p)).2=j

/-- It suffices to solve a rotation representative with no singleton columns. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n], (∀ S : Finset (Cell n), S.card=n →
    (∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) →
    let score (v : Shifts n) (d : Fin n) : ℕ := ∑p∈S, 2^(n*(p.2+d).val+(p.1+v p.2).val)
    (∀ c z : Fin n, score 0 0 ≤ score (Function.update 0 c z) 0) →
    (∀ d : Fin n, score 0 0 ≤ score 0 d) →
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p∈S ∧ (shiftRows h (shiftColumns v p)).2=j) → hasColumnTransversal n

/-- Every prime side admits a shuffle. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → hasColumnTransversal p

/-- The two-fiber packing certificate settles side 58. -/
def H4 : Prop := hasColumnTransversal 58

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_271115_R8.H1 := by
  intro residual normalize primes at58
  intro i large except
  by_cases prime : i.val.Prime
  · exact primes i.val prime
  by_cases is58 : i.val=58
  · rw [is58]
    exact at58
  letI : NeZero i.val := ⟨by omega⟩
  exact normalize i.val (residual i.val i.isLt large except prime is58)
end OMA.R_mo_271115_R8_H1_R1
