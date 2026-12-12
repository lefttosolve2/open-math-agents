import OMAReductions.R_mo_271115_R8_H1_R1
import Mathlib

/-! The five admissible composite boards up to side 40 and the two sides 55 and 57 each admit a one-shuffle column transversal.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1
open Finset OMA.S_mo_271115
open scoped Classical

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
  ∀ (n : ℕ) [NeZero n], n < N → 40 < n → ¬n.Prime → n ≠ 55 → n ≠ 57 → n ≠ 58 →
  ∀ S : Finset (Cell n), S.card=n →
    (∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) →
    let score (v : Shifts n) (d : Fin n) : ℕ := ∑p∈S, 2^(n*(p.2+d).val+(p.1+v p.2).val)
    (∀ c z : Fin n, score 0 0 ≤ score (Function.update 0 c z) 0) →
    (∀ d : Fin n, score 0 0 ≤ score 0 d) →
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p∈S ∧ (shiftRows h (shiftColumns v p)).2=j

def H2 : Prop := ∀ n : ℕ, n∈([35,36,38,39,40] : List ℕ) → hasColumnTransversal n

def H3 : Prop := hasColumnTransversal 55

def H4 : Prop := hasColumnTransversal 57

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_271115_R8_H1_R1.H1 := by
  intro later small at55 at57 n inst upper lower ne37 composite ne58 S size paired
  by_cases after : 40 < n
  · by_cases e55 : n=55
    · subst n
      exact fun _ _ => at55 S size
    by_cases e57 : n=57
    · subst n
      exact fun _ _ => at57 S size
    exact later n upper after composite e55 e57 ne58 S size paired
  · have included : n∈([35,36,38,39,40] : List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    exact fun _ _ => small n included S size
end OMA.R_mo_271115_R8_H1_R1_H1_R1
