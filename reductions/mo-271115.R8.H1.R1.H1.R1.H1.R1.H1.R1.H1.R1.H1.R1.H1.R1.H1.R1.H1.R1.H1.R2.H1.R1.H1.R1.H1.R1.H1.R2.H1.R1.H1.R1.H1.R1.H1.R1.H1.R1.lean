import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Put the columns of size three before all pairs, or use
a collision bound on the columns outside the two-mark class.
The third proof covers the next composite side, 84.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Finset OMA.S_mo_271115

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
  ∀ (n : ℕ) [NeZero n], n < N → 84 < n → ¬n.Prime → (¬ (∀ A : Fin n → Finset (Fin n), (∑ i, (A i).card) = n →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin n → Fin n, ∃ r : List ℕ,
    (let load := fun y : Fin n => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ n + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ n + 8 ∧
    3 * r.count 2 + 2 * (3 * r.count 3 + 4 * r.count 4) ≤ n + 1)) →
  ∀ S : Finset (Cell n), S.card=n →
    (∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) →
    let score (v : Shifts n) (d : Fin n) : ℕ := ∑p∈S, 2^(n*(p.2+d).val+(p.1+v p.2).val)
    (∀ c z : Fin n, score 0 0 ≤ score (Function.update 0 c z) 0) →
    (∀ d : Fin n, score 0 0 ≤ score 0 d) →
    let c := fun i : Fin n => (univ.filter (fun a => (a,i)∈S)).card
    let D := univ.filter (fun i => c i ≠ 2)
    max (2*n^2) (3*n*(∑ i∈D, c i))+3*(∑ i∈D, (c i)^2) < 3*(∑ i∈D, c i)^2+n^2 →
    4 ≤ (univ.filter (fun i => 3 ≤ c i)).card →
    (∃ i, 4 ≤ c i) →
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p∈S ∧ (shiftRows h (shiftColumns v p)).2=j

/-- A second-moment condition that accounts for the number of remaining pairs. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n] (S : Finset (Cell n)), S.card=n →
    let c := fun i : Fin n => (univ.filter (fun a => (a,i)∈S)).card
    let D := univ.filter (fun i => c i ≠ 2)
    3*(∑ i∈D, c i)^2+n^2 ≤ 3*n*(∑ i∈D, c i)+3*(∑ i∈D, (c i)^2) →
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p∈S ∧ (shiftRows h (shiftColumns v p)).2=j

/-- Any number of columns of size two or three. -/
def H3 : Prop := ∀ (n : ℕ) [NeZero n] (S : Finset (Cell n)), S.card=n →
    (∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) →
    let c := fun i : Fin n => (univ.filter (fun a => (a,i)∈S)).card
    (∀ i, c i ≤ 3) →
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p∈S ∧ (shiftRows h (shiftColumns v p)).2=j

def H4 : Prop := ∀ A : Fin 84 → Finset (Fin 84), (∑ i, (A i).card) = 84 →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin 84 → Fin 84, ∃ r : List ℕ,
    (let load := fun y : Fin 84 => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ 84 + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ 84 + 8 ∧
    3 * r.count 2 + 2 * (3 * r.count 3 + 4 * r.count 4) ≤ 84 + 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro later energy triples side84 n inst upper lower composite fails S size paired
  intro score one all c D heavy many
  have ne83 : n ≠ 83 := by
    rintro rfl
    exact composite (by decide)
  have ne84 : n ≠ 84 := by
    rintro rfl
    exact fails side84
  by_cases cheap : 3*(∑ i∈D, c i)^2+n^2 ≤ 3*n*(∑ i∈D, c i)+3*(∑ i∈D, (c i)^2)
  · exact energy n S size cheap
  by_cases big : ∃ i, 4 ≤ c i
  · apply later n upper (by omega) composite fails S size paired one all _ many big
    change max (2*n^2) (3*n*(∑ i∈D, c i))+3*(∑ i∈D, (c i)^2) < 3*(∑ i∈D, c i)^2+n^2
    omega
  exact triples n S size paired (fun i => by change c i ≤ 3; have h : ¬ 4 ≤ c i := fun hi => big ⟨i,hi⟩; omega)
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
