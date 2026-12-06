import OMAReductions.R_oeis_a399743_R1

/-!
# Short signed Fibonacci representations on even Pascal rows

Felix Huber conjectured that each Fibonacci number is a signed sum of at most
ceil(n/3)+2 distinct positions in row n of Pascal's triangle. This file gives
certificates for row 188 (64 terms), row 190 (66 terms), row 192 (65 terms). A bounded-prefix search with suffix-gcd divisibility
found the new vectors. Lean checks the explicit coefficients independently.

The earlier reduction by @connoranderson (PR #36770) checks the initial range
and selected later rows. The certificates for 176, 194, 196, 198 and 200 below
are from @Kanash1i's PR #184591. The new rows were among the open cases listed
in that PR. The even tail remains open.

https://oeis.org/A399743
https://github.com/lefttosolve2/open-math-agents/pull/36770
https://github.com/lefttosolve2/open-math-agents/pull/184591
-/

namespace HuberEvenWindow
open Finset

private theorem checked (n budget code : ℕ)
    (ok : let w (k : ℕ) : ℤ := ((code / 5^k % 5 : ℕ) : ℤ) - 2
          (∀ i : Fin (n/2+1), (w i.val).natAbs ≤ if 2*i.val=n then 1 else 2) ∧
          (∑ k ∈ range (n/2+1), w k * (n.fast_choose k : ℤ)) = (n.fastFib : ℤ) ∧
          (∑ k ∈ range (n/2+1), (w k).natAbs) ≤ budget) :
    (∃ p q : Finset (Fin ((n:ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((n:ℕ).choose k.val : ℤ)) - (∑ k ∈ q, ((n:ℕ).choose k.val : ℤ)) =
      (Nat.fib (n) : ℤ) ∧ p.card+q.card ≤ budget) := by
  apply (Fib743.folded_iff n _ _).mp
  obtain ⟨cap, val, weight⟩ := ok
  refine ⟨fun k => ((code/5^k%5 : ℕ) : ℤ)-2,
    fun k hk => cap ⟨k, by omega⟩, ?_, weight⟩
  simpa only [Nat.choose_eq_fast_choose, Nat.fastFib_eq] using val

theorem row176 : (∃ p q : Finset (Fin ((176:ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((176:ℕ).choose k.val : ℤ)) - (∑ k ∈ q, ((176:ℕ).choose k.val : ℤ)) =
      (Nat.fib (176) : ℤ) ∧ p.card+q.card ≤ 61) :=
  checked 176 _ 80986073077738841119459091051490416275091748694009598286226581 (by decide +kernel)

theorem row188 : (∃ p q : Finset (Fin ((188:ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((188:ℕ).choose k.val : ℤ)) - (∑ k ∈ q, ((188:ℕ).choose k.val : ℤ)) =
      (Nat.fib (188) : ℤ) ∧ p.card+q.card ≤ 64) :=
  checked 188 _ 1261376115895792687476991507839433697085295861726433592666184904568 (by decide +kernel)

theorem row190 : (∃ p q : Finset (Fin ((190:ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((190:ℕ).choose k.val : ℤ)) - (∑ k ∈ q, ((190:ℕ).choose k.val : ℤ)) =
      (Nat.fib (190) : ℤ) ∧ p.card+q.card ≤ 66) :=
  checked 190 _ 6311824002708896494036447652858049215937156292704409286147624411592 (by decide +kernel)

theorem row192 : (∃ p q : Finset (Fin ((192:ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((192:ℕ).choose k.val : ℤ)) - (∑ k ∈ q, ((192:ℕ).choose k.val : ℤ)) =
      (Nat.fib (192) : ℤ) ∧ p.card+q.card ≤ 65) :=
  checked 192 _ 28876856463529138044445678049438308717409578094711159279983586601567 (by decide +kernel)

theorem row194 : (∃ p q : Finset (Fin ((194:ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((194:ℕ).choose k.val : ℤ)) - (∑ k ∈ q, ((194:ℕ).choose k.val : ℤ)) =
      (Nat.fib (194) : ℤ) ∧ p.card+q.card ≤ 65) :=
  checked 194 _ 160096311393070048641541565290897581874682755733306260820085131351691 (by decide +kernel)

theorem row196 : (∃ p q : Finset (Fin ((196:ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((196:ℕ).choose k.val : ℤ)) - (∑ k ∈ q, ((196:ℕ).choose k.val : ℤ)) =
      (Nat.fib (196) : ℤ) ∧ p.card+q.card ≤ 65) :=
  checked 196 _ 1026288427444311096469758903908603470043657063839491478013993510820435 (by decide +kernel)

theorem row198 : (∃ p q : Finset (Fin ((198:ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((198:ℕ).choose k.val : ℤ)) - (∑ k ∈ q, ((198:ℕ).choose k.val : ℤ)) =
      (Nat.fib (198) : ℤ) ∧ p.card+q.card ≤ 64) :=
  checked 198 _ 4007331933556188146761396950049502008184458646285068291425779477966562 (by decide +kernel)

theorem row200 : (∃ p q : Finset (Fin ((200:ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((200:ℕ).choose k.val : ℤ)) - (∑ k ∈ q, ((200:ℕ).choose k.val : ℤ)) =
      (Nat.fib (200) : ℤ) ∧ p.card+q.card ≤ 66) :=
  checked 200 _ 20922727668138676260503226410857443573335628134373102277001260397008292 (by decide +kernel)

theorem widen {n a b : ℕ} (h : (∃ p q : Finset (Fin ((n:ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((n:ℕ).choose k.val : ℤ)) - (∑ k ∈ q, ((n:ℕ).choose k.val : ℤ)) =
      (Nat.fib (n) : ℤ) ∧ p.card+q.card ≤ a)) (ab : a≤b) : (∃ p q : Finset (Fin ((n:ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((n:ℕ).choose k.val : ℤ)) - (∑ k ∈ q, ((n:ℕ).choose k.val : ℤ)) =
      (Nat.fib (n) : ℤ) ∧ p.card+q.card ≤ b) := by
  obtain ⟨p,q,hd,hs,hc⟩ := h
  exact ⟨p,q,hd,hs,hc.trans ab⟩

end HuberEvenWindow

namespace OMA.R_oeis_a399743_R1_H1_R1
open Finset Fib743 HuberEvenWindow

/-- The remaining even rows divisible by four. -/
def H1 : Prop := ∀ m : ℕ, 205 < 4*m → ∃ p q : Finset (Fin (4*m+1)), Disjoint p q ∧
    (∑ k ∈ p, ((4*m).choose k.val : ℤ)) - (∑ k ∈ q, ((4*m).choose k.val : ℤ)) = (Nat.fib (4*m) : ℤ) ∧
    p.card+q.card ≤ ((4*m)+2)/3+2

/-- The remaining even rows congruent to two modulo four. -/
def H2 : Prop := ∀ m : ℕ, 205 < 4*m+2 → ∃ p q : Finset (Fin (4*m+2+1)), Disjoint p q ∧
    (∑ k ∈ p, ((4*m+2).choose k.val : ℤ)) - (∑ k ∈ q, ((4*m+2).choose k.val : ℤ)) = (Nat.fib (4*m+2) : ℤ) ∧
    p.card+q.card ≤ ((4*m+2)+2)/3+2

/-- Every even Pascal row through 204 meets Huber's bound. -/
theorem even_through_204 (m : ℕ) (bounded : 2*m ≤ 204) :
    (∃ p q : Finset (Fin (((2*m):ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, (((2*m):ℕ).choose k.val : ℤ)) - (∑ k ∈ q, (((2*m):ℕ).choose k.val : ℤ)) =
      (Nat.fib ((2*m)) : ℤ) ∧ p.card+q.card ≤ ((2*m+2)/3+2)) := by
  by_cases hm : 2*m < 147
  · exact initial_checked _ hm
  have lo : 74 ≤ m := by omega
  have hi : m ≤ 102 := by omega
  interval_cases m <;> first
    | exact widen row176 (by decide)
    | exact widen row188 (by decide)
    | exact widen row190 (by decide)
    | exact widen row192 (by decide)
    | exact widen row194 (by decide)
    | exact widen row196 (by decide)
    | exact widen row198 (by decide)
    | exact widen row200 (by decide)
    | exact initial_and_selected_checked _ (Or.inr (by decide))

theorem main : H1 → H2 → OMA.R_oeis_a399743_R1.H1 := by
  intro h₁ h₂ m hm
  have row : (∃ p q : Finset (Fin (((2*m):ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, (((2*m):ℕ).choose k.val : ℤ)) - (∑ k ∈ q, (((2*m):ℕ).choose k.val : ℤ)) =
      (Nat.fib ((2*m)) : ℤ) ∧ p.card+q.card ≤ ((2*m+2)/3+2)) := by
    by_cases ht : 205 < 2*m
    · rcases Nat.mod_two_eq_zero_or_one m with hp|hp
      · have eq : 4*(m/2) = 2*m := by omega
        exact eq ▸ h₁ _ (by omega)
      · have eq : 4*(m/2)+2 = 2*m := by omega
        exact eq ▸ h₂ _ (by omega)
    exact even_through_204 m (by omega)

  let v (k : ℕ) : ℤ := (if k%5=(m+1)%5 then 1 else 0) - (if k%5=(m+2)%5 then 1 else 0)
  let r (k : ℕ) := v k + if k=m then 0 else v (2*m-k)
  have bv : ∑ k ∈ range ((2*m)/2+1), r k*((2*m).choose k:ℤ) = Nat.fib (2*m) := by
    simpa only [r,v,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.mul_mod_right,
      ↓reduceIte,show ∀ k : ℕ, 2*k=2*m ↔ k=m by intro k; omega] using baseline (2*m)
  obtain ⟨z,_,zero,cap,cost⟩ := exchange_of_witness _ r bv row
  refine ⟨z,?_,?_,?_⟩
  · simpa only [show 2*m/2=m by omega] using zero
  · intro k hk
    simpa only [show 2*k=2*m ↔ k=m by omega] using cap k (by omega)
  · simpa only [show 2*m/2=m by omega] using cost

private theorem even_signed_of_parent (h : OMA.R_oeis_a399743_R1.H1)
    (m : ℕ) (hm : 147 ≤ 2*m) : (∃ p q : Finset (Fin (((2*m):ℕ)+1)), Disjoint p q ∧
    (∑ k ∈ p, (((2*m):ℕ).choose k.val : ℤ)) - (∑ k ∈ q, (((2*m):ℕ).choose k.val : ℤ)) =
      (Nat.fib ((2*m)) : ℤ) ∧ p.card+q.card ≤ ((2*m+2)/3+2)) := by
  apply (folded_iff (2*m) _ _).mp
  let v (k : ℕ) : ℤ := (if k%5=(m+1)%5 then 1 else 0) - (if k%5=(m+2)%5 then 1 else 0)
  let r (k : ℕ) := v k + if k=m then 0 else v (2*m-k)
  obtain ⟨z,hz,hcap,hcost⟩ := h m hm
  have bv : ∑ k ∈ range (m+1), r k*((2*m).choose k:ℤ) = Nat.fib (2*m) := by
    simpa only [r,v,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.mul_mod_right,
      ↓reduceIte,show ∀ k : ℕ, 2*k=2*m ↔ k=m by intro k; omega] using baseline (2*m)
  refine ⟨fun k => r k+z k, ?_, ?_, ?_⟩
  · intro k hk
    simpa only [show 2*k=2*m ↔ k=m by omega] using hcap k (by omega)
  · rw [show 2*m/2=m by omega]
    simp_rw [add_mul,sum_add_distrib,bv,hz,add_zero]
  · simpa only [show 2*m/2=m by omega] using hcost

/-- The two remaining tail statements are equivalent to the original even subproblem. -/
theorem remaining_iff : OMA.R_oeis_a399743_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro m hm
      have eq : 2*(2*m)=4*m := by omega
      exact eq ▸ even_signed_of_parent h (2*m) (by omega)
    · intro m hm
      have eq : 2*(2*m+1)=4*m+2 := by omega
      exact eq ▸ even_signed_of_parent h (2*m+1) (by omega)
  · rintro ⟨h₁,h₂⟩
    exact main h₁ h₂

end OMA.R_oeis_a399743_R1_H1_R1
