import OMAReductions.R_oeis_a048820_R1

/-! Work with four integer endpoint discrepancies along the Stern–Brocot subdivision. A surviving fork can remain a pair of inward children for only a bounded number of generations. The two endpoint width tests preclude new exterior children throughout this period. Credit: @Oceanswave. -/

namespace OMA.R_oeis_a048820_R1_H3_R2
open Set OMA.S_oeis_a048820

def H1 : Prop :=
  let rows : ℕ → List (ℤ × ℤ × ℤ × ℤ) := Nat.rec [(12,7,-4,-5)] fun _ xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
  ∀ n : ℕ, n=100000 → (rows n).length=1

def H2 : Prop :=
  let rows : ℕ → List (ℤ × ℤ × ℤ × ℤ) := Nat.rec [(12,7,-4,-5)] fun _ xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
  ∀ n : ℕ, (rows n).length=1 → ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f →
  ∀ x ∈ Icc (0:ℝ) 1, f x=(4+x)/(12-5*x) →
  ∀ y ∈ Icc (0:ℝ) 1, f y=(4+y)/(12-5*y) → (2:ℝ)^n*|f x-f y|≤1

def H3 : Prop :=
  let rows : ℕ → List (ℤ × ℤ × ℤ × ℤ) := Nat.rec [(12,7,-4,-5)] fun _ xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
  ∀ n : ℕ, 100000≤n → ∀ t u d e : ℤ, rows n=[(t,u,d,e)] →
  (∀ m : ℕ, n < m → (rows m).length≠1) → (rows (n+1)).length=2 ∧ ¬(let l:=2*d+t
    let r:=2*e+u
    let g:=l+r
    let last:ℕ:=if 0<g then ((-r)/g).toNat else (l/(-g)).toNat
    ∀ k ∈ [0,last], (2:ℤ)^k*(2*(k:ℤ)+1)*(2*(l*u-r*t)) <
      (t+k*(t+u))*(u+k*(t+u)))

def H4 : Prop :=
  let rows : ℕ → List (ℤ × ℤ × ℤ × ℤ) := Nat.rec [(12,7,-4,-5)] fun _ xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
  ∀ n : ℕ, 100000≤n → ∀ t u d e : ℤ, rows n=[(t,u,d,e)] → (rows (n+1)).length=2 →
  let l:=2*d+t
  let r:=2*e+u
  let g:=l+r
  let last:ℕ:=if 0<g then ((-r)/g).toNat else (l/(-g)).toNat
  ∀ k ∈ [0,last], (2:ℤ)^k*(2*(k:ℤ)+1)*(2*(l*u-r*t)) <
    (t+k*(t+u))*(u+k*(t+u))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a048820_R1.H3 := by
  intro seed capture obstruction narrow f hf x hx cx y hy cy
  let rows : ℕ → List (ℤ × ℤ × ℤ × ℤ) := Nat.rec [(12,7,-4,-5)] fun _ xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
  change ∀ n : ℕ, n=100000 → (rows n).length=1 at seed
  change ∀ n : ℕ, (rows n).length=1 → ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f →
  ∀ x ∈ Icc (0:ℝ) 1, f x=(4+x)/(12-5*x) →
  ∀ y ∈ Icc (0:ℝ) 1, f y=(4+y)/(12-5*y) → (2:ℝ)^n*|f x-f y|≤1 at capture
  change ∀ n : ℕ, 100000≤n → ∀ t u d e : ℤ, rows n=[(t,u,d,e)] →
  (∀ m : ℕ, n < m → (rows m).length≠1) → (rows (n+1)).length=2 ∧ ¬(let l:=2*d+t
    let r:=2*e+u
    let g:=l+r
    let last:ℕ:=if 0<g then ((-r)/g).toNat else (l/(-g)).toNat
    ∀ k ∈ [0,last], (2:ℤ)^k*(2*(k:ℤ)+1)*(2*(l*u-r*t)) <
      (t+k*(t+u))*(u+k*(t+u))) at obstruction
  change ∀ n : ℕ, 100000≤n → ∀ t u d e : ℤ, rows n=[(t,u,d,e)] → (rows (n+1)).length=2 →
  let l:=2*d+t
  let r:=2*e+u
  let g:=l+r
  let last:ℕ:=if 0<g then ((-r)/g).toNat else (l/(-g)).toNat
  ∀ k ∈ [0,last], (2:ℤ)^k*(2*(k:ℤ)+1)*(2*(l*u-r*t)) <
    (t+k*(t+u))*(u+k*(t+u)) at narrow
  have step (n : ℕ) (lo : 100000≤n) (one : (rows n).length=1) :
      ∃ m : ℕ, n < m ∧ (rows m).length=1 := by
    by_contra! never
    obtain ⟨⟨t,u,d,e⟩,atn⟩ := List.length_eq_one_iff.mp one
    obtain ⟨fork,wide⟩ := obstruction n lo t u d e atn never
    exact wide (narrow n lo t u d e atn fork)
  have cofinal (N : ℕ) : ∃ n : ℕ, N≤n ∧ 100000≤n ∧ (rows n).length=1 := by
    induction N with
    | zero => exact ⟨100000,by decide,by decide,seed 100000 rfl⟩
    | succ N ih =>
      obtain ⟨n,hn,lo,len⟩ := ih
      obtain ⟨m,lt,len'⟩ := step n lo len
      exact ⟨m,by omega,by omega,len'⟩
  have same : f x=f y := by
    by_contra ne
    have gap : 0 < |f x-f y| := abs_pos.mpr (sub_ne_zero.mpr ne)
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / |f x-f y|)
    obtain ⟨n,hn,_,len⟩ := cofinal N
    have near := capture n len f hf x ⟨hx.1.le,hx.2.le⟩ cx y ⟨hy.1.le,hy.2.le⟩ cy
    have far : (1:ℝ)/|f x-f y| < 2^n :=
      hN.trans_le (by exact_mod_cast (hn.trans Nat.lt_two_pow_self.le))
    exact (not_lt_of_ge near) ((div_lt_iff₀ gap).mp far)
  rw [cx,cy] at same
  have cross := (div_eq_div_iff (show 12-5*x≠0 by linarith [hx.2]) (show 12-5*y≠0 by linarith [hy.2])).mp same
  nlinarith
end OMA.R_oeis_a048820_R1_H3_R2
