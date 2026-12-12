import OMAReductions.R_oeis_a048820_R1
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! At a persistent fork with sufficient denominator growth the Stern–Brocot mediant is a continued-fraction convergent of the inverse fractional linear image of the dyadic center. Derived from the crossing formulation of @julianibarz. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R5
open Set OMA.S_oeis_a048820

def H1 : Prop :=
  let tick : List (ℤ × ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ × ℤ) := fun xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
  let walk := fun (xs : List (ℤ × ℤ × ℤ × ℤ)) (j : ℕ) => Nat.rec xs (fun _ acc => tick acc) j
  let children : (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) := fun (a,b,c,d,j) =>
    [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]
  let keep := fun (n : ℕ) (z : ℕ × ℕ × ℕ × ℕ × ℕ) => match z with
    | (a,b,c,d,j) => decide (j*(12*d-5*c)≤2^n*(4*d+c) ∧ 2^n*(4*b+a)≤(j+1)*(12*b-5*a))
  let cells : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) := Nat.rec [(0,1,1,1,0)] (fun n xs => (xs.flatMap children).filter (keep (n+1)))
  ∃ base : ℕ,(cells base).length=1 ∧ ∀ n ≥ base, ∀ a b c d j : ℕ,(a,b,c,d,j)∈cells n →
    let t:ℤ:=12*b-5*a
    let u:ℤ:=12*d-5*c
    let leftError:ℤ:=j*t-(2:ℤ)^n*(4*b+a)
    let rightError:ℤ:=j*u-(2:ℤ)^n*(4*d+c)
    (let g:=2*leftError+t+(2*rightError+u)
    let scale:ℤ:=2^(n+1)
    let center:ℤ:=2*(j:ℤ)+1
    4*((2:ℤ)^n*64)≤(if 0<g then u else t)*(t+u) →
      ∃ m, Rat.divInt ((a:ℤ)+c) ((b:ℤ)+d)=(((12*center-4*scale:ℤ):ℝ)/((5*center+scale:ℤ):ℝ)).convergent m) → ∃ h : ℕ,walk [(t,t+u,2*leftError,2*(leftError+rightError))] h=[] ∨ walk [(t+u,u,2*(leftError+rightError)+t+u,2*rightError+u)] h=[]

def H2 : Prop :=
  let tick : List (ℤ × ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ × ℤ) := fun xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
  let walk := fun (xs : List (ℤ × ℤ × ℤ × ℤ)) (j : ℕ) => Nat.rec xs (fun _ acc => tick acc) j
  let children : (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) := fun (a,b,c,d,j) =>
    [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]
  let keep := fun (n : ℕ) (z : ℕ × ℕ × ℕ × ℕ × ℕ) => match z with
    | (a,b,c,d,j) => decide (j*(12*d-5*c)≤2^n*(4*d+c) ∧ 2^n*(4*b+a)≤(j+1)*(12*b-5*a))
  let cells : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) := Nat.rec [(0,1,1,1,0)] (fun n xs => (xs.flatMap children).filter (keep (n+1)))
  ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f → ∀ x∈Ioo (0:ℝ) 1, f x=(4+x)/(12-5*x) →
    ∀ y∈Ioo (0:ℝ) 1, f y=(4+y)/(12-5*y) → x≠y → ∀ base : ℕ, (cells base).length=1 →
    ∃ n ≥ base, ∃ a b c d j : ℕ,(a,b,c,d,j)∈cells n ∧
    (let t:ℤ:=12*b-5*a
    let u:ℤ:=12*d-5*c
    let leftError:ℤ:=j*t-(2:ℤ)^n*(4*b+a)
    let rightError:ℤ:=j*u-(2:ℤ)^n*(4*d+c)
    (let g:=2*leftError+t+(2*rightError+u)
    let scale:ℤ:=2^(n+1)
    let center:ℤ:=2*(j:ℤ)+1
    4*((2:ℤ)^n*64)≤(if 0<g then u else t)*(t+u) →
      ∃ m, Rat.divInt ((a:ℤ)+c) ((b:ℤ)+d)=(((12*center-4*scale:ℤ):ℝ)/((5*center+scale:ℤ):ℝ)).convergent m) ∧ ∀ h : ℕ,walk [(t,t+u,2*leftError,2*(leftError+rightError))] h≠[] ∧ walk [(t+u,u,2*(leftError+rightError)+t+u,2*rightError+u)] h≠[])

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1.H3 := by
  intro visits fork f hf x hx eqx y hy eqy
  by_contra different
  obtain ⟨base,one,kill⟩:=visits
  obtain ⟨n,lo,a,b,c,d,j,mem,converges,live⟩:=fork f hf x hx eqx y hy eqy different base one
  obtain ⟨h,dead⟩:=kill n lo a b c d j mem converges
  exact dead.elim (live h).1 (live h).2
end OMA.R_oeis_a048820_R1_H3_R5
