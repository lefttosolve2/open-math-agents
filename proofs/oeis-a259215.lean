import OMAStatements.S_oeis_a259215

-- Original proof by @ceejcake.

open OMA.S_oeis_a259215 PowerSeries Real
open Finset hiding ext mk val

abbrev Row := Fin 2 → Fin 2

def Tr (p c : Row) : Prop := goodPattern [p 0,p 1,c 1,c 0]

instance (p c : Row) : Decidable (Tr p c) := by unfold Tr; infer_instance

theorem cCn {α : Type} [Fintype α] [DecidableEq α] (n : ℕ)
    (P : (Fin (n+1) → α) → Prop) [DecidablePred P] :
    (univ.filter P).card =
      ∑ c : α,(univ.filter fun y : Fin n → α => P (Fin.cons c y)).card := by
  simp only [card_filter]
  rw [← (Fin.consEquiv fun _ => α).sum_comp,Fintype.sum_prod_type]
  simp [Fin.consEquiv]
  simp only [card_filter]
  congr! 3

theorem vCn (n : ℕ) (c : Row) (y : Fin (n+1) → Row) :
    valid (n+1) (Fin.cons c y) ↔ Tr c (y 0) ∧ valid n y := by
  unfold valid Tr
  rw [Fin.forall_fin_succ]
  simp [Fin.cons_succ]

theorem vZ (y : Fin 1 → Row) : valid 0 y := fun i => i.elim0

-- Number of continuations y of length n+1 after the row p.
def D (n : ℕ) (p : Row) : ℕ :=
  (univ.filter fun y : Fin (n+1) → Row => Tr p (y 0) ∧ valid n y).card

theorem sRw (g : Row → ℕ) :
    ∑ c : Row,g c=g ![0,0]+g ![0,1]+g ![1,0]+g ![1,1] := by
  have h : (univ : Finset Row)={![0,0],![0,1],![1,0],![1,1]} := by decide
  rw [h,sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  ring

def cnt : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,1,1)
  | n+1 => ((cnt n).1+(cnt n).2.1,(cnt n).1,2*(cnt n).2.2)

def val (n : ℕ) (p : Row) : ℕ :=
  if p=![0,0] then (cnt n).1 else if p=![1,1] then (cnt n).2.1 else (cnt n).2.2

theorem rCs (p : Row) :
    p=![0,0] ∨ p=![0,1] ∨ p=![1,0] ∨ p=![1,1] := by
  revert p; decide

/-- Adjacent rows agree in whether their bits match,and cannot both be 11. -/
theorem tIf : ∀ p c : Row,Tr p c ↔
    (p 0=p 1 ↔ c 0=c 1) ∧ (p 0=0 ∨ p 1=0 ∨ c 0=0 ∨ c 1=0) := by
  decide

theorem step (m : ℕ) (p : Row) :
    ∑ c : Row,(if Tr p c then val m c else 0)=val (m+1) p := by
  rw [sRw]
  rcases rCs p with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) [tIf,val,cnt] <;> omega

theorem dSc (n : ℕ) (p : Row) :
    D (n+1) p=∑ c : Row,(if Tr p c then D n c else 0) := by
  rw [D,cCn]
  refine sum_congr rfl fun c _ => ?_
  simp only [Fin.cons_zero,vCn]
  by_cases h : Tr p c <;> simp [h,D]

theorem dEq (n : ℕ) : ∀ p : Row,D n p=val (n+1) p := by
  induction n with
  | zero =>
    intro p
    rw [← step,D,cCn]
    refine sum_congr rfl fun c _ => ?_
    have h1 : val 0 c=1 := by unfold val; split_ifs <;> rfl
    rw [h1]
    by_cases h : Tr p c
    · simp [h,vZ]
    · simp [h]
  | succ n ih =>
    intro p
    rw [dSc,← step]
    simp only [ih]

def A' (m : ℕ) : ℕ := (cnt m).1+(cnt m).2.1+2*(cnt m).2.2

theorem aSc (n : ℕ) : a (n+1)=A' (n+1) := by
  rw [a,cCn]
  have h : ∀ c : Row,(univ.filter fun y : Fin (n+1) → Row =>
      valid (n+1) (Fin.cons c y)).card=val (n+1) c := by
    intro c
    rw [← dEq]
    simp only [vCn,D]
  simp only [h]
  rw [sRw]
  simp (disch := decide) [val,A']
  ring

theorem aRc (m : ℕ) : A' (m+3)+A' (m+1)+2*A' m=3*A' (m+2) := by
  simp only [A',cnt]
  ring

theorem aR (m : ℕ) : a (m+4)+a (m+2)+2*a (m+1)=3*a (m+3) := by
  rw [aSc,aSc,aSc,aSc]
  exact aRc (m+1)

theorem a1 : a 1=7 := by rw [aSc]; rfl
theorem a2 : a 2=13 := by rw [aSc]; rfl
theorem a3 : a 3=24 := by rw [aSc]; rfl

theorem gf :
    (1 - 2*X)*(1 - X - X ^ 2)*mk (fun n => if n=0 then 0 else (a n : ℤ)) =
      (X*(7 - 8*X - 8*X ^ 2) : PowerSeries ℤ) := by
  let s : PowerSeries ℤ := mk (fun n => if n=0 then 0 else (a n : ℤ))
  have hd : (1 - 2*X)*(1 - X - X ^ 2)*s =
      s - C 3*(X ^ 1*s)+X ^ 2*s+C 2*(X ^ 3*s) := by
    simp only [map_ofNat]
    ring
  have hn : (X*(7 - 8*X - 8*X ^ 2) : PowerSeries ℤ) =
      C 7*X ^ 1 - C 8*X ^ 2 - C 8*X ^ 3 := by
    simp only [map_ofNat]
    ring
  change _*s=_
  rw [hd,hn]
  ext n
  simp only [s,map_add,map_sub,coeff_X_pow_mul',coeff_C_mul,coeff_X_pow,coeff_mk]
  by_cases h : n < 4
  · interval_cases n <;> norm_num [a1,a2,a3]
  · obtain ⟨m,rfl⟩ : ∃ m,n=m+4 := ⟨n - 4,by omega⟩
    simp (disch := omega) [Nat.add_sub_assoc]
    have := aR m
    omega


noncomputable def T (n : ℕ) : ℝ :=
  2 ^ (1+n)+(((1 - sqrt 5) / 2) ^ n*(-2+sqrt 5) +
    ((1+sqrt 5) / 2) ^ n*(2+sqrt 5)) / sqrt 5

theorem tEq (n : ℕ) :
    2 ^ (1+n)+((2 : ℝ) ^ (-(n : ℤ))*((1 - sqrt 5) ^ n*(-2+sqrt 5) +
      (1+sqrt 5) ^ n*(2+sqrt 5))) / sqrt 5=T n := by
  rw [T,zpow_neg,zpow_natCast,div_pow,div_pow]
  ring

theorem cFb (n : ℕ) : cnt n=((n+2).fib,(n+1).fib,2 ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cnt (n+1)=((n+1+2).fib,(n+2).fib,2 ^ (n+1))
    simp only [cnt,ih,Nat.fib_add_two (n := n+1),pow_succ]
    rw [Nat.add_comm ((n+2).fib) ((n+1).fib),Nat.mul_comm 2]

theorem aFb (n : ℕ) : A' n=(n+3).fib+2 ^ (n+1) := by
  change A' n=(n+1+2).fib+2 ^ (n+1)
  simp only [A',cFb,Nat.fib_add_two (n := n+1),pow_succ]
  rw [Nat.add_comm ((n+2).fib) ((n+1).fib),Nat.mul_comm 2]

theorem OMA.solution : type_of% @OMA.S_oeis_a259215.main := by
  refine ⟨gf,fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [tEq,aSc,aFb]
  push_cast
  have hs : sqrt 5 ^ 2=5 := sq_sqrt (by norm_num)
  have hp : ((1+sqrt 5) / 2) ^ 3=2+sqrt 5 := by
    linear_combination ((3+sqrt 5) / 8)*hs
  have hm : ((1 - sqrt 5) / 2) ^ 3=2 - sqrt 5 := by
    linear_combination ((3 - sqrt 5) / 8)*hs
  simp only [T,coe_fib_eq,goldenRatio,goldenConj,pow_add,hp,hm]
  ring
