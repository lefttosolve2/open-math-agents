import OMAReductions.R_CongruentNumber_Tunnell_even_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! The exact winding values at twists 2 and 34 and a positive class of norm 34. -/
open Finset Polynomial
open scoped Classical
noncomputable section

def q1 : GaussianInt := ⟨0,1⟩
def q2 (k : ℤ) : GaussianInt :=
  if k%4=0 then 1 else if k%4=1 then q1 else if k%4=2 then -1 else -q1
def q3 := Nat.rec (motive:=fun _ => ℤ → ℕ → GaussianInt) (fun _ _ => 1)
  (fun _ f a n => let r := a.bmod n
                  q2 (a.bdiv n)*(if r=0 then 1 else if 2*r= -(n:ℤ) then 1-q1 else
                    1-f (if 0≤r then -(n:ℤ) else (n:ℤ)) (2*r.natAbs)))
def q4 (a : ℤ) (d : ℕ) := q3 d a d
def q5 (n m : ℕ) : ℤ := if Odd m then jacobiSym n m else 0
def q6 (n : ℕ) (hn : 0<n) : ℤ :=
  haveI : NeZero (4*n) := ⟨by omega⟩
  ∑ j : ZMod (4*n),q5 n j.val*(q4 j.val n).re
def q7 (d j : ℕ) : ℤ[X] := (X^(16*d-j)-X^j)*X^(4*d)
def q8 (d : ℕ) : ℤ[X] := q7 d (2*d)*∏ j ∈ range (4*d-1),q7 d (j+1)
def q9 (d : ℕ) (hd : 0<d) : ℤ[X] :=
  haveI : NeZero (4*(2*d)) := ⟨by omega⟩
  ∑ j : ZMod (4*(2*d)),C (q5 (2*d) j.val)*X^(2*j.val)
def q10 (d : ℕ) (hd : 0<d) : ℤ :=
  if (q9 d hd-q8 d) %ₘ cyclotomic (16*d) ℤ=0 then 1 else -1

private def q11 (n j : ℕ) : ℤ :=
  if j%2=0 then 0 else
  (if j%8=1 ∨ j%8=7 then 1 else -1) *
  (if n=2 then 1 else if j%17=0 then 0 else
    if j%17∈([1,2,4,8,9,13,15,16] : List ℕ) then 1 else -1)

private lemma q12 (j : Fin 8) : q5 2 j.val = q11 2 j.val := by
  fin_cases j <;> norm_num [q5,Nat.odd_iff,q11,List.mem_cons]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma q13 (j : Fin 136) : q5 34 j.val = q11 34 j.val := by
  fin_cases j <;> norm_num [q5,Nat.odd_iff,q11,List.mem_cons]

lemma q14 : q6 2 (by decide) = 4 := by
  change (∑ j : Fin 8, q5 2 j.val*(q4 (j.val:ℤ) 2).re) = _
  simp_rw [q12]
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma q15 : q6 34 (by decide) = 0 := by
  change (∑ j : Fin 136, q5 34 j.val*(q4 (j.val:ℤ) 34).re) = _
  simp_rw [q13]
  decide


private lemma q16 : q9 1 (by decide)= X^2-X^6-X^10+X^14 := by
  change (∑ i : Fin 8, C (q5 2 i.val)*X^(2*i.val))=_
  rw [Fin.sum_univ_eight]
  norm_num [q5,Nat.odd_iff]
  ring

lemma q17 : q10 1 (by decide)=1 := by
  rw [q10,if_pos]
  rw [modByMonic_eq_zero_iff_dvd (cyclotomic.monic _ _),q16]
  have h : cyclotomic 16 ℤ = X^8+1 := by
    simpa [sum_range_succ,add_comm] using cyclotomic_prime_pow_eq_geom_sum (R:=ℤ) (n:=3) Nat.prime_two
  change cyclotomic 16 ℤ ∣ _
  rw [h]
  refine ⟨(1)*X^2 + (-1)*X^6 + (-2)*X^10 + (2)*X^14 + (2)*X^18 + (-2)*X^22 + (-1)*X^24 + (-2)*X^26 + (2)*X^30 + (1)*X^32 + (3)*X^34 + (2)*X^36 + (-1)*X^38 + (-1)*X^40 + (-3)*X^42 + (-2)*X^44 + (-1)*X^46 + (-1)*X^48 + (1)*X^50 + (2)*X^52 + (1)*X^54 + (1)*X^56 + (-1)*X^64,?_⟩
  norm_num [q8,q7,prod_range_succ]
  ring



def q18 (d : ℕ) : Finset (ℤ×ℤ×ℤ) :=
  let b := Icc (-((2*d:ℕ):ℤ)-1) (((2*d:ℕ):ℤ)+1)
  let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((2*d:ℕ):ℤ))
  s.filter (fun v => Odd v.1 ∧ Odd v.2.1 ∧ Even v.2.2 ∧ 0<v.1 ∧ 0<v.2.1)

lemma q19 (d : ℕ) (x y z : ℤ) (hs : x^2+y^2+z^2=((2*d:ℕ):ℤ))
    (hx : Odd x) (hy : Odd y) (hz : Even z) (hp : 0<x) (hq : 0<y)
    (hx' : x∈Icc (-((2*d:ℕ):ℤ)-1) (((2*d:ℕ):ℤ)+1))
    (hy' : y∈Icc (-((2*d:ℕ):ℤ)-1) (((2*d:ℕ):ℤ)+1))
    (hz' : z∈Icc (-((2*d:ℕ):ℤ)-1) (((2*d:ℕ):ℤ)+1)) : 0<(q18 d).card := by
  apply Finset.card_pos.mpr
  refine ⟨(x,y,z),?_⟩
  unfold q18
  simp only [mem_filter,mem_product]
  exact ⟨⟨⟨hx',hy',hz'⟩,hs⟩,hx,hy,hz,hp,hq⟩

end

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H3_R1_H2_R1_H1_R1.H3 := by
  change ∀ k : ℕ, (hk:k%4=1) → (k=1 → q10 k (by omega)*q6 (2*k) (by omega)=4) ∧
    (k=17 → q10 k (by omega)*q6 (2*k) (by omega)=0 ∧ 0<(q18 k).card)
  intro k hk
  constructor
  · rintro rfl
    rw [q17,q14,one_mul]
  rintro rfl
  refine ⟨by rw [q15,mul_zero],?_⟩
  exact q19 17 3 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Finset.mem_Icc.mpr (by decide)) (Finset.mem_Icc.mpr (by decide)) (Finset.mem_Icc.mpr (by decide))
