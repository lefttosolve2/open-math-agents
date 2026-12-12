import OMAReductions.R_oeis_a048820_R1_H3_R14

/-! Direct finite check of the first 4096 products. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.Bisection
abbrev Registers := ℤ×ℤ×ℤ×ℤ
def midpoint (v:Registers):ℤ:= 2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
def left (v:Registers):Registers:=(v.1,v.1+v.2.1,2*v.2.2.1,-midpoint v)
def right (v:Registers):Registers:=(v.1+v.2.1,v.2.1,midpoint v,2*v.2.2.2)
def next (v:Registers) := if midpoint v ≤ 0 then left v else right v
def other (v:Registers) := if midpoint v ≤ 0 then right v else left v
def start:Registers:=(1237,697,607,302)
def registers:ℕ→Registers := Nat.rec start (fun _ v=>next v)
def denProduct (n:ℕ):ℤ:=(registers n).1*(registers n).2.1
private def initialCheck : ℕ→ℤ→Registers→Bool
  | 0,_,_=>true
  | k+1,p,s=>decide (6*p < s.1*s.2.1) && initialCheck k (2*p) (next s)
private theorem initial_sound (k a:ℕ) (h:initialCheck k ((2:ℤ)^(16+a)) (registers a)=true) (i:ℕ) (ai:a ≤ i) (ik:i < a+k):
    6*(2:ℤ)^(16+i) < denProduct i:=by
  induction k generalizing a with
  | zero=>omega
  | succ k ih=>
    obtain ⟨first,rest⟩:=Bool.and_eq_true_iff.mp h
    by_cases eq:i=a
    · subst i;exact of_decide_eq_true first
    · apply ih (a+1) _ (by omega) (by omega)
      change initialCheck k (2^(16+(a+1))) (next (registers a))=true
      rw [←Nat.add_assoc,pow_succ,mul_comm];exact rest
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem area_initial : OMA.R_oeis_a048820_R1_H3_R14.H2:=by
  change ∀ n:ℕ,n < 4096 → 6*(2:ℤ)^(16+n) < denProduct n
  intro n h
  exact initial_sound 4096 0 (by decide +kernel) n (by omega) h

end MinkowskiSeparation.Bisection
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R14.H2:=MinkowskiSeparation.Bisection.area_initial
