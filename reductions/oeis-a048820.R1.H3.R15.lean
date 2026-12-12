import OMAReductions.R_oeis_a048820_R1
/-! Two different crossings force b·d ≤ 4·2ᴺ on the signed path. The signed Farey endpoints constrain which child can separate two fixed points. The crossing formulation is due to @julianibarz. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R15
open Set OMA.S_oeis_a048820
def H1 : Prop := let G:ℤ×ℤ×ℤ×ℤ→ℤ:=fun v=>2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
  let L:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1,v.1+v.2.1,2*v.2.2.1,-G v)
  let R:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1+v.2.1,v.2.1,G v,2*v.2.2.2)
  let next:=fun v=>if G v ≤ 0 then L v else R v
  let state:ℕ→ℤ×ℤ×ℤ×ℤ:=Nat.rec (1237,697,607,302) (fun _ v=>next v)
  ∀ n:ℕ,4096 ≤ n → 4*(2:ℤ)^(16+n) < (state n).1*(state n).2.1
def H2 : Prop := let G:ℤ×ℤ×ℤ×ℤ→ℤ:=fun v=>2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
  let L:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1,v.1+v.2.1,2*v.2.2.1,-G v)
  let R:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1+v.2.1,v.2.1,G v,2*v.2.2.2)
  let next:=fun v=>if G v ≤ 0 then L v else R v
  let state:ℕ→ℤ×ℤ×ℤ×ℤ:=Nat.rec (1237,697,607,302) (fun _ v=>next v)
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ s∈Ioo (0:ℝ) 1,f s=(4+s)/(12-5*s) →
  ∀ t∈Ioo (0:ℝ) 1,f t=(4+t)/(12-5*t) → s<t → ∃ n:ℕ,4096 ≤ n ∧ (state n).1*(state n).2.1 ≤ 4*(2:ℤ)^(16+n)

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1.H3:=by
  intro bound witness f hf s hs fs t ht ft
  have no (a b:ℝ) (ha:a∈Ioo (0:ℝ) 1) (hb:b∈Ioo (0:ℝ) 1)
      (fa:f a=(4+a)/(12-5*a)) (fb:f b=(4+b)/(12-5*b)) (ab:a<b):False:=by
    obtain ⟨n,late,small⟩:=witness f hf a ha fa b hb fb ab
    exact (not_lt_of_ge small) (bound n late)
  rcases lt_trichotomy s t with lt|eq|gt
  · exact (no s t hs ht fs ft lt).elim
  · exact eq
  · exact (no t s ht hs ft fs gt).elim
end OMA.R_oeis_a048820_R1_H3_R15
