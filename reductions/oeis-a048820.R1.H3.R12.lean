import OMAReductions.R_oeis_a048820_R1

/-! A finite Stern–Brocot tree test for the five fixed points. For each natural
threshold K it suffices to find a finite depth at which each interval meeting the
diagonal and the prescribed dyadic window has an ancestor with squared maximum
denominator greater than K times the dyadic scale. Two distinct fixed points
would produce a common fixed point with a single uniform upper bound at all
depths. The uniform bound uses an exhaustive eleven-bit word lemma.
Credit: @Oceanswave, using the project's crossing formulation of @julianibarz. -/
namespace OMA.R_oeis_a048820_R1_H3_R12
open Set OMA.S_oeis_a048820

def H1 : Prop := ∀ V:ℕ→ℕ→ℕ×ℕ,((∀ i,V 0 i=if i=0 then (0,1) else (1,1)) ∧
      (∀ n i,V (n+1) (2*i)=V n i) ∧
      (∀ n i,V (n+1) (2*i+1)=((V n i).1+(V n (i+1)).1,(V n i).2+(V n (i+1)).2))) →
  ∀ K:ℕ,∃ n:ℕ,∀ i:ℕ,i<2^n → (27549*2^n ≤ 65536*(i+1) ∧ 65536*i ≤ 27550*2^n ∧
    (V n i).1*2^n ≤ (i+1)*(V n i).2 ∧ i*(V n (i+1)).2 ≤ (V n (i+1)).1*2^n) →
    ∃ k:ℕ,k≤n ∧ let j:=i/2^(n-k)
      K*2^k < (max (V k j).2 (V k (j+1)).2)^2

def H2 : Prop := ∃ V:ℕ→ℕ→ℕ×ℕ,((∀ i,V 0 i=if i=0 then (0,1) else (1,1)) ∧
      (∀ n i,V (n+1) (2*i)=V n i) ∧
      (∀ n i,V (n+1) (2*i+1)=((V n i).1+(V n (i+1)).1,(V n i).2+(V n (i+1)).2))) ∧
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f →
  ∀ s∈Ioo (0:ℝ) 1,f s=(4+s)/(12-5*s) →
  ∀ t∈Ioo (0:ℝ) 1,f t=(4+t)/(12-5*t) → s<t →
  ∃ K:ℕ,∀ n:ℕ,∃ i:ℕ,i<2^n ∧ (27549*2^n ≤ 65536*(i+1) ∧ 65536*i ≤ 27550*2^n ∧
    (V n i).1*2^n ≤ (i+1)*(V n i).2 ∧ i*(V n (i+1)).2 ≤ (V n (i+1)).1*2^n) ∧
    ∀ k:ℕ,k≤n → let j:=i/2^(n-k)
      (max (V k j).2 (V k (j+1)).2)^2 ≤ K*2^k

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1.H3 := by
  intro escape witness f hf s hs fs t ht ft
  obtain ⟨V,laws,path⟩:=witness
  have no (a b:ℝ) (ha:a∈Ioo (0:ℝ) 1) (hb:b∈Ioo (0:ℝ) 1)
      (fa:f a=(4+a)/(12-5*a)) (fb:f b=(4+b)/(12-5*b)) (lt:a<b) : False := by
    obtain ⟨K,alln⟩:=path f hf a ha fa b hb fb lt
    obtain ⟨n,clear⟩:=escape V laws K
    obtain ⟨i,hi,live,cap⟩:=alln n
    obtain ⟨k,hk,exceeds⟩:=clear i hi live
    exact (not_lt_of_ge (cap k hk)) exceeds
  rcases lt_trichotomy s t with l|e|r
  · exact (no s t hs ht fs ft l).elim
  · exact e
  · exact (no t s ht hs ft fs r).elim
end OMA.R_oeis_a048820_R1_H3_R12
