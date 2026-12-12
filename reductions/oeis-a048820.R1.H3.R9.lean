import OMAReductions.R_oeis_a048820_R1

/-! Two distinct crossings force a crossing with arbitrarily short secants of slope at most one third whose ordinate belongs to an explicit Lebesgue-null set. It suffices to prove local expansion for that exceptional set. Its dyadic covers have an explicit geometric measure bound. Credit: @Oceanswave, building on the crossing formulation of @julianibarz. -/
namespace OMA.R_oeis_a048820_R1_H3_R9
open Set OMA.S_oeis_a048820
def H1 : Prop :=
  let digits : ℕ → ℕ → List ℕ := Nat.rec (fun _=>[]) (fun _ rec j=>j%64::rec (j/64))
  let rare := fun (i : Fin 64) (B : ℕ)=>(Finset.range (64^(66*B))).filter (fun j=>(digits (66*B) j).count i.val≤B)
  let cover := fun (i : Fin 64) (B : ℕ)=>⋃ j∈rare i B, Ico ((j:ℝ)/2^(396*B)) ((j+1:ℝ)/2^(396*B))
  let E := ⋃ i : Fin 64, Filter.limsup (cover i) Filter.atTop
  (MeasureTheory.volume E=0 ∧ ∀ i : Fin 64,∀ B : ℕ,(rare i B).card*(31*32^65)^B≤(2047^66)^B) → ∀ f : ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ z∈Icc (24/55:ℝ) (7/16),
    f z=(4+z)/(12-5*z) → (4+z)/(12-5*z)∈E → ∃ δ>0,∀ t∈Icc (24/55:ℝ) (7/16),
    0 < |t-z| → |t-z| < δ → (1/3:ℝ)*(t-z)^2<(f t-f z)*(t-z)

def H2 : Prop :=
  let digits : ℕ → ℕ → List ℕ := Nat.rec (fun _=>[]) (fun _ rec j=>j%64::rec (j/64))
  let rare := fun (i : Fin 64) (B : ℕ)=>(Finset.range (64^(66*B))).filter (fun j=>(digits (66*B) j).count i.val≤B)
  let cover := fun (i : Fin 64) (B : ℕ)=>⋃ j∈rare i B, Ico ((j:ℝ)/2^(396*B)) ((j+1:ℝ)/2^(396*B))
  let E := ⋃ i : Fin 64, Filter.limsup (cover i) Filter.atTop
  MeasureTheory.volume E=0 ∧ ∀ i : Fin 64,∀ B : ℕ,(rare i B).card*(31*32^65)^B≤(2047^66)^B

def H3 : Prop :=
  let digits : ℕ → ℕ → List ℕ := Nat.rec (fun _=>[]) (fun _ rec j=>j%64::rec (j/64))
  let rare := fun (i : Fin 64) (B : ℕ)=>(Finset.range (64^(66*B))).filter (fun j=>(digits (66*B) j).count i.val≤B)
  let cover := fun (i : Fin 64) (B : ℕ)=>⋃ j∈rare i B, Ico ((j:ℝ)/2^(396*B)) ((j+1:ℝ)/2^(396*B))
  let E := ⋃ i : Fin 64, Filter.limsup (cover i) Filter.atTop
  ∀ f : ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ x∈Ioo (0:ℝ) 1,f x=(4+x)/(12-5*x) →
    ∀ y∈Ioo (0:ℝ) 1,f y=(4+y)/(12-5*y) → x<y → ∃ z∈Icc (24/55:ℝ) (7/16),
    f z=(4+z)/(12-5*z) ∧ (4+z)/(12-5*z)∈E ∧ ∀ δ>0,∃ t∈Icc (24/55:ℝ) (7/16),0 < |t-z| ∧ |t-z| < δ ∧ (f t-f z)*(t-z)≤(1/3:ℝ)*(t-z)^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1.H3 := by
  intro steep size obstruction f hf x hx fx y hy fy
  have no (a b : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1)
      (fa : f a=(4+a)/(12-5*a)) (fb : f b=(4+b)/(12-5*b)) (lt : a<b) : False := by
    obtain ⟨z,hz,eq,member,bad⟩:=obstruction f hf a ha fa b hb fb lt
    obtain ⟨δ,pos,good⟩:=steep size f hf z hz eq member
    obtain ⟨t,ht,ne,near,slope⟩:=bad δ pos
    exact (not_lt_of_ge slope) (good t ht ne near)
  rcases lt_trichotomy x y with lt|same|lt
  · exact False.elim (no x y hx hy fx fy lt)
  · exact same
  · exact False.elim (no y x hy hx fy fx lt)
end OMA.R_oeis_a048820_R1_H3_R9
