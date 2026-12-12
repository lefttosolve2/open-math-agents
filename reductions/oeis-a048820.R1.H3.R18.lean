import OMAReductions.R_oeis_a048820_R1
/-! A pair of finite rational interval covers at each cutoff suffices for all five fixed points. Credit: @Oceanswave. -/
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace OMA.R_oeis_a048820_R1_H3_R18
open Set OMA.S_oeis_a048820
def H1 : Prop := let D:=fun (f:ℝ→ℝ) (r:ℚ)=>if (r:ℝ)∈Set.Icc (0:ℝ) 1 then Set.Ioo (r:ℝ) (f r) ∪ Set.Ioo (f r) (r:ℝ) else ∅
  let I:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℕ×ℕ)=>let r:=(v.1:ℝ)/v.2;let w:=1/(v.2:ℝ)^2;if Q < v.2 ∧ v.1≤v.2 then (if dir then (if r<f r then Set.Ioo (r-w) r else ∅) else (if f r<r then Set.Ioo r (r+w) else ∅)) else ∅
  let U:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℚ⊕(ℕ×ℕ))=>match v with | .inl r=>D f r | .inr v=>I f Q dir v
  let K:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool)=>∃ S:Finset (ℚ⊕(ℕ×ℕ)),∀ x∈Set.Icc (5/12:ℚ) (3/7),∃ v∈S,(x:ℝ)∈U f Q dir v
  ∀ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ∀ Q:ℕ,∀ dir:Bool,K f Q dir
def H2 : Prop := let D:=fun (f:ℝ→ℝ) (r:ℚ)=>if (r:ℝ)∈Set.Icc (0:ℝ) 1 then Set.Ioo (r:ℝ) (f r) ∪ Set.Ioo (f r) (r:ℝ) else ∅
  let I:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℕ×ℕ)=>let r:=(v.1:ℝ)/v.2;let w:=1/(v.2:ℝ)^2;if Q < v.2 ∧ v.1≤v.2 then (if dir then (if r<f r then Set.Ioo (r-w) r else ∅) else (if f r<r then Set.Ioo r (r+w) else ∅)) else ∅
  let U:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℚ⊕(ℕ×ℕ))=>match v with | .inl r=>D f r | .inr v=>I f Q dir v
  let K:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool)=>∃ S:Finset (ℚ⊕(ℕ×ℕ)),∀ x∈Set.Icc (5/12:ℚ) (3/7),∃ v∈S,(x:ℝ)∈U f Q dir v
  let A:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool)=>∃ S:Finset (ℚ⊕(ℕ×ℕ)),Set.Icc (5/12:ℝ) (3/7)⊆⋃ v∈S,U f Q dir v
  ∀ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ∀ Q:ℕ,∀ dir:Bool,K f Q dir ↔ A f Q dir
def H3 : Prop := let D:=fun (f:ℝ→ℝ) (r:ℚ)=>if (r:ℝ)∈Set.Icc (0:ℝ) 1 then Set.Ioo (r:ℝ) (f r) ∪ Set.Ioo (f r) (r:ℝ) else ∅
  let I:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℕ×ℕ)=>let r:=(v.1:ℝ)/v.2;let w:=1/(v.2:ℝ)^2;if Q < v.2 ∧ v.1≤v.2 then (if dir then (if r<f r then Set.Ioo (r-w) r else ∅) else (if f r<r then Set.Ioo r (r+w) else ∅)) else ∅
  let U:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℚ⊕(ℕ×ℕ))=>match v with | .inl r=>D f r | .inr v=>I f Q dir v
  let A:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool)=>∃ S:Finset (ℚ⊕(ℕ×ℕ)),Set.Icc (5/12:ℝ) (3/7)⊆⋃ v∈S,U f Q dir v
  ∀ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ∀ a∈Ioo (5/12:ℝ) (3/7),∀ b∈Ioo (5/12:ℝ) (3/7),a < b → f a=a → f b=b → ∃ Q:ℕ,∃ dir:Bool,¬A f Q dir
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1.H3:=by
  intro covers lift obstruct f hf s hs fs t ht ft
  have hit (v:ℝ) (hv:v∈Ioo (0:ℝ) 1) (cross:f v=(4+v)/(12-5*v)):
      (5-2*v)/(12-5*v)∈Ioo (5/12:ℝ) (3/7) ∧ f ((5-2*v)/(12-5*v))=(5-2*v)/(12-5*v):=by
    have d:0 < 12-5*v:=by linarith [hv.2]
    refine ⟨⟨(lt_div_iff₀ d).mpr (by linarith [hv.1]),(div_lt_iff₀ d).mpr (by linarith [hv.2])⟩,?_⟩
    have value:=OMA.R_oeis_a048820_R1.branch_value hf ⟨hv.1.le,hv.2.le⟩
    rw [cross] at value
    rw [value];apply (div_eq_div_iff (by norm_num : (32:ℝ)≠0) d.ne').mpr
    rw [add_mul,div_mul_cancel₀ _ d.ne'];ring
  obtain ⟨ws,gs⟩:=hit s hs fs
  obtain ⟨wt,gt⟩:=hit t ht ft
  have no (a b:ℝ) (wa:a∈Ioo (5/12:ℝ) (3/7)) (wb:b∈Ioo (5/12:ℝ) (3/7)) (fa:f a=a) (fb:f b=b) (lt:a < b):False:=by
    obtain ⟨Q,dir,bad⟩:=obstruct f hf a wa b wb lt fa fb
    exact bad ((lift f hf Q dir).mp (covers f hf Q dir))
  have eq:=le_antisymm (le_of_not_gt (no _ _ wt ws gt gs)) (le_of_not_gt (no _ _ ws wt gs gt))
  have same:=(div_eq_div_iff (by linarith [hs.2] : 12-5*s≠0) (by linarith [ht.2] : 12-5*t≠0)).mp eq
  linarith only [same]
end OMA.R_oeis_a048820_R1_H3_R18
