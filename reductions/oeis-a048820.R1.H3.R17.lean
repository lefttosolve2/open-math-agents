import OMAReductions.R_oeis_a048820_R1
/-! If there are exactly two lower fixed points, one touches the diagonal from one side. Its binary tail, or its complement, avoids 100, 010, 0110 and 0111111. The remaining questions concern three distinct lower points and contact points in this explicit digit set. The rescaling of the fixed-point interval is due to @julianibarz. Credit: @Oceanswave. -/
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace OMA.R_oeis_a048820_R1_H3_R17
open Set OMA.S_oeis_a048820
def H1 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ a∈Ioo (5/12:ℝ) (3/7),∀ b∈Ioo (5/12:ℝ) (3/7),f a=a → f b=b → a < b → (∀ z∈Ioo (5/12:ℝ) (3/7),f z=z → z=a ∨ z=b)
def H2 : Prop := let words: (ℕ→Bool)→Prop:=fun s=>let B:ℕ→ℕ→ℕ:=fun m=>Nat.rec 0 (fun j v=>2*v+if s (m+j) then 1 else 0)
    ∃ T:ℕ,∀ m≥T,B m 3≠4 ∧ B m 3≠2 ∧ B m 4≠6 ∧ B m 7≠63
  let digit:ℝ→ℕ→Bool:=fun y n=>decide (⌊(2:ℝ)^(n+1)*y⌋₊≠2*⌊(2:ℝ)^n*y⌋₊)
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ¬∃ y∈Ioo (5/12:ℝ) (3/7),f y=y ∧ ((IsLocalMax (fun t=>f t-t) y ∧ words (digit y)) ∨ (IsLocalMin (fun t=>f t-t) y ∧ words (fun n=> !digit y n)))
def H3 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ a∈Ioo (5/12:ℝ) (3/7),∀ b∈Ioo (5/12:ℝ) (3/7),f a=a → f b=b → a < b → (∀ z∈Ioo (5/12:ℝ) (3/7),f z=z → z=a ∨ z=b) → ∃ y∈Ioo (5/12:ℝ) (3/7),f y=y ∧ (IsLocalMax (fun t=>f t-t) y ∨ IsLocalMin (fun t=>f t-t) y)
def H4 : Prop := let words: (ℕ→Bool)→Prop:=fun s=>let B:ℕ→ℕ→ℕ:=fun m=>Nat.rec 0 (fun j v=>2*v+if s (m+j) then 1 else 0)
    ∃ T:ℕ,∀ m≥T,B m 3≠4 ∧ B m 3≠2 ∧ B m 4≠6 ∧ B m 7≠63
  let digit:ℝ→ℕ→Bool:=fun y n=>decide (⌊(2:ℝ)^(n+1)*y⌋₊≠2*⌊(2:ℝ)^n*y⌋₊)
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ y∈Ioo (5/12:ℝ) (3/7),f y=y → (IsLocalMax (fun t=>f t-t) y → words (digit y)) ∧ (IsLocalMin (fun t=>f t-t) y → words (fun n=> !digit y n))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a048820_R1.H3:=by
  intro few exclude tangent digits f hf s hs fs t ht ft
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
    obtain ⟨y,wy,fy,side⟩:=tangent f hf a wa b wb fa fb lt (few f hf a wa b wb fa fb lt)
    obtain ⟨up,down⟩:=digits f hf y wy fy
    apply exclude f hf
    exact ⟨y,wy,fy,side.elim (fun m=>Or.inl ⟨m,up m⟩) (fun m=>Or.inr ⟨m,down m⟩)⟩
  have eq:=le_antisymm (le_of_not_gt (no _ _ wt ws gt gs)) (le_of_not_gt (no _ _ ws wt gs gt))
  have same:=(div_eq_div_iff (by linarith [hs.2] : 12-5*s≠0) (by linarith [ht.2] : 12-5*t≠0)).mp eq
  linarith only [same]
end OMA.R_oeis_a048820_R1_H3_R17
