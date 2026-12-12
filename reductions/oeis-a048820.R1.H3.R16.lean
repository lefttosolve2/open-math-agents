import OMAReductions.R_oeis_a048820_R1
/-! Gayfulin and Shulga proved exponent two for the smallest and largest lower fixed points (Acta Arith. 195, 2020). We give a Lean proof via rational fan flatness, one-sided repulsion and Farey height growth. The crossing parametrization is due to @julianibarz. Formalization: @Oceanswave. -/
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace OMA.R_oeis_a048820_R1_H3_R16
open OMA.S_oeis_a048820 Set
def H1 : Prop := let two:ℝ→Prop:=fun x=>∀ ε:ℝ,0<ε → ∃ Q:ℕ,∀ r:ℚ,Q≤r.den → 1/(r.den:ℝ)^(2+ε)≤|x-(r:ℝ)|
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ l∈Ioo (5/12:ℝ) (3/7),∀ u∈Ioo (5/12:ℝ) (3/7),
    f l=l → f u=u → two l → two u → l=u
def H2 : Prop := let two:ℝ→Prop:=fun x=>∀ ε:ℝ,0<ε → ∃ Q:ℕ,∀ r:ℚ,Q≤r.den → 1/(r.den:ℝ)^(2+ε)≤|x-(r:ℝ)|
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∃ l u:ℝ,l∈Ioo (5/12:ℝ) (3/7) ∧ u∈Ioo (5/12:ℝ) (3/7) ∧
    f l=l ∧ f u=u ∧ two l ∧ two u ∧ ∀ x∈Icc (5/12:ℝ) (3/7),f x=x → l≤x ∧ x≤u

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1.H3:=by
  intro uniq extrema f hf s hs fs t ht ft
  obtain ⟨l,u,hl,hu,fl,fu,el,eu,bound⟩:=extrema f hf
  have eq:=uniq f hf l hl u hu fl fu el eu
  have hit (v:ℝ) (hv:v∈Ioo (0:ℝ) 1) (cross:f v=(4+v)/(12-5*v)):
      (5-2*v)/(12-5*v)=l:=by
    have d:0<12-5*v:=by linarith [hv.2]
    have mem:(5-2*v)/(12-5*v)∈Icc (5/12:ℝ) (3/7):=
      ⟨(le_div_iff₀ d).mpr (by linarith [hv.1]),(div_le_iff₀ d).mpr (by linarith [hv.2])⟩
    have value:=OMA.R_oeis_a048820_R1.branch_value hf ⟨hv.1.le,hv.2.le⟩
    rw [cross] at value
    have fixed:f ((5-2*v)/(12-5*v))=(5-2*v)/(12-5*v):=by
      rw [value];apply (div_eq_div_iff (by norm_num : (32:ℝ)≠0) d.ne').mpr
      rw [add_mul,div_mul_cancel₀ _ d.ne'];ring
    obtain ⟨low,high⟩:=bound _ mem fixed
    exact le_antisymm (high.trans_eq eq.symm) low
  have same:=(hit s hs fs).trans (hit t ht ft).symm
  have cross:=(div_eq_div_iff (by linarith [hs.2] : 12-5*s≠0) (by linarith [ht.2] : 12-5*t≠0)).mp same
  linarith only [cross]
end OMA.R_oeis_a048820_R1_H3_R16
