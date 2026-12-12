import OMAReductions.R_oeis_a048820_R1
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1

/-! The 12-bit words of a lower-half fixed point are counted after its initial five digits.
Any interval between distinct fixed points contains a fixed point at which one word exceeds
a frequency of 1/3427 infinitely often. Uniform frequency would be 1/4096. The remaining
digit-frequency bound suffices for uniqueness. Credit: @Oceanswave, using the five-branch
identity of @julianibarz. -/
namespace OMA.R_oeis_a048820_R1_H3_R10
open Set OMA.S_oeis_a048820

private theorem transfer {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) 1) (cross : f t=(4+t)/(12-5*t)) :
    let x:=(5-2*t)/(12-5*t)
    x∈Ioo (0:ℝ) (1/2) ∧ f x=x := by
  have den : 0<12-5*t:=by linarith [ht.2]
  obtain val_:=OMA.R_oeis_a048820_R1.branch_value hf ⟨ht.1.le,ht.2.le⟩
  rw [cross] at val_
  refine ⟨⟨div_pos (by linarith [ht.2]) den,(div_lt_iff₀ den).mpr (by linarith [ht.2])⟩,val_.trans ?_⟩
  apply (div_eq_div_iff (by norm_num : (32:ℝ)≠0) den.ne').mpr
  rw [add_mul,div_mul_cancel₀ _ den.ne']
  ring

def H1 : Prop :=
  let count := fun (x : ℝ) (m i : ℕ) =>
    ((Finset.range m).filter fun t => (⌊(2:ℝ)^(12*m)*(32*x-13)⌋₊ / 4096^t)%4096=i).card
  ∀ f : ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ x∈Ioo (0:ℝ) (1/2), f x=x →
    ∀ i : Fin 4096,∃ B : ℕ,∀ m>B,3427*count x m i ≤ m

def H2 : Prop :=
  let count := fun (x : ℝ) (m i : ℕ) =>
    ((Finset.range m).filter fun t => (⌊(2:ℝ)^(12*m)*(32*x-13)⌋₊ / 4096^t)%4096=i).card
  ∀ f : ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ a∈Ioo (0:ℝ) (1/2), f a=a →
    ∀ b∈Ioo (0:ℝ) (1/2), f b=b → a<b → ∃ x∈Icc a b, f x=x ∧
      ∃ i : Fin 4096,∀ B : ℕ,∃ m>B,m < 3427*count x m i

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1.H3 := by
  intro sparse recurrent f hf s hs fs t ht ft
  have no (a b : ℝ) (ha : a∈Ioo (0:ℝ) (1/2)) (hb : b∈Ioo (0:ℝ) (1/2))
      (fa : f a=a) (fb : f b=b) (lt : a<b) : False := by
    obtain ⟨x,hx,fx,i,often⟩:=recurrent f hf a ha fa b hb fb lt
    obtain ⟨B,low⟩:=sparse f hf x ⟨ha.1.trans_le hx.1,hx.2.trans_lt hb.2⟩ fx i
    obtain ⟨m,late,high⟩:=often B
    exact (not_lt_of_ge (low m late)) high
  obtain ⟨ha,fa⟩:=transfer hf hs fs
  obtain ⟨hb,fb⟩:=transfer hf ht ft
  have equal : (5-2*s)/(12-5*s)=(5-2*t)/(12-5*t):=by
    rcases lt_trichotomy ((5-2*s)/(12-5*s)) ((5-2*t)/(12-5*t)) with lt|eq|lt
    · exact (no _ _ ha hb fa fb lt).elim
    · exact eq
    · exact (no _ _ hb ha fb fa lt).elim
  have cross:=(div_eq_div_iff (by linarith [hs.2] : 12-5*s≠0) (by linarith [ht.2] : 12-5*t≠0)).mp equal
  nlinarith only [cross]
end OMA.R_oeis_a048820_R1_H3_R10
