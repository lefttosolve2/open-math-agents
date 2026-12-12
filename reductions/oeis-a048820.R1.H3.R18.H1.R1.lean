import OMAReductions.R_oeis_a048820_R1_H3_R18
/-! One rationally checkable directed interval per rational input, with a cutoff fixed by the measured displacement. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R18_H1_R1
open Set OMA.S_oeis_a048820
def H1 : Prop := let D:=fun (f:ℝ→ℝ) (r:ℚ)=>if (r:ℝ)∈Set.Icc (0:ℝ) 1 then Set.Ioo (r:ℝ) (f r) ∪ Set.Ioo (f r) (r:ℝ) else ∅
  let I:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℕ×ℕ)=>let r:=(v.1:ℝ)/v.2;let w:=1/(v.2:ℝ)^2;if Q < v.2 ∧ v.1≤v.2 then (if dir then (if r<f r then Set.Ioo (r-w) r else ∅) else (if f r<r then Set.Ioo r (r+w) else ∅)) else ∅
  let U:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℚ⊕(ℕ×ℕ))=>match v with | .inl r=>D f r | .inr v=>I f Q dir v
  let T:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (l h:ℚ)=>∃ S:Finset (ℚ⊕(ℕ×ℕ)),∀ x∈Set.Icc l h,∃ v∈S,(x:ℝ)∈U f Q dir v
  let E:=fun (f:ℝ→ℝ) (r y:ℚ)=>∃ Q:ℕ,1/((Q:ℝ)+1)^2≤|(y:ℝ)-r| ∧ (if r < y then T f Q false y (3/7) else T f Q true (5/12) y)
  ∀ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ∀ r y:ℚ,r∈Icc 0 1 → y∈Icc (5/12:ℚ) (3/7) → (y:ℝ)=f (r:ℝ) → r≠y → E f r y
def H2 : Prop := ∀ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ∀ a∈Icc (0:ℝ) 1,∀ b∈Icc (0:ℝ) 1,a < b → f a=a → f b=b → ∃ r y:ℚ,(r:ℝ)∈Ioo a b ∧ (y:ℝ)∈Ioo a b ∧ (y:ℝ)=f (r:ℝ) ∧ (b-a)/64≤|(y:ℝ)-r|
def H3 : Prop := let D:=fun (f:ℝ→ℝ) (r:ℚ)=>if (r:ℝ)∈Set.Icc (0:ℝ) 1 then Set.Ioo (r:ℝ) (f r) ∪ Set.Ioo (f r) (r:ℝ) else ∅
  let I:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℕ×ℕ)=>let r:=(v.1:ℝ)/v.2;let w:=1/(v.2:ℝ)^2;if Q < v.2 ∧ v.1≤v.2 then (if dir then (if r<f r then Set.Ioo (r-w) r else ∅) else (if f r<r then Set.Ioo r (r+w) else ∅)) else ∅
  let U:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℚ⊕(ℕ×ℕ))=>match v with | .inl r=>D f r | .inr v=>I f Q dir v
  let T:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (l h:ℚ)=>∃ S:Finset (ℚ⊕(ℕ×ℕ)),∀ x∈Set.Icc l h,∃ v∈S,(x:ℝ)∈U f Q dir v
  let E:=fun (f:ℝ→ℝ) (r y:ℚ)=>∃ Q:ℕ,1/((Q:ℝ)+1)^2≤|(y:ℝ)-r| ∧ (if r < y then T f Q false y (3/7) else T f Q true (5/12) y)
  ∀ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ∀ a b:ℝ,5/12≤a → b≤3/7 → f a=a → f b=b → ∀ r y:ℚ,(r:ℝ)∈Ioo a b → (y:ℝ)=f (r:ℝ) → ¬E f r y
def H4 : Prop := let D:=fun (f:ℝ→ℝ) (r:ℚ)=>if (r:ℝ)∈Set.Icc (0:ℝ) 1 then Set.Ioo (r:ℝ) (f r) ∪ Set.Ioo (f r) (r:ℝ) else ∅
  let I:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℕ×ℕ)=>let r:=(v.1:ℝ)/v.2;let w:=1/(v.2:ℝ)^2;if Q < v.2 ∧ v.1≤v.2 then (if dir then (if r<f r then Set.Ioo (r-w) r else ∅) else (if f r<r then Set.Ioo r (r+w) else ∅)) else ∅
  let U:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℚ⊕(ℕ×ℕ))=>match v with | .inl r=>D f r | .inr v=>I f Q dir v
  let K:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool)=>∃ S:Finset (ℚ⊕(ℕ×ℕ)),∀ x∈Set.Icc (5/12:ℚ) (3/7),∃ v∈S,(x:ℝ)∈U f Q dir v
  ∀ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ¬(∃ a∈Ioo (5/12:ℝ) (3/7),∃ b∈Ioo (5/12:ℝ) (3/7),a < b ∧ f a=a ∧ f b=b) → ∀ Q:ℕ,∀ dir:Bool,K f Q dir
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a048820_R1_H3_R18.H1 := by
  intro tails hole reject finish f hf
  apply finish f hf
  rintro ⟨a,wa,b,wb,ab,fa,fb⟩
  have unit {x:ℝ} (w:x∈Ioo (5/12:ℝ) (3/7)):x∈Icc (0:ℝ) 1:=⟨by linarith only [w.1],by linarith only [w.2]⟩
  obtain ⟨r,y,w,h,eq,gap⟩:=hole f hf a (unit wa) b (unit wb) ab fa fb
  have r0:r∈Icc (0:ℚ) 1:=⟨by exact_mod_cast (unit wa).1.trans w.1.le,by exact_mod_cast w.2.le.trans (unit wb).2⟩
  have y0:y∈Icc (5/12:ℚ) (3/7):=⟨Rat.cast_le.mp (by push_cast;exact wa.1.le.trans h.1.le : ((5/12:ℚ):ℝ)≤(y:ℝ)),Rat.cast_le.mp (by push_cast;exact h.2.le.trans wb.2.le : (y:ℝ)≤((3/7:ℚ):ℝ))⟩
  have ne:r≠y:=by rintro rfl;rw [sub_self,abs_zero] at gap;linarith only [ab,gap]
  exact reject f hf a b wa.1.le wb.2.le fa fb r y w eq (tails f hf r y r0 y0 eq ne)
end OMA.R_oeis_a048820_R1_H3_R18_H1_R1
