import OMAStatements.S_mo_235641
import Mathlib

/-!
For a finite graphical model, group the variables on the separator into J
and the entire observed configuration into K. Contracting the factors on the
unchanged side gives a fixed nonnegative table B. The changed side supplies
boundary weights p or q. Every measurement has the same law precisely when
the two output weight vectors are proportional with the ratio of their
partition functions. This also covers unnormalized factor graphs.

For a stochastic channel the normalized criterion becomes a linear nullspace
condition. A joint table of new source and separator weights can be converted
back to a new source marginal and conditional channel, including rows of zero
mass. Finally, for every proposed lower sensitivity bound in total variation,
it suffices to check pairs of disjointly supported separator distributions.
Thus any invisible change between distinct separator laws can be amplified
to one between laws at total variation distance one.
-/

namespace GraphicalCut
open Finset
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def output (B : J → K → ℝ) (p : J → ℝ) (k : K) := ∑ j, p j * B j k
def prob (p : J → ℝ) := (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1
noncomputable def tv (p q : J → ℝ) := (∑ j, |p j-q j|)/2

omit [Fintype K] in
theorem kernel_criterion (B : J → K → ℝ) (p q : J → ℝ) :
    output B p = output B q ↔ ∀ k, ∑ j, (p j-q j)*B j k = 0 := by
  simp [output,sub_mul,sum_sub_distrib,sub_eq_zero,funext_iff]

theorem all_tests (a b : K → ℝ) :
    (∀ t : K → ℝ, (∑ k, a k*t k) = ∑ k, b k*t k) ↔ a=b := by
  classical
  constructor
  · intro h; funext k
    simpa using h (fun x => if x=k then 1 else 0)
  · rintro rfl; simp

theorem normalized_cut (B : J → K → ℝ) (p q : J → ℝ)
    (hp : ∑ k, output B p k ≠ 0) (hq : ∑ k, output B q k ≠ 0) :
    (∀ t : K → ℝ, ∑ k, (output B p k/(∑ y, output B p y))*t k =
                   ∑ k, (output B q k/(∑ y, output B q y))*t k) ↔
      ∀ k, ∑ j, (((∑ y, output B q y)*p j-(∑ y, output B p y)*q j)*B j k)=0 := by
  rw [all_tests,funext_iff]
  apply forall_congr'; intro k
  rw [div_eq_div_iff hp hq]
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,sub_eq_zero,output]
  constructor <;> intro h <;> linarith

theorem source_channel (W : I → J → ℝ) (nonneg : ∀ i j, 0 ≤ W i j)
    (total : ∑ i, ∑ j, W i j = 1) (fallback : J → ℝ) (hf : prob fallback) :
    ∃ q : I → ℝ, ∃ C : I → J → ℝ, prob q ∧ (∀ i, prob (C i)) ∧
      (∀ i j, q i*C i j=W i j) := by
  let q i := ∑ j, W i j
  let C i j := if q i=0 then fallback j else W i j/q i
  have hq i : 0 ≤ q i := sum_nonneg fun j _ => nonneg i j
  refine ⟨q,C,⟨hq,total⟩,?_,?_⟩
  · intro i
    by_cases hi : q i=0
    · simpa [C,hi] using hf
    · refine ⟨fun j => by simpa [C,hi] using div_nonneg (nonneg i j) (hq i),?_⟩
      simp [C,hi,← Finset.sum_div,q]
  · intro i j
    by_cases hi : q i=0
    · have hle : W i j ≤ q i := single_le_sum (fun j _ => nonneg i j) (mem_univ j)
      simp [C,hi]; linarith [nonneg i j]
    · simp [C,hi]; field_simp

theorem tv_eq_zero (p q : J → ℝ) : tv p q = 0 ↔ p=q := by
  unfold tv
  rw [div_eq_zero_iff]; norm_num
  simp [sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (p i-q i)),sub_eq_zero,funext_iff]

theorem disjoint_tv {p q : J → ℝ} (hp : prob p) (hq : prob q)
    (h : ∀ j, p j=0 ∨ q j=0) : tv p q=1 := by
  have hx j : |p j-q j|=p j+q j := by
    rcases h j with hj|hj <;> simp [hj,abs_of_nonneg (hp.1 j),abs_of_nonneg (hq.1 j)]
  simp [tv,hx,sum_add_distrib,hp.2,hq.2]

/-- Removing and renormalizing the common mass preserves the ratio of output
to input total variation for every real table B. -/
theorem disjoint_reduction (B : J → K → ℝ) {p q : J → ℝ}
    (hp : prob p) (hq : prob q) (hne : p ≠ q) :
    ∃ a b : J → ℝ, prob a ∧ prob b ∧ (∀ j, a j=0 ∨ b j=0) ∧
      0 < tv p q ∧ tv (output B p) (output B q) =
        tv p q * tv (output B a) (output B b) := by
  let f j := max (p j-q j) 0
  let g j := max (q j-p j) 0
  have sub j : f j-g j=p j-q j := by
    dsimp [f,g]; rcases le_total (p j) (q j) with h|h
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
  have add j : f j+g j=|p j-q j| := by
    dsimp [f,g]; rcases le_total (p j) (q j) with h|h
    · rw [max_eq_right (by linarith),max_eq_left (by linarith),abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left (by linarith),max_eq_right (by linarith),abs_of_nonneg (by linarith)]; ring
  have eq : ∑ j, f j = ∑ j, g j := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]; simp only [sub,sum_sub_distrib,hp.2,hq.2,sub_self]
  have mass : ∑ j, f j = tv p q := by
    unfold tv; simp_rw [← add]; rw [sum_add_distrib,← eq]; ring
  have pos : 0 < tv p q := lt_of_le_of_ne (by unfold tv; positivity)
    (Ne.symm (mt (tv_eq_zero p q).mp hne))
  let a j := f j/tv p q
  let b j := g j/tv p q
  have dif j : p j-q j = tv p q*(a j-b j) := by
    dsimp [a,b]; rw [← sub]; field_simp
  refine ⟨a,b,⟨fun j => div_nonneg (le_max_right _ _) pos.le,?_⟩,
    ⟨fun j => div_nonneg (le_max_right _ _) pos.le,?_⟩,?_,pos,?_⟩
  · dsimp [a]; rw [← sum_div,mass,div_self pos.ne']
  · dsimp [b]; rw [← sum_div,← eq,mass,div_self pos.ne']
  · intro j; rcases le_total (p j) (q j) with h|h
    · left; simp [a,f,max_eq_right (by linarith : p j-q j≤0)]
    · right; simp [b,g,max_eq_right (by linarith : q j-p j≤0)]
  · have step k : output B p k-output B q k = tv p q*(output B a k-output B b k) := by
      simp only [output,← sum_sub_distrib,Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      linear_combination B j k*dif j
    unfold tv at ⊢
    simp_rw [step,abs_mul,abs_of_pos pos]
    rw [← mul_sum]; unfold tv; ring

theorem sharp_lower_bound (B : J → K → ℝ) (c : ℝ) :
    (∀ p q : J → ℝ, prob p → prob q → c*tv p q ≤ tv (output B p) (output B q)) ↔
    (∀ a b : J → ℝ, prob a → prob b → (∀ j, a j=0 ∨ b j=0) →
        c ≤ tv (output B a) (output B b)) := by
  constructor
  · intro h a b ha hb hd; simpa [disjoint_tv ha hb hd] using h a b ha hb
  · intro h p q hp hq
    by_cases he : p=q
    · subst q; simp [tv]
    obtain ⟨a,b,ha,hb,hd,ht,heq⟩ := disjoint_reduction B hp hq he
    rw [heq,mul_comm c]; exact mul_le_mul_of_nonneg_left (h a b ha hb hd) ht.le


/-- Every invisible perturbation with a genuinely different boundary law gives
two entirely disjoint input populations with identical output laws. -/
theorem invisible_iff_disjoint (B : J → K → ℝ) :
    (∃ p q, prob p ∧ prob q ∧ p ≠ q ∧ output B p = output B q) ↔
    (∃ a b, prob a ∧ prob b ∧ (∀ j, a j=0 ∨ b j=0) ∧ output B a=output B b) := by
  constructor
  · rintro ⟨p,q,hp,hq,hne,hout⟩
    obtain ⟨a,b,ha,hb,hd,ht,h⟩ := disjoint_reduction B hp hq hne
    refine ⟨a,b,ha,hb,hd,(tv_eq_zero _ _).mp ?_⟩
    rw [(tv_eq_zero _ _).mpr hout] at h
    exact (mul_eq_zero.mp h.symm).resolve_left ht.ne'
  · rintro ⟨a,b,ha,hb,hd,hout⟩
    refine ⟨a,b,ha,hb,?_,hout⟩
    intro eq
    have H := (tv_eq_zero _ _).mpr eq
    rw [disjoint_tv ha hb hd] at H
    norm_num at H

/-- The unknowns are the perturbed joint entries. Nonnegativity, unit total,
and this homogeneous set of equations give all admissible edits. The theorem
source_channel recovers the corresponding source marginals and conditionals. -/
theorem joint_edit (B : J → K → ℝ) (W V : I → J → ℝ) :
    (∀ t : K → ℝ, ∑ k, output B (fun j => ∑ i, W i j) k * t k =
                   ∑ k, output B (fun j => ∑ i, V i j) k * t k) ↔
    ∀ k, (∑ i, ∑ j, (W i j-V i j)*B j k)=0 := by
  rw [all_tests,kernel_criterion]
  apply forall_congr'; intro k
  rw [Finset.sum_comm (f:=fun i j => (W i j-V i j)*B j k)]
  simp only [← Finset.sum_sub_distrib,Finset.sum_mul]

end GraphicalCut

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K _ _ _ p q A C B h k
  calc _ = ∑ j, (∑ i, p i*A i j)*B j k := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
       _ = ∑ j, (∑ i, q i*C i j)*B j k := by simp_rw [h]
       _ = _ := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
