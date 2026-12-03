import OMAStatements.S_mo_433323

open Finset Function OMA.S_mo_433323 Real
open scoped Real

noncomputable def c : ℝ := cos (π/8)
noncomputable def s : ℝ := cos (3*π/8)
noncomputable def u : ℝ := cos (π/4)
noncomputable def ct : Fin 16 → ℝ := ![1,c,u,s,0,-s,-u,-c,-1,-c,-u,-s,0,s,u,c]

lemma ctb (i : Fin 16) : cos ((i.val:ℝ)*(π/8))=ct i := by
  fin_cases i
  · simp [ct]
  · simp [ct,c]
  · change cos (2*(π/8))=u; rw [show (2:ℝ)*(π/8)=π/4 by ring]; rfl
  · change cos (3*(π/8))=s; rw [show (3:ℝ)*(π/8)=3*π/8 by ring]; rfl
  · change cos (4*(π/8))=0; rw [show (4:ℝ)*(π/8)=π/2 by ring]; exact cos_pi_div_two
  · change cos (5*(π/8))=-s; rw [show (5:ℝ)*(π/8)=π-3*π/8 by ring]; exact cos_pi_sub _
  · change cos (6*(π/8))=-u; rw [show (6:ℝ)*(π/8)=π-π/4 by ring]; exact cos_pi_sub _
  · change cos (7*(π/8))=-c; rw [show (7:ℝ)*(π/8)=π-π/8 by ring]; exact cos_pi_sub _
  · change cos (8*(π/8))=-1; rw [show (8:ℝ)*(π/8)=π by ring]; exact cos_pi
  · change cos (9*(π/8))=-c; rw [show (9:ℝ)*(π/8)=π/8+π by ring]; exact cos_add_pi _
  · change cos (10*(π/8))=-u; rw [show (10:ℝ)*(π/8)=π/4+π by ring]; exact cos_add_pi _
  · change cos (11*(π/8))=-s; rw [show (11:ℝ)*(π/8)=3*π/8+π by ring]; exact cos_add_pi _
  · change cos (12*(π/8))=0; rw [show (12:ℝ)*(π/8)=π/2+π by ring,cos_add_pi,cos_pi_div_two,neg_zero]
  · change cos (13*(π/8))=s; rw [show (13:ℝ)*(π/8)=2*π-3*π/8 by ring]; exact cos_two_pi_sub _
  · change cos (14*(π/8))=u; rw [show (14:ℝ)*(π/8)=2*π-π/4 by ring]; exact cos_two_pi_sub _
  · change cos (15*(π/8))=c; rw [show (15:ℝ)*(π/8)=2*π-π/8 by ring]; exact cos_two_pi_sub _

lemma cp (i j : ℕ) : cos (2*(i:ℝ)*(j:ℝ)*π/16)=ct ⟨i*j%16,Nat.mod_lt _ (by decide)⟩ := by
  have h : (i:ℝ)*(j:ℝ)=((i*j%16:ℕ):ℝ)+16*((i*j/16:ℕ):ℝ) := by exact_mod_cast (Nat.mod_add_div (i*j) 16).symm
  rw [show 2*(i:ℝ)*(j:ℝ)*π/16=((i*j%16:ℕ):ℝ)*(π/8)+((i*j/16:ℕ):ℝ)*(2*π) by linear_combination π/8*h,cos_add_nat_mul_two_pi]
  exact ctb ⟨i*j%16,Nat.mod_lt _ (by decide)⟩

lemma e16 (i j : Fin 16) :
    entry i j=(1/2:ℝ)*ct ⟨i.val*j.val%16,Nat.mod_lt _ (by decide)⟩+
      if i.val=0 ∧ j.val=0 then 2 else if i.val≠0 ∧ j.val≠0 ∧ (i=j ∨ i.val+j.val=16) then 1 else 0 := by
  unfold entry
  rw [show ((16:ℕ):ℝ)=16 by norm_num,show sqrt (16:ℝ)=4 by norm_num,cp]; ring

def ch (j : Fin 4) : Fin 16 := ⟨4*j.val+1,by have := j.isLt; omega⟩
noncomputable def wt : Fin 4 → ℝ := ![s,1+c,-s,-(1+c)]

lemma uc : c^2+s^2=1 := by
  have hs : s=sin (π/8) := by unfold s; rw [show 3*π/8=π/2-π/8 by ring,cos_pi_div_two_sub]
  simpa [c,hs] using cos_sq_add_sin_sq (π/8)

lemma cP : 0<c := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
lemma sP : 0<s := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
lemma sC : s<c := strictAntiOn_cos ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ (by linarith [pi_pos])

lemma vr (k : Fin 16) : (∑ j : Fin 4, wt j*entry k (ch j))=0 := by
  rw [Fin.sum_univ_four]
  change s*entry k (ch 0)+(1+c)*entry k (ch 1)+(-s)*entry k (ch 2)+(-(1+c))*entry k (ch 3)=0
  simp only [e16]
  fin_cases k <;> norm_num [ch,ct,Fin.isValue] <;> nlinarith [uc]

lemma r1 (j : Fin 4) : entry 1 (ch j)=(![1+c/2,-s/2,-c/2,s/2] : Fin 4 → ℝ) j := by
  rw [e16]; fin_cases j <;> norm_num [ch,ct,show (1:Fin 16).val=1 by decide] <;> ring

lemma vd : Injective (fun j : Fin 4 => fun i : Fin 16 => (entry i (ch j) : ℂ)) := by
  intro j l he
  have hr := congrArg (fun v : Fin 16 → ℂ => (v 1).re) he
  change (↑(entry 1 (ch j)) : ℂ).re=(↑(entry 1 (ch l)) : ℂ).re at hr
  simp only [Complex.ofReal_re,r1] at hr
  fin_cases j <;> fin_cases l <;> simp at hr ⊢ <;> linarith [cP,sP,sC]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433323.main) := by
  intro h
  have hf : ¬ LinearIndepOn ℂ id (candidateColumns 16) := by
    intro hl
    let idx : Fin 4 → candidateColumns 16 := fun j => ⟨fun i => (entry i (ch j) : ℂ),⟨⟨ch j,by simp [ch]⟩,rfl⟩⟩
    have hl' : LinearIndependent ℂ (fun j : Fin 4 => fun i : Fin 16 => (entry i (ch j) : ℂ)) :=
      hl.comp idx (fun _ _ he => vd (congrArg Subtype.val he))
    have rel : (∑ j : Fin 4, (wt j : ℂ) • (fun i : Fin 16 => (entry i (ch j) : ℂ)))=0 := by
      funext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,←Complex.ofReal_mul,
        ←Complex.ofReal_sum,Complex.ofReal_eq_zero]
      exact vr i
    have hre := congrArg Complex.re (Fintype.linearIndependent_iff.mp hl' _ rel (1 : Fin 4))
    simp [wt] at hre; linarith [cP]
  exact hf (by simpa using h 4)
