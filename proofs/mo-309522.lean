import OMAStatements.S_mo_309522

open OMA.S_mo_309522

namespace OMA.P309522

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma pd_mul {d : ℕ} (k : Fin d) (g h : E d → ℝ) (x : E d)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    pd k (fun y => g y * h y) x = g x * pd k h x + pd k g x * h x := by
  unfold pd
  rw [fderiv_fun_mul hg hh]
  simp [mul_comm]

lemma pd_sub {d : ℕ} (k : Fin d) (g h : E d → ℝ) (x : E d)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    pd k (fun y => g y - h y) x = pd k g x - pd k h x := by
  unfold pd
  rw [fderiv_fun_sub hg hh]
  simp

lemma pd_sum {d : ℕ} (k : Fin d) (g : Fin d → E d → ℝ) (x : E d)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    pd k (fun y => ∑ i, g i y) x = ∑ i, pd k (g i) x := by
  unfold pd
  rw [fderiv_fun_sum (fun i _ => hg i)]
  simp

lemma comm_core {d : ℕ} (k : Fin d) (A B f : E d → ℝ) (x : E d)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hf : DifferentiableAt ℝ f x) :
    A x * (B x * pd k f x + pd k (fun y => B y * f y) x)
      - (B x * pd k (fun y => A y * f y) x + pd k (fun y => B y * (A y * f y)) x)
    = -2 * B x * pd k A x * f x := by
  have hAf : DifferentiableAt ℝ (fun y => A y * f y) x := hA.mul hf
  rw [pd_mul k B f x hB hf, pd_mul k A f x hA hf,
    pd_mul k B (fun y => A y * f y) x hB hAf, pd_mul k A f x hA hf]
  ring

lemma comp_diff {d : ℕ} (W : E d → E d) (hW : ContDiff ℝ 2 W) (l : Fin d) :
    ContDiff ℝ 2 (fun z => W z l) := by
  have : ContDiff ℝ 2 (fun z => (EuclideanSpace.proj l : E d →L[ℝ] ℝ) (W z)) :=
    (EuclideanSpace.proj l : E d →L[ℝ] ℝ).contDiff.comp hW
  simpa using this

lemma pd_cd {d : ℕ} (k : Fin d) (g : E d → ℝ) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (pd k g) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  unfold pd
  exact h1.clm_apply contDiff_const

end OMA.P309522

theorem OMA.solution : type_of% @OMA.S_mo_309522.main := by
  intro d W hW k f hf x V
  have hWl : ∀ l : Fin d, ContDiff ℝ 2 (fun z => W z l) := OMA.P309522.comp_diff W hW
  have hpl : ∀ l : Fin d, ContDiff ℝ 1 (pd l (fun z => W z l)) :=
    fun l => OMA.P309522.pd_cd l _ (hWl l)
  have hS : ContDiff ℝ 1 (fun y => ∑ i, (W y i) ^ 2) :=
    ContDiff.sum (fun i _ => ((hWl i).of_le (by norm_num)).pow 2)
  have hP : ContDiff ℝ 1 (fun y => ∑ l, pd l (fun z => W z l) y) :=
    ContDiff.sum (fun l _ => hpl l)
  have hV : ContDiff ℝ 1 V := hS.sub hP
  have hB : ContDiff ℝ 1 (fun y => W y k) := (hWl k).of_le (by norm_num)
  have h := OMA.P309522.comm_core k V (fun y => W y k) f x
    (hV.differentiable (by norm_num) x) (hB.differentiable (by norm_num) x)
    (hf.differentiable (by norm_num) x)
  rw [h]
  have hV' : pd k V x = pd k (fun y => ∑ i, (W y i) ^ 2) x
      - ∑ l, pd k (fun y => pd l (fun z => W z l) y) x := by
    show pd k (fun y => (∑ i, (W y i) ^ 2) - ∑ l, pd l (fun z => W z l) y) x = _
    rw [OMA.P309522.pd_sub k _ _ x (hS.differentiable (by norm_num) x)
      (hP.differentiable (by norm_num) x)]
    rw [OMA.P309522.pd_sum k (fun l y => pd l (fun z => W z l) y) x
      (fun l => (hpl l).differentiable (by norm_num) x)]
  rw [hV']
