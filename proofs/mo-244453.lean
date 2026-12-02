import OMAStatements.S_mo_244453
import Mathlib

namespace D8Sympl

noncomputable section

open scoped Matrix.Norms.Operator ContDiff
open Matrix OMA.S_mo_244453
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
local instance : AddCommGroup M := (Matrix.linftyOpNormedAddCommGroup : NormedAddCommGroup M).toAddCommGroup
local instance : Module ℝ M := (Matrix.linftyOpNormedSpace : NormedSpace ℝ M).toModule
local instance : TopologicalSpace M :=
  (Matrix.linftyOpNormedAddCommGroup : NormedAddCommGroup M).toUniformSpace.toTopologicalSpace
local instance : Module ℝ ℝ := (NormedAlgebra.toNormedSpace ℝ : NormedSpace ℝ ℝ).toModule
noncomputable def tr : BoundedMap M ℝ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
@[simp] lemma tr_apply (A : M) : tr A=A.trace := rfl
noncomputable def trSq (A : M) : ℝ := (A*A).trace
lemma trSq_smooth : ContDiff ℝ ∞ trSq := by
  exact tr.contDiff.comp (contDiff_id.mul contDiff_id)
lemma tr_smooth : ContDiff ℝ ∞ (fun A : M => A.trace) := tr.contDiff
lemma tr_deriv (A : M) : fderiv ℝ (fun A : M => A.trace) A=tr := tr.hasFDerivAt.fderiv
lemma trSq_deriv (A B : M) : fderiv ℝ trSq A B=2*(A*B).trace := by
  have hd := tr.hasFDerivAt.comp A ((hasFDerivAt_id A).mul' (hasFDerivAt_id A))
  change fderiv ℝ (fun A : M => tr (A*A)) A B=_
  simp only [Function.comp_def,Pi.mul_apply,id_eq] at hd
  rw [hd.fderiv]
  change (A*B+B*A).trace=2*(A*B).trace
  rw [Matrix.trace_add,Matrix.trace_mul_comm B A]
  ring
lemma trSq_cyclic (A B : M) : trSq (A*B)=trSq (B*A) := by
  simpa only [trSq,mul_assoc] using Matrix.trace_mul_cycle A (B*A) B

lemma deriv_curve (H : M → M) (hH : DifferentiableAt ℝ H 0) (A : M) :
    HasDerivAt (fun t : ℝ => 2*((t • A)*H (t • A)).trace) (2*(A*H 0).trace) 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • A) A 0 := by
    convert! (hasDerivAt_id (0 : ℝ)).smul_const A using 1 <;> simp
  have hh := hH.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hp := hl.mul hh
  have ht := tr.hasFDerivAt.comp_hasDerivAt 0 hp
  convert! ht.const_mul 2 using 1 <;> simp

lemma force_scalar (H : M → M) (hH : DifferentiableAt ℝ H 0)
    (hi : ∀ A B : M, 2*((A*B)*H (A*B)).trace=2*((B*A)*H (B*A)).trace) :
    H 0=(H 0 0 0) • (1 : M) := by
  have hd : ∀ A B : M, 2*((A*B)*H 0).trace=2*((B*A)*H 0).trace := by
    intro A B
    have he : (fun t : ℝ => 2*((t • (A*B))*H (t • (A*B))).trace)=
        (fun t : ℝ => 2*((t • (B*A))*H (t • (B*A))).trace) := by
      funext t
      simpa only [smul_mul_assoc,mul_smul_comm] using hi (t • A) B
    have ha := deriv_curve H hH (A*B)
    have hb := deriv_curve H hH (B*A)
    rw [he] at ha
    exact ha.unique hb
  have h10 := hd !![1,0;0,0] !![0,1;0,0]
  have h01 := hd !![0,0;0,1] !![0,0;1,0]
  have hdiag := hd !![0,1;0,0] !![0,0;1,0]
  norm_num [Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at h10 h01 hdiag
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_eq_mul,Matrix.one_apply] <;> linarith

open OMA.S_mo_244453
open scoped Matrix.Norms.Operator ContDiff
noncomputable def ham (form : SymplecticForm 1) (A : M) : M := (form.equiv A).symm tr
lemma ham_flat (form : SymplecticForm 1) (A : M) : form.flat A (ham form A)=tr :=
  (form.equiv A).apply_symm_apply tr
lemma ham_diff (form : SymplecticForm 1) : DifferentiableAt ℝ (ham form) 0 := by
  have hi : ContDiffAt ℝ ∞ (fun A : M => ContinuousLinearMap.inverse (form.flat A)) 0 :=
    by simpa only [Function.comp_def] using
      (contDiffAt_map_inverse (form.equiv 0)).comp 0 form.smooth.contDiffAt
  have hh := hi.clm_apply (contDiffAt_const (c:=tr))
  have he : (fun A : M => ContinuousLinearMap.inverse (form.flat A) tr)=ham form := by
    funext A
    change ContinuousLinearMap.inverse ((form.equiv A) : BoundedMap M (BoundedMap M ℝ)) tr=ham form A
    rw [ContinuousLinearMap.inverse_equiv]
    rfl
  rw [he] at hh
  exact hh.differentiableAt (by simp)

lemma no_form (form : SymplecticForm 1)
    (hc : ∀ f g : Mat 1 → ℝ, Invariant (n:=1) f → Invariant (n:=1) g → Invariant (n:=1) (poissonBracket form f g)) : False := by
  have ht : Invariant (n:=1) (fun A : Mat 1 => A.trace) := ⟨tr_smooth,Matrix.trace_mul_comm⟩
  have hq : Invariant (n:=1) (trSq : Mat 1 → ℝ) := ⟨trSq_smooth,trSq_cyclic⟩
  have hb := hc trSq (fun A : Mat 1 => A.trace) hq ht
  have hval : ∀ A : M, poissonBracket form trSq (fun A : Mat 1 => A.trace) A=
      2*(A*ham form A).trace := by
    intro A
    unfold poissonBracket
    rw [tr_deriv]
    exact trSq_deriv A _
  have hs := force_scalar (ham form) (ham_diff form) (by
    intro A B
    rw [← hval,← hval]
    exact hb.2 A B)
  have hflat := ham_flat form 0
  have heval := congrArg (fun L : BoundedMap M ℝ => L (ham form 0)) hflat
  have htrace : (ham form 0).trace=0 := by
    calc
      (ham form 0).trace=form.flat 0 (ham form 0) (ham form 0) := heval.symm
      _ = 0 := form.alternating 0 (ham form 0)
  have hc0 : ham form 0 0 0=0 := by
    have he : (ham form 0 0 0)*(2 : ℝ)=0 := by
      calc
        (ham form 0 0 0)*2=((ham form 0 0 0) • (1 : M)).trace := by
          simp [Matrix.trace_smul,Matrix.trace_one]
        _ = (ham form 0).trace := congrArg Matrix.trace hs.symm
        _ = 0 := htrace
    linarith
  have hz : ham form 0=0 := by
    calc
      ham form 0=(ham form 0 0 0) • (1 : M) := hs
      _ = 0 := by rw [hc0,zero_smul]
  rw [hz,map_zero] at hflat
  have hbad := congrArg (fun L : BoundedMap M ℝ => L !![1,0;0,0]) hflat
  norm_num [tr_apply,Matrix.trace,Fin.sum_univ_two] at hbad
lemma full : ¬ (type_of% @OMA.S_mo_244453.main) := by
  intro h
  obtain ⟨form,hf⟩ := h 1 (by decide)
  exact no_form form hf

end
end D8Sympl


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244453.main) := D8Sympl.full
