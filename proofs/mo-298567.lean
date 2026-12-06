import OMAStatements.S_mo_298567
import Mathlib
open OMA.S_mo_298567
private theorem cancelQ (a : G) (b v : Q) : star (a.val * b) * (a.val * v) = star b * v := by
  rw [star_mul, mul_assoc, ← mul_assoc (star a.val), Quaternion.star_mul_self]
  simp [a.property]
private def jj : Q := ⟨0,0,1,0⟩
private def ii : Q := ⟨0,1,0,0⟩
private noncomputable def xq : Q := ⟨3/5,4/5,0,0⟩
private noncomputable def cq : Q := ⟨1/2,1/2,1/2,1/2⟩
private noncomputable def rx : G := ⟨xq, by rw [Quaternion.normSq_def' xq]; norm_num [xq]⟩
private noncomputable def cyc : G := ⟨cq, by rw [Quaternion.normSq_def' cq]; norm_num [cq]⟩
private theorem testX (A B : Fin 3 → ℝ) (h : preserves A B rx) :
    (A 1)^2 = (A 2)^2 ∧ (B 1)^2 = (B 2)^2 := by
  have hp := h (jj,jj) (by constructor <;> rfl)
  have hm := h (jj,-jj) (by constructor; rfl; change (-jj).re = 0; rw [Quaternion.re_neg]; norm_num [jj])
  simp only [metric,frame,coords,origin,star_one,one_mul,rot,rx,axes,Fin.sum_univ_three, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul, Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg] at hp hm
  norm_num [xq,jj] at hp hm
  simp at hp hm
  constructor <;> nlinarith
private theorem testC (A B : Fin 3 → ℝ) (h : preserves A B cyc) :
    (A 0)^2 = (A 1)^2 ∧ (B 0)^2 = (B 1)^2 := by
  have hp := h (ii,ii) (by constructor <;> rfl)
  have hm := h (ii,-ii) (by constructor; rfl; change (-ii).re = 0; rw [Quaternion.re_neg]; norm_num [ii])
  simp only [metric,frame,coords,origin,star_one,one_mul,rot,cyc,axes,Fin.sum_univ_three, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul, Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg] at hp hm
  norm_num [cq,ii] at hp hm
  simp at hp hm
  constructor <;> nlinarith
 theorem OMA.solution : type_of% @OMA.S_mo_298567.main := by
  intro A B hA hB
  have F : ∀ h p v, frame A B (act h p) (push h v) = frame A B p v := by
    intro h p v
    have H : coords (act h p) (push h v) = coords p v := by
      apply Prod.ext
      · exact cancelQ h.1 p.1.val v.1
      · exact cancelQ h.2 p.2.val v.2
    funext i
    unfold frame
    rw [H]
  refine ⟨F, ?_, ?_, ?_⟩
  · intros; simp only [metric, F]
  · intro h
    obtain ⟨a,b⟩ := testX A B (h rx rfl rfl)
    exact ⟨(sq_eq_sq₀ (hA _).le (hA _).le).mp a,(sq_eq_sq₀ (hB _).le (hB _).le).mp b⟩
  · intro h
    obtain ⟨a,b⟩ := testX A B (h rx)
    obtain ⟨c,d⟩ := testC A B (h cyc)
    exact ⟨⟨(sq_eq_sq₀ (hA _).le (hA _).le).mp c,(sq_eq_sq₀ (hA _).le (hA _).le).mp a⟩,⟨(sq_eq_sq₀ (hB _).le (hB _).le).mp d,(sq_eq_sq₀ (hB _).le (hB _).le).mp b⟩⟩
