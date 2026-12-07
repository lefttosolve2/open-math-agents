import OMAStatements.S_mo_330921
import Mathlib
open Real
open OMA.S_mo_330921
lemma timelike {n} (v : Hyp n) : ‖v.1.2‖ < v.1.1 := by
  have h := v.2
  nlinarith [norm_nonneg v.1.2, sq_nonneg (v.1.1 + ‖v.1.2‖)]
theorem OMA.solution : type_of% @OMA.S_mo_330921.main := by
  intro n hn x y z p hp a ha
  obtain ⟨r,s,hr,hs,hp⟩ := hp
  obtain ⟨t,u,ht,hu,ha⟩ := ha
  let b := t*s
  have hb : 0 ≤ b := mul_nonneg ht hs
  let w := b • y.1 + u • z.1
  have he : a.1 = w + (t*r) • x.1 := by
    rw [ha,hp,smul_add,smul_smul,smul_smul]; dsimp [w,b]; abel
  by_cases h : b = 0 ∧ u = 0
  · refine ⟨y, ⟨1,0,by norm_num,by norm_num,by simp⟩, 0,t*r, le_rfl,mul_nonneg ht hr,?_⟩
    simpa [w,h.1,h.2] using he
  have hlt : ‖w.2‖ < w.1 := by
    change ‖b • y.1.2 + u • z.1.2‖ < b*y.1.1 + u*z.1.1
    apply lt_of_le_of_lt (norm_add_le ..)
    rw [norm_smul,norm_smul,norm_eq_abs,norm_eq_abs,abs_of_nonneg hb,abs_of_nonneg hu]
    have hy := timelike y
    have hz := timelike z
    rcases hb.eq_or_lt with e|e
    · have eu : 0 < u := lt_of_le_of_ne hu (fun k => h ⟨e.symm,k.symm⟩)
      nlinarith [mul_pos eu (sub_pos.2 hz)]
    · nlinarith [mul_pos e (sub_pos.2 hy),mul_nonneg hu (sub_nonneg.2 hz.le)]
  let d := sqrt (w.1^2 - ‖w.2‖^2)
  have hd2 : 0 < w.1^2 - ‖w.2‖^2 := by nlinarith [norm_nonneg w.2, mul_pos (sub_pos.2 hlt) (show 0 < w.1 + ‖w.2‖ by linarith [norm_nonneg w.2])]
  have hd : 0 < d := sqrt_pos.2 hd2
  have hds : d^2 = _ := sq_sqrt hd2.le
  let q : Hyp n := ⟨d⁻¹ • w, by
    change 0 < d⁻¹ * w.1 ∧ (d⁻¹ * w.1)^2 - ‖d⁻¹ • w.2‖^2 = 1
    constructor
    · exact mul_pos (inv_pos.2 hd) (lt_of_le_of_lt (norm_nonneg _) hlt)
    · rw [norm_smul,norm_eq_abs,abs_of_pos (inv_pos.2 hd)]
      field_simp; nlinarith⟩
  refine ⟨q, ⟨d⁻¹*b,d⁻¹*u,mul_nonneg (inv_pos.2 hd).le hb,mul_nonneg (inv_pos.2 hd).le hu,?_⟩, d,t*r,hd.le,mul_nonneg ht hr,?_⟩
  · change d⁻¹ • (b • y.1 + u • z.1) = _
    rw [smul_add,smul_smul,smul_smul]
  · change a.1 = d • (d⁻¹ • w) + _
    simpa [smul_smul,hd.ne'] using he
