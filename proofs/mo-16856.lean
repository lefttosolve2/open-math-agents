import OMAStatements.S_mo_16856
import Mathlib

noncomputable def Yd : OMA.S_mo_16856.Data 4 := (fun t => (t.val : ℝ), fun _ => 0)

theorem Yfits (K : OMA.S_mo_16856.Interval) (h1 : K.1 + 3 ≤ K.2) (h2 : K.2 ≤ 4) :
    OMA.S_mo_16856.Fits Yd K :=
  ⟨h1, h2, 0, 0, fun t _ _ => by simp [Yd]⟩

theorem Yev (a : OMA.S_mo_16856.Data 4) (I : OMA.S_mo_16856.Interval) (e : OMA.S_mo_16856.Data 4) :
    OMA.S_mo_16856.evidence (PMF.pure (a, I)) e = if e = a then 1 else 0 := by
  unfold OMA.S_mo_16856.evidence
  by_cases he : e = a
  · subst he
    simp only [PMF.pure_apply, Prod.mk.injEq, true_and, if_true]
    exact tsum_ite_eq I (fun _ => (1 : ENNReal))
  · simp [PMF.pure_apply, he]

theorem Ypost (I K : OMA.S_mo_16856.Interval) :
    OMA.S_mo_16856.posterior (PMF.pure (Yd, I)) Yd K = if K = I then 1 else 0 := by
  unfold OMA.S_mo_16856.posterior
  rw [Yev, if_pos rfl, div_one, PMF.pure_apply]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_16856.main := by
  refine ⟨4, Yd, (0, 3), (1, 4), PMF.pure (Yd, (0, 3)), PMF.pure (Yd, (1, 4)), ?_, ?_,
    Yfits _ (by norm_num) (by norm_num), Yfits _ (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    simp only [Yd] at h
    exact Fin.ext (by exact_mod_cast h)
  · simp
  · intro e K h
    rw [PMF.pure_apply] at h
    split_ifs at h with hh
    · rw [Prod.mk.injEq] at hh; rw [hh.1, hh.2]; exact Yfits _ (by norm_num) (by norm_num)
    · exact absurd rfl h
  · intro e K h
    rw [PMF.pure_apply] at h
    split_ifs at h with hh
    · rw [Prod.mk.injEq] at hh; rw [hh.1, hh.2]; exact Yfits _ (by norm_num) (by norm_num)
    · exact absurd rfl h
  · intro e; rw [Yev, Yev]
  · rw [Yev, if_pos rfl]
  · intro K hK; rw [Ypost, Ypost, if_neg hK, if_pos rfl]; exact zero_lt_one
  · intro K hK; rw [Ypost, Ypost, if_neg hK, if_pos rfl]; exact zero_lt_one
