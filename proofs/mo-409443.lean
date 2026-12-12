import OMAStatements.S_mo_409443
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Real Set

private lemma inc {U : Set ℝ} (cv : Convex ℝ U) {f : ℝ → ℝ} (h : ContinuousOn f U)
    (diff : ∀ x ∈ interior U, ∃ y, HasDerivAt f y x ∧ 0 ≤ y) : MonotoneOn f U := by
  apply monotoneOn_of_deriv_nonneg cv h
  · intro x hx
    obtain ⟨_,hd,_⟩ := diff x hx
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨_,hd,hy⟩ := diff x hx
    rwa [hd.deriv]

theorem OMA.solution : type_of% @OMA.S_mo_409443.main := by
  intro F H D X c d N r R hc hr hrR cf ch cd h0 pos eq endpt
  have hR : 0 < R := hr.trans_le hrR
  have mono : MonotoneOn (fun t => t*D t/H t) (Ioc 0 R) := by
    refine inc (convex_Ioc ..) ((continuousOn_id.mul (cd.mono Ioc_subset_Icc_self)).div
      (ch.mono Ioc_subset_Icc_self) (fun t ht => (pos t ht).2.ne')) ?_
    rw [interior_Ioc]
    intro t ht
    have hp := ht.1
    obtain ⟨hf,hh⟩ := pos t ⟨hp,ht.2.le⟩
    obtain ⟨cs,_,dh,dd⟩ := eq t ht
    refine ⟨_,((hasDerivAt_id' t).mul dd).div dh hh.ne',?_⟩
    apply div_nonneg _ (sq_nonneg _)
    simp only [Pi.mul_apply]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left cs hp.le,show 0 ≤ c*F t*H t by positivity,
      mul_le_mul_of_nonneg_left cs (sq_nonneg t),show 0 ≤ t*c*F t*H t by positivity]
  refine ⟨mono,?_⟩
  let m := d+2*N
  have aux : MonotoneOn (fun t => m*F t-t*H t) (Icc 0 R) := by
    refine inc (convex_Icc ..) ((continuousOn_const.mul cf).sub (continuousOn_id.mul ch)) ?_
    rw [interior_Icc]
    intro t ht
    have hp := ht.1
    have ht' : t ∈ Ioc (0:ℝ) R := ⟨hp,ht.2.le⟩
    have hh := (pos t ht').2
    have hn := (div_le_iff₀ hh).mp ((mono ht' ⟨hR,le_rfl⟩ ht.2.le).trans endpt)
    obtain ⟨_,df,dh,_⟩ := eq t ht
    refine ⟨_,(df.const_mul m).sub ((hasDerivAt_id' t).mul dh),?_⟩
    unfold m
    field_simp
    nlinarith
  have bnd : MonotoneOn (fun t => -(F t/t^m)) (Ioc 0 R) := by
    refine inc (convex_Ioc ..) (((cf.mono Ioc_subset_Icc_self).div
      (continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt ht.1)))
      (fun t ht => (rpow_pos_of_pos ht.1 m).ne')).neg) ?_
    rw [interior_Ioc]
    intro t ht
    have hp := ht.1
    have h := aux ⟨le_rfl,hR.le⟩ ⟨hp.le,ht.2.le⟩ hp.le
    simp only [h0,mul_zero,zero_mul,sub_zero,sub_nonneg] at h
    obtain ⟨_,df,_,_⟩ := eq t ht
    refine ⟨_,(df.div (Real.hasDerivAt_rpow_const (p := m) (Or.inl hp.ne'))
      (rpow_pos_of_pos hp m).ne').neg,?_⟩
    apply neg_nonneg.mpr
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [Real.rpow_sub_one hp.ne']
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h (rpow_pos_of_pos hp m).le]
  have h := neg_le_neg_iff.mp (bnd ⟨hr,hrR⟩ ⟨hR,le_rfl⟩ hrR)
  rw [div_le_div_iff₀ (rpow_pos_of_pos hR m) (rpow_pos_of_pos hr m)] at h
  change F R ≤ (R/r)^m*F r
  rw [Real.div_rpow hR.le hr.le,div_mul_eq_mul_div,le_div_iff₀ (rpow_pos_of_pos hr m)]
  rwa [mul_comm (R^m)]
