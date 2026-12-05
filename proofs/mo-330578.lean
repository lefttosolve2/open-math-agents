import OMAStatements.S_mo_330578
import Mathlib

open OMA.S_mo_330578

theorem OMA.solution : type_of% @OMA.S_mo_330578.main := by
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hp := Real.exp_pos (-1)
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩; simp [orbit]
  · intro p t
    have h : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by simpa using (hasDerivAt_id t).neg.exp
    convert (h.mul_const p.1).prodMk ((h.mul_const (p.2-p.1^2)).add ((h.mul_const p.1).pow 2)) using 1 <;> simp [field, orbit] <;> ring
  · intro p
    have h := Real.tendsto_exp_neg_atTop_nhds_zero
    simpa [orbit] using (h.mul_const p.1).prodMk_nhds ((h.mul_const (p.2-p.1^2)).add ((h.mul_const p.1).pow 2))
  · intro p h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change -p.1 = 0 at hx
    change -p.2 - p.1^2 = 0 at hy
    change p.2 = 0
    rw [neg_eq_zero.mp hx] at hy
    linarith
  · intro K hc hi p hpk
    let V : Plane → ℝ := fun q => q.1^2 + (q.2-q.1^2)^2
    have hv : Continuous V := by dsimp [V]; fun_prop
    obtain ⟨q,hq,hm⟩ := hc.exists_isMaxOn ⟨p,hpk⟩ hv.continuousOn
    have hq' : q ∈ orbit 1 '' K := by rwa [hi 1 (by norm_num)]
    obtain ⟨r,hr,hrq⟩ := hq'
    have scale : V q = Real.exp (-1)^2 * V r := by rw [← hrq]; simp [V,orbit]; ring
    have hrle := isMaxOn_iff.mp hm r hr
    have hple := isMaxOn_iff.mp hm p hpk
    have hr0 : 0 ≤ V r := by dsimp [V]; positivity
    have hsmall : Real.exp (-1)^2 < 1 := by nlinarith [mul_pos hp (sub_pos.mpr he)]
    have hz : V r = 0 := by by_contra hn; nlinarith [mul_pos (sub_pos.mpr hsmall) (lt_of_le_of_ne hr0 (Ne.symm hn))]
    rw [hz,mul_zero] at scale
    rw [scale] at hple
    change p.1^2 + (p.2-p.1^2)^2 ≤ 0 at hple
    have hx : p.1^2 = 0 := by nlinarith [sq_nonneg (p.2-p.1^2),sq_nonneg p.1]
    rw [hx] at hple
    change p.2 = 0
    nlinarith [sq_nonneg p.2]
  · rintro ⟨d,i,e,hd,hm⟩
    have hh := hm (1,0) rfl 1 (by norm_num)
    have hmem := hd (e 1 (i (1,0)))
    rw [hh] at hmem
    change Real.exp (-1) * (0-1^2) + (Real.exp (-1)*1)^2 = 0 at hmem
    nlinarith [mul_pos hp (sub_pos.mpr he)]
