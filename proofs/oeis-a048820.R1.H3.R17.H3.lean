import OMAReductions.R_oeis_a048820_R1_H3_R17
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
/-! With exactly two lower zeros of the displacement, the graph touches the diagonal at one of them. The sign at each endpoint comes from the crossing parametrization of @julianibarz. Credit: @Oceanswave. -/
namespace TwoLowerContacts
open OMA.S_oeis_a048820 Set
open scoped Topology

private theorem middle {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (a0:0≤a) (b1:b≤1) (ab:a < b) (change_:(f a < a ∧ b < f b) ∨ (a < f a ∧ f b < b)):
    ∃ t∈Ioo a b,f t=t:=by
  let g:=fun z=>f z-z
  have sub_:Icc a b⊆Icc (0:ℝ) 1:=fun _ h=>⟨a0.trans h.1,h.2.trans b1⟩
  have cont:ContinuousOn g (Icc a b):=(hf.1.mono sub_).sub continuousOn_id
  have ex:∃ z∈Icc a b,g z=0:=by
    rcases change_ with ⟨l,r⟩|⟨l,r⟩
    · exact intermediate_value_Icc ab.le cont (show (0:ℝ)∈Icc (g a) (g b) from ⟨sub_nonpos.mpr l.le,sub_nonneg.mpr r.le⟩)
    · exact intermediate_value_Icc' ab.le cont (show (0:ℝ)∈Icc (g b) (g a) from ⟨sub_nonpos.mpr r.le,sub_nonneg.mpr l.le⟩)
  obtain ⟨t,ht,zero⟩:=ex
  have ft:f t=t:=sub_eq_zero.mp zero
  have la:a≠t:=by rintro rfl;rcases change_ with h|h <;> linarith [h.1]
  have rb:t≠b:=by rintro rfl;rcases change_ with h|h <;> linarith [h.2]
  exact ⟨t,⟨ht.1.lt_of_ne la,ht.2.lt_of_ne rb⟩,ft⟩

theorem result:OMA.R_oeis_a048820_R1_H3_R17.H3:=by
  intro f hf a wa b wb fa fb ab only_
  have leftE:=OMA.R_oeis_a048820_R1.branch_value hf (t:=0) (by norm_num)
  have rightE:=OMA.R_oeis_a048820_R1.branch_value hf (t:=1) (by norm_num)
  rw [hf.2.1] at leftE;rw [hf.2.2.1] at rightE
  norm_num at leftE rightE
  have lE:f (5/12) < 5/12:=by linarith only [leftE]
  have rE:3/7 < f (3/7):=by linarith only [rightE]
  have low (t:ℝ) (lt_:5/12 < t) (ta:t < a):f t≤t:=by
    by_contra! sign
    obtain ⟨v,hv,fv⟩:=middle hf (by norm_num) (by linarith [wa.2]) lt_ (Or.inl ⟨lE,sign⟩)
    rcases only_ v ⟨hv.1,hv.2.trans (ta.trans wa.2)⟩ fv with rfl|rfl <;> linarith [hv.2]
  have high (t:ℝ) (bt:b < t) (tr:t < 3/7):t≤f t:=by
    by_contra! sign
    obtain ⟨v,hv,fv⟩:=middle hf (by linarith [wb.1]) (by norm_num) tr (Or.inl ⟨sign,rE⟩)
    rcases only_ v ⟨wb.1.trans (bt.trans hv.1),hv.2⟩ fv with rfl|rfl <;> linarith [hv.1]
  by_cases pos:∃ s∈Ioo a b,s < f s
  · obtain ⟨s,hs,fs⟩:=pos
    have neg (t:ℝ) (st:s < t) (tb:t < b):t≤f t:=by
      by_contra! bad
      obtain ⟨v,hv,fv⟩:=middle hf (by linarith [wa.1,hs.1]) (by linarith [wb.2]) st (Or.inr ⟨fs,bad⟩)
      rcases only_ v ⟨wa.1.trans (hs.1.trans hv.1),hv.2.trans (tb.trans wb.2)⟩ fv with rfl|rfl <;> linarith [hv.1,hv.2,hs.1]
    refine ⟨b,wb,fb,Or.inr ?_⟩
    have near:Ioo s (3/7:ℝ)∈𝓝 b:=Ioo_mem_nhds hs.2 wb.2
    filter_upwards [near] with t ht
    change f b-b≤f t-t
    rw [fb,sub_self];apply sub_nonneg.mpr
    rcases lt_trichotomy t b with lt|rfl|gt
    · exact neg t ht.1 lt
    · exact fb.ge
    · exact high t gt ht.2
  · refine ⟨a,wa,fa,Or.inl ?_⟩
    have near:Ioo (5/12:ℝ) b∈𝓝 a:=Ioo_mem_nhds wa.1 ab
    filter_upwards [near] with t ht
    change f t-t≤f a-a
    rw [fa,sub_self];apply sub_nonpos.mpr
    rcases lt_trichotomy t a with lt|rfl|gt
    · exact low t ht.1 lt
    · exact fa.le
    · exact le_of_not_gt (fun h=>pos ⟨t,⟨gt,ht.2⟩,h⟩)
end TwoLowerContacts

theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17.H3:=TwoLowerContacts.result

