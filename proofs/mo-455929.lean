import OMAStatements.S_mo_455929

open Filter Set
open scoped Topology NNReal

namespace OMA.X_mo_455929

private theorem root_gap (s a : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    0 ≤ Real.sqrt (s+a^2) - Real.sqrt s ∧ Real.sqrt (s+a^2) - Real.sqrt s ≤ a := by
  have h₁ : Real.sqrt s ≤ Real.sqrt (s+a^2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  have h₂ : Real.sqrt (s+a^2) ≤ Real.sqrt s + a := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) ha,?_⟩
    nlinarith [Real.sq_sqrt hs, mul_nonneg (Real.sqrt_nonneg s) ha]
  exact ⟨by linarith,by linarith⟩

private theorem root_lipschitz (a : ℝ) (ha : 0 < a) (c : ℝ) :
    LipschitzWith (Real.toNNReal (1/(2*a))) (fun x : ℝ => Real.sqrt (max x 0+a^2)-c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let u := Real.sqrt (max x 0+a^2)
  let v := Real.sqrt (max y 0+a^2)
  have hpos (x : ℝ) : 0 ≤ max x 0 + a^2 := add_nonneg (le_max_right _ _) (sq_nonneg _)
  have hl (x : ℝ) : a ≤ Real.sqrt (max x 0+a^2) := by
    have h := Real.sqrt_le_sqrt (show a^2 ≤ max x 0+a^2 by linarith [le_max_right x 0])
    rwa [Real.sqrt_sq ha.le] at h
  have hdiff : |u-v| * (u+v) = |max x 0-max y 0| := by
    rw [← abs_of_nonneg (show 0 ≤ u+v by positivity), ← abs_mul]
    congr 1
    rw [show (u-v)*(u+v) = u^2-v^2 by ring]
    dsimp [u,v]
    rw [Real.sq_sqrt (hpos x),Real.sq_sqrt (hpos y)]
    ring
  have hsum : 2*a ≤ u+v := by linarith [hl x,hl y]
  have hh := (mul_le_mul_of_nonneg_left hsum (abs_nonneg (u-v))).trans
    (hdiff.le.trans (abs_max_sub_max_le_abs x y 0))
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by positivity)]
  change |(u-c)-(v-c)| ≤ (1/(2*a))*|x-y|
  rw [sub_sub_sub_cancel_right,one_div,mul_comm,← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr hh

end OMA.X_mo_455929

open OMA.X_mo_455929

theorem OMA.solution : type_of% @OMA.S_mo_455929.main := by
  let a (n : ℕ) := 1 / ((n : ℝ)+1)
  let b (x : ℝ) := Real.sqrt (max x 0)
  let bN (n : ℕ) (x : ℝ) :=
    Real.sqrt (max x 0+(a n)^2) - (if Even n then a n else 0)
  let Y (n : ℕ) (t : ℝ) :=
    if Even n then 0 else (a n+t/2)^2 - (a n)^2
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨b,bN,Y,fun n => ⟨_,root_lipschitz (a n) (ha n) _⟩,?_,?_,?_⟩
  · intro K _
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [ha0.eventually (gt_mem_nhds hε)] with n hn
    intro x _
    have hg := root_gap (max x 0) (a n) (le_max_right _ _) (ha n).le
    have hb : |bN n x-b x| ≤ a n := by
      apply abs_le.mpr
      by_cases h : Even n <;> simp only [bN,b,h,if_true,if_false] <;> constructor <;> linarith [hg.1,hg.2,ha n]
    simpa [Real.dist_eq,abs_sub_comm] using hb.trans_lt hn
  · intro n
    by_cases hn : Even n
    · refine ⟨by simp [Y,hn],?_⟩
      intro t _
      simp only [Y,hn,if_true,bN,max_self,zero_add,Real.sqrt_sq (ha n).le,sub_self]
      exact (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt
    · refine ⟨by simp [Y,hn],?_⟩
      intro t ht
      have hnon : 0 ≤ (a n+t/2)^2-(a n)^2 := by
        nlinarith [mul_nonneg (ha n).le ht.1, sq_nonneg t]
      have hpos : 0 ≤ a n+t/2 := by linarith [ha n,ht.1]
      have hval : bN n (Y n t) = a n+t/2 := by
        simp [bN,Y,hn,max_eq_left hnon,Real.sqrt_sq hpos]
      rw [hval]
      simp only [Y,hn,if_false]
      apply HasDerivAt.hasDerivWithinAt
      have hh := ((((hasDerivAt_id t).div_const 2).const_add (a n)).pow 2).sub_const ((a n)^2)
      convert hh using 1 <;> simp [id_eq] <;> ring
  · rintro ⟨l,hl⟩
    have heven : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
    have hodd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
    have h0 : Tendsto (fun n : ℕ => Y (2*n) 1) atTop (𝓝 (0:ℝ)) := by
      have he : (fun n : ℕ => Y (2*n) 1) = fun _ => (0:ℝ) := by
        funext n
        simp [Y,show Even (2*n) from ⟨n,by omega⟩]
      rw [he]
      exact tendsto_const_nhds
    have h1 : Tendsto (fun n : ℕ => Y (2*n+1) 1) atTop (𝓝 (1/4 : ℝ)) := by
      have hh : (fun n : ℕ => Y (2*n+1) 1) = fun n => a (2*n+1)+1/4 := by
        funext n
        have hn : ¬ Even (2*n+1) := by rw [Nat.even_iff]; omega
        simp [Y,hn]
        ring
      rw [hh]
      simpa using (ha0.comp hodd).add_const (1/4 : ℝ)
    have hz := tendsto_nhds_unique (hl.comp heven) h0
    have hz' := tendsto_nhds_unique (hl.comp hodd) h1
    linarith
