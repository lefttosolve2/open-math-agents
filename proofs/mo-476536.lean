import OMAStatements.S_mo_476536
open OMA.S_mo_476536
open scoped NNReal

private lemma killed {Y : Type} [MetricSpace Y] [CompactSpace Y]
    {V : Submodule ℝ C(Y,ℝ)} {B : V →ₗ[ℝ] C(Y,ℝ)}
    (hr : Resolvents B) (a : C(Y,ℝ)) (ha : ∀ y, 0 ≤ a y)
    (r : ℝ) (h : 0 < r) (g : C(Y,ℝ)) :
    ∃ v : V, ∀ y, (r + a y) * v.val y - B v y = g y := by
  let M := ‖a‖
  have hm : 0 ≤ M := norm_nonneg _
  have hs : 0 < r + M := by linarith
  obtain ⟨R,hR,hL⟩ := hr (r+M) hs
  let b := ContinuousMap.const Y M - a
  have hb : ‖b‖ ≤ M := by
    apply (ContinuousMap.norm_le _ hm).mpr
    intro y
    have hy := a.norm_coe_le_norm y
    rw [Real.norm_eq_abs,abs_of_nonneg (ha y)] at hy
    change ‖M - a y‖ ≤ M
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy)]
    exact sub_le_self _ (ha y)
  let F : C(Y,ℝ) → C(Y,ℝ) := fun w => (R (g + b * w)).val
  let k : ℝ≥0 := ⟨M / (r+M), div_nonneg hm hs.le⟩
  have hf : ContractingWith k F := by
    constructor
    · change M / (r+M) < 1
      exact (div_lt_one hs).mpr (by linarith)
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm]
    change ‖F u - F v‖ ≤ M / (r+M) * ‖u-v‖
    rw [div_mul_eq_mul_div,le_div_iff₀ hs,mul_comm _ (r+M)]
    refine (hL (g+b*u) (g+b*v)).trans ?_
    rw [add_sub_add_left_eq_sub,← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  let w := ContractingWith.fixedPoint F hf
  have hw : (R (g+b*w)).val = w := hf.fixedPoint_isFixedPt
  refine ⟨R (g+b*w),fun y => ?_⟩
  have eq := hR (g+b*w) y
  rw [hw] at eq ⊢
  change (r+M)*w y - B (R (g+b*w)) y = g y + (M - a y)*w y at eq
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_476536.main := by
  intro X Y I _ _ _ _ U V D A B L hA hB hr hu hv hd ht hs e a ha he htotal
  have prod (u : U) (v : V) (x : X) (y : Y) :
      L ⟨tensor u.val v.val,ht u v⟩ (x,y) =
        v.val y * A y u x + u.val x * B v y := by
    obtain ⟨u',v',hu',hv',heq⟩ := hs ⟨tensor u.val v.val,ht u v⟩ x y
    have eu : u' = v.val y • u := by
      apply Subtype.ext
      ext z
      rw [hu']
      exact mul_comm _ _
    have ev : v' = u.val x • v := by
      apply Subtype.ext
      ext z
      rw [hv']
      rfl
    rw [heq,eu,ev,map_smul,map_smul]
    rfl
  refine ⟨?_,?_,hd,?_⟩
  · obtain ⟨u,hu1,hu0⟩ := hu
    obtain ⟨v,hv1,hv0⟩ := hv
    refine ⟨⟨tensor u.val v.val,ht u v⟩,?_,?_⟩
    · ext ⟨x,y⟩
      change u.val x * v.val y = 1
      simp [hu1,hv1]
    · ext ⟨x,y⟩
      simp [prod,hu0,hv0]
  · intro f z hz hm
    obtain ⟨x,y⟩ := z
    obtain ⟨u,v,hu',hv',heq⟩ := hs f x y
    rw [heq]
    exact add_nonpos (hA y u x (hu' x ▸ hz) (fun z => by rw [hu',hu']; exact hm (z,y)))
      (hB v y (hv' y ▸ hz) (fun z => by rw [hv',hv']; exact hm (x,z)))
  intro r h
  apply htotal
  intro i g
  obtain ⟨v,hv'⟩ := killed hr (a i) (ha i) r h g
  refine LinearMap.mem_range.mpr ⟨⟨tensor (e i).val v.val,ht (e i) v⟩,?_⟩
  ext ⟨x,y⟩
  change r * ((e i).val x * v.val y) - L ⟨_,ht (e i) v⟩ (x,y) = (e i).val x * g y
  rw [prod,he,← hv' y]
  ring

