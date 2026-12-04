import OMAStatements.S_mo_512936

open OMA.S_mo_512936

namespace OMA.Mo512936

variable {K : Type} [Field K]

set_option maxHeartbeats 1000000 in
lemma act_mul (a b c d e f g h : K) (v : V K)
    (h₁ : a*d-b*c ≠ 0) (h₂ : e*h-f*g ≠ 0) :
    act a b c d (act e f g h v) =
      act (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) v := by
  have hd : (a*e+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e+d*g) =
      (a*d-b*c)*(e*h-f*g) := by ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    simp only [act]
    rw [hd]
    field_simp [h₁, h₂]
    ring

lemma act_smul (s a b c d : K) (v : V K) (hs : s ≠ 0) :
    act (s*a) (s*b) (s*c) (s*d) v = act a b c d v := by
  have hd : (s*a)*(s*d)-(s*b)*(s*c) = s^2*(a*d-b*c) := by ring
  by_cases hn : a*d-b*c = 0
  · simp [act, hd, hn]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    all_goals
      simp only [act]
      rw [hd]
      field_simp [hs, hn]

lemma fixed_entries [CharP K 2] (a b c d : K)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (hn : a*d-b*c ≠ 0) : act a b c d (1,1,1) = (1,1,1) := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hadd : (1 : K) + 1 = 0 := by linear_combination htwo
  have hthree : (3 : K) = 1 := by linear_combination htwo
  have hneg : -(1 : K) = 1 := neg_eq_iff_add_eq_zero.mpr hadd
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    norm_num [htwo, hadd, hneg] at hn <;> norm_num [act, htwo, hadd, hneg] <;>
    simp [hneg, hthree]

lemma fixed_square [CharP K 2] (a b c d s : K)
    (hn : a*d-b*c ≠ 0) (hs : s ≠ 0)
    (ha : a^2 = s*a) (hb : b^2 = s*b) (hc : c^2 = s*c) (hd : d^2 = s*d) :
    act a b c d (1,1,1) = (1,1,1) := by
  have h01 (z : K) (hz : z^2 = s*z) : z/s = 0 ∨ z/s = 1 := by
    have hm : z*(z-s) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hm with hz | hz
    · left
      simp [hz]
    · right
      simp [sub_eq_zero.mp hz, hs]
  have hcancel (z : K) : s*(z/s) = z := by field_simp
  have hdet : (a/s)*(d/s)-(b/s)*(c/s) ≠ 0 := by
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div]
    exact div_ne_zero hn (mul_ne_zero hs hs)
  calc
    act a b c d (1,1,1) = act (a/s) (b/s) (c/s) (d/s) (1,1,1) := by
      simpa only [hcancel] using act_smul s (a/s) (b/s) (c/s) (d/s) (1,1,1) hs
    _ = (1,1,1) := fixed_entries _ _ _ _ (h01 a ha) (h01 b hb) (h01 c hc) (h01 d hd) hdet

lemma scalar_eq_one (s w : K) (hw : w ≠ 0) (he : w = s*w) : s = 1 := by
  by_contra hn
  have hh : (s-1)*w = 0 := by linear_combination -he
  exact (mul_ne_zero (sub_ne_zero.mpr hn) hw) hh

lemma no_line [CharP K 2] [IsAlgClosed K] :
    ¬ (∃ v : V K, v ≠ (0,0,0) ∧ ∀ a b c d : K, a*d-b*c ≠ 0 →
      ∃ s, act a b c d v = scale s v) := by
  rintro ⟨⟨x,y,z⟩, hv, hall⟩
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hadd (w : K) : w + w = 0 := by rw [← two_mul, htwo, zero_mul]
  obtain ⟨su, hu⟩ := hall 1 1 0 1 (by simp)
  have hux : x+y+z = su*x := by simpa [act, scale] using congrArg Prod.fst hu
  have huy : y = su*y := by simpa [act, scale, htwo] using congrArg (fun v => v.2.1) hu
  have huz : z = su*z := by simpa [act, scale] using congrArg (fun v => v.2.2) hu
  have hyz : y+z = 0 := by
    by_cases hy : y = 0
    · by_cases hz : z = 0
      · simp [hy, hz]
      · rw [scalar_eq_one su z hz huz, one_mul] at hux
        linear_combination hux
    · rw [scalar_eq_one su y hy huy, one_mul] at hux
      linear_combination hux
  obtain ⟨sl, hl⟩ := hall 1 0 1 1 (by simp)
  have hlx : x = sl*x := by simpa [act, scale] using congrArg Prod.fst hl
  have hly : y = sl*y := by simpa [act, scale, htwo] using congrArg (fun v => v.2.1) hl
  have hlz : x+y+z = sl*z := by simpa [act, scale] using congrArg (fun v => v.2.2) hl
  have hxy : x+y = 0 := by
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · simp [hx, hy]
      · rw [scalar_eq_one sl y hy hly, one_mul] at hlz
        linear_combination hlz
    · rw [scalar_eq_one sl x hx hlx, one_mul] at hlz
      linear_combination hlz
  have hx : x = y := by linear_combination hxy - hadd y
  have hz : z = y := by linear_combination hyz - hadd y
  have hy : y ≠ 0 := by
    intro hy
    exact hv (by simp [hx, hz, hy])
  have hx0 : x ≠ 0 := by simpa only [hx] using hy
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have ht0 : t ≠ 0 := fun h => ht (by simp [h])
  have ht1 : t ≠ 1 := fun h => ht (by simp [h])
  obtain ⟨s, hs⟩ := hall t 0 0 1 (by simpa using ht0)
  have hdy : y = s*y := by
    simpa [act, scale, ht0] using congrArg (fun v => v.2.1) hs
  have hdx : x * t^2 / t = s*x := by
    simpa [act, scale] using congrArg Prod.fst hs
  rw [scalar_eq_one s y hy hdy, one_mul] at hdx
  have he : x*t^2 = x*t := (div_eq_iff ht0).mp hdx
  have hzero : x*t*(t-1) = 0 := by linear_combination he
  exact (mul_ne_zero (mul_ne_zero hx0 ht0) (sub_ne_zero.mpr ht1)) hzero

end OMA.Mo512936

theorem OMA.solution : type_of% @OMA.S_mo_512936.main := by
  intro K _ _ _
  classical
  refine ⟨OMA.Mo512936.act_mul, OMA.Mo512936.act_smul, ?_, OMA.Mo512936.no_line⟩
  refine ⟨(1,1,1), by simp, ?_⟩
  rintro a b c d hn ⟨s, hs, ha, hb, hc, hd⟩
  exact OMA.Mo512936.fixed_square a b c d s hn hs ha hb hc hd
