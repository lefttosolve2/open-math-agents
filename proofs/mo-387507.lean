import OMAStatements.S_mo_387507

open OMA.S_mo_387507
open Set Finset
open scoped BigOperators

namespace Race387507

private noncomputable def v : Fin 4 → Plane := ![(0,0), (20,0), (10,2), (-1,1/2)]

private def K : Set Plane := convexHull ℝ (Set.range v)

private noncomputable def mix (w : Fin 4 → ℝ) : Plane := ∑ i, w i • v i

private def Good (w : Fin 4 → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

private lemma mem_mix (p : Plane) : p ∈ K ↔ ∃ w, Good w ∧ mix w = p := by
  constructor
  · intro hp
    rw [K, convexHull_range_eq_exists_affineCombination] at hp
    obtain ⟨s,w,hw,hs,hp⟩ := hp
    let u : Fin 4 → ℝ := fun i => if i ∈ s then w i else 0
    refine ⟨u, ⟨fun i => ?_, ?_⟩, ?_⟩
    · by_cases hi : i ∈ s <;> simp [u,hi,hw]
    · simpa [u, ← Finset.sum_filter] using hs
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hp
      simpa [mix,u,ite_smul, ← Finset.sum_filter] using hp
  · rintro ⟨w,hw,rfl⟩
    exact mem_convexHull_of_exists_fintype w v hw.1 hw.2 (fun i => mem_range_self i) rfl

private lemma vertex (i : Fin 4) : v i ∈ K := subset_convexHull ℝ _ (mem_range_self i)

private lemma compact : IsCompact K := (Set.finite_range v).isCompact_convexHull ℝ

private lemma bounds : K ⊆ Icc (-1 : ℝ) 20 ×ˢ Icc (0 : ℝ) 2 := by
  apply convexHull_min _ ((convex_Icc (-1 : ℝ) 20).prod (convex_Icc (0 : ℝ) 2))
  rintro _ ⟨i,rfl⟩
  fin_cases i <;> norm_num [v]

private lemma front (i : Fin 4) : v i ∈ frontier K := by
  apply (mem_frontier_iff_notMem_interior (vertex i)).2
  intro h
  have hh := interior_mono bounds h
  rw [interior_prod_eq, interior_Icc, interior_Icc] at hh
  fin_cases i <;> norm_num [v] at hh

private lemma inside : (interior K).Nonempty := by
  have h : Ioo (9 : ℝ) 11 ×ˢ Ioo (0 : ℝ) 1 ⊆ K := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_mix]
    refine ⟨![1-x/20-y/4,x/20-y/4,y/2,0], ⟨?_,?_⟩, ?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith [hx.1,hx.2,hy.1,hy.2]
    · simp [Fin.sum_univ_succ]; ring
    · ext <;> simp [mix,v,Fin.sum_univ_succ] <;> ring
  exact ⟨(10,1/2), interior_mono h ((subset_interior_iff_isOpen.mpr (isOpen_Ioo.prod isOpen_Ioo)) (by norm_num))⟩

private def det (p q r : Plane) : ℝ :=
  (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

private lemma cycle (p q r : Plane) : det p q r = det q r p := by
  unfold det; ring

private lemma avg (w : Fin 4 → ℝ) (hw : Good w) (q r : Plane) :
    det (mix w) q r = ∑ i, w i * det (v i) q r := by
  have hs := hw.2
  simp [Fin.sum_univ_succ] at hs
  simp [mix, det, v, Fin.sum_univ_succ]
  linear_combination (q.2*r.1-q.1*r.2) * hs

private lemma weighted (w f : Fin 4 → ℝ) (hw : Good w) (hf : ∀ i, |f i| ≤ 40) :
    |∑ i, w i * f i| ≤ 40 ∧
    (|∑ i, w i * f i| = 40 → ∀ i, 0 < w i → |f i| = 40) := by
  have hnon : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i * (40 - |f i|) :=
    fun i _ => mul_nonneg (hw.1 i) (sub_nonneg.mpr (hf i))
  have hsum : ∑ i, w i * (40 - |f i|) = 40 - ∑ i, w i * |f i| := by
    simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2]
  have hle := Finset.sum_nonneg hnon
  rw [hsum] at hle
  have ht : |∑ i, w i * f i| ≤ ∑ i, w i * |f i| := by
    simpa [abs_mul, abs_of_nonneg (hw.1 _)] using
      (Finset.abs_sum_le_sum_abs (fun i => w i * f i) Finset.univ)
  refine ⟨by linarith, fun he i hi => ?_⟩
  have hz : ∑ i, w i * (40 - |f i|) = 0 := by rw [hsum]; linarith
  have hh := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hz i (Finset.mem_univ i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt hi)) |>.symm

private lemma corner (i j k : Fin 4) :
    |det (v i) (v j) (v k)| ≤ 40 ∧
    (|det (v i) (v j) (v k)| = 40 →
      i < 3 ∧ j < 3 ∧ k < 3 ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [det,v,Fin.lt_def]

private lemma step (w : Fin 4 → ℝ) (hw : Good w) (q r : Plane)
    (h : ∀ i, |det (v i) q r| ≤ 40) :
    |det (mix w) q r| ≤ 40 ∧
    (|det (mix w) q r| = 40 → ∀ i, 0 < w i → |det (v i) q r| = 40) := by
  rw [avg w hw]
  exact weighted w _ hw h

private lemma allbound (u w z : Fin 4 → ℝ) (hu : Good u) (hw : Good w) (hz : Good z) :
    |det (mix u) (mix w) (mix z)| ≤ 40 ∧
    (|det (mix u) (mix w) (mix z)| = 40 →
      ∀ i j k, 0 < u i → 0 < w j → 0 < z k →
      i < 3 ∧ j < 3 ∧ k < 3 ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i) := by
  have h₁ (i j : Fin 4) := step z hz (v i) (v j) (fun k => (corner k i j).1)
  have h₂ (i : Fin 4) := step w hw (mix z) (v i) (fun j => by rw [cycle]; exact (h₁ i j).1)
  have h₃ := step u hu (mix w) (mix z) (fun i => by rw [cycle]; exact (h₂ i).1)
  refine ⟨h₃.1, fun he i j k hi hj hk => ?_⟩
  have e₁ := h₃.2 he i hi
  rw [cycle] at e₁
  have e₂ := (h₂ i).2 e₁ j hj
  rw [cycle] at e₂
  have e₃ := (h₁ i j).2 e₂ k hk
  obtain ⟨a,b,c,d,e,f⟩ := (corner k i j).2 e₃
  exact ⟨b,c,a,e,f,d⟩

private lemma positive (w : Fin 4 → ℝ) (hw : Good w) : ∃ i, 0 < w i := by
  by_contra! h
  have hh : ∑ i, w i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
  linarith [hw.2]

private lemma single (w : Fin 4 → ℝ) (hw : Good w) (i : Fin 4)
    (h : ∀ j, 0 < w j → j = i) : mix w = v i := by
  have hz (j : Fin 4) (hj : j ≠ i) : w j = 0 := by
    by_contra hh
    exact hj (h j (lt_of_le_of_ne (hw.1 j) (Ne.symm hh)))
  have hs : w i = 1 := by
    rw [← hw.2, Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)]
  unfold mix
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hz j hj]) (by simp), hs, one_smul]

private lemma unequal (i j k a : Fin 4) (h : i < 3 ∧ j < 3 ∧ k < 3 ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i)
    (ha : a < 3) (haj : a ≠ j) (hka : k ≠ a) : a = i := by
  omega

private lemma perimeter_bound (i j k : Fin 4)
    (h : i < 3 ∧ j < 3 ∧ k < 3 ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i) :
    perimeter (v i) (v j) (v k) < 42 := by
  have hs : Real.sqrt 104 < 11 := by
    have hh := Real.sq_sqrt (show (0:ℝ) ≤ 104 by norm_num)
    nlinarith [Real.sqrt_nonneg 104]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [Fin.lt_def] at h <;> norm_num [v,perimeter,length] <;> linarith

private lemma rival : 42 ≤ perimeter (v 0) (v 1) (v 3) := by
  change 42 ≤ Real.sqrt ((0-20)^2+(0-0)^2) + Real.sqrt ((20-(-1))^2+(0-1/2)^2) + Real.sqrt (((-1)-0)^2+(1/2-0)^2)
  norm_num
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1765 by norm_num)
  have h' := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h1 : 42 ≤ Real.sqrt 1765 := by nlinarith [Real.sqrt_nonneg 1765]
  have h2 : 2 ≤ Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  linarith

end Race387507

open Race387507 in
theorem OMA.solution : type_of% @OMA.S_mo_387507.main := by
  have fm (p : Plane) (h : p ∈ frontier K) : ∃ w, Good w ∧ mix w = p :=
    (mem_mix p).mp (compact.isClosed.closure_eq ▸ h.1)
  have area : twiceArea (v 0) (v 1) (v 2) = 40 := by
    change |(20-0)*(2-0)-(0-0)*(10-0)| = (40:ℝ)
    norm_num
  refine ⟨K, compact, convex_convexHull ℝ _, inside, ?_, ?_⟩
  · refine ⟨v 0,v 1,v 2,⟨front 0,front 1,front 2⟩,?_⟩
    rintro a b c ⟨ha,hb,hc⟩
    obtain ⟨u,hu,rfl⟩ := fm a ha
    obtain ⟨w,hw,rfl⟩ := fm b hb
    obtain ⟨z,hz,rfl⟩ := fm c hc
    rw [area]
    exact (allbound u w z hu hw hz).1
  · rintro ⟨p,q,r,⟨⟨hp,hq,hr⟩,ha⟩,hb⟩
    obtain ⟨u,hu,rfl⟩ := fm p hp
    obtain ⟨w,hw,rfl⟩ := fm q hq
    obtain ⟨z,hz,rfl⟩ := fm r hr
    have hm := ha (v 0) (v 1) (v 2) ⟨front 0,front 1,front 2⟩
    rw [area] at hm
    have H := allbound u w z hu hw hz
    have he : |det (mix u) (mix w) (mix z)| = 40 := le_antisymm H.1 hm
    obtain ⟨i,hi⟩ := positive u hu
    obtain ⟨j,hj⟩ := positive w hw
    obtain ⟨k,hk⟩ := positive z hz
    have hs := H.2 he i j k hi hj hk
    have eu := single u hu i (fun a ha => by have h := H.2 he a j k ha hj hk; exact unequal i j k a hs h.1 h.2.2.2.1 h.2.2.2.2.2)
    have ew := single w hw j (fun a ha => by have h := H.2 he i a k hi ha hk; omega)
    have ez := single z hz k (fun a ha => by have h := H.2 he i j a hi hj ha; omega)
    have hh := hb.2 (v 0) (v 1) (v 3) ⟨front 0,front 1,front 3⟩
    rw [eu,ew,ez] at hh
    linarith [rival, perimeter_bound i j k hs]
