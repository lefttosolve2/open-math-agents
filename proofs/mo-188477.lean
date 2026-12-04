import OMAStatements.S_mo_188477

open OMA.S_mo_188477 Set MeasureTheory
set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_mo_188477.main := by
  classical
  intro d n p f g c₁ c₂ B hn _ hbox _ _ density hB herr
  let S := stdSimplex ℝ (Fin n)
  let L := barycenter p
  let K := sampleHull p
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hS : IsCompact S := isCompact_stdSimplex _ _
  have hK : IsCompact K := hS.image hL
  have bary (w : Fin n → ℝ) (j : Fin d) : L w j=∑ i,w i*p i j := by simp [L,barycenter,LinearMap.sum_apply,Finset.sum_apply]
  have inside : K ⊆ Icc 0 1 := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨fun j => ?_,fun j => ?_⟩
    · change 0≤L w j
      rw [bary]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hbox i).1 j)
    · change L w j≤1
      rw [bary,←hw.2]
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw.1 i) ((hbox i).2 j)
  have sample (i : Fin n) : p i∈K := by
    refine ⟨Pi.single i 1,single_mem_stdSimplex _ _,?_⟩
    funext j
    rw [show barycenter p (Pi.single i 1) j = _ from bary _ _]
    simp [Pi.single_apply,ite_mul]
  have count : sampleCount p K=n := by simp [sampleCount,sample]
  have vol : volume.real K≤c₂ := by
    have h := (density K ((convex_stdSimplex ℝ (Fin n)).linear_image L) inside (by simpa [count] using hn)).2
    rw [count] at h
    have hn' : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    rwa [mul_div_cancel_left₀ _ hn'] at h
  let F (v : Space d → ℝ) (w : Fin n → ℝ) := ∑ i,w i*v (p i)
  have cf (v : Space d → ℝ) : Continuous (F v) := by dsimp [F]; fun_prop
  let fiber (x : Space d) := S ∩ L ⁻¹' {x}
  have hc (v : Space d → ℝ) (x : Space d) : IsCompact (F v '' fiber x) :=
    (hS.inter_right (isClosed_singleton.preimage hL)).image (cf v)
  have minw (v : Space d → ℝ) {x : Space d} (hx : x∈K) :
      ∃ w∈fiber x,F v w=interpolant p v x := by
    obtain ⟨u,hu,he⟩ := hx
    have H : (F v '' fiber x).Nonempty := ⟨_,u,⟨hu,he⟩,rfl⟩
    exact (hc v x).isClosed.csInf_mem H (hc v x).bddBelow
  have low (v : Space d → ℝ) {x : Space d} {w : Fin n → ℝ} (hw : w∈fiber x) :
      interpolant p v x ≤ F v w := csInf_le (hc v x).bddBelow ⟨w,hw,rfl⟩
  have meas (v : Space d → ℝ) : Measurable (interpolant p v) := by
    apply measurable_of_Iic
    intro a
    let D := L '' (S ∩ F v ⁻¹' Iic a)
    have hd : IsCompact D := (hS.inter_right (isClosed_Iic.preimage (cf v))).image hL
    have he : interpolant p v ⁻¹' Iic a=D ∪ (if 0≤a then Kᶜ else ∅) := by
      ext x
      by_cases hx : x∈K
      · have hx' : x∉(if 0≤a then Kᶜ else ∅) := by split_ifs <;> simp [hx]
        simp only [mem_preimage,mem_Iic,mem_union,hx',or_false]
        constructor
        · intro h
          obtain ⟨w,hw,hm⟩ := minw v hx
          exact ⟨w,⟨hw.1,hm.le.trans h⟩,hw.2⟩
        · rintro ⟨w,hw,rfl⟩; exact (low v ⟨hw.1,rfl⟩).trans hw.2
      · have hd' : x∉D := fun ⟨w,hw,he⟩ => hx ⟨w,hw.1,he⟩
        have hem : fiber x=∅ := eq_empty_iff_forall_notMem.mpr fun w hw => hx ⟨w,hw.1,hw.2⟩
        have z : interpolant p v x=0 := by change sInf (F v '' fiber x)=_; simp [hem]
        simp [hd',z,hx]
    rw [he]
    exact hd.isClosed.measurableSet.union (by split_ifs; exact hK.isClosed.measurableSet.compl; exact MeasurableSet.empty)
  have near (v u : Space d → ℝ) (hu : ∀ i,v (p i)-u (p i)≤B) {x : Space d} (hx : x∈K) :
      interpolant p v x-interpolant p u x≤B := by
    obtain ⟨w,hw,he⟩ := minw u hx
    have sm : (∑ i,w i*(v (p i)-u (p i)))≤∑ i,w i*B :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hw.1.1 i)
    rw [←Finset.sum_mul,hw.1.2,one_mul] at sm
    simp only [mul_sub,Finset.sum_sub_distrib] at sm
    linarith only [low v hw,he,sm]
  have bound (x : Space d) (hx : x∈K) : (interpolant p f x-interpolant p g x)^2≤B^2 := by
    have a := near f g (fun i => (abs_le.mp (herr i)).2) hx
    have b := near g f (fun i => (by linarith only [(abs_le.mp (herr i)).1])) hx
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact abs_le.mpr ⟨by linarith,a⟩)
  let h (x : Space d) := (interpolant p f x-interpolant p g x)^2
  have ih : IntegrableOn h K := IntegrableOn.of_bound hK.measure_lt_top
    (((meas f).sub (meas g)).pow_const 2 |>.aestronglyMeasurable) (C := B^2)
    ((ae_restrict_mem hK.isClosed.measurableSet).mono fun x hx => by change ‖(interpolant p f x-interpolant p g x)^2‖≤B^2; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact bound x hx)
  refine ⟨ih,?_⟩
  calc
    _ ≤ ∫ _ in K,B^2 := setIntegral_mono_on ih (integrableOn_const hK.measure_ne_top) hK.isClosed.measurableSet bound
    _ ≤ _ := by rw [setIntegral_const,smul_eq_mul]; exact mul_le_mul_of_nonneg_right vol (sq_nonneg _)
