import OMAStatements.S_mo_503857
import Mathlib

open OMA.S_mo_503857 Matrix

variable {n : ℕ}

lemma inc_exists (E : Edges n) : ∃ B : Matrix (Fin n) (Fin n) ℤ,
    (∀ g : Fin (n+1) → ℝ, B.map (Int.castRingHom ℝ) *ᵥ (fun k => g k.succ - g 0)
      = fun i => g (E i).2 - g (E i).1) ∧
    (∀ i k, (E i).1 = (E i).2 → B i k = 0) ∧ (edgeConnected E → IsUnit B.det) := by
  have key : ∀ (g : Fin (n+1) → ℝ) (u : Fin (n+1)),
      ∑ k : Fin n, (if u = k.succ then (1:ℝ) else 0) * (g k.succ - g 0) = g u - g 0 := by
    intro g u
    cases u using Fin.cases with
    | zero => simp [(Fin.succ_ne_zero _).symm]
    | succ j => simp [Fin.succ_inj]
  obtain ⟨B, hB⟩ : ∃ B : Fin n → Fin n → ℤ, ∀ i, B i =
      (fun k : Fin n => if (E i).2 = k.succ then (1:ℤ) else 0)
      - (fun k : Fin n => if (E i).1 = k.succ then (1:ℤ) else 0) := ⟨_, fun _ => rfl⟩
  refine ⟨Matrix.of B, fun g => ?_, fun i k h => ?_, fun h => ?_⟩
  · funext i
    show ∑ k, (Int.castRingHom ℝ) (B i k) * (g k.succ - g 0) = _
    simp only [hB, Pi.sub_apply, map_sub, apply_ite (Int.castRingHom ℝ), map_one, map_zero,
      sub_mul, Finset.sum_sub_distrib, key g]
    ring
  · show B i k = 0
    rw [hB, h, sub_self]
    rfl
  · have H : ∀ a b, Relation.EqvGen (edgeStep E) a b →
        ((fun k : Fin n => if b = k.succ then (1:ℤ) else 0)
          - (fun k : Fin n => if a = k.succ then (1:ℤ) else 0)) ∈ Submodule.span ℤ (Set.range B) := by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        obtain ⟨i, rfl, rfl⟩ := hxy
        exact Submodule.subset_span ⟨i, hB i⟩
      | refl x => rw [sub_self]; exact zero_mem _
      | symm x y _ ih => rw [← neg_sub]; exact neg_mem ih
      | trans x y z _ _ h1 h2 =>
        have := add_mem h2 h1
        rwa [sub_add_sub_cancel] at this
    have h' : ∀ k : Fin n, ∃ c : Fin n → ℤ,
        ∑ i, c i • B i = fun j : Fin n => if k.succ = j.succ then (1:ℤ) else 0 := by
      intro k
      apply (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      convert H 0 k.succ (h k.succ) using 1
      funext j
      simp [(Fin.succ_ne_zero j).symm]
    choose C hC using h'
    have : Matrix.of C * Matrix.of B = 1 := by
      ext k j
      rw [mul_apply, one_apply]
      have := congrFun (hC k) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.succ_inj] at this
      exact this
    exact Matrix.isUnit_det_of_left_inverse this

lemma rows_data (v : Vertices n) (hv : (anchor v).det ≠ 0) (E : Edges n) :
    ((rows v E).det ≠ 0 ↔ edgeConnected E) ∧
    (edgeConnected E → |(rows v E).det| = |(anchor v).det|) := by
  obtain ⟨B, hg, -, hunit⟩ := inc_exists E
  have hr : rows v E = B.map (Int.castRingHom ℝ) * anchor v := by
    ext i j
    exact (congrFun (hg fun w => v w j) i).symm
  have hd : (rows v E).det = (B.det : ℝ) * (anchor v).det := by
    rw [hr, det_mul]
    congr 1
    exact ((Int.castRingHom ℝ).map_det B).symm
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · by_contra hc
    classical
    obtain ⟨u, hu0⟩ := not_forall.mp hc
    obtain ⟨g, hgd⟩ : ∃ g : Fin (n+1) → ℝ, ∀ w, g w =
        if Relation.EqvGen (edgeStep E) 0 w then 0 else 1 := ⟨_, fun _ => rfl⟩
    have hu1 : u ≠ 0 := by
      rintro rfl
      exact hu0 (.refl _)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hu1
    have hz : (B.map (Int.castRingHom ℝ)).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun k => g k.succ - g 0, fun h0 => ?_, ?_⟩
      · have := congrFun h0 j
        simp [hgd, hu0, Relation.EqvGen.refl] at this
      · rw [hg g]
        funext i
        have : Relation.EqvGen (edgeStep E) 0 (E i).1 ↔ Relation.EqvGen (edgeStep E) 0 (E i).2 :=
          ⟨fun h => .trans _ _ _ h (.rel _ _ ⟨i, rfl, rfl⟩),
           fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ ⟨i, rfl, rfl⟩))⟩
        simp [hgd, this]
    apply h
    rw [hr, det_mul, hz, zero_mul]
  · rw [hd]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (hunit h).ne_zero) hv
  · rcases Int.isUnit_iff.mp (hunit h) with e | e <;> simp [hd, e]

lemma norm_data (v : Vertices n) (hv : (anchor v).det ≠ 0) (E : Edges n) :
    ((normalized v E).det ≠ 0 ↔ edgeConnected E) ∧ (edgeConnected E →
      (∀ i, 0 < edgeLength v E i) ∧
      |(normalized v E).det| = |(anchor v).det| / ∏ i, edgeLength v E i) := by
  have hlen : (rows v E).det ≠ 0 → ∀ i, 0 < edgeLength v E i := fun h i =>
    (norm_nonneg _).lt_of_ne' fun h0 => h (det_eq_zero_of_row_eq_zero i fun j => by
      simpa using congrArg (fun p : Point n => p j) (norm_eq_zero.mp h0))
  have hd : (normalized v E).det = (∏ i, (edgeLength v E i)⁻¹) * (rows v E).det := by
    rw [normalized, det_mul, det_diagonal]
  have hr := rows_data v hv E
  refine ⟨⟨fun h => hr.1.mp (right_ne_zero_of_mul (hd ▸ h)), fun h => ?_⟩, fun h => ?_⟩
  · rw [hd]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
      inv_ne_zero (hlen (hr.1.mpr h) i).ne') (hr.1.mpr h)
  · have hl := hlen (hr.1.mpr h)
    refine ⟨hl, ?_⟩
    rw [hd, abs_mul, hr.2 h, Finset.prod_inv_distrib, abs_inv,
      abs_of_pos (Finset.prod_pos fun i _ => hl i), inv_mul_eq_div]

lemma exch (v : Vertices n) (hv : (anchor v).det ≠ 0) (E F : Edges n) (hE : edgeConnected E)
    (hF : edgeConnected F) (M : Square n) (hM : M * rows v E = rows v F) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, M (σ i) i ≠ 0 ∧
      edgeConnected (Function.update E i (F (σ i))) := by
  have hd : M.det ≠ 0 := fun h => (rows_data v hv F).1.mpr hF (by rw [← hM, det_mul, h, zero_mul])
  rw [det_apply] at hd
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have h1 : ∀ i, M (σ i) i ≠ 0 := fun i h => hσ (by
    rw [Finset.prod_eq_zero (f := fun j => M (σ j) j) (Finset.mem_univ i) h, smul_zero])
  refine ⟨σ, fun i => ⟨h1 i, (rows_data v hv _).1.mp ?_⟩⟩
  have h2 : rows v (Function.update E i (F (σ i)))
      = (rows v E).updateRow i (∑ k, M (σ i) k • rows v E k) := by
    ext a b
    rcases eq_or_ne a i with rfl | h
    · rw [updateRow_self, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Matrix.mul_apply, hM]
      simp [rows]
    · rw [updateRow_ne h]
      simp [rows, Function.update_of_ne h]
  rw [h2, det_updateRow_sum, smul_eq_mul]
  exact mul_ne_zero (h1 i) ((rows_data v hv E).1.mpr hE)

lemma starc (n : ℕ) : edgeConnected (fun i : Fin n => ((0 : Fin (n+1)), i.succ)) := by
  intro u
  cases u using Fin.cases with
  | zero => exact .refl _
  | succ j => exact .rel _ _ ⟨j, rfl, rfl⟩

lemma inv_act (A : Square n) (h : IsUnit A.det) (y : Point n) :
    action A⁻¹ (action A y) = y ∧ action A (action A⁻¹ y) = y := by
  have e : ∀ (M : Square n) (z : Point n), (action M z).ofLp = M *ᵥ z.ofLp := fun _ _ => rfl
  constructor <;> apply WithLp.ofLp_injective 2
  · rw [e, e, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]
  · rw [e, e, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

lemma gain (A : Square n) (h : IsUnit A.det) (g : ℝ) (hg : 0 < g) :
    (∀ d : Point n, g * ‖d‖ ≤ ‖action A d‖) ↔ amplification A ≤ 1/g := by
  constructor
  · intro H
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have := H (action A⁻¹ y)
    rw [(inv_act A h y).2] at this
    rwa [div_mul_eq_mul_div, one_mul, le_div_iff₀ hg, mul_comm]
  · intro H d
    have := (action A⁻¹).le_of_opNorm_le H (action A d)
    rwa [(inv_act A h d).1, div_mul_eq_mul_div, one_mul, le_div_iff₀ hg, mul_comm] at this

theorem OMA.solution : type_of% @OMA.S_mo_503857.main := by
  refine ⟨fun n v hv => ?_, ?_⟩
  · have hN := norm_data v hv
    have hU : ∀ E, edgeConnected E → IsUnit (normalized v E).det :=
      fun E h => isUnit_iff_ne_zero.mpr ((hN E).1.mpr h)
    have hEq : ∀ E, edgeConnected E → ∀ x : Point n,
        Equidistant v x ↔ x = action (normalized v E)⁻¹ (rhs v E) := by
      intro E hE x
      have hl := ((hN E).2 hE).1
      have key : ∀ i, action (normalized v E) x i - rhs v E i
          = (sqdist x (v (E i).1) - sqdist x (v (E i).2)) / (2 * edgeLength v E i) := by
        intro i
        have h1 : action (normalized v E) x i
            = (edgeLength v E i)⁻¹ * ∑ j, rows v E i j * x j := by
          show (normalized v E *ᵥ x.ofLp) i = _
          rw [normalized, ← mulVec_mulVec, mulVec_diagonal]
          rfl
        have h2 : rhs v E i = ((∑ j, (v (E i).2 j)^2) - (∑ j, (v (E i).1 j)^2)) /
            (2 * edgeLength v E i) := rfl
        have h3 : sqdist x (v (E i).1) - sqdist x (v (E i).2) = 2 * (∑ j, rows v E i j * x j)
            - ((∑ j, (v (E i).2 j)^2) - (∑ j, (v (E i).1 j)^2)) := by
          simp only [sqdist, rows, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h2, h3]
        ring
      have step : Equidistant v x ↔ action (normalized v E) x = rhs v E := by
        constructor
        · intro h
          ext i
          apply sub_eq_zero.mp
          rw [key i, h (E i).1 (E i).2, sub_self, zero_div]
        · intro h
          have he : ∀ i, sqdist x (v (E i).1) = sqdist x (v (E i).2) := fun i => by
            have := key i
            rw [h, sub_self, eq_comm, div_eq_zero_iff] at this
            exact sub_eq_zero.mp (this.resolve_right (mul_ne_zero two_ne_zero (hl i).ne'))
          have H : ∀ a b, Relation.EqvGen (edgeStep E) a b → sqdist x (v a) = sqdist x (v b) := by
            intro a b hab
            induction hab with
            | rel a b hxy =>
              obtain ⟨i, rfl, rfl⟩ := hxy
              exact he i
            | refl a => rfl
            | symm a b _ ih => exact ih.symm
            | trans a b c _ _ h1 h2 => exact h1.trans h2
          exact fun i j => (H 0 i (hE i)).symm.trans (H 0 j (hE j))
      rw [step]
      constructor
      · intro h
        rw [← h, (inv_act _ (hU E hE) x).1]
      · intro h
        rw [h, (inv_act _ (hU E hE) _).2]
    have hne : {E : Edges n | edgeConnected E}.Nonempty := ⟨_, starc n⟩
    refine ⟨fun E => ⟨(hN E).1, fun h => ⟨(rows_data v hv E).2 h, ((hN E).2 h).2, hEq E h⟩⟩,
      ?_, ?_, ?_, fun E hE => ?_⟩
    · exact Set.exists_min_image _ (fun E => ∑ i, edgeLength v E i) (Set.toFinite _) hne
    · intro E hE F
      by_cases hF : edgeConnected F
      swap
      · rw [not_not.mp (mt (hN F).1.mp hF), abs_zero]
        exact abs_nonneg _
      have hu : IsUnit (rows v E).det := isUnit_iff_ne_zero.mpr ((rows_data v hv E).1.mpr hE.1)
      obtain ⟨M, hM⟩ : ∃ M : Square n, M * rows v E = rows v F :=
        ⟨rows v F * (rows v E)⁻¹, by rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]⟩
      obtain ⟨σ, hσ⟩ := exch v hv E F hE.1 hF M hM
      have hle : ∀ i, edgeLength v E i ≤ edgeLength v F (σ i) := fun i => by
        have h2 := hE.2 _ (hσ i).2
        have h3 : ∑ j, (edgeLength v (Function.update E i (F (σ i))) j - edgeLength v E j)
            = edgeLength v F (σ i) - edgeLength v E i := by
          rw [Fintype.sum_eq_single i]
          · have hr1 : rows v (Function.update E i (F (σ i))) i = rows v F (σ i) := by
              funext k
              simp only [rows, Function.update_self]
            simp only [edgeLength, hr1]
          · intro j hj
            have hr2 : rows v (Function.update E i (F (σ i))) j = rows v E j := by
              funext k
              simp only [rows, Function.update_of_ne hj]
            simp only [edgeLength, hr2, sub_self]
        rw [Finset.sum_sub_distrib] at h3
        linarith
      rw [((hN F).2 hF).2, ((hN E).2 hE.1).2]
      refine div_le_div_of_nonneg_left (abs_nonneg _)
        (Finset.prod_pos fun i _ => ((hN E).2 hE.1).1 i) ?_
      rw [← Equiv.prod_comp σ (edgeLength v F)]
      exact Finset.prod_le_prod (fun i _ => (((hN E).2 hE.1).1 i).le) fun i _ => hle i
    · obtain ⟨E, h1, h2⟩ := Set.exists_min_image _
        (fun E => amplification (normalized v E)) (Set.toFinite _) hne
      exact ⟨E, h1, h2⟩
    · intro A
      have hA : IsUnit A.det := hU E hE
      have hc : ∀ c, Equidistant v c → action A c = rhs v E := fun c h => by
        rw [(hEq E hE c).mp h]
        exact (inv_act A hA _).2
      refine ⟨gain A hA, fun c hcE K hK => ⟨fun h e x hx => ?_, fun h => ?_⟩,
        fun c x e D hcE hx h1 => ?_⟩
      · have : x - c = action A⁻¹ e := by
          rw [← (inv_act A hA (x - c)).1, map_sub (action A), hx, hc c hcE, add_sub_cancel_left]
        rw [this]
        exact (action A⁻¹).le_of_opNorm_le h e
      · refine ContinuousLinearMap.opNorm_le_bound _ hK fun e => ?_
        have := h e (c + action A⁻¹ e) (by rw [map_add, hc c hcE, (inv_act A hA e).2])
        rwa [add_sub_cancel_left] at this
      · have h2 : x - c = action A⁻¹ (e - action D x) := by
          rw [← (inv_act A hA (x - c)).1, map_sub (action A), hc c hcE, eq_sub_of_add_eq hx,
            sub_right_comm, add_sub_cancel_left]
        have h3 : ‖x - c‖ ≤ amplification A * (‖e‖ + ‖action D‖ * (‖x - c‖ + ‖c‖)) :=
          calc ‖x - c‖ ≤ amplification A * ‖e - action D x‖ := by
                rw [h2]
                exact (action A⁻¹).le_opNorm _
            _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl
                ((action D).le_of_opNorm_le_of_le le_rfl (norm_le_norm_sub_add x c))))
                (norm_nonneg (action A⁻¹))
        rw [le_div_iff₀ (sub_pos.mpr h1)]
        nlinarith [h3]
  · have e : ∀ (a b : ℝ) (u : Fin 1 → ℝ), Matrix.vecCons a (Matrix.vecCons b u) 2 = u 0 :=
      fun _ _ _ => rfl
    obtain ⟨v, hw⟩ : ∃ v : Vertices 3, v = fun i => WithLp.toLp 2
        ((![![0,0,0], ![1,1,0], ![1,0,1], ![-1,0,1]] : Fin 4 → Fin 3 → ℝ) i) := ⟨_, rfl⟩
    obtain ⟨E, hEd⟩ : ∃ E : Edges 3, E = fun i => (0, i.succ) := ⟨_, rfl⟩
    obtain ⟨F, hFd⟩ : ∃ F : Edges 3, F = ![(0,1), (1,2), (0,3)] := ⟨_, rfl⟩
    have ha : anchor v = !![1,1,0; 1,0,1; -1,0,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [anchor, hw] <;> norm_num
    have hrF : rows v F = !![1,1,0; 0,-1,1; -1,0,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rows, hw, hFd] <;> norm_num
    have hrE : rows v E = anchor v := by
      subst hEd
      rfl
    have hv : (anchor v).det ≠ 0 := by
      rw [ha, Matrix.det_fin_three]
      show (1:ℝ)*0*1 - 1*1*0 - 1*1*1 + 1*1*(-1) + 0*1*0 - 0*0*(-1) ≠ 0
      norm_num
    have hE : edgeConnected E := by
      rw [hEd]
      exact starc 3
    have hdF : (rows v F).det ≠ 0 := by
      rw [hrF, Matrix.det_fin_three]
      show (1:ℝ)*(-1)*1 - 1*1*0 - 1*0*1 + 1*1*(-1) + 0*0*0 - 0*(-1)*(-1) ≠ 0
      norm_num
    have hF : edgeConnected F := (rows_data v hv F).1.mp hdF
    have hlE : ∀ i, edgeLength v E i = Real.sqrt 2 := fun i => by
      rw [edgeLength, hrE, ha, EuclideanSpace.norm_eq]
      congr 1
      fin_cases i <;> norm_num [Fin.sum_univ_three, e, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail]
    have hlF : ∀ i, edgeLength v F i = Real.sqrt 2 := fun i => by
      rw [edgeLength, hrF, EuclideanSpace.norm_eq]
      congr 1
      fin_cases i <;> norm_num [Fin.sum_univ_three, e, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail]
    have hfar : ∀ a b : Fin 4, a ≠ b →
        Real.sqrt 2 ≤ ‖(WithLp.toLp 2 (fun j => v b j - v a j) : Point 3)‖ := by
      intro a b hab
      rw [EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab
        | norm_num [hw, Fin.sum_univ_three, e, Matrix.cons_val_two, Matrix.vecHead,
            Matrix.vecTail]
    have hmin : MinimumTree v E := by
      refine ⟨hE, fun G hG => ?_⟩
      obtain ⟨B, hg, h0, -⟩ := inc_exists G
      have hM : B.map (Int.castRingHom ℝ) * rows v E = rows v G := by
        rw [hrE]
        ext i j
        exact congrFun (hg fun w => v w j) i
      obtain ⟨σ, hσ⟩ := exch v hv E G hE hG _ hM
      rw [← Equiv.sum_comp σ (edgeLength v G)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hlE]
      exact hfar (G (σ i)).1 (G (σ i)).2 fun h =>
        (hσ i).1 (by rw [Matrix.map_apply, h0 _ _ h, map_zero])
    have hq : ∀ G : Edges 3, (∀ i, edgeLength v G i = Real.sqrt 2) → ∀ d : Point 3,
        ‖action (normalized v G) d‖^2 = (∑ i, ((rows v G *ᵥ d.ofLp) i)^2) / 2 := by
      intro G hG d
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      show ((normalized v G *ᵥ d.ofLp) i)^2 = _
      rw [normalized, ← mulVec_mulVec, mulVec_diagonal, hG, mul_pow, inv_pow,
        Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      ring
    have hU : ∀ G, edgeConnected G → IsUnit (normalized v G).det :=
      fun G h => isUnit_iff_ne_zero.mpr ((norm_data v hv G).1.mpr h)
    refine ⟨v, E, F, hv, hmin, hF, ?_⟩
    have hg : (0:ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    have h1 : amplification (normalized v F) ≤ 1 / (Real.sqrt 2)⁻¹ :=
      (gain _ (hU F hF) _ hg).mp fun d => by
        refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
        rw [mul_pow, inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), hq F hlF,
          EuclideanSpace.real_norm_sq_eq, hrF]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (d 0 + d 1 - d 2)]
    refine h1.trans_lt (not_le.mp fun h => ?_)
    have h2 := pow_le_pow_left₀ (by positivity)
      ((gain _ (hU E hE) _ hg).mpr h (WithLp.toLp 2 ![1,-2,0])) 2
    rw [mul_pow, inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), hq E hlE,
      EuclideanSpace.real_norm_sq_eq, hrE, ha] at h2
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail] at h2
