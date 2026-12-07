import OMAStatements.S_mo_368145
import Mathlib

/-!
# Proof of mo-368145

Disproves the claim using a linear area-preserving map `A = A(2π/3)` of order 3
on the ellipse `U₀ = {4 x₀² + x₁² / 4 < 1}` punctured along one 3-point orbit
`{p₀, A p₀, A² p₀}` for `p₀ = (1/4, 1/2)`. The punctured ellipse `U` is open,
bounded, and path-connected, preserved by `A` and `A⁻¹`, and has constant
singular values `σ₁ < σ₂` with `σ₁ * σ₂ = 1`. Any affine isometry preserving
`U` must preserve `closure U = closure U₀`, fix `0`, map `{±(0, 2)}` to
itself, and preserve `{p₀, A p₀, A² p₀}`, forcing it to be the identity, while
`A ≠ A⁻¹`.
-/

namespace OMA.P_mo_368145

open OMA.S_mo_368145 Set

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def mkE2 (a b : ℝ) : E2 :=
  a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ)

@[simp]
lemma mkE2_apply_0 (a b : ℝ) : mkE2 a b 0 = a := by
  simp [mkE2]

@[simp]
lemma mkE2_apply_1 (a b : ℝ) : mkE2 a b 1 = b := by
  simp [mkE2]

lemma norm_sq_E2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

noncomputable def Q (x : E2) : ℝ := 4 * x 0 ^ 2 + (1 / 4) * x 1 ^ 2

lemma Q_smul (c : ℝ) (x : E2) : Q (c • x) = c ^ 2 * Q x := by
  simp [Q, PiLp.smul_apply, smul_eq_mul]
  ring

lemma Q_nonneg (x : E2) : 0 ≤ Q x := by
  unfold Q; positivity

lemma continuous_Q : Continuous Q := by
  unfold Q; fun_prop

noncomputable def fLin : E2 →ₗ[ℝ] E2 where
  toFun x := mkE2 (-(1 / 2) * x 0 - (Real.sqrt 3 / 8) * x 1)
    (2 * Real.sqrt 3 * x 0 - (1 / 2) * x 1)
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

noncomputable def gLin : E2 →ₗ[ℝ] E2 where
  toFun x := mkE2 (-(1 / 2) * x 0 + (Real.sqrt 3 / 8) * x 1)
    (-2 * Real.sqrt 3 * x 0 - (1 / 2) * x 1)
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

noncomputable def fCLM : E2 →L[ℝ] E2 := fLin.toContinuousLinearMap
noncomputable def gCLM : E2 →L[ℝ] E2 := gLin.toContinuousLinearMap

lemma gf_eq (x : E2) : gCLM (fCLM x) = x := by
  ext i
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    · simp [gCLM, fCLM, gLin, fLin]
      ring_nf
      try rw [hs3]
      ring

lemma fg_eq (x : E2) : fCLM (gCLM x) = x := by
  ext i
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    · simp [gCLM, fCLM, gLin, fLin]
      ring_nf
      try rw [hs3]
      ring

lemma Q_f (x : E2) : Q (fCLM x) = Q x := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Q, fCLM, LinearMap.coe_toContinuousLinearMap', fLin, LinearMap.coe_mk,
    AddHom.coe_mk, mkE2_apply_0, mkE2_apply_1]
  ring_nf
  rw [hs3]
  ring

lemma Q_g (x : E2) : Q (gCLM x) = Q x := by
  simpa [fg_eq x] using (Q_f (gCLM x)).symm

lemma f_f_eq_g (x : E2) : fCLM (fCLM x) = gCLM x := by
  ext i
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    · simp [fCLM, gCLM, fLin, gLin]
      ring_nf
      try rw [hs3]
      ring

noncomputable def p0 : E2 := mkE2 (1 / 4) (1 / 2)
noncomputable def p1 : E2 := fCLM p0
noncomputable def p2 : E2 := gCLM p0

lemma Q_p0 : Q p0 = 5 / 16 := by
  simp [Q, p0]
  norm_num

lemma Q_p1 : Q p1 = 5 / 16 := by rw [p1, Q_f, Q_p0]
lemma Q_p2 : Q p2 = 5 / 16 := by rw [p2, Q_g, Q_p0]

def U0 : Set E2 := {x | Q x < 1}
def U : Set E2 := U0 \ {p0, p1, p2}

lemma U_open : IsOpen U := by
  have hU0 : IsOpen U0 := isOpen_lt continuous_Q continuous_const
  have hfin : ({p0, p1, p2} : Set E2).Finite := by simp
  exact hU0.sdiff hfin.isClosed

lemma U_bounded : Bornology.IsBounded U := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2, fun x hx => ?_⟩
  have hQx : Q x < 1 := hx.1
  unfold Q at hQx
  have hnorm : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [norm_sq_E2]
    linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  nlinarith [norm_nonneg x]

lemma U_mapsTo_f : MapsTo fCLM U U := by
  intro x hx
  refine ⟨?_, ?_⟩
  · simpa [U0, Q_f] using hx.1
  · intro hmem
    apply hx.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h | h
    · have := congrArg gCLM h
      rw [gf_eq] at this
      exact Or.inr (Or.inr this)
    · have := congrArg gCLM h
      rw [gf_eq, p1, gf_eq] at this
      exact Or.inl this
    · have := congrArg gCLM h
      rw [gf_eq, p2, ← f_f_eq_g p0, gf_eq, ← p1] at this
      exact Or.inr (Or.inl this)

lemma U_mapsTo_g : MapsTo gCLM U U := by
  intro x hx
  refine ⟨?_, ?_⟩
  · simpa [U0, Q_g] using hx.1
  · intro hmem
    apply hx.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h | h
    · have := congrArg fCLM h
      rw [fg_eq] at this
      exact Or.inr (Or.inl this)
    · have := congrArg fCLM h
      rw [fg_eq, p1, f_f_eq_g] at this
      exact Or.inr (Or.inr this)
    · have := congrArg fCLM h
      rw [fg_eq, p2, fg_eq] at this
      exact Or.inl this

lemma U_connected : IsConnected U := by
  have hpc : IsPathConnected U := by
    let qStar : E2 := mkE2 (Real.sqrt 3 / 4) 0
    have hqStar_Q : Q qStar = 3 / 4 := by
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      simp [Q, qStar]
      nlinarith
    have hqStar_U : qStar ∈ U := by
      refine ⟨by rw [U0, Set.mem_ofPred_eq, hqStar_Q]; norm_num, ?_⟩
      intro hmem
      have h0 : qStar 1 = 0 := by simp [qStar]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      have hs3 : Real.sqrt 3 > 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rcases hmem with h | h | h
      · have := congrArg (fun z : E2 => z 1) h; simp [qStar, p0] at this
      · have := congrArg (fun z : E2 => z 1) h
        simp [qStar, p1, fCLM, fLin, p0] at this; linarith
      · have := congrArg (fun z : E2 => z 1) h
        simp [qStar, p2, gCLM, gLin, p0] at this; linarith
    have h0_U : (0 : E2) ∈ U := by
      refine ⟨by simp [U0, Q], ?_⟩
      intro hmem
      have hQ0 : Q (0 : E2) = 0 := by simp [Q]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h
      · rw [h, Q_p0] at hQ0; norm_num at hQ0
      · rw [h, Q_p1] at hQ0; norm_num at hQ0
      · rw [h, Q_p2] at hQ0; norm_num at hQ0
    have h0_to_qStar : JoinedIn U (0 : E2) qStar := by
      refine ⟨⟨⟨fun t => (t : ℝ) • qStar, by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hQt : Q ((t : ℝ) • qStar) < 1 := by
        rw [Q_smul, hqStar_Q]
        nlinarith
      refine ⟨hQt, ?_⟩
      intro hmem
      change ((t : ℝ) • qStar) ∈ ({p0, p1, p2} : Set E2) at hmem
      have h1_0 : ((t : ℝ) • qStar) 1 = 0 := by simp [qStar]
      have hs3 : Real.sqrt 3 > 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h
      · have := congrArg (fun z : E2 => z 1) h; rw [h1_0] at this; simp [p0] at this
      · have := congrArg (fun z : E2 => z 1) h; rw [h1_0] at this
        simp [p1, fCLM, fLin, p0] at this; linarith
      · have := congrArg (fun z : E2 => z 1) h; rw [h1_0] at this
        simp [p2, gCLM, gLin, p0] at this; linarith
    refine ⟨qStar, hqStar_U, fun x hx => ?_⟩
    by_cases hlow : Q x < 5 / 16
    · have hx_to_0 : JoinedIn U x 0 := by
        refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • x, by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hQt : Q ((1 - (t : ℝ)) • x) < 5 / 16 := by
          rw [Q_smul]
          have hsq : (1 - (t : ℝ)) ^ 2 ≤ 1 := by nlinarith
          nlinarith [Q_nonneg x]
        refine ⟨show Q ((1 - (t : ℝ)) • x) < 1 by linarith, ?_⟩
        intro hmem
        change ((1 - (t : ℝ)) • x) ∈ ({p0, p1, p2} : Set E2) at hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h | h
        · rw [h, Q_p0] at hQt; norm_num at hQt
        · rw [h, Q_p1] at hQt; norm_num at hQt
        · rw [h, Q_p2] at hQt; norm_num at hQt
      exact (hx_to_0.trans h0_to_qStar).symm
    · have hge : 5 / 16 ≤ Q x := le_of_not_gt hlow
      have hQx_pos : 0 < Q x := by linarith
      let lam : ℝ := Real.sqrt ((3 / 4) / Q x)
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by norm_num) hQx_pos)
      have hlam_sq : lam ^ 2 = (3 / 4) / Q x := Real.sq_sqrt (div_pos (by norm_num) hQx_pos).le
      let y : E2 := lam • x
      have hQy : Q y = 3 / 4 := by
        rw [Q_smul, hlam_sq, div_mul_cancel₀ _ hQx_pos.ne']
      have hx_to_y : JoinedIn U x y := by
        refine ⟨⟨⟨fun t => ((1 - (t : ℝ)) + (t : ℝ) * lam) • x, by fun_prop⟩,
          by simp, by simp [y]⟩, fun t => ?_⟩
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        let c : ℝ := 1 - (t : ℝ) + (t : ℝ) * lam
        have hc_pos : 0 < c := by nlinarith
        have hQc : Q (c • x) = c ^ 2 * Q x := Q_smul c x
        have hQc_lt : Q (c • x) < 1 := by
          rw [hQc]
          by_cases h1 : lam ≤ 1
          · have hc1 : c ≤ 1 := by nlinarith
            have hc2 : c ^ 2 ≤ 1 := by nlinarith
            have hQx1 : Q x < 1 := hx.1
            nlinarith [Q_nonneg x]
          · have h1' : 1 < lam := lt_of_not_ge h1
            have hc_le : c ≤ lam := by nlinarith
            have hc2 : c ^ 2 ≤ lam ^ 2 := by nlinarith
            have : lam ^ 2 * Q x = 3 / 4 := by rw [hlam_sq, div_mul_cancel₀ _ hQx_pos.ne']
            nlinarith [Q_nonneg x]
        refine ⟨hQc_lt, ?_⟩
        intro hmem
        change c • x ∈ ({p0, p1, p2} : Set E2) at hmem
        have hQc_eq : Q (c • x) = 5 / 16 := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h | h | h
          · rw [h, Q_p0]
          · rw [h, Q_p1]
          · rw [h, Q_p2]
        by_cases ht_zero : (t : ℝ) = 0
        · have hc1 : c = 1 := by simp [c, ht_zero]
          have : c • x = x := by rw [hc1, one_smul]
          rw [this] at hmem
          exact hx.2 hmem
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
          by_cases hle34 : Q x ≤ 3 / 4
          · have hlam_ge1 : 1 ≤ lam := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hQx_pos]; linarith)
            by_cases heq34 : Q x = 3 / 4
            · have hlam1 : lam = 1 := by simp [lam, heq34]
              have hc1 : c = 1 := by simp [c, hlam1]
              have : c • x = x := by rw [hc1, one_smul]
              rw [this] at hmem
              exact hx.2 hmem
            · have hlt34 : Q x < 3 / 4 := lt_of_le_of_ne hle34 heq34
              have hlam_gt1 : 1 < lam := by
                rw [← Real.sqrt_one]
                exact Real.sqrt_lt_sqrt (by norm_num) (by rw [lt_div_iff₀ hQx_pos]; linarith)
              have hc_gt1 : 1 < c := by nlinarith
              have hc2_gt1 : 1 < c ^ 2 := by nlinarith
              rw [hQc] at hQc_eq
              nlinarith
          · have hlt34 : 3 / 4 < Q x := lt_of_not_ge hle34
            have hlam_lt1 : lam < 1 := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_lt_sqrt (div_pos (by norm_num) hQx_pos).le
                (by rw [div_lt_iff₀ hQx_pos]; linarith)
            have hc_ge_lam : lam ≤ c := by nlinarith
            have hc2 : lam ^ 2 ≤ c ^ 2 := by nlinarith
            have : lam ^ 2 * Q x = 3 / 4 := by rw [hlam_sq, div_mul_cancel₀ _ hQx_pos.ne']
            rw [hQc] at hQc_eq
            nlinarith
      -- Connect qStar to y along Q = 3/4!
      let a0 : ℝ := (4 / Real.sqrt 3) * y 0
      let b0 : ℝ := (1 / Real.sqrt 3) * y 1
      have ha0b0 : a0 ^ 2 + b0 ^ 2 = 1 := by
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        simp only [a0, b0]
        have hQy' : 4 * y 0 ^ 2 + 1 / 4 * y 1 ^ 2 = 3 / 4 := hQy
        have hsum : (4 / Real.sqrt 3 * y 0) ^ 2 + (1 / Real.sqrt 3 * y 1) ^ 2 =
            (16 * y 0 ^ 2 + y 1 ^ 2) / Real.sqrt 3 ^ 2 := by ring
        rw [hsum, hs3]
        linarith
      have ha0_bd : -1 ≤ a0 ∧ a0 ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg b0]
      let θ : ℝ := if 0 ≤ b0 then Real.arccos a0 else -Real.arccos a0
      have hcos : Real.cos θ = a0 := by
        dsimp [θ]
        split_ifs
        · exact Real.cos_arccos ha0_bd.1 ha0_bd.2
        · rw [Real.cos_neg]; exact Real.cos_arccos ha0_bd.1 ha0_bd.2
      have hsin : Real.sin θ = b0 := by
        have hsq_b : 1 - a0 ^ 2 = b0 ^ 2 := by linarith
        have habs : Real.sqrt (1 - a0 ^ 2) = |b0| := by
          rw [hsq_b, Real.sqrt_sq_eq_abs]
        dsimp [θ]
        split_ifs with hb
        · rw [Real.sin_arccos, habs, abs_of_nonneg hb]
        · rw [Real.sin_neg, Real.sin_arccos, habs, abs_of_neg (lt_of_not_ge hb), neg_neg]
      have hcont_arc : Continuous (fun t : unitInterval =>
          mkE2 ((Real.sqrt 3 / 4) * Real.cos ((t : ℝ) * θ))
            (Real.sqrt 3 * Real.sin ((t : ℝ) * θ))) := by
        change Continuous (fun t : unitInterval =>
          ((Real.sqrt 3 / 4) * Real.cos ((t : ℝ) * θ)) • EuclideanSpace.single 0 (1 : ℝ) +
            (Real.sqrt 3 * Real.sin ((t : ℝ) * θ)) • EuclideanSpace.single 1 (1 : ℝ))
        fun_prop
      have hy_to_qStar : JoinedIn U qStar y := by
        refine ⟨⟨⟨fun t => mkE2 ((Real.sqrt 3 / 4) * Real.cos ((t : ℝ) * θ))
            (Real.sqrt 3 * Real.sin ((t : ℝ) * θ)), hcont_arc⟩, ?_, ?_⟩, fun t => ?_⟩
        · dsimp only
          rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_mul, Real.cos_zero, Real.sin_zero,
            mul_one, mul_zero]
        · dsimp only
          rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_mul, hcos, hsin]
          have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
          ext i; fin_cases i
          · change (mkE2 (Real.sqrt 3 / 4 * a0) (Real.sqrt 3 * b0)) 0 = y 0
            simp only [mkE2_apply_0, a0]
            rw [show (Real.sqrt 3 / 4) * ((4 / Real.sqrt 3) * y 0) =
              (Real.sqrt 3 / Real.sqrt 3) * y 0 by ring, div_self hs3_pos.ne', one_mul]
          · change (mkE2 (Real.sqrt 3 / 4 * a0) (Real.sqrt 3 * b0)) 1 = y 1
            simp only [mkE2_apply_1, b0]
            rw [← mul_assoc, mul_one_div, div_self hs3_pos.ne', one_mul]
        · change mkE2 ((Real.sqrt 3 / 4) * Real.cos ((t : ℝ) * θ))
              (Real.sqrt 3 * Real.sin ((t : ℝ) * θ)) ∈ U
          have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hQt : Q (mkE2 ((Real.sqrt 3 / 4) * Real.cos ((t : ℝ) * θ))
              (Real.sqrt 3 * Real.sin ((t : ℝ) * θ))) = 3 / 4 := by
            simp only [Q, mkE2_apply_0, mkE2_apply_1]
            have hcs := Real.cos_sq_add_sin_sq ((t : ℝ) * θ)
            nlinarith
          refine ⟨by rw [U0, Set.mem_ofPred_eq, hQt]; norm_num, ?_⟩
          intro hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h | h | h
          · have := congrArg Q h; rw [hQt, Q_p0] at this; norm_num at this
          · have := congrArg Q h; rw [hQt, Q_p1] at this; norm_num at this
          · have := congrArg Q h; rw [hQt, Q_p2] at this; norm_num at this
      exact hy_to_qStar.trans hx_to_y.symm
  exact hpc.isConnected

lemma fderiv_fCLM (x : E2) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
      fderiv ℝ fCLM x (EuclideanSpace.single j (1 : ℝ)) i
    A = !![-(1 / 2), -(Real.sqrt 3 / 8); 2 * Real.sqrt 3, -(1 / 2)] := by
  intro A
  have hd : fderiv ℝ fCLM x = fCLM := fCLM.fderiv
  ext i j
  dsimp [A]
  rw [hd]
  fin_cases i <;> fin_cases j <;>
    simp [fCLM, fLin]

lemma charpoly_fCLM (x : E2) :
    let T : ℝ := 803 / 64
    let s1 : ℝ := (T - Real.sqrt (T ^ 2 - 4)) / 2
    let s2 : ℝ := (T + Real.sqrt (T ^ 2 - 4)) / 2
    let σ1 : ℝ := Real.sqrt s1
    let σ2 : ℝ := Real.sqrt s2
    let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
      fderiv ℝ fCLM x (EuclideanSpace.single j (1 : ℝ)) i
    (A.transpose * A).charpoly =
      (Polynomial.X - Polynomial.C (σ1 ^ 2)) * (Polynomial.X - Polynomial.C (σ2 ^ 2)) := by
  intro T s1 s2 σ1 σ2 A
  have hA := fderiv_fCLM x
  change A = _ at hA
  rw [hA]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htr : Matrix.trace ((!![-(1 / 2), -(Real.sqrt 3 / 8); 2 * Real.sqrt 3, -(1 / 2)] :
      Matrix (Fin 2) (Fin 2) ℝ).transpose *
      !![-(1 / 2), -(Real.sqrt 3 / 8); 2 * Real.sqrt 3, -(1 / 2)]) = T := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    dsimp [T]
    nlinarith
  have hdet : Matrix.det ((!![-(1 / 2), -(Real.sqrt 3 / 8); 2 * Real.sqrt 3, -(1 / 2)] :
      Matrix (Fin 2) (Fin 2) ℝ).transpose *
      !![-(1 / 2), -(Real.sqrt 3 / 8); 2 * Real.sqrt 3, -(1 / 2)]) = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  rw [Matrix.charpoly_fin_two, htr, hdet]
  have hT2 : 0 ≤ T ^ 2 - 4 := by dsimp [T]; norm_num
  have hsq : Real.sqrt (T ^ 2 - 4) ^ 2 = T ^ 2 - 4 := Real.sq_sqrt hT2
  have hs1_nonneg : 0 ≤ s1 := by
    dsimp [s1]
    have hlt : Real.sqrt (T ^ 2 - 4) ≤ T := by
      rw [Real.sqrt_le_left (by dsimp [T]; norm_num)]
      dsimp [T]; norm_num
    dsimp [T] at hlt ⊢
    linarith
  have hs2_nonneg : 0 ≤ s2 := by
    dsimp [s2]
    have : 0 ≤ Real.sqrt (T ^ 2 - 4) := Real.sqrt_nonneg _
    dsimp [T] at *; linarith
  have hσ1 : σ1 ^ 2 = s1 := Real.sq_sqrt hs1_nonneg
  have hσ2 : σ2 ^ 2 = s2 := Real.sq_sqrt hs2_nonneg
  rw [hσ1, hσ2]
  have hsum : s1 + s2 = T := by dsimp [s1, s2]; ring
  have hprod : s1 * s2 = 1 := by
    dsimp [s1, s2]
    calc (T - Real.sqrt (T ^ 2 - 4)) / 2 * ((T + Real.sqrt (T ^ 2 - 4)) / 2)
        = (T ^ 2 - Real.sqrt (T ^ 2 - 4) ^ 2) / 4 := by ring
      _ = 1 := by rw [hsq]; dsimp [T]; norm_num
  rw [← hsum, ← hprod]
  simp only [map_add, map_mul]
  ring

lemma closure_U_eq : closure U = {x : E2 | Q x ≤ 1} := by
  apply Subset.antisymm
  · refine closure_minimal (fun x hx => show Q x ≤ 1 from le_of_lt hx.1) ?_
    exact isClosed_le continuous_Q continuous_const
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hx0 : x = 0
    · refine ⟨0, ?_, by simpa [hx0] using hε⟩
      refine ⟨by simp [U0, Q], ?_⟩
      intro hmem
      have hQ0 : Q (0 : E2) = 0 := by simp [Q]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h
      · rw [h, Q_p0] at hQ0; norm_num at hQ0
      · rw [h, Q_p1] at hQ0; norm_num at hQ0
      · rw [h, Q_p2] at hQ0; norm_num at hQ0
    · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ / ε)
      have hN_pos : 0 < (N : ℝ) := lt_trans (div_pos hxn_pos hε) hN
      have hk_small : ∀ k : ℕ, N ≤ k → (1 : ℝ) / ((k : ℝ) + 2) * ‖x‖ < ε := by
        intro k hk
        have h1 : 1 / ((k : ℝ) + 2) < 1 / (N : ℝ) :=
          one_div_lt_one_div_of_lt hN_pos (by exact_mod_cast (by omega : N < k + 2))
        have h2 : 1 / (N : ℝ) * ‖x‖ < ε := by
          rw [one_div_mul_eq_div, div_lt_iff₀ hN_pos]
          rw [div_lt_iff₀ hε] at hN
          linarith
        nlinarith [norm_nonneg x]
      have h_in_U0 : ∀ k : ℕ, ((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x ∈ U0 := by
        intro k
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : 2 ≤ k + 2)
        have hc0 : 0 < (1 : ℝ) - 1 / ((k : ℝ) + 2) := by
          rw [sub_pos, div_lt_one (by positivity)]; linarith
        have hc1 : (1 : ℝ) - 1 / ((k : ℝ) + 2) < 1 := by
          linarith [one_div_pos.mpr (by positivity : 0 < (k : ℝ) + 2)]
        rw [U0, Set.mem_ofPred_eq, Q_smul]
        have hqx : Q x ≤ 1 := hx
        have hsq : ((1 : ℝ) - 1 / ((k : ℝ) + 2)) ^ 2 < 1 := by nlinarith
        nlinarith [Q_nonneg x, hqx]
      have h_inj : ∀ j k : ℕ, ((1 : ℝ) - 1 / ((j : ℝ) + 2)) • x =
          ((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x → j = k := by
        intro j k heq
        have hsub : ((1 : ℝ) - 1 / ((j : ℝ) + 2) - (1 - 1 / ((k : ℝ) + 2))) • x = 0 := by
          rw [sub_smul, heq, sub_self]
        rcases smul_eq_zero.mp hsub with hc | hx0'
        · have hj : (j : ℝ) + 2 ≠ 0 := by positivity
          have hk : (k : ℝ) + 2 ≠ 0 := by positivity
          have hinv : ((j : ℝ) + 2)⁻¹ = ((k : ℝ) + 2)⁻¹ := by
            simpa [one_div] using (by linarith : (1 : ℝ) / ((j : ℝ) + 2) = 1 / ((k : ℝ) + 2))
          have : (j : ℝ) = k := by linarith [inv_inj.mp hinv]
          exact_mod_cast this
        · exact absurd hx0' hx0
      let S : Finset ℕ := Finset.Icc N (N + 3)
      have hScard : S.card = 4 := by simp [S, Nat.card_Icc]; omega
      have hex : ∃ k ∈ S, ((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x ∉ ({p0, p1, p2} : Set E2) := by
        let g0 : ℕ → E2 := fun k => ((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x
        have hg0_inj : Set.InjOn g0 (S : Set ℕ) := fun a _ b _ h => h_inj a b h
        have himg_card : (S.image g0).card = 4 := by
          rw [Finset.card_image_of_injOn hg0_inj, hScard]
        have htri_card : ({p0, p1, p2} : Finset E2).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        have hnot : ¬ S.image g0 ⊆ ({p0, p1, p2} : Finset E2) := by
          intro hsub
          have := (Finset.card_le_card hsub).trans htri_card
          omega
        rcases Finset.not_subset.mp hnot with ⟨y, hy_img, hy_not⟩
        rcases Finset.mem_image.mp hy_img with ⟨k, hkS, rfl⟩
        refine ⟨k, hkS, ?_⟩
        simpa [g0] using hy_not
      rcases hex with ⟨k, hkS, hkNot⟩
      refine ⟨((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x, ⟨h_in_U0 k, hkNot⟩, ?_⟩
      rw [dist_eq_norm, show x - ((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x =
        (1 / ((k : ℝ) + 2)) • x by module, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact hk_small k (Finset.mem_Icc.mp hkS).1

lemma isometry_image_compact_eq {C : Set E2} (hC : IsCompact C)
    (φ : AffineIsometry ℝ E2 E2) (hsub : φ '' C ⊆ C) : φ '' C = C := by
  apply Subset.antisymm hsub
  intro y hy
  by_contra hy_not
  have himg_comp : IsCompact (φ '' C) := hC.image φ.continuous
  have himg_closed : IsClosed (φ '' C) := himg_comp.isClosed
  have hne_dist : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ φ '' C, δ ≤ dist y z := by
    by_cases himg_ne : (φ '' C).Nonempty
    · obtain ⟨z0, hz0, hzmin⟩ := himg_comp.exists_isMinOn himg_ne (continuous_const.dist continuous_id).continuousOn
      have hpos : 0 < dist y z0 := dist_pos.mpr (fun heq => hy_not (heq ▸ hz0))
      exact ⟨dist y z0, hpos, fun z hz => hzmin hz⟩
    · exact ⟨1, by norm_num, fun z hz => absurd ⟨z, hz⟩ himg_ne⟩
  rcases hne_dist with ⟨δ, hδpos, hδ⟩
  let seq : ℕ → E2 := fun n => φ^[n] y
  have hseq_C : ∀ n : ℕ, seq n ∈ C := by
    intro n
    induction n with
    | zero => exact hy
    | succ n ih => exact hsub ⟨seq n, ih, (Function.iterate_succ_apply' φ n y).symm⟩
  have hseq_sep : ∀ m n : ℕ, m < n → δ ≤ dist (seq m) (seq n) := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    have hiter : dist (φ^[m] y) (φ^[m + k + 1] y) = dist y (φ^[k + 1] y) := by
      clear hmn
      induction m with
      | zero => simp
      | succ m ih =>
          rw [show m + 1 + k + 1 = (m + k + 1) + 1 by omega,
            Function.iterate_succ_apply', Function.iterate_succ_apply', φ.isometry.dist_eq]
          exact ih
    dsimp [seq]
    change δ ≤ dist (φ^[m] y) (φ^[m + k + 1] y)
    rw [hiter]
    exact hδ (φ^[k + 1] y) ⟨φ^[k] y, hseq_C k, (Function.iterate_succ_apply' φ k y).symm⟩
  obtain ⟨x, _, ns, hns_mono, hns_tend⟩ := hC.tendsto_subseq hseq_C
  rw [tendsto_iff_norm_sub_tendsto_zero] at hns_tend
  have hcauchy : CauchySeq (seq ∘ ns) := Filter.Tendsto.cauchySeq (by
    rw [← tendsto_iff_norm_sub_tendsto_zero] at hns_tend
    exact hns_tend)
  rw [Metric.cauchySeq_iff] at hcauchy
  rcases hcauchy δ hδpos with ⟨N, hN⟩
  have hlt : ns N < ns (N + 1) := hns_mono (Nat.lt_succ_self N)
  have h1 := hseq_sep (ns N) (ns (N + 1)) hlt
  have h2 := hN N (le_refl N) (N + 1) (Nat.le_succ N)
  dsimp [Function.comp_def] at h2
  linarith

lemma affineIsometry_mapsTo_U_eq_id (φ : AffineIsometry ℝ E2 E2)
    (hφ : MapsTo φ U U) : ∀ x : E2, φ x = x := by
  let C : Set E2 := closure U
  have hC_eq : C = {x : E2 | Q x ≤ 1} := closure_U_eq
  have hC_comp : IsCompact C := by
    rw [hC_eq]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_Q continuous_const) ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2, fun x hx => ?_⟩
    have hx' : 4 * x 0 ^ 2 + 1 / 4 * x 1 ^ 2 ≤ 1 := hx
    have : ‖x‖ ^ 2 ≤ 2 ^ 2 := by rw [norm_sq_E2]; linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    nlinarith [norm_nonneg x]
  have hC_sub : φ '' C ⊆ C :=
    (image_closure_subset_closure_image φ.continuous).trans (closure_mono hφ.image_subset)
  have hC_img : φ '' C = C := isometry_image_compact_eq hC_comp φ hC_sub
  let eTop : E2 := mkE2 0 2
  let eBot : E2 := mkE2 0 (-2)
  have heTop_C : eTop ∈ C := by rw [hC_eq, Set.mem_ofPred_eq, Q]; simp [eTop]; norm_num
  have heBot_C : eBot ∈ C := by rw [hC_eq, Set.mem_ofPred_eq, Q]; simp [eBot]; norm_num
  have hC_norm : ∀ a ∈ C, ‖a‖ ≤ 2 ∧ (‖a‖ = 2 → a = eTop ∨ a = eBot) := by
    intro a ha
    rw [hC_eq, Set.mem_ofPred_eq, Q] at ha
    have hsq : ‖a‖ ^ 2 ≤ 2 ^ 2 := by rw [norm_sq_E2]; linarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    refine ⟨by nlinarith [norm_nonneg a], fun h2 => ?_⟩
    have hsq2 : ‖a‖ ^ 2 = 4 := by rw [h2]; norm_num
    rw [norm_sq_E2] at hsq2
    have ha0 : a 0 = 0 := by
      have : 15 / 4 * a 0 ^ 2 ≤ 0 := by linarith
      have : a 0 ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    have ha1 : a 1 ^ 2 = 4 := by
      rw [ha0, zero_pow (by norm_num), zero_add] at hsq2
      exact hsq2
    have h1 : a 1 = 2 ∨ a 1 = -2 := by
      have : a 1 ^ 2 = 2 ^ 2 := by linarith
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    rcases h1 with hpos | hneg
    · left; ext i; fin_cases i <;> simp [eTop, ha0, hpos]
    · right; ext i; fin_cases i <;> simp [eBot, ha0, hneg]
  have hdiam : dist (φ eTop) (φ eBot) = 4 := by
    rw [φ.isometry.dist_eq, dist_eq_norm]
    have hsub : eTop - eBot = mkE2 0 4 := by ext i; fin_cases i <;> simp [eTop, eBot]; norm_num
    rw [hsub]
    have hsq4 : ‖mkE2 0 4‖ ^ 2 = 4 ^ 2 := by rw [norm_sq_E2]; simp
    nlinarith [norm_nonneg (mkE2 0 4)]
  have hextr : ∀ a b : E2, a ∈ C → b ∈ C → dist a b = 4 →
      (a = eTop ∧ b = eBot) ∨ (a = eBot ∧ b = eTop) := by
    intro a b ha hb hab
    obtain ⟨ha2, haeq⟩ := hC_norm a ha
    obtain ⟨hb2, hbeq⟩ := hC_norm b hb
    have htri : dist a b ≤ ‖a‖ + ‖b‖ := by
      rw [dist_eq_norm]; exact norm_sub_le a b
    have ha_eq2 : ‖a‖ = 2 := by linarith
    have hb_eq2 : ‖b‖ = 2 := by linarith
    rcases haeq ha_eq2 with rfl | rfl <;> rcases hbeq hb_eq2 with rfl | rfl
    · simp at hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · simp at hab
  have hφ_top_C : φ eTop ∈ C := hC_sub ⟨eTop, heTop_C, rfl⟩
  have hφ_bot_C : φ eBot ∈ C := hC_sub ⟨eBot, heBot_C, rfl⟩
  have hswap := hextr (φ eTop) (φ eBot) hφ_top_C hφ_bot_C hdiam
  have hφ0 : φ 0 = 0 := by
    have hd_top : dist (φ 0) (φ eTop) = 2 := by
      rw [φ.isometry.dist_eq, dist_zero_left]
      have : ‖eTop‖ ^ 2 = 2 ^ 2 := by rw [norm_sq_E2]; simp [eTop]
      nlinarith [norm_nonneg eTop]
    have hd_bot : dist (φ 0) (φ eBot) = 2 := by
      rw [φ.isometry.dist_eq, dist_zero_left]
      have : ‖eBot‖ ^ 2 = 2 ^ 2 := by rw [norm_sq_E2]; simp [eBot]
      nlinarith [norm_nonneg eBot]
    have hsq_top : ‖φ 0 - eTop‖ ^ 2 = 4 := by
      rcases hswap with ⟨ht, hb⟩ | ⟨ht, hb⟩
      · rw [← ht, ← dist_eq_norm, hd_top]; norm_num
      · rw [← hb, ← dist_eq_norm, hd_bot]; norm_num
    have hsq_bot : ‖φ 0 - eBot‖ ^ 2 = 4 := by
      rcases hswap with ⟨ht, hb⟩ | ⟨ht, hb⟩
      · rw [← hb, ← dist_eq_norm, hd_bot]; norm_num
      · rw [← ht, ← dist_eq_norm, hd_top]; norm_num
    rw [norm_sq_E2] at hsq_top hsq_bot
    simp only [PiLp.sub_apply, eTop, eBot, mkE2_apply_0, mkE2_apply_1] at hsq_top hsq_bot
    have hz0 : (φ 0) 0 = 0 := by
      have : (φ 0) 0 ^ 2 ≤ 0 := by linarith [sq_nonneg ((φ 0) 1)]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    have hz1 : (φ 0) 1 = 0 := by linarith
    ext i; fin_cases i <;> simp [hz0, hz1]
  have hφ_norm : ∀ x : E2, ‖φ x‖ = ‖x‖ := by
    intro x
    simpa [dist_zero_right, hφ0] using φ.isometry.dist_eq x 0
  let eR : E2 := mkE2 (1 / 2) 0
  have heR_C : eR ∈ C := by rw [hC_eq, Set.mem_ofPred_eq, Q]; simp [eR]; norm_num
  have hφR_C : φ eR ∈ C := hC_sub ⟨eR, heR_C, rfl⟩
  have hφR_norm : ‖φ eR‖ = 1 / 2 := by
    rw [hφ_norm]
    have : ‖eR‖ ^ 2 = (1 / 2) ^ 2 := by rw [norm_sq_E2]; simp [eR]
    nlinarith [norm_nonneg eR]
  have hφR_orth : inner ℝ (φ eR) (φ eTop) = 0 := by
    have hdist_sq : ‖φ eR - φ eTop‖ ^ 2 = ‖eR - eTop‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, φ.isometry.dist_eq]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hdist_sq
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hφ_norm] at hdist_sq
    have he_orth : inner ℝ eR eTop = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [eR, eTop]
    linarith [real_inner_comm (φ eR) (φ eTop), real_inner_comm eR eTop]
  have hφR_1 : (φ eR) 1 = 0 := by
    rcases hswap with ⟨ht, _⟩ | ⟨ht, _⟩
    · rw [ht, PiLp.inner_apply, Fin.sum_univ_two] at hφR_orth
      simp [eTop] at hφR_orth
      linarith
    · rw [ht, PiLp.inner_apply, Fin.sum_univ_two] at hφR_orth
      simp [eBot] at hφR_orth
      linarith
  have hφR_0 : (φ eR) 0 = 1 / 2 ∨ (φ eR) 0 = -(1 / 2) := by
    have hsq : ‖φ eR‖ ^ 2 = (1 / 2) ^ 2 := by rw [hφR_norm]
    rw [norm_sq_E2, hφR_1] at hsq
    have : (φ eR) 0 ^ 2 = (1 / 2) ^ 2 := by linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  let s1 : ℝ := if (φ eR) 0 = 1 / 2 then 1 else -1
  let s2 : ℝ := if φ eTop = eTop then 1 else -1
  have hs1 : s1 = 1 ∨ s1 = -1 := by dsimp [s1]; split_ifs <;> simp
  have hs2 : s2 = 1 ∨ s2 = -1 := by dsimp [s2]; split_ifs <;> simp
  have hφ_formula : ∀ x : E2, φ x = mkE2 (s1 * x 0) (s2 * x 1) := by
    intro x
    have hx_decomp : x = (2 * x 0) • eR + ((1 / 2) * x 1) • eTop := by
      ext i; fin_cases i <;> simp [eR, eTop] <;> ring
    have hφ_lin : ∀ a b : ℝ, φ (a • eR + b • eTop) = a • φ eR + b • φ eTop := by
      intro a b
      have hmap : ∀ z : E2, φ z = φ.linearIsometry z := by
        intro z
        have h := φ.map_vadd 0 z
        simp only [vadd_eq_add, add_zero, hφ0] at h
        exact h
      rw [hmap, map_add, map_smul, map_smul, ← hmap eR, ← hmap eTop]
    rw [hx_decomp, hφ_lin]
    have hφR_val : φ eR = mkE2 (s1 * (1 / 2)) 0 := by
      ext i; fin_cases i
      · dsimp [s1]; rcases hφR_0 with h | h <;> simp [h]
      · simp [hφR_1]
    have hφT_val : φ eTop = mkE2 0 (s2 * 2) := by
      rcases hswap with ⟨ht, _⟩ | ⟨ht, _⟩
      · dsimp [s2]; simp [ht, eTop]
      · dsimp [s2]
        have hne : eBot ≠ eTop := by
          intro he; have := congrArg (fun z : E2 => z 1) he; simp [eBot, eTop] at this; norm_num at this
        simp [ht, hne, eBot]
    rw [hφR_val, hφT_val]
    ext i; fin_cases i <;> simp [eR, eTop] <;> ring
  have hφ_invol : ∀ x : E2, φ (φ x) = x := by
    intro x
    rw [hφ_formula (φ x), hφ_formula x]
    have hs1sq : s1 * s1 = 1 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
    have hs2sq : s2 * s2 = 1 := by rcases hs2 with h | h <;> rw [h] <;> norm_num
    ext i; fin_cases i
    · simp; rw [← mul_assoc, hs1sq, one_mul]
    · simp; rw [← mul_assoc, hs2sq, one_mul]
  have hp0_mem : p0 ∈ ({p0, p1, p2} : Set E2) := Set.mem_insert p0 _
  have hφp0_notU : φ p0 ∉ U := by
    intro hinU
    have := hφ hinU
    rw [hφ_invol] at this
    exact this.2 hp0_mem
  have hφp0_U0 : φ p0 ∈ U0 := by
    rw [U0, Set.mem_ofPred_eq, hφ_formula p0, Q]
    have hs1sq : s1 ^ 2 = 1 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
    have hs2sq : s2 ^ 2 = 1 := by rcases hs2 with h | h <;> rw [h] <;> norm_num
    simp only [mkE2_apply_0, mkE2_apply_1, p0]
    have : 4 * (s1 * (1 / 4)) ^ 2 + 1 / 4 * (s2 * (1 / 2)) ^ 2 = 5 / 16 := by
      rw [mul_pow, mul_pow, hs1sq, hs2sq]; norm_num
    linarith
  have hφp0_orb : φ p0 ∈ ({p0, p1, p2} : Set E2) := by
    by_contra hnot
    exact hφp0_notU ⟨hφp0_U0, hnot⟩
  have hs3_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_lt2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs1_eq1 : s1 = 1 := by
    rcases hs1 with h_s1 | h_s1
    · exact h_s1
    · exfalso
      have h0 : (φ p0) 0 = -(1 / 4) := by
        rw [hφ_formula p0, h_s1]; simp [p0]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφp0_orb
      rcases hφp0_orb with h | h | h
      · have := congrArg (fun z : E2 => z 0) h; rw [h0] at this; simp [p0] at this; linarith
      · have := congrArg (fun z : E2 => z 0) h; rw [h0] at this
        simp [p1, fCLM, fLin, p0] at this; linarith
      · have := congrArg (fun z : E2 => z 0) h; rw [h0] at this
        simp [p2, gCLM, gLin, p0] at this; linarith
  have hs2_eq1 : s2 = 1 := by
    rcases hs2 with h_s2 | h_s2
    · exact h_s2
    · exfalso
      have h0 : (φ p0) 0 = 1 / 4 := by
        rw [hφ_formula p0, hs1_eq1]; simp [p0]
      have h1 : (φ p0) 1 = -(1 / 2) := by
        rw [hφ_formula p0, h_s2]; simp [p0]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφp0_orb
      rcases hφp0_orb with h | h | h
      · have := congrArg (fun z : E2 => z 1) h; rw [h1] at this; simp [p0] at this; linarith
      · have := congrArg (fun z : E2 => z 0) h; rw [h0] at this
        simp [p1, fCLM, fLin, p0] at this; linarith
      · have := congrArg (fun z : E2 => z 0) h; rw [h0] at this
        simp [p2, gCLM, gLin, p0] at this; linarith
  intro x
  rw [hφ_formula x, hs1_eq1, hs2_eq1]
  ext i; fin_cases i <;> simp

end OMA.P_mo_368145

theorem OMA.solution : type_of% @OMA.S_mo_368145.main := by
  intro hall
  let T : ℝ := 803 / 64
  let s1 : ℝ := (T - Real.sqrt (T ^ 2 - 4)) / 2
  let s2 : ℝ := (T + Real.sqrt (T ^ 2 - 4)) / 2
  let σ1 : ℝ := Real.sqrt s1
  let σ2 : ℝ := Real.sqrt s2
  have hT2 : 0 < T ^ 2 - 4 := by dsimp [T]; norm_num
  have hsq : Real.sqrt (T ^ 2 - 4) ^ 2 = T ^ 2 - 4 := Real.sq_sqrt hT2.le
  have hs1_pos : 0 < s1 := by
    dsimp [s1]
    have hlt : Real.sqrt (T ^ 2 - 4) < T := by
      rw [Real.sqrt_lt' (by dsimp [T]; norm_num)]
      dsimp [T]; norm_num
    dsimp [T] at hlt ⊢
    linarith
  have hs2_pos : 0 < s2 := by
    dsimp [s2]
    have := Real.sqrt_nonneg (T ^ 2 - 4)
    dsimp [T] at *; linarith
  have hs1_lt_s2 : s1 < s2 := by
    have hpos : 0 < Real.sqrt (T ^ 2 - 4) := Real.sqrt_pos.mpr hT2
    dsimp [s1, s2]
    rw [← sub_pos]
    have hdiff : (T + Real.sqrt (T ^ 2 - 4)) / 2 - (T - Real.sqrt (T ^ 2 - 4)) / 2 =
        Real.sqrt (T ^ 2 - 4) := by ring
    rw [hdiff]
    exact hpos
  have hσ1_pos : 0 < σ1 := Real.sqrt_pos.mpr hs1_pos
  have hσ1_lt_σ2 : σ1 < σ2 := Real.sqrt_lt_sqrt hs1_pos.le hs1_lt_s2
  have hσ1σ2 : σ1 * σ2 = 1 := by
    rw [← Real.sqrt_mul hs1_pos.le]
    have hprod : s1 * s2 = 1 := by
      dsimp [s1, s2]
      calc (T - Real.sqrt (T ^ 2 - 4)) / 2 * ((T + Real.sqrt (T ^ 2 - 4)) / 2)
          = (T ^ 2 - Real.sqrt (T ^ 2 - 4) ^ 2) / 4 := by ring
        _ = 1 := by rw [hsq]; dsimp [T]; norm_num
    rw [hprod, Real.sqrt_one]
  obtain ⟨φ1, φ2, hφ1_maps, hφ2_maps, hconj⟩ :=
    hall OMA.P_mo_368145.U σ1 σ2 OMA.P_mo_368145.fCLM OMA.P_mo_368145.gCLM
      OMA.P_mo_368145.U_open OMA.P_mo_368145.U_connected OMA.P_mo_368145.U_bounded
      hσ1_pos hσ1_lt_σ2 hσ1σ2
      OMA.P_mo_368145.U_mapsTo_f OMA.P_mo_368145.U_mapsTo_g
      (fun x _ => OMA.P_mo_368145.gf_eq x) (fun x _ => OMA.P_mo_368145.fg_eq x)
      OMA.P_mo_368145.fCLM.contDiff.contDiffOn OMA.P_mo_368145.gCLM.contDiff.contDiffOn
      (fun x _ => OMA.P_mo_368145.charpoly_fCLM x)
  have hφ1_id := OMA.P_mo_368145.affineIsometry_mapsTo_U_eq_id φ1 hφ1_maps
  have hφ2_id := OMA.P_mo_368145.affineIsometry_mapsTo_U_eq_id φ2 hφ2_maps
  have h0_U : (0 : OMA.P_mo_368145.E2) ∈ OMA.P_mo_368145.U := by
    refine ⟨by simp [OMA.P_mo_368145.U0, OMA.P_mo_368145.Q], ?_⟩
    intro hmem
    have hQ0 : OMA.P_mo_368145.Q 0 = 0 := by simp [OMA.P_mo_368145.Q]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h
    · rw [h, OMA.P_mo_368145.Q_p0] at hQ0; norm_num at hQ0
    · rw [h, OMA.P_mo_368145.Q_p1] at hQ0; norm_num at hQ0
    · rw [h, OMA.P_mo_368145.Q_p2] at hQ0; norm_num at hQ0
  let q : OMA.P_mo_368145.E2 := OMA.P_mo_368145.mkE2 (1 / 4) 0
  have hQq : OMA.P_mo_368145.Q q = 1 / 4 := by
    simp [OMA.P_mo_368145.Q, q]; norm_num
  have hq_U : q ∈ OMA.P_mo_368145.U := by
    refine ⟨by rw [OMA.P_mo_368145.U0, Set.mem_ofPred_eq, hQq]; norm_num, ?_⟩
    intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h
    · rw [h, OMA.P_mo_368145.Q_p0] at hQq; norm_num at hQq
    · rw [h, OMA.P_mo_368145.Q_p1] at hQq; norm_num at hQq
    · rw [h, OMA.P_mo_368145.Q_p2] at hQq; norm_num at hQq
  have hfg_q := hconj q hq_U
  rw [hφ2_id q, hφ1_id] at hfg_q
  have h1 := congrArg (fun z : OMA.P_mo_368145.E2 => z 1) hfg_q
  simp [OMA.P_mo_368145.fCLM, OMA.P_mo_368145.gCLM, OMA.P_mo_368145.fLin,
    OMA.P_mo_368145.gLin, q] at h1
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

