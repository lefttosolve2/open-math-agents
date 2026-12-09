import OMAStatements.S_mo_416593

open scoped Manifold ContDiff
open CategoryTheory Limits AlgebraicTopology Set Topology OMA.S_mo_416593

namespace MO416593Proof

/-! ### Section 1: Elementary lifting to ℝ and winding number on H₁ -/

private lemma exists_lift_of_compact_convex {m : ℕ} {K : Set (Fin m → ℝ)}
    (hKc : IsCompact K) (hKconv : Convex ℝ K) (x₀ : K)
    (u : K → ℂ) (hu_cont : Continuous u) (hu_norm : ∀ x, ‖u x‖ = 1) :
    ∃ θ : K → ℝ, Continuous θ ∧ ∀ x, Complex.exp ((θ x : ℂ) * Complex.I) = u x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hunif : UniformContinuous u := CompactSpace.uniformContinuous_of_continuous hu_cont
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif 1 one_pos
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall x₀.1
  have hR_bound : ∀ x : K, dist x.1 x₀.1 ≤ max R 1 := fun x =>
    le_trans (Metric.mem_closedBall.mp (hR x.2)) (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (max R 1 / δ)
  have hNpos : 0 < N := by
    by_contra h
    have h0 : N = 0 := Nat.eq_zero_of_not_pos h
    subst h0
    have : 0 < max R 1 / δ := div_pos (lt_of_lt_of_le one_pos (le_max_right R 1)) hδpos
    linarith
  have hNR : (N : ℝ) > 0 := Nat.cast_pos.mpr hNpos
  have hstep_lt : max R 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNR]
    have := (div_lt_iff₀ hδpos).mp hN
    linarith
  let seg (k : ℕ) (hk : k ≤ N) (x : K) : K :=
    ⟨(1 - (k : ℝ) / (N : ℝ)) • x₀.1 + ((k : ℝ) / (N : ℝ)) • x.1, by
      refine hKconv x₀.2 x.2 ?_ ?_ (by ring)
      · have : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr (Nat.cast_le.mpr hk)
        linarith
      · exact div_nonneg (Nat.cast_nonneg k) (le_of_lt hNR)⟩
  have hseg_cont : ∀ k (hk : k ≤ N), Continuous (seg k hk) := by
    intro k hk
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.add (continuous_subtype_val.const_smul ((k : ℝ) / (N : ℝ)))
  have hseg_dist : ∀ (k : ℕ) (hk : k < N) (x : K),
      dist (seg (k + 1) hk x) (seg k (le_of_lt hk) x) < δ := by
    intro k hk x
    change dist (seg (k + 1) hk x).1 (seg k (le_of_lt hk) x).1 < δ
    have hdiff : (seg (k + 1) hk x).1 - (seg k (le_of_lt hk) x).1 =
        (1 / (N : ℝ)) • (x.1 - x₀.1) := by
      ext i
      simp only [seg, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    calc (1 / (N : ℝ)) * dist x.1 x₀.1
        ≤ (1 / (N : ℝ)) * max R 1 := by
          gcongr; exact hR_bound x
      _ = max R 1 / (N : ℝ) := by ring
      _ < δ := hstep_lt
  have hratio_slit : ∀ (k : ℕ) (hk : k < N) (x : K),
      u (seg (k + 1) hk x) / u (seg k (le_of_lt hk) x) ∈ Complex.slitPlane := by
    intro k hk x
    have hclose : ‖u (seg (k + 1) hk x) - u (seg k (le_of_lt hk) x)‖ < 1 := by
      simpa [dist_eq_norm] using hδ (hseg_dist k hk x)
    have hne : u (seg k (le_of_lt hk) x) ≠ 0 := by
      intro h0
      have := hu_norm (seg k (le_of_lt hk) x)
      rw [h0, norm_zero] at this
      norm_num at this
    have hnorm_sub : ‖u (seg (k + 1) hk x) / u (seg k (le_of_lt hk) x) - 1‖ < 1 := by
      rw [div_sub_one hne, norm_div, hu_norm, div_one]
      exact hclose
    have hre : 0 < (u (seg (k + 1) hk x) / u (seg k (le_of_lt hk) x)).re := by
      have h1 : 1 - (u (seg (k + 1) hk x) / u (seg k (le_of_lt hk) x)).re ≤
          ‖u (seg (k + 1) hk x) / u (seg k (le_of_lt hk) x) - 1‖ := by
        have hneg : (1 - u (seg (k + 1) hk x) / u (seg k (le_of_lt hk) x)).re ≤
            ‖1 - u (seg (k + 1) hk x) / u (seg k (le_of_lt hk) x)‖ := Complex.re_le_norm _
        rw [norm_sub_rev] at hneg
        simpa using hneg
      linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  let step (k : ℕ) (x : K) : ℝ :=
    if hk : k < N then (Complex.log (u (seg (k + 1) hk x) / u (seg k (le_of_lt hk) x))).im else 0
  have hstep_cont : ∀ k, Continuous (step k) := by
    intro k
    by_cases hk : k < N
    · simp only [step, dif_pos hk]
      have hne : ∀ x : K, u (seg k (le_of_lt hk) x) ≠ 0 := fun x h0 => by
        have := hu_norm (seg k (le_of_lt hk) x); rw [h0, norm_zero] at this; norm_num at this
      have hquot : Continuous (fun x : K =>
          u (seg (k + 1) hk x) / u (seg k (le_of_lt hk) x)) :=
        (hu_cont.comp (hseg_cont (k + 1) hk)).div (hu_cont.comp (hseg_cont k (le_of_lt hk))) hne
      exact Complex.continuous_im.comp (hquot.clog (hratio_slit k hk))
    · simp only [step, dif_neg hk]; exact continuous_const
  refine ⟨fun x => Complex.arg (u x₀) + ∑ k ∈ Finset.range N, step k x, ?_, ?_⟩
  · exact continuous_const.add (continuous_finsetSum _ fun k _ => hstep_cont k)
  · intro x
    push_cast
    rw [add_mul, Complex.exp_add, Finset.sum_mul, Complex.exp_sum]
    have h0 : Complex.exp ((Complex.arg (u x₀) : ℂ) * Complex.I) = u x₀ := by
      have := Complex.norm_mul_exp_arg_mul_I (u x₀)
      rw [hu_norm x₀, Complex.ofReal_one, one_mul] at this
      exact this
    have hprod : ∏ k ∈ Finset.range N, Complex.exp ((step k x : ℂ) * Complex.I) =
        ∏ k ∈ Finset.range N,
          (if hk : k < N then u (seg (k + 1) hk x) / u (seg k (le_of_lt hk) x) else 1) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkN : k < N := Finset.mem_range.mp hk
      simp only [step, dif_pos hkN]
      set q := u (seg (k + 1) hkN x) / u (seg k (le_of_lt hkN) x)
      have hqnorm : ‖q‖ = 1 := by simp [q, hu_norm]
      have hqne : q ≠ 0 := by intro h; rw [h, norm_zero] at hqnorm; norm_num at hqnorm
      have hre : (Complex.log q).re = 0 := by
        rw [Complex.log_re, hqnorm, Real.log_one]
      have hlog : ((Complex.log q).im : ℂ) * Complex.I = Complex.log q := by
        apply Complex.ext <;> simp [hre]
      rw [hlog, Complex.exp_log hqne]
    rw [h0, hprod]
    let seq (k : ℕ) : ℂ := if hk : k ≤ N then u (seg k hk x) else 1
    have hseq_ne : ∀ k ≤ N, seq k ≠ 0 := by
      intro k hk
      simp only [seq, dif_pos hk]
      intro h; have := hu_norm (seg k hk x); rw [h, norm_zero] at this; norm_num at this
    have htel_aux : ∀ m ≤ N,
        ∏ k ∈ Finset.range m, seq (k + 1) / seq k = seq m / seq 0 := by
      intro m hm
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.prod_empty]
        exact (div_self (hseq_ne 0 (Nat.zero_le N))).symm
      | succ j ihj =>
        rw [Finset.prod_range_succ, ihj (Nat.le_of_succ_le hm)]
        have hjne : seq j ≠ 0 := hseq_ne j (Nat.le_of_succ_le hm)
        field_simp [hjne]
    have hrew : ∏ k ∈ Finset.range N,
        (if hk : k < N then u (seg (k + 1) hk x) / u (seg k (le_of_lt hk) x) else 1) =
        ∏ k ∈ Finset.range N, seq (k + 1) / seq k := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkN : k < N := Finset.mem_range.mp hk
      have hk1 : k + 1 ≤ N := hkN
      simp only [dif_pos hkN, seq, dif_pos hk1, dif_pos (le_of_lt hkN)]
    rw [hrew, htel_aux N le_rfl]
    have hseqN : seq N = u x := by
      simp only [seq, dif_pos le_rfl]
      congr 1
      apply Subtype.ext
      ext i
      simp [seg, div_self (ne_of_gt hNR)]
    have hseq0 : seq 0 = u x₀ := by
      simp only [seq, dif_pos (Nat.zero_le N)]
      congr 1
      apply Subtype.ext
      ext i
      simp [seg]
    have hux0 : u x₀ ≠ 0 := by
      intro h; have := hu_norm x₀; rw [h, norm_zero] at this; norm_num at this
    rw [hseqN, hseq0, mul_div_cancel₀ _ hux0]

private lemma lift_diff_unique {K : Type*} [TopologicalSpace K] [ConnectedSpace K]
    {θ₁ θ₂ : K → ℝ} (h₁ : Continuous θ₁) (h₂ : Continuous θ₂)
    (heq : ∀ x, Complex.exp ((θ₁ x : ℂ) * Complex.I) = Complex.exp ((θ₂ x : ℂ) * Complex.I))
    (x y : K) : θ₁ y - θ₁ x = θ₂ y - θ₂ x := by
  let d : K → ℝ := fun z => (θ₁ z - θ₂ z) / (2 * Real.pi)
  have hd_cont : Continuous d := (h₁.sub h₂).div_const _
  have hd_int : ∀ z, ∃ k : ℤ, d z = k := by
    intro z
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (heq z)
    refine ⟨k, ?_⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : ((θ₁ z : ℂ) - (θ₂ z : ℂ)) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hk
    have h2 : (θ₁ z : ℂ) - (θ₂ z : ℂ) = (k : ℂ) * (2 * Real.pi : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [mul_assoc] using h1
    have h3 : θ₁ z - θ₂ z = (k : ℝ) * (2 * Real.pi) := by
      have := congr_arg Complex.re h2
      simpa using this
    dsimp [d]
    rw [h3, mul_div_cancel_right₀ _ hpi]
  let S : Set K := {z | d z = d x}
  have hS_closed : IsClosed S := isClosed_eq hd_cont continuous_const
  have hS_open : IsOpen S := by
    have hlt : S = {z | |d z - d x| < (1 / 2 : ℝ)} := by
      ext z
      simp only [S, Set.mem_ofPred_eq]
      constructor
      · intro h; rw [h, sub_self, abs_zero]; norm_num
      · intro h
        obtain ⟨kz, hkz⟩ := hd_int z
        obtain ⟨kx, hkx⟩ := hd_int x
        rw [hkz, hkx] at h ⊢
        have habs : (|(kz - kx : ℤ)| : ℝ) < (1 / 2 : ℝ) := by
          simpa [Int.cast_sub, Int.cast_abs] using h
        have hzero : kz - kx = 0 := by
          by_contra hne
          have h1 : (1 : ℤ) ≤ |kz - kx| := Int.one_le_abs hne
          have h1r : (1 : ℝ) ≤ (|(kz - kx : ℤ)| : ℝ) := by exact_mod_cast h1
          linarith
        exact_mod_cast sub_eq_zero.mp hzero
    rw [hlt]
    exact isOpen_lt (hd_cont.sub continuous_const).abs continuous_const
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨x, rfl⟩
  have hy : d y = d x := by
    have : y ∈ S := hS_univ ▸ Set.mem_univ y
    exact this
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsub : θ₁ y - θ₂ y = θ₁ x - θ₂ x := by
    dsimp [d] at hy
    exact (div_left_inj' hpi).mp hy
  linarith

private abbrev S1 : Type := {w : ℂ // ‖w‖ = 1}

private noncomputable def simplexWinding
    (σ : C(stdSimplex ℝ (Fin 2), S1)) : ℝ :=
  let h := exists_lift_of_compact_convex (isCompact_stdSimplex ℝ (Fin 2))
    (convex_stdSimplex ℝ (Fin 2)) (stdSimplex.vertex (S := ℝ) (0 : Fin 2))
    (fun x => (σ x).1) (continuous_subtype_val.comp σ.continuous) (fun x => (σ x).2)
  h.choose (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) -
    h.choose (stdSimplex.vertex (S := ℝ) (0 : Fin 2))

private lemma simplexWinding_eq_of_lift (σ : C(stdSimplex ℝ (Fin 2), S1))
    {θ : stdSimplex ℝ (Fin 2) → ℝ} (hθ : Continuous θ)
    (hlift : ∀ x, Complex.exp ((θ x : ℂ) * Complex.I) = (σ x).1) :
    simplexWinding σ = θ (stdSimplex.vertex (S := ℝ) 1) - θ (stdSimplex.vertex (S := ℝ) 0) := by
  dsimp [simplexWinding]
  set h := exists_lift_of_compact_convex (isCompact_stdSimplex ℝ (Fin 2))
    (convex_stdSimplex ℝ (Fin 2)) (stdSimplex.vertex (S := ℝ) (0 : Fin 2))
    (fun x => (σ x).1) (continuous_subtype_val.comp σ.continuous) (fun x => (σ x).2)
  have : ConnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.connectedSpace ((convex_stdSimplex ℝ (Fin 2)).isConnected
      ⟨(stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1, (stdSimplex.vertex (S := ℝ) (0 : Fin 2)).2⟩)
  exact lift_diff_unique h.choose_spec.1 hθ (fun x => (h.choose_spec.2 x).trans (hlift x).symm)
    (stdSimplex.vertex (S := ℝ) 0) (stdSimplex.vertex (S := ℝ) 1)

private noncomputable def zToR (r : ℝ) : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℝ :=
  AddCommGrpCat.ofHom
    { toFun := fun n => (n : ℝ) * r
      map_zero' := by simp
      map_add' := fun a b => by push_cast; ring }

private lemma zToR_apply (r : ℝ) (n : ℤ) : zToR r n = (n : ℝ) * r := rfl

private lemma zToR_add (a b : ℝ) : zToR a + zToR b = zToR (a + b) := by
  apply AddCommGrpCat.hom_ext
  ext
  simp [zToR]

private lemma zToR_neg (a : ℝ) : -zToR a = zToR (-a) := by
  apply AddCommGrpCat.hom_ext
  ext
  simp [zToR]

private lemma zToR_zero : zToR 0 = 0 := by
  apply AddCommGrpCat.hom_ext
  ext
  simp [zToR]

private lemma toSSetObjEquiv_delta {A : TopCat.{0}} {n : ℕ} (i : Fin (n + 2))
    (τ : (TopCat.toSSet.obj A).obj (.op (SimplexCategory.mk (n + 1))))
    (x : stdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv A (.op (SimplexCategory.mk n)) ((TopCat.toSSet.obj A).δ i τ) x =
      TopCat.toSSetObjEquiv A (.op (SimplexCategory.mk (n + 1))) τ
        (stdSimplex.map (SimplexCategory.δ i) x) := rfl

private lemma not_isZero_homology_one_of_loop {A : Type} [TopologicalSpace A]
    (g : C(A, S1)) (γ : C(stdSimplex ℝ (Fin 2), A))
    (hloop : γ (stdSimplex.vertex (S := ℝ) 1) = γ (stdSimplex.vertex (S := ℝ) 0))
    (hwind : simplexWinding (g.comp γ) ≠ 0) :
    ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 1).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of A)) := by
  set XA : SSet.{0} := TopCat.toSSet.obj (TopCat.of A)
  set K : ChainComplex AddCommGrpCat.{0} ℕ := XA.chainComplex (AddCommGrpCat.of ℤ)
  set S : ShortComplex AddCommGrpCat.{0} := K.sc' 2 1 0
  intro hzero
  have hzeroS : IsZero S.homology := by
    have he : K.sc 1 ≅ S := K.isoSc' 2 1 0 (by simp) (by simp)
    exact hzero.of_iso (ShortComplex.homologyMapIso he).symm
  let w : K.X 1 ⟶ AddCommGrpCat.of ℝ :=
    Sigma.desc fun σ : XA.obj (.op (SimplexCategory.mk 1)) =>
      zToR (simplexWinding (g.comp (TopCat.toSSetObjEquiv (TopCat.of A)
        (.op (SimplexCategory.mk 1)) σ)))
  have hw_d : K.d 2 1 ≫ w = 0 := by
    apply XA.chainComplex_hom_ext
    intro τ
    rw [comp_zero, ← Category.assoc, SSet.ιChainComplex_d]
    rw [Preadditive.sum_comp]
    have hterm : ∀ i : Fin 3,
        ((-1 : ℤ) ^ i.val • XA.ιChainComplex (XA.δ i τ)) ≫ w =
          (-1 : ℤ) ^ i.val • zToR (simplexWinding
            (g.comp (TopCat.toSSetObjEquiv (TopCat.of A)
              (.op (SimplexCategory.mk 1)) (XA.δ i τ)))) := by
      intro i
      rw [Preadditive.zsmul_comp]
      congr 1
      dsimp [SSet.ιChainComplex, w]
      exact Sigma.ι_desc _ _
    simp_rw [hterm]
    let uτ : C(stdSimplex ℝ (Fin 3), S1) :=
      g.comp (TopCat.toSSetObjEquiv (TopCat.of A) (.op (SimplexCategory.mk 2)) τ)
    obtain ⟨θ, hθ_cont, hθ_lift⟩ :=
      exists_lift_of_compact_convex (isCompact_stdSimplex ℝ (Fin 3))
        (convex_stdSimplex ℝ (Fin 3)) (stdSimplex.vertex (S := ℝ) (0 : Fin 3))
        (fun x => (uτ x).1) (continuous_subtype_val.comp uτ.continuous) (fun x => (uτ x).2)
    have hface : ∀ i : Fin 3,
        simplexWinding (g.comp (TopCat.toSSetObjEquiv (TopCat.of A)
          (.op (SimplexCategory.mk 1)) (XA.δ i τ))) =
          θ (stdSimplex.vertex (S := ℝ) (i.succAbove 1)) -
            θ (stdSimplex.vertex (S := ℝ) (i.succAbove 0)) := by
      intro i
      have hcont_i : Continuous (fun x : stdSimplex ℝ (Fin 2) =>
          θ (stdSimplex.map (SimplexCategory.δ i) x)) :=
        hθ_cont.comp (stdSimplex.continuous_map (SimplexCategory.δ i))
      have hlift_i : ∀ x, Complex.exp ((θ (stdSimplex.map (SimplexCategory.δ i) x) : ℂ) *
          Complex.I) = ((g.comp (TopCat.toSSetObjEquiv (TopCat.of A)
            (.op (SimplexCategory.mk 1)) (XA.δ i τ))) x).1 := by
        intro x
        exact hθ_lift (stdSimplex.map (SimplexCategory.δ i) x)
      rw [simplexWinding_eq_of_lift _ hcont_i hlift_i,
        stdSimplex.map_vertex, stdSimplex.map_vertex]
      rfl
    simp_rw [hface]
    rw [Fin.sum_univ_three]
    have hs01 : (0 : Fin 3).succAbove 1 = 2 := rfl
    have hs00 : (0 : Fin 3).succAbove 0 = 1 := rfl
    have hs11 : (1 : Fin 3).succAbove 1 = 2 := rfl
    have hs10 : (1 : Fin 3).succAbove 0 = 0 := rfl
    have hs21 : (2 : Fin 3).succAbove 1 = 1 := rfl
    have hs20 : (2 : Fin 3).succAbove 0 = 0 := rfl
    have hpow2 : ((-1 : ℤ) ^ (2 : ℕ)) = 1 := by norm_num
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, hpow2,
      one_zsmul, neg_zsmul, hs01, hs00, hs11, hs10, hs21, hs20, zToR_neg, zToR_add]
    convert zToR_zero
    ring
  let wS : S.X₂ ⟶ AddCommGrpCat.of ℝ := w
  have hw_dS : S.f ≫ wS = 0 := hw_d
  let wBar : S.homology ⟶ AddCommGrpCat.of ℝ :=
    S.homologyIsCokernel.desc (CokernelCofork.ofπ (S.iCycles ≫ wS) (by
      rw [← Category.assoc, S.toCycles_i, hw_dS]))
  have hwBar_fac : S.homologyπ ≫ wBar = S.iCycles ≫ wS :=
    S.homologyIsCokernel.fac (CokernelCofork.ofπ (S.iCycles ≫ wS) _) WalkingParallelPair.one
  let γs : XA.obj (.op (SimplexCategory.mk 1)) :=
    (TopCat.toSSetObjEquiv (TopCat.of A) (.op (SimplexCategory.mk 1))).symm γ
  let k : AddCommGrpCat.of ℤ ⟶ S.X₂ := XA.ιChainComplex γs
  have hk_cycle : k ≫ S.g = 0 := by
    change XA.ιChainComplex γs ≫ K.d 1 0 = 0
    rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
    have hd_eq : XA.δ 0 γs = XA.δ 1 γs := by
      apply (TopCat.toSSetObjEquiv (TopCat.of A) (.op (SimplexCategory.mk 0))).injective
      ext x
      have hx : x = stdSimplex.vertex (S := ℝ) (0 : Fin 1) := Subsingleton.elim _ _
      subst hx
      rw [toSSetObjEquiv_delta, toSSetObjEquiv_delta,
        stdSimplex.map_vertex, stdSimplex.map_vertex]
      simp only [γs, Equiv.apply_symm_apply]
      exact hloop
    rw [hd_eq]
    simp
  have hcomp : (S.liftCycles k hk_cycle ≫ S.homologyπ) ≫ wBar = k ≫ wS := by
    rw [Category.assoc, hwBar_fac, ← Category.assoc, S.liftCycles_i]
  have hcomp_zero : k ≫ wS = 0 := by
    rw [← hcomp]
    have : S.liftCycles k hk_cycle ≫ S.homologyπ = 0 := hzeroS.eq_zero_of_tgt _
    rw [this, zero_comp]
  have hkw : k ≫ wS = zToR (simplexWinding (g.comp γ)) := by
    have h1 : k ≫ wS = zToR (simplexWinding (g.comp (TopCat.toSSetObjEquiv (TopCat.of A)
        (.op (SimplexCategory.mk 1)) γs))) := by
      dsimp [k, SSet.ιChainComplex, wS, w]
      exact Sigma.ι_desc _ _
    rw [h1]
    simp [γs]
  have hval : (k ≫ wS) (1 : ℤ) = simplexWinding (g.comp γ) := by
    rw [hkw, zToR_apply, Int.cast_one, one_mul]
  rw [hcomp_zero] at hval
  exact hwind hval.symm

/-! ### Section 2: Homotopy equivalence preserves integral singular homology -/

private lemma isIntegralHomologyIso_of_homotopyEquiv {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (g : C(A, B)) (h : C(B, A))
    (H₁ : ContinuousMap.Homotopy (h.comp g) (ContinuousMap.id A))
    (H₂ : ContinuousMap.Homotopy (g.comp h) (ContinuousMap.id B)) :
    IsIntegralHomologyIso g g.continuous := by
  intro d
  set F := (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} d).obj
    (AddCommGrpCat.of ℤ)
  let fg : TopCat.of A ⟶ TopCat.of B := TopCat.ofHom g
  let fh : TopCat.of B ⟶ TopCat.of A := TopCat.ofHom h
  have h1 : F.map fg ≫ F.map fh = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    have H1' : TopCat.Homotopy (fg ≫ fh) (𝟙 (TopCat.of A)) := H₁
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H1'
      (AddCommGrpCat.of ℤ) d
  have h2 : F.map fh ≫ F.map fg = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    have H2' : TopCat.Homotopy (fh ≫ fg) (𝟙 (TopCat.of B)) := H₂
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H2'
      (AddCommGrpCat.of ℤ) d
  exact ⟨⟨F.map fh, h1, h2⟩⟩

private lemma isZero_homology_one_e2 :
    IsZero (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 1).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of (EuclideanSpace ℝ (Fin 2)))) := by
  let g : C(EuclideanSpace ℝ (Fin 2), PUnit) := ContinuousMap.const _ PUnit.unit
  let h : C(PUnit, EuclideanSpace ℝ (Fin 2)) := ContinuousMap.const _ 0
  have hiso : IsIntegralHomologyIso g g.continuous := by
    refine isIntegralHomologyIso_of_homotopyEquiv g h ?_ ?_
    · exact
        { toFun := fun p => (p.1 : ℝ) • p.2
          continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul continuous_snd
          map_zero_left := fun x => by simp [g, h]
          map_one_left := fun x => by simp }
    · exact
        { toFun := fun _ => PUnit.unit
          continuous_toFun := continuous_const
          map_zero_left := fun _ => rfl
          map_one_left := fun _ => rfl }
  have : CategoryTheory.IsIso (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 1).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom g)) := hiso 1
  have hz : IsZero (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 1).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of PUnit)) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (C := AddCommGrpCat.{0}) 1 (AddCommGrpCat.of ℤ) (TopCat.of PUnit) one_ne_zero
  exact hz.of_iso (asIso (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 1).obj
    (AddCommGrpCat.of ℤ)).map (TopCat.ofHom g)))

/-! ### Section 3: The counterexample manifold X = Bl₀(ℝ²) \ {(0, 1)} -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev E0 := EuclideanSpace ℝ (Fin 0)

private noncomputable def mkE2 (a b : ℝ) : E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private noncomputable def mkE1 (a : ℝ) : E1 :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm ![a]

private lemma mkE2_zero (a b : ℝ) : mkE2 a b 0 = a := rfl
private lemma mkE2_one (a b : ℝ) : mkE2 a b 1 = b := rfl
private lemma mkE1_zero (a : ℝ) : mkE1 a 0 = a := rfl

private lemma continuous_mkE2 : Continuous (fun p : ℝ × ℝ => mkE2 p.1 p.2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd)

private lemma e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma continuous_mkE1 : Continuous mkE1 :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i; exact continuous_id)

private noncomputable def e2ToC : E2 ≃L[ℝ] ℂ :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans
    Complex.equivRealProdCLM.symm

private def BlowupSet : Set (ℂ × ℂ) :=
  {p | ‖p.2‖ = 1 ∧ starRingEnd ℂ p.1 * p.2 = p.1 ∧ p ≠ (0, 1)}

private abbrev BlowupX : Type := ↥BlowupSet

private noncomputable def thetaOf (w : ℂ) : ℝ :=
  (Real.pi + (Complex.log (-w)).im) / 2

private noncomputable def tOf (z w : ℂ) : ℝ :=
  (z * Complex.exp (-(thetaOf w : ℂ) * Complex.I)).re

private lemma neg_mem_slitPlane_of_unit_ne_one {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ 1) :
    -w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  have him : w.im = 0 := by simpa using h.2
  have hre : 0 ≤ w.re := by simpa using h.1
  have hnorm : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w
    rw [hw, one_pow, Complex.normSq_apply] at this
    linarith
  rw [him] at hnorm
  have hre1 : w.re = 1 := by nlinarith
  exact hne (Complex.ext hre1 him)

private lemma thetaOf_bounds {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ 1) :
    0 < thetaOf w ∧ thetaOf w < Real.pi := by
  have harg : -Real.pi < (-w).arg ∧ (-w).arg < Real.pi := by
    refine ⟨Complex.neg_pi_lt_arg (-w), lt_of_le_of_ne (Complex.arg_le_pi (-w)) ?_⟩
    intro hpi
    have hsp := neg_mem_slitPlane_of_unit_ne_one hw hne
    rw [Complex.mem_slitPlane_iff_arg] at hsp
    exact hsp.1 hpi
  dsimp [thetaOf]
  rw [Complex.log_im]
  constructor <;> linarith

private lemma exp_two_thetaOf {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.exp ((2 * thetaOf w : ℝ) * Complex.I) = w := by
  have hne0 : -w ≠ 0 := by
    intro h; have h0 : w = 0 := neg_eq_zero.mp h; rw [h0, norm_zero] at hw; norm_num at hw
  have hre : (Complex.log (-w)).re = 0 := by
    rw [Complex.log_re, norm_neg, hw, Real.log_one]
  have him_eq : ((Complex.log (-w)).im : ℂ) * Complex.I = Complex.log (-w) := by
    apply Complex.ext <;> simp [hre]
  have h2 : ((2 * thetaOf w : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I + Complex.log (-w) := by
    rw [← him_eq]
    dsimp [thetaOf]
    push_cast
    ring
  rw [h2, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_log hne0]
  ring

private lemma tOf_mul_exp_thetaOf {z w : ℂ} (hw : ‖w‖ = 1)
    (hrel : starRingEnd ℂ z * w = z) :
    (tOf z w : ℂ) * Complex.exp ((thetaOf w : ℂ) * Complex.I) = z := by
  set θ := thetaOf w
  set u := z * Complex.exp (-(θ : ℂ) * Complex.I)
  have hu_conj : starRingEnd ℂ u = u := by
    dsimp [u]
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-(θ : ℂ) * Complex.I) = (θ : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal]
    rw [hconj]
    have hexp2 : Complex.exp ((θ : ℂ) * Complex.I) =
        w * Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [← exp_two_thetaOf hw, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp2, ← mul_assoc, hrel]
  have hu_im : u.im = 0 := by
    have := congr_arg Complex.im hu_conj
    simp at this
    linarith
  have hu_eq : (u.re : ℂ) = u := Complex.ext rfl (by simp [hu_im])
  change (u.re : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z
  rw [hu_eq]
  dsimp [u]
  rw [mul_assoc, ← Complex.exp_add]
  simp

private lemma thetaOf_exp_two {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    thetaOf (Complex.exp ((2 * θ : ℝ) * Complex.I)) = θ := by
  dsimp [thetaOf]
  have hneg : -Complex.exp ((2 * θ : ℝ) * Complex.I) =
      Complex.exp (((2 * θ - Real.pi : ℝ) : ℂ) * Complex.I) := by
    have : ((2 * θ - Real.pi : ℝ) : ℂ) * Complex.I =
        ((2 * θ : ℝ) : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  rw [hneg, Complex.log_exp]
  · simp
  · simp; linarith
  · simp; linarith

private lemma tOf_exp {θ t : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    tOf ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.exp ((2 * θ : ℝ) * Complex.I)) = t := by
  dsimp [tOf]
  rw [thetaOf_exp_two h0 hpi, mul_assoc, ← Complex.exp_add]
  simp

private lemma mem_blowup_phi1 {θ t : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I),
      Complex.exp ((2 * θ : ℝ) * Complex.I)) ∈ BlowupSet := by
  refine ⟨?_, ?_, ?_⟩
  · exact Complex.norm_exp_ofReal_mul_I (2 * θ)
  · rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ ((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal]
    rw [hconj, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · intro heq
    have hw : Complex.exp ((2 * θ : ℝ) * Complex.I) = 1 := congr_arg Prod.snd heq
    have h1 := thetaOf_exp_two h0 hpi
    rw [hw] at h1
    have harg : (Complex.log (-1 : ℂ)).im = Real.pi := by
      rw [Complex.log_im, Complex.arg_neg_one]
    dsimp [thetaOf] at h1
    rw [harg] at h1
    linarith

private lemma mem_blowup_phi2 {z : ℂ} (hz : z ≠ 0) :
    (z, z / starRingEnd ℂ z) ∈ BlowupSet := by
  have hcz : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hz)]
  · exact mul_div_cancel₀ z hcz
  · intro heq; exact hz (congr_arg Prod.fst heq)

private noncomputable def blowupOne : BlowupX :=
  ⟨(1, 1), ⟨by simp, by simp, by intro h; have := congr_arg Prod.fst h; norm_num at this⟩⟩

private noncomputable def chart1Inv (v : E2) : BlowupX :=
  if h : 0 < v 0 ∧ v 0 < Real.pi then
    ⟨((v 1 : ℂ) * Complex.exp ((v 0 : ℂ) * Complex.I),
      Complex.exp ((2 * v 0 : ℝ) * Complex.I)), mem_blowup_phi1 h.1 h.2⟩
  else blowupOne

private lemma chart1Inv_val {v : E2} (hv : 0 < v 0 ∧ v 0 < Real.pi) :
    (chart1Inv v).1 =
      ((v 1 : ℂ) * Complex.exp ((v 0 : ℂ) * Complex.I),
        Complex.exp ((2 * v 0 : ℝ) * Complex.I)) := by
  simp [chart1Inv, hv]

private noncomputable def chart1 : OpenPartialHomeomorph BlowupX E2 where
  toFun p := mkE2 (thetaOf p.1.2) (tOf p.1.1 p.1.2)
  invFun := chart1Inv
  source := {p : BlowupX | p.1.2 ≠ 1}
  target := {v : E2 | 0 < v 0 ∧ v 0 < Real.pi}
  map_source' p hp := by
    change 0 < mkE2 (thetaOf p.1.2) (tOf p.1.1 p.1.2) 0 ∧
      mkE2 (thetaOf p.1.2) (tOf p.1.1 p.1.2) 0 < Real.pi
    rw [mkE2_zero]
    exact thetaOf_bounds p.2.1 hp
  map_target' v hv := by
    change (chart1Inv v).1.2 ≠ 1
    rw [chart1Inv_val hv]
    intro hw
    dsimp only at hw
    have h1 := thetaOf_exp_two hv.1 hv.2
    rw [hw] at h1
    dsimp [thetaOf] at h1
    rw [Complex.log_im, Complex.arg_neg_one] at h1
    have hv2 : v 0 < Real.pi := hv.2
    linarith
  left_inv' p hp := by
    have hb : 0 < (mkE2 (thetaOf p.1.2) (tOf p.1.1 p.1.2)) 0 ∧
        (mkE2 (thetaOf p.1.2) (tOf p.1.1 p.1.2)) 0 < Real.pi := by
      rw [mkE2_zero]; exact thetaOf_bounds p.2.1 hp
    apply Subtype.ext
    rw [chart1Inv_val hb, mkE2_zero, mkE2_one]
    exact Prod.ext (tOf_mul_exp_thetaOf p.2.1 p.2.2.1) (exp_two_thetaOf p.2.1)
  right_inv' v hv := by
    apply e2_ext
    · rw [chart1Inv_val hv, mkE2_zero]; exact thetaOf_exp_two hv.1 hv.2
    · rw [chart1Inv_val hv, mkE2_one]; exact tOf_exp hv.1 hv.2
  open_source := isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
  open_target := (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)
  continuousOn_toFun := by
    have hθ : ContinuousOn (fun p : BlowupX => thetaOf p.1.2) {p : BlowupX | p.1.2 ≠ 1} := by
      intro p hp
      have hsp := neg_mem_slitPlane_of_unit_ne_one p.2.1 hp
      have hlog : ContinuousAt (fun q : BlowupX => (Complex.log (-q.1.2)).im) p :=
        Complex.continuous_im.continuousAt.comp
          (ContinuousAt.comp (g := Complex.log) (f := fun q : BlowupX => -q.1.2)
            (continuousAt_clog hsp)
            (continuous_neg.comp (continuous_snd.comp continuous_subtype_val)).continuousAt)
      exact ((continuousAt_const.add hlog).div_const 2).continuousWithinAt
    have ht : ContinuousOn (fun p : BlowupX => tOf p.1.1 p.1.2) {p : BlowupX | p.1.2 ≠ 1} := by
      intro p hp
      have h1 : ContinuousWithinAt (fun q : BlowupX => q.1.1) {p | p.1.2 ≠ 1} p :=
        (continuous_fst.comp continuous_subtype_val).continuousWithinAt
      have h2 : ContinuousWithinAt (fun q : BlowupX =>
          Complex.exp (-(thetaOf q.1.2 : ℂ) * Complex.I)) {p | p.1.2 ≠ 1} p :=
        Complex.continuous_exp.continuousAt.comp_continuousWithinAt
          (((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hθ p hp)).neg).mul
            continuousWithinAt_const)
      exact Complex.continuous_re.continuousAt.comp_continuousWithinAt (h1.mul h2)
    exact continuous_mkE2.comp_continuousOn (hθ.prodMk ht)
  continuousOn_invFun := by
    have hg : Continuous (fun v : E2 =>
        ((v 1 : ℂ) * Complex.exp ((v 0 : ℂ) * Complex.I),
          Complex.exp ((2 * v 0 : ℝ) * Complex.I))) := by
      have hv0 : Continuous (fun v : E2 => v 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
      have hv1 : Continuous (fun v : E2 => v 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
      exact ((Complex.continuous_ofReal.comp hv1).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp hv0).mul continuous_const))).prodMk
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul hv0)).mul continuous_const))
    have hsub : ContinuousOn (fun v : E2 => (chart1Inv v).1)
        {v : E2 | 0 < v 0 ∧ v 0 < Real.pi} :=
      hg.continuousOn.congr fun v hv => chart1Inv_val hv
    exact continuousOn_iff_continuous_domRestrict.mpr
      (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hsub) _)

private noncomputable def chart2Inv (v : E2) : BlowupX :=
  if h : v ≠ 0 then
    ⟨(e2ToC v, e2ToC v / starRingEnd ℂ (e2ToC v)), mem_blowup_phi2 (by simpa using h)⟩
  else blowupOne

private lemma chart2Inv_val {v : E2} (hv : v ≠ 0) :
    (chart2Inv v).1 = (e2ToC v, e2ToC v / starRingEnd ℂ (e2ToC v)) := by
  simp [chart2Inv, hv]

private noncomputable def chart2 : OpenPartialHomeomorph BlowupX E2 where
  toFun p := e2ToC.symm p.1.1
  invFun := chart2Inv
  source := {p : BlowupX | p.1.1 ≠ 0}
  target := {v : E2 | v ≠ 0}
  map_source' p hp := by
    change e2ToC.symm p.1.1 ≠ 0
    intro h0
    apply hp
    have := congr_arg e2ToC h0
    simpa using this
  map_target' v hv := by
    change (chart2Inv v).1.1 ≠ 0
    rw [chart2Inv_val hv]
    simpa using hv
  left_inv' p hp := by
    have hv : e2ToC.symm p.1.1 ≠ 0 := by
      intro h0; apply hp; have := congr_arg e2ToC h0; simpa using this
    apply Subtype.ext
    rw [chart2Inv_val hv, ContinuousLinearEquiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    have hcz : starRingEnd ℂ p.1.1 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hp
    exact (div_eq_iff hcz).mpr (p.2.2.1.symm.trans (mul_comm _ _))
  right_inv' v hv := by
    rw [chart2Inv_val hv, ContinuousLinearEquiv.symm_apply_apply]
  open_source := isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := isOpen_ne
  continuousOn_toFun :=
    (e2ToC.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn
  continuousOn_invFun := by
    have hcont : ContinuousOn (fun v : E2 =>
        (e2ToC v, e2ToC v / starRingEnd ℂ (e2ToC v))) {v : E2 | v ≠ 0} := by
      have hz : ContinuousOn (fun v : E2 => e2ToC v) {v : E2 | v ≠ 0} :=
        e2ToC.continuous.continuousOn
      have hcz : ContinuousOn (fun v : E2 => starRingEnd ℂ (e2ToC v)) {v : E2 | v ≠ 0} :=
        (Complex.continuous_conj.comp e2ToC.continuous).continuousOn
      refine hz.prodMk (hz.div hcz fun v hv => ?_)
      exact (map_ne_zero (starRingEnd ℂ)).mpr (by simpa using hv)
    have hsub : ContinuousOn (fun v : E2 => (chart2Inv v).1) {v : E2 | v ≠ 0} :=
      hcont.congr fun v hv => chart2Inv_val hv
    exact continuousOn_iff_continuous_domRestrict.mpr
      (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hsub) _)

private noncomputable instance instChartedSpaceBlowupX : ChartedSpace E2 BlowupX where
  atlas := {chart1, chart2}
  chartAt p := if p.1.2 ≠ 1 then chart1 else chart2
  mem_chart_source p := by
    by_cases h : p.1.2 ≠ 1
    · rw [if_pos h]
      exact h
    · rw [if_neg h]
      change p.1.1 ≠ 0
      push Not at h
      intro hz
      exact p.2.2.2 (Prod.ext hz h)
  chart_mem_atlas p := by
    by_cases h : p.1.2 ≠ 1 <;> simp [h]

private lemma contDiffOn_chart1_symm_trans_chart2 :
    ContDiffOn ℝ (⊤ : ℕ∞) (chart1.symm.trans chart2) (chart1.symm.trans chart2).source := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun v : E2 =>
      e2ToC.symm ((v 1 : ℂ) * Complex.exp ((v 0 : ℂ) * Complex.I))) := by
    have hv0 : ContDiff ℝ (⊤ : ℕ∞) (fun v : E2 => v 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
    have hv1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : E2 => v 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
    have hof0 : ContDiff ℝ (⊤ : ℕ∞) (fun v : E2 => (v 0 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hv0
    have hof1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : E2 => (v 1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hv1
    have hexp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
      (Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ
    exact e2ToC.symm.contDiff.comp (hof1.mul (hexp.comp (hof0.mul contDiff_const)))
  refine hg.contDiffOn.congr fun v hv => ?_
  have hv1 : 0 < v 0 ∧ v 0 < Real.pi := by simpa [chart1] using hv.1
  change e2ToC.symm (chart1Inv v).1.1 = _
  rw [chart1Inv_val hv1]

private lemma contDiffOn_chart2_symm_trans_chart1 :
    ContDiffOn ℝ (⊤ : ℕ∞) (chart2.symm.trans chart1) (chart2.symm.trans chart1).source := by
  intro v hv
  have hv0 : v ≠ 0 := by simpa [chart2] using hv.1
  have hz : e2ToC v ≠ 0 := by simpa using hv0
  have hw_ne : e2ToC v / starRingEnd ℂ (e2ToC v) ≠ 1 := by
    have h2 : (chart2Inv v).1.2 ≠ 1 := hv.2
    rwa [chart2Inv_val hv0] at h2
  have hw_norm : ‖e2ToC v / starRingEnd ℂ (e2ToC v)‖ = 1 :=
    (mem_blowup_phi2 hz).1
  have hsp : -(e2ToC v / starRingEnd ℂ (e2ToC v)) ∈ Complex.slitPlane :=
    neg_mem_slitPlane_of_unit_ne_one hw_norm hw_ne
  let wfn (u : E2) : ℂ := e2ToC u / starRingEnd ℂ (e2ToC u)
  have hwfn : ContDiffAt ℝ (⊤ : ℕ∞) wfn v := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : E2 => e2ToC u) v := e2ToC.contDiff.contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : E2 => starRingEnd ℂ (e2ToC u)) v :=
      (Complex.conjCLE.contDiff.comp e2ToC.contDiff).contDiffAt
    have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (Inv.inv : ℂ → ℂ) (starRingEnd ℂ (e2ToC v)) :=
      contDiffAt_inv ℝ ((map_ne_zero (starRingEnd ℂ)).mpr hz)
    have hdiv : wfn = fun u : E2 => e2ToC u * (starRingEnd ℂ (e2ToC u))⁻¹ := by
      ext u; exact div_eq_mul_inv _ _
    rw [hdiv]
    exact h1.mul (hinv.comp v h2)
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : E2 => Complex.log (-wfn u)) v := by
    have hcl : ContDiffAt ℝ (⊤ : ℕ∞) Complex.log (-wfn v) :=
      (Complex.contDiffAt_log hsp : ContDiffAt ℂ (⊤ : ℕ∞) Complex.log (-wfn v)).restrict_scalars ℝ
    exact hcl.comp v hwfn.neg
  have hθ : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : E2 => thetaOf (wfn u)) v :=
    (contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp v hlog)).div_const 2
  have ht : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : E2 => tOf (e2ToC u) (wfn u)) v := by
    have hexpR : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
      (Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ
    have hexp : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun u : E2 => Complex.exp (-(thetaOf (wfn u) : ℂ) * Complex.I)) v :=
      hexpR.contDiffAt.comp v
        (((Complex.ofRealCLM.contDiff.contDiffAt.comp v hθ).neg).mul contDiffAt_const)
    exact Complex.reCLM.contDiff.contDiffAt.comp v (e2ToC.contDiff.contDiffAt.mul hexp)
  have hfull : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun u : E2 => mkE2 (thetaOf (wfn u)) (tOf (e2ToC u) (wfn u))) v := by
    have hmk : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => mkE2 p.1 p.2) := by
      have hlin : (fun p : ℝ × ℝ => mkE2 p.1 p.2) =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i => match i with
              | ⟨0, _⟩ => ContinuousLinearMap.fst ℝ ℝ ℝ
              | ⟨1, _⟩ => ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        ext p i; fin_cases i <;> rfl
      rw [hlin]
      exact ContinuousLinearMap.contDiff _
    exact hmk.contDiffAt.comp v (hθ.prodMk ht)
  refine hfull.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hopen : IsOpen (chart2.symm.trans chart1).source := (chart2.symm.trans chart1).open_source
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hv)] with u hu
    have hu0 : u ≠ 0 := by simpa [chart2] using hu.1
    change mkE2 (thetaOf (chart2Inv u).1.2) (tOf (chart2Inv u).1.1 (chart2Inv u).1.2) = _
    rw [chart2Inv_val hu0]
  · change mkE2 (thetaOf (chart2Inv v).1.2) (tOf (chart2Inv v).1.1 (chart2Inv v).1.2) = _
    rw [chart2Inv_val hv0]

private instance instIsManifoldBlowupX : IsManifold (𝓡 2) (⊤ : ℕ∞) BlowupX := by
  have : HasGroupoid BlowupX (contDiffGroupoid (⊤ : ℕ∞) (𝓡 2)) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    change e ∈ ({chart1, chart2} : Set _) at he
    change e' ∈ ({chart1, chart2} : Set _) at he'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact symm_trans_mem_contDiffGroupoid chart1
    · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_id, Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ]
      exact ⟨contDiffOn_chart1_symm_trans_chart2, contDiffOn_chart2_symm_trans_chart1⟩
    · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_id, Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ]
      exact ⟨contDiffOn_chart2_symm_trans_chart1, contDiffOn_chart1_symm_trans_chart2⟩
    · exact symm_trans_mem_contDiffGroupoid chart2
  exact IsManifold.mk' (𝓡 2) (⊤ : ℕ∞) BlowupX

private instance instConnectedSpaceBlowupX : ConnectedSpace BlowupX := by
  have hU1 : IsConnected chart1.source := by
    have ht : IsConnected chart1.target := by
      have hconv : Convex ℝ chart1.target := by
        intro x hx y hy a b ha hb hab
        have hx' : 0 < x 0 ∧ x 0 < Real.pi := hx
        have hy' : 0 < y 0 ∧ y 0 < Real.pi := hy
        change 0 < (a • x + b • y) 0 ∧ (a • x + b • y) 0 < Real.pi
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          subst ha0 hb1
          simpa using hy'
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          constructor <;> nlinarith
      refine hconv.isConnected ⟨mkE2 (Real.pi / 2) 0, ?_⟩
      change 0 < (mkE2 (Real.pi / 2) 0) 0 ∧ (mkE2 (Real.pi / 2) 0) 0 < Real.pi
      rw [mkE2_zero]
      exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    have := ht.image chart1.symm chart1.continuousOn_invFun
    rwa [chart1.symm_image_target_eq_source] at this
  have hU2 : IsConnected chart2.source := by
    have ht : IsConnected chart2.target := by
      have hdim : (1 : Cardinal) < Module.rank ℝ E2 := by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num
      have hpc : IsPathConnected ({(0 : E2)}ᶜ) :=
        isPathConnected_compl_singleton_of_one_lt_rank hdim 0
      exact hpc.isConnected
    have := ht.image chart2.symm chart2.continuousOn_invFun
    rwa [chart2.symm_image_target_eq_source] at this
  have hcov : chart1.source ∪ chart2.source = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true, chart1, chart2, Set.mem_ofPred_eq]
    by_cases h : p.1.2 ≠ 1
    · exact Or.inl h
    · push Not at h
      exact Or.inr fun hz => p.2.2.2 (Prod.ext hz h)
  have hinter : (chart1.source ∩ chart2.source).Nonempty := by
    refine ⟨⟨(Complex.I, -1), ?_⟩, ?_, ?_⟩
    · refine ⟨by simp, by simp, ?_⟩
      intro h; have := congr_arg Prod.fst h; exact Complex.I_ne_zero this
    · change (-1 : ℂ) ≠ 1; norm_num
    · change (Complex.I : ℂ) ≠ 0; exact Complex.I_ne_zero
  rw [connectedSpace_iff_univ, ← hcov]
  exact ⟨hU1.1.mono Set.subset_union_left, hU1.2.union' hinter hU2.2⟩

/-! ### Section 4: The smooth projection f : BlowupX → E2 and its two strata -/

private noncomputable def blowupProj (p : BlowupX) : E2 := e2ToC.symm p.1.1

private lemma contMDiff_blowupProj : ContMDiff (𝓡 2) (𝓡 2) (⊤ : ℕ∞) blowupProj := by
  intro x
  have hcont : Continuous blowupProj :=
    e2ToC.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)
  by_cases hx : x.1.2 ≠ 1
  · have hch1 : chart1 ∈ IsManifold.maximalAtlas (𝓡 2) (⊤ : ℕ∞) BlowupX :=
      IsManifold.subset_maximalAtlas (Set.mem_insert chart1 {chart2})
    rw [contMDiffAt_iff_of_mem_maximalAtlas hch1
      (IsManifold.subset_maximalAtlas (chart_mem_atlas E2 (blowupProj x))) hx (Set.mem_univ _)]
    refine ⟨hcont.continuousAt, ?_⟩
    have hg : ContDiff ℝ (⊤ : ℕ∞) (fun v : E2 =>
        e2ToC.symm ((v 1 : ℂ) * Complex.exp ((v 0 : ℂ) * Complex.I))) := by
      have hv0 : ContDiff ℝ (⊤ : ℕ∞) (fun v : E2 => v 0) :=
        (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
      have hv1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : E2 => v 1) :=
        (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
      have hexpR : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
        (Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ
      exact e2ToC.symm.contDiff.comp
        ((Complex.ofRealCLM.contDiff.comp hv1).mul
          (hexpR.comp ((Complex.ofRealCLM.contDiff.comp hv0).mul contDiff_const)))
    have hmem_tgt : (chart1.extend (𝓡 2)) x ∈ chart1.target := chart1.map_source hx
    refine hg.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (chart1.open_target.mem_nhds hmem_tgt)] with v hv
      change e2ToC.symm (chart1Inv v).1.1 = _
      rw [chart1Inv_val hv]
    · change e2ToC.symm (chart1Inv ((chart1.extend (𝓡 2)) x)).1.1 = _
      rw [chart1Inv_val hmem_tgt]
  · have hx2 : x ∈ chart2.source := by
      push Not at hx
      change x.1.1 ≠ 0
      intro hz
      exact x.2.2.2 (Prod.ext hz hx)
    have hch2 : chart2 ∈ IsManifold.maximalAtlas (𝓡 2) (⊤ : ℕ∞) BlowupX :=
      IsManifold.subset_maximalAtlas (Set.mem_insert_of_mem _ (Set.mem_singleton chart2))
    rw [contMDiffAt_iff_of_mem_maximalAtlas hch2
      (IsManifold.subset_maximalAtlas (chart_mem_atlas E2 (blowupProj x))) hx2 (Set.mem_univ _)]
    refine ⟨hcont.continuousAt, ?_⟩
    have hmem_tgt : (chart2.extend (𝓡 2)) x ∈ chart2.target := chart2.map_source hx2
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (chart2.open_target.mem_nhds hmem_tgt)] with v hv
      change e2ToC.symm (chart2Inv v).1.1 = v
      rw [chart2Inv_val hv, ContinuousLinearEquiv.symm_apply_apply]
    · change e2ToC.symm (chart2Inv ((chart2.extend (𝓡 2)) x)).1.1 = (chart2.extend (𝓡 2)) x
      rw [chart2Inv_val hmem_tgt, ContinuousLinearEquiv.symm_apply_apply]

private def strata2 : Fin 2 → Set E2 := fun i =>
  if i.val = 0 then {(0 : E2)} else {(0 : E2)}ᶜ

private lemma strata2_pairwise : Pairwise (Function.onFun Disjoint strata2) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact disjoint_compl_right
  · exact disjoint_compl_left
  · exact absurd rfl hij

private lemma strata2_union : (⋃ i, strata2 i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases h : x = 0
  · exact ⟨0, by simp [strata2, h]⟩
  · exact ⟨1, by simp [strata2, h]⟩

private lemma strata2_locallyClosed : ∀ i, IsLocallyClosed (strata2 i) := by
  intro i
  fin_cases i
  · exact isClosed_singleton.isLocallyClosed
  · exact isClosed_singleton.isOpen_compl.isLocallyClosed

/-! #### Stratum 0: Y₀ = {0} and X₀ = f⁻¹({0}) ≅ (0, π) -/

private noncomputable def y0Homeo : ({(0 : E2)} : Set E2) ≃ₜ E0 where
  toFun _ := 0
  invFun _ := ⟨0, rfl⟩
  left_inv x := Subtype.ext x.2.symm
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

private noncomputable instance instChartedSpaceY0 : ChartedSpace E0 ({(0 : E2)} : Set E2) :=
  y0Homeo.isOpenEmbedding.singletonChartedSpace

private instance isManifoldY0 : IsManifold (𝓡 0) (⊤ : ℕ∞) ({(0 : E2)} : Set E2) := by
  have : HasGroupoid ({(0 : E2)} : Set E2) (contDiffGroupoid (⊤ : ℕ∞) (𝓡 0)) :=
    y0Homeo.isOpenEmbedding.singleton_hasGroupoid (contDiffGroupoid (⊤ : ℕ∞) (𝓡 0))
  exact IsManifold.mk' (𝓡 0) (⊤ : ℕ∞) ({(0 : E2)} : Set E2)

private lemma isSmoothEmbeddingY0 :
    Manifold.IsSmoothEmbedding (𝓡 0) (𝓡 2) (⊤ : ℕ∞) (Subtype.val : ({(0 : E2)} : Set E2) → E2) := by
  refine ⟨?_, IsEmbedding.subtypeVal⟩
  refine ⟨E2, inferInstance, inferInstance, fun x => ?_⟩
  let eqv : (E0 × E2) ≃L[ℝ] E2 :=
    { toFun := Prod.snd
      invFun := fun v => (0, v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd
      continuous_invFun := continuous_const.prodMk continuous_id }
  let y0Chart := y0Homeo.isOpenEmbedding.toOpenPartialHomeomorph y0Homeo
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts eqv y0Chart
    (OpenPartialHomeomorph.refl E2)
    (by simp [y0Chart]) (by simp)
    (IsManifold.subset_maximalAtlas (Set.mem_singleton y0Chart))
    (IsManifold.subset_maximalAtlas (by simp))
    (by intro _ _; simp)
    (by
      intro u _
      change ((y0Chart.symm u : ({(0 : E2)} : Set E2)) : E2) = 0
      exact (y0Chart.symm u).2)

private noncomputable def x0Map (p : ↥(blowupProj ⁻¹' {(0 : E2)})) : E1 :=
  mkE1 (thetaOf p.1.1.2)

private lemma x0_w_ne_one (p : ↥(blowupProj ⁻¹' {(0 : E2)})) : p.1.1.2 ≠ 1 := by
  intro hw
  have hz : p.1.1.1 = 0 := by
    have h0 : blowupProj p.1 = 0 := p.2
    have := congr_arg e2ToC h0
    simpa [blowupProj] using this
  exact p.1.2.2.2 (Prod.ext hz hw)

private lemma x0_z_eq_zero (p : ↥(blowupProj ⁻¹' {(0 : E2)})) : p.1.1.1 = 0 := by
  have h0 : blowupProj p.1 = 0 := p.2
  have := congr_arg e2ToC h0
  simpa [blowupProj] using this

private noncomputable def x0Default : ↥(blowupProj ⁻¹' {(0 : E2)}) :=
  ⟨⟨(0, -1), ⟨by simp, by simp, by intro h; have := congr_arg Prod.snd h; norm_num at this⟩⟩,
    by simp [blowupProj]⟩

private noncomputable def x0ChartInv (u : E1) : ↥(blowupProj ⁻¹' {(0 : E2)}) :=
  if h : 0 < u 0 ∧ u 0 < Real.pi then
    ⟨⟨(0, Complex.exp ((2 * u 0 : ℝ) * Complex.I)), by
      have := mem_blowup_phi1 (t := 0) h.1 h.2
      simpa using this⟩, by simp [blowupProj]⟩
  else x0Default

private lemma x0ChartInv_val {u : E1} (hu : 0 < u 0 ∧ u 0 < Real.pi) :
    (x0ChartInv u).1.1 = (0, Complex.exp ((2 * u 0 : ℝ) * Complex.I)) := by
  simp [x0ChartInv, hu]

private noncomputable def x0Chart :
    OpenPartialHomeomorph ↥(blowupProj ⁻¹' {(0 : E2)}) E1 where
  toFun := x0Map
  invFun := x0ChartInv
  source := Set.univ
  target := {u : E1 | 0 < u 0 ∧ u 0 < Real.pi}
  map_source' p _ := by
    change 0 < mkE1 (thetaOf p.1.1.2) 0 ∧ mkE1 (thetaOf p.1.1.2) 0 < Real.pi
    rw [mkE1_zero]
    exact thetaOf_bounds p.1.2.1 (x0_w_ne_one p)
  map_target' _ _ := Set.mem_univ _
  left_inv' p _ := by
    have hb : 0 < (x0Map p) 0 ∧ (x0Map p) 0 < Real.pi := by
      change 0 < mkE1 (thetaOf p.1.1.2) 0 ∧ mkE1 (thetaOf p.1.1.2) 0 < Real.pi
      rw [mkE1_zero]
      exact thetaOf_bounds p.1.2.1 (x0_w_ne_one p)
    apply Subtype.ext; apply Subtype.ext
    rw [x0ChartInv_val hb]
    change (0, Complex.exp ((2 * mkE1 (thetaOf p.1.1.2) 0 : ℝ) * Complex.I)) = p.1.1
    rw [mkE1_zero]
    exact Prod.ext (x0_z_eq_zero p).symm (exp_two_thetaOf p.1.2.1)
  right_inv' u hu := by
    ext i; fin_cases i
    change mkE1 (thetaOf (x0ChartInv u).1.1.2) 0 = u 0
    rw [mkE1_zero, x0ChartInv_val hu]
    exact thetaOf_exp_two hu.1 hu.2
  open_source := isOpen_univ
  open_target := (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
  continuousOn_toFun := by
    intro p _
    have hsp := neg_mem_slitPlane_of_unit_ne_one p.1.2.1 (x0_w_ne_one p)
    have hlog : ContinuousAt (fun q : ↥(blowupProj ⁻¹' {(0 : E2)}) =>
        (Complex.log (-q.1.1.2)).im) p :=
      Complex.continuous_im.continuousAt.comp
        (ContinuousAt.comp (g := Complex.log)
          (f := fun q : ↥(blowupProj ⁻¹' {(0 : E2)}) => -q.1.1.2)
          (continuousAt_clog hsp)
          (continuous_neg.comp (continuous_snd.comp
            (continuous_subtype_val.comp continuous_subtype_val))).continuousAt)
    have hθ : ContinuousAt (fun q : ↥(blowupProj ⁻¹' {(0 : E2)}) => thetaOf q.1.1.2) p :=
      (continuousAt_const.add hlog).div_const 2
    exact (continuous_mkE1.continuousAt.comp hθ).continuousWithinAt
  continuousOn_invFun := by
    have hg : Continuous (fun u : E1 => ((0 : ℂ), Complex.exp ((2 * u 0 : ℝ) * Complex.I))) := by
      have hu0 : Continuous (fun u : E1 => u 0) := (EuclideanSpace.proj (0 : Fin 1)).continuous
      exact continuous_const.prodMk
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul hu0)).mul continuous_const))
    have hsub : ContinuousOn (fun u : E1 => (x0ChartInv u).1.1)
        {u : E1 | 0 < u 0 ∧ u 0 < Real.pi} :=
      hg.continuousOn.congr fun u hu => x0ChartInv_val hu
    exact continuousOn_iff_continuous_domRestrict.mpr
      (Continuous.subtype_mk (Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.mp hsub) _) _)

private noncomputable instance instChartedSpaceX0 :
    ChartedSpace E1 ↥(blowupProj ⁻¹' {(0 : E2)}) :=
  x0Chart.singletonChartedSpace rfl

private instance isManifoldX0 :
    IsManifold (𝓡 1) (⊤ : ℕ∞) ↥(blowupProj ⁻¹' {(0 : E2)}) := by
  have : HasGroupoid ↥(blowupProj ⁻¹' {(0 : E2)}) (contDiffGroupoid (⊤ : ℕ∞) (𝓡 1)) :=
    x0Chart.singleton_hasGroupoid rfl (contDiffGroupoid (⊤ : ℕ∞) (𝓡 1))
  exact IsManifold.mk' (𝓡 1) (⊤ : ℕ∞) ↥(blowupProj ⁻¹' {(0 : E2)})

private lemma isSmoothEmbeddingX0 :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) (⊤ : ℕ∞)
      (Subtype.val : ↥(blowupProj ⁻¹' {(0 : E2)}) → BlowupX) := by
  refine ⟨?_, IsEmbedding.subtypeVal⟩
  refine ⟨E1, inferInstance, inferInstance, fun p => ?_⟩
  let eqv : (E1 × E1) ≃L[ℝ] E2 :=
    { toFun := fun q => mkE2 (q.1 0) (q.2 0)
      invFun := fun v => (mkE1 (v 0), mkE1 (v 1))
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun r a => by ext i; fin_cases i <;> rfl
      left_inv := fun q => by apply Prod.ext <;> (ext i; fin_cases i; rfl)
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      continuous_toFun := continuous_mkE2.comp
        (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst).prodMk
          ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd))
      continuous_invFun :=
        (continuous_mkE1.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).prodMk
        (continuous_mkE1.comp (EuclideanSpace.proj (1 : Fin 2)).continuous) }
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts eqv x0Chart chart1
    (Set.mem_univ p) (x0_w_ne_one p)
    (IsManifold.subset_maximalAtlas (Set.mem_singleton x0Chart))
    (IsManifold.subset_maximalAtlas (Set.mem_insert chart1 {chart2}))
    (fun q _ => x0_w_ne_one q)
    (by
      intro u hu
      have hu' : 0 < u 0 ∧ u 0 < Real.pi := by simpa [x0Chart] using hu
      change mkE2 (thetaOf (x0ChartInv u).1.1.2) (tOf (x0ChartInv u).1.1.1 (x0ChartInv u).1.1.2) =
        mkE2 (u 0) 0
      rw [x0ChartInv_val hu']
      apply e2_ext
      · rw [mkE2_zero, mkE2_zero]; exact thetaOf_exp_two hu'.1 hu'.2
      · rw [mkE2_one, mkE2_one]; simp [tOf])

private lemma isSmoothFiberBundle_stratum0 :
    IsSmoothFiberBundle 1 0
      (Set.MapsTo.restrict blowupProj (blowupProj ⁻¹' {(0 : E2)}) {(0 : E2)}
        (Set.mapsTo_preimage blowupProj {(0 : E2)}))
      (contMDiff_blowupProj.continuous.restrict (Set.mapsTo_preimage blowupProj {(0 : E2)})) := by
  refine ⟨1, ↥(blowupProj ⁻¹' {(0 : E2)}), inferInstance, inferInstance, inferInstance,
    instChartedSpaceX0, isManifoldX0, fun y => ⟨⊤, Set.mem_univ y, ?_, ?_⟩⟩
  · let p0 := Set.MapsTo.restrict blowupProj (blowupProj ⁻¹' {(0 : E2)}) {(0 : E2)}
      (Set.mapsTo_preimage blowupProj {(0 : E2)})
    let hp0 : Continuous p0 :=
      contMDiff_blowupProj.continuous.restrict (Set.mapsTo_preimage blowupProj {(0 : E2)})
    let domOpen : TopologicalSpace.Opens ↥(blowupProj ⁻¹' {(0 : E2)}) :=
      ⟨p0 ⁻¹' ((⊤ : TopologicalSpace.Opens ({(0 : E2)} : Set E2)) : Set _),
        (⊤ : TopologicalSpace.Opens _).isOpen.preimage hp0⟩
    refine
      { toFun := fun x => (⟨p0 x.1, trivial⟩, x.1)
        invFun := fun q => ⟨q.2, trivial⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun q => by
          refine Prod.ext (Subtype.ext (Subtype.ext ?_)) rfl
          have h1 : (p0 q.2).1 = 0 := (p0 q.2).2
          have h2 : q.1.1.1 = 0 := q.1.1.2
          exact h1.trans h2.symm
        contMDiff_toFun := ?_
        contMDiff_invFun := ?_ }
    · refine ContMDiff.prodMk ?_ ?_
      · refine (contMDiff_const (c := (⟨y, trivial⟩ :
            ↥(⊤ : TopologicalSpace.Opens ({(0 : E2)} : Set E2))))).congr fun x => ?_
        apply Subtype.ext; apply Subtype.ext
        have h1 : (p0 x.1).1 = 0 := (p0 x.1).2
        have h2 : y.1 = 0 := y.2
        exact h1.trans h2.symm
      · exact (Manifold.IsImmersion.of_opens domOpen).contMDiff
    · rw [ContMDiff.iff_comp_isImmersion (Manifold.IsImmersion.of_opens domOpen)]
      exact ⟨Continuous.subtype_mk continuous_snd _, contMDiff_snd⟩
  · intro _; rfl

private lemma isIntegralHomologyIso_stratum0 :
    IsIntegralHomologyIso
      (Set.MapsTo.restrict blowupProj (blowupProj ⁻¹' {(0 : E2)}) {(0 : E2)}
        (Set.mapsTo_preimage blowupProj {(0 : E2)}))
      (contMDiff_blowupProj.continuous.restrict (Set.mapsTo_preimage blowupProj {(0 : E2)})) := by
  let p0 : C(↥(blowupProj ⁻¹' {(0 : E2)}), ({(0 : E2)} : Set E2)) :=
    ⟨Set.MapsTo.restrict blowupProj (blowupProj ⁻¹' {(0 : E2)}) {(0 : E2)}
      (Set.mapsTo_preimage blowupProj {(0 : E2)}),
      contMDiff_blowupProj.continuous.restrict (Set.mapsTo_preimage blowupProj {(0 : E2)})⟩
  let basePt : ↥(blowupProj ⁻¹' {(0 : E2)}) := x0Chart.symm (mkE1 (Real.pi / 2))
  refine isIntegralHomologyIso_of_homotopyEquiv p0 (ContinuousMap.const _ basePt) ?_ ?_
  · refine
      { toFun := fun q =>
          x0Chart.symm (mkE1 ((1 - (q.1 : ℝ)) * (Real.pi / 2) + (q.1 : ℝ) * (x0Chart q.2 0)))
        continuous_toFun := ?_
        map_zero_left := fun _ => by simp [basePt]
        map_one_left := fun x => by
          have h1 : mkE1 (x0Chart x 0) = x0Chart x := by ext i; fin_cases i; rfl
          simpa [h1] using x0Chart.left_inv (Set.mem_univ x) }
    have harg_mem : ∀ q : unitInterval × ↥(blowupProj ⁻¹' {(0 : E2)}),
        mkE1 ((1 - (q.1 : ℝ)) * (Real.pi / 2) + (q.1 : ℝ) * (x0Chart q.2 0)) ∈ x0Chart.target := by
      intro q
      have ht : 0 ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ 1 := q.1.2
      have hx : 0 < x0Chart q.2 0 ∧ x0Chart q.2 0 < Real.pi :=
        x0Chart.map_source (Set.mem_univ q.2)
      change 0 < (mkE1 _ 0) ∧ (mkE1 _ 0) < Real.pi
      rw [mkE1_zero]
      constructor <;> nlinarith [Real.pi_pos]
    have harg_cont : Continuous (fun q : unitInterval × ↥(blowupProj ⁻¹' {(0 : E2)}) =>
        mkE1 ((1 - (q.1 : ℝ)) * (Real.pi / 2) + (q.1 : ℝ) * (x0Chart q.2 0))) := by
      have hx0 : Continuous (fun x : ↥(blowupProj ⁻¹' {(0 : E2)}) => x0Chart x 0) :=
        (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
          (continuousOn_univ.mp x0Chart.continuousOn_toFun)
      have hs : Continuous (fun q : unitInterval × ↥(blowupProj ⁻¹' {(0 : E2)}) => (q.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact continuous_mkE1.comp (((continuous_const.sub hs).mul continuous_const).add
        (hs.mul (hx0.comp continuous_snd)))
    exact x0Chart.continuousOn_invFun.comp_continuous harg_cont harg_mem
  · exact
      { toFun := fun q => q.2
        continuous_toFun := continuous_snd
        map_zero_left := fun y => by
          apply Subtype.ext
          have h1 : (p0 basePt).1 = 0 := (p0 basePt).2
          have h2 : y.1 = 0 := y.2
          exact h2.trans h1.symm
        map_one_left := fun _ => rfl }

/-! #### Stratum 1: Y₁ = {0}ᶜ and X₁ = f⁻¹({0}ᶜ) (open submanifolds, diffeomorphic!) -/

private def y1Open : TopologicalSpace.Opens E2 :=
  ⟨{(0 : E2)}ᶜ, isClosed_singleton.isOpen_compl⟩

private def x1Open : TopologicalSpace.Opens BlowupX :=
  ⟨blowupProj ⁻¹' {(0 : E2)}ᶜ,
    isClosed_singleton.isOpen_compl.preimage contMDiff_blowupProj.continuous⟩

private noncomputable instance instChartedSpaceY1 : ChartedSpace E2 ↥(({(0 : E2)} : Set E2)ᶜ) :=
  inferInstanceAs (ChartedSpace E2 y1Open)

private instance isManifoldY1 : IsManifold (𝓡 2) (⊤ : ℕ∞) ↥(({(0 : E2)} : Set E2)ᶜ) :=
  inferInstanceAs (IsManifold (𝓡 2) (⊤ : ℕ∞) y1Open)

private noncomputable instance instChartedSpaceX1 :
    ChartedSpace E2 ↥(blowupProj ⁻¹' {(0 : E2)}ᶜ) :=
  inferInstanceAs (ChartedSpace E2 x1Open)

private instance isManifoldX1 :
    IsManifold (𝓡 2) (⊤ : ℕ∞) ↥(blowupProj ⁻¹' {(0 : E2)}ᶜ) :=
  inferInstanceAs (IsManifold (𝓡 2) (⊤ : ℕ∞) x1Open)

private noncomputable def str1Diffeo :
    Diffeomorph (𝓡 2) (𝓡 2) x1Open y1Open (⊤ : ℕ∞) where
  toFun x := ⟨blowupProj x.1, x.2⟩
  invFun y := ⟨chart2Inv y.1, by
    change e2ToC.symm (chart2Inv y.1).1.1 ≠ 0
    have hy : y.1 ≠ 0 := y.2
    rw [chart2Inv_val hy, ContinuousLinearEquiv.symm_apply_apply]
    exact hy⟩
  left_inv x := by
    apply Subtype.ext
    have hx : x.1 ∈ chart2.source := by
      change x.1.1.1 ≠ 0
      intro h0
      have : blowupProj x.1 = 0 := by simp [blowupProj, h0]
      exact x.2 this
    exact chart2.left_inv hx
  right_inv y := by
    apply Subtype.ext
    have hy : y.1 ≠ 0 := y.2
    change e2ToC.symm (chart2Inv y.1).1.1 = y.1
    rw [chart2Inv_val hy, ContinuousLinearEquiv.symm_apply_apply]
  contMDiff_toFun := by
    rw [ContMDiff.iff_comp_isImmersion (Manifold.IsImmersion.of_opens y1Open)]
    exact ⟨Continuous.subtype_mk
        (contMDiff_blowupProj.continuous.comp continuous_subtype_val) _,
      contMDiff_blowupProj.comp (Manifold.IsImmersion.of_opens x1Open).contMDiff⟩
  contMDiff_invFun := by
    rw [ContMDiff.iff_comp_isImmersion (Manifold.IsImmersion.of_opens x1Open)]
    have hcont_val : Continuous (fun y : y1Open => chart2Inv y.1) :=
      chart2.continuousOn_invFun.comp_continuous continuous_subtype_val (fun y => y.2)
    refine ⟨Continuous.subtype_mk hcont_val _, ?_⟩
    intro y
    have hy : y.1 ≠ 0 := y.2
    have hmem : chart2Inv y.1 ∈ chart2.source := chart2.map_target hy
    have hch : chart2 ∈ IsManifold.maximalAtlas (𝓡 2) (⊤ : ℕ∞) BlowupX :=
      IsManifold.subset_maximalAtlas (Set.mem_insert_of_mem _ (Set.mem_singleton chart2))
    rw [contMDiffAt_iff_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem_atlas E2 y)) hch
      (mem_chart_source _ y) hmem]
    refine ⟨hcont_val.continuousAt, ?_⟩
    have hopen : IsOpen (chartAt E2 y).target := (chartAt E2 y).open_target
    have hy_tgt : (chartAt E2 y) y ∈ (chartAt E2 y).target :=
      (chartAt E2 y).map_source (mem_chart_source _ y)
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hy_tgt)] with v hv
      have hq : ((chartAt E2 y).symm v).1 = v := (chartAt E2 y).right_inv hv
      have hv0 : v ≠ 0 := by rw [← hq]; exact ((chartAt E2 y).symm v).2
      change e2ToC.symm (chart2Inv ((chartAt E2 y).symm v).1).1.1 = v
      rw [hq, chart2Inv_val hv0, ContinuousLinearEquiv.symm_apply_apply]
    · have hqy : ((chartAt E2 y).symm ((chartAt E2 y) y)).1 = (chartAt E2 y) y :=
        (chartAt E2 y).right_inv hy_tgt
      have hy0 : (chartAt E2 y) y ≠ 0 := by
        rw [← hqy]; exact ((chartAt E2 y).symm ((chartAt E2 y) y)).2
      change e2ToC.symm (chart2Inv ((chartAt E2 y).symm ((chartAt E2 y) y)).1).1.1 =
        (chartAt E2 y) y
      rw [hqy, chart2Inv_val hy0, ContinuousLinearEquiv.symm_apply_apply]

private lemma isSmoothFiberBundle_stratum1 :
    IsSmoothFiberBundle 2 2
      (Set.MapsTo.restrict blowupProj (blowupProj ⁻¹' {(0 : E2)}ᶜ) {(0 : E2)}ᶜ
        (Set.mapsTo_preimage blowupProj {(0 : E2)}ᶜ))
      (contMDiff_blowupProj.continuous.restrict (Set.mapsTo_preimage blowupProj {(0 : E2)}ᶜ)) := by
  let p1 : ↥(blowupProj ⁻¹' ({(0 : E2)} : Set E2)ᶜ) → ↥(({(0 : E2)} : Set E2)ᶜ) :=
    Set.MapsTo.restrict blowupProj (blowupProj ⁻¹' {(0 : E2)}ᶜ) {(0 : E2)}ᶜ
      (Set.mapsTo_preimage blowupProj {(0 : E2)}ᶜ)
  let hp1 : Continuous p1 :=
    contMDiff_blowupProj.continuous.restrict (Set.mapsTo_preimage blowupProj {(0 : E2)}ᶜ)
  let domOpen : TopologicalSpace.Opens ↥(blowupProj ⁻¹' ({(0 : E2)} : Set E2)ᶜ) :=
    ⟨p1 ⁻¹' ((⊤ : TopologicalSpace.Opens ↥(({(0 : E2)} : Set E2)ᶜ)) : Set _),
      (⊤ : TopologicalSpace.Opens _).isOpen.preimage hp1⟩
  let d1 : Diffeomorph (𝓡 2) (𝓡 2)
      ↥(blowupProj ⁻¹' ({(0 : E2)} : Set E2)ᶜ) ↥(({(0 : E2)} : Set E2)ᶜ) (⊤ : ℕ∞) := str1Diffeo
  refine ⟨0, E0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun y => ⟨⊤, Set.mem_univ y, ?_, ?_⟩⟩
  · refine
      { toFun := fun x => (⟨d1 x.1, trivial⟩, (0 : E0))
        invFun := fun q => ⟨d1.symm q.1.1, trivial⟩
        left_inv := fun x => Subtype.ext (d1.left_inv x.1)
        right_inv := fun q => Prod.ext (Subtype.ext (d1.right_inv q.1.1))
          (Subsingleton.elim _ _)
        contMDiff_toFun := ?_
        contMDiff_invFun := ?_ }
    · refine ContMDiff.prodMk ?_ contMDiff_const
      rw [ContMDiff.iff_comp_isImmersion
        (Manifold.IsImmersion.of_opens (⊤ : TopologicalSpace.Opens ↥(({(0 : E2)} : Set E2)ᶜ)))]
      exact ⟨Continuous.subtype_mk
          (d1.contMDiff_toFun.continuous.comp continuous_subtype_val) _,
        d1.contMDiff_toFun.comp (Manifold.IsImmersion.of_opens domOpen).contMDiff⟩
    · rw [ContMDiff.iff_comp_isImmersion (Manifold.IsImmersion.of_opens domOpen)]
      exact ⟨Continuous.subtype_mk
          (d1.contMDiff_invFun.continuous.comp
            (continuous_subtype_val.comp continuous_fst)) _,
        d1.contMDiff_invFun.comp
          ((Manifold.IsImmersion.of_opens
            (⊤ : TopologicalSpace.Opens ↥(({(0 : E2)} : Set E2)ᶜ))).contMDiff.comp
            contMDiff_fst)⟩
  · intro _; rfl

private lemma isIntegralHomologyIso_stratum1 :
    IsIntegralHomologyIso
      (Set.MapsTo.restrict blowupProj (blowupProj ⁻¹' {(0 : E2)}ᶜ) {(0 : E2)}ᶜ
        (Set.mapsTo_preimage blowupProj {(0 : E2)}ᶜ))
      (contMDiff_blowupProj.continuous.restrict (Set.mapsTo_preimage blowupProj {(0 : E2)}ᶜ)) := by
  let h : x1Open ≃ₜ y1Open := str1Diffeo.toHomeomorph
  refine isIntegralHomologyIso_of_homotopyEquiv ⟨h, h.continuous⟩ ⟨h.symm, h.symm.continuous⟩ ?_ ?_
  · exact
      { toFun := fun q => q.2
        continuous_toFun := continuous_snd
        map_zero_left := fun x => (h.left_inv x).symm
        map_one_left := fun _ => rfl }
  · exact
      { toFun := fun q => q.2
        continuous_toFun := continuous_snd
        map_zero_left := fun y => (h.right_inv y).symm
        map_one_left := fun _ => rfl }

/-! ### Section 5: Disproof of MainStmt -/

private lemma not_isIntegralHomologyIso_blowupProj :
    ¬ IsIntegralHomologyIso blowupProj contMDiff_blowupProj.continuous := by
  intro hiso
  have : CategoryTheory.IsIso
      (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 1).obj
        (AddCommGrpCat.of ℤ)).map
        (TopCat.ofHom ⟨blowupProj, contMDiff_blowupProj.continuous⟩)) := hiso 1
  have hzeroX : IsZero (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 1).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of BlowupX)) :=
    isZero_homology_one_e2.of_iso (asIso (((AlgebraicTopology.singularHomologyFunctor
      AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)).map
      (TopCat.ofHom ⟨blowupProj, contMDiff_blowupProj.continuous⟩)))
  let g : C(BlowupX, S1) :=
    ⟨fun p => ⟨p.1.2, p.2.1⟩, Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _⟩
  let γ : C(stdSimplex ℝ (Fin 2), BlowupX) :=
    { toFun := fun s =>
        ⟨(Complex.exp ((2 * Real.pi * s.1 1 : ℝ) * Complex.I),
          Complex.exp ((4 * Real.pi * s.1 1 : ℝ) * Complex.I)), by
          refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_, ?_⟩
          · rw [← Complex.exp_conj]
            have hc : starRingEnd ℂ (((2 * Real.pi * s.1 1 : ℝ) : ℂ) * Complex.I) =
                -((2 * Real.pi * s.1 1 : ℝ) : ℂ) * Complex.I := by
              rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
              ring
            rw [hc, ← Complex.exp_add]
            congr 1; push_cast; ring
          · intro heq
            exact Complex.exp_ne_zero _ (congr_arg Prod.fst heq)⟩
      continuous_toFun := by
        have hs1 : Continuous (fun s : stdSimplex ℝ (Fin 2) => s.1 1) :=
          (continuous_apply 1).comp continuous_subtype_val
        refine Continuous.subtype_mk ?_ _
        exact (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul hs1)).mul continuous_const)).prodMk
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul hs1)).mul continuous_const)) }
  have hv1 : (stdSimplex.vertex (S := ℝ) (1 : Fin 2)).1 1 = 1 := by
    simp
  have hv0 : (stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 1 = 0 := by
    simp
  have hloop : γ (stdSimplex.vertex (S := ℝ) 1) = γ (stdSimplex.vertex (S := ℝ) 0) := by
    apply Subtype.ext
    apply Prod.ext
    · change Complex.exp ((2 * Real.pi * (stdSimplex.vertex (S := ℝ) (1 : Fin 2)).1 1 : ℝ) *
          Complex.I) =
        Complex.exp ((2 * Real.pi * (stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 1 : ℝ) * Complex.I)
      rw [hv1, hv0]
      norm_num [Complex.exp_two_pi_mul_I]
    · change Complex.exp ((4 * Real.pi * (stdSimplex.vertex (S := ℝ) (1 : Fin 2)).1 1 : ℝ) *
          Complex.I) =
        Complex.exp ((4 * Real.pi * (stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 1 : ℝ) * Complex.I)
      rw [hv1, hv0]
      have h4 : ((4 * Real.pi : ℝ) : ℂ) * Complex.I =
          (2 : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [mul_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, h4,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hwind : simplexWinding (g.comp γ) ≠ 0 := by
    have hθ : Continuous (fun s : stdSimplex ℝ (Fin 2) => 4 * Real.pi * s.1 1) :=
      continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)
    rw [simplexWinding_eq_of_lift _ hθ (fun _ => rfl), hv1, hv0]
    have : (0 : ℝ) < 4 * Real.pi := by positivity
    linarith
  exact not_isZero_homology_one_of_loop g γ hloop hwind hzeroX

end MO416593Proof

open MO416593Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416593.main) := by
  intro hmain
  have hiso := hmain 2 2 BlowupX E2 blowupProj contMDiff_blowupProj 2 strata2
    strata2_pairwise strata2_union strata2_locallyClosed (by
      intro i
      fin_cases i
      · exact ⟨0, instChartedSpaceY0, isManifoldY0, 1, instChartedSpaceX0, isManifoldX0,
          isSmoothEmbeddingY0, isSmoothEmbeddingX0,
          isSmoothFiberBundle_stratum0, isIntegralHomologyIso_stratum0⟩
      · exact ⟨2, instChartedSpaceY1, isManifoldY1, 2, instChartedSpaceX1, isManifoldX1,
          Manifold.IsSmoothEmbedding.of_opens y1Open,
          Manifold.IsSmoothEmbedding.of_opens x1Open,
          isSmoothFiberBundle_stratum1, isIntegralHomologyIso_stratum1⟩)
  exact not_isIntegralHomologyIso_blowupProj hiso
