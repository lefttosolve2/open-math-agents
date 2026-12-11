import OMAStatements.S_mo_316000

namespace OMA.P_mo_316000

open OMA.S_mo_316000

private lemma finrank_eq_of_bijective {A B : Type}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (f : A →ₗ[ℚ] B) (h : Function.Bijective f) :
    Module.finrank ℚ A = Module.finrank ℚ B :=
  (LinearEquiv.ofBijective f h).finrank_eq

private lemma finrank_ker_eq_zero_of_injective {A B : Type}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (f : A →ₗ[ℚ] B) (h : Function.Injective f) :
    Module.finrank ℚ (LinearMap.ker f) = 0 := by
  rw [LinearMap.ker_eq_bot.mpr h, finrank_bot]

private lemma finrank_range_eq_of_injective {A B : Type}
    [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    [AddCommGroup B] [Module ℚ B]
    (f : A →ₗ[ℚ] B) (h : Function.Injective f) :
    Module.finrank ℚ (LinearMap.range f) = Module.finrank ℚ A := by
  have hrn := f.finrank_range_add_finrank_ker
  rw [finrank_ker_eq_zero_of_injective f h, add_zero] at hrn
  exact hrn

lemma finrank_range_eq_of_surjective {A B : Type}
    [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B]
    (f : A →ₗ[ℚ] B) (h : Function.Surjective f) :
    Module.finrank ℚ (LinearMap.range f) = Module.finrank ℚ B := by
  rw [LinearMap.range_eq_top.mpr h, finrank_top]

private lemma finrank_middle_of_exact {A B C : Type}
    [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    [AddCommGroup C] [Module ℚ C]
    {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] C} (hex : IsExactAt f g) :
    Module.finrank ℚ B =
      Module.finrank ℚ (LinearMap.range f) + Module.finrank ℚ (LinearMap.range g) := by
  have hrn := g.finrank_range_add_finrank_ker
  rw [← hex] at hrn
  omega

private lemma bijective_of_nonzero_finrank_one {A B : Type}
    [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    (f : A →ₗ[ℚ] B) (hA : Module.finrank ℚ A = 1) (hB : Module.finrank ℚ B = 1)
    (hne : f ≠ 0) : Function.Bijective f := by
  have hrange_ne : LinearMap.range f ≠ ⊥ := by
    intro hbot
    apply hne
    ext x
    have hx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
    rw [hbot] at hx
    exact hx
  have hpos : 0 < Module.finrank ℚ (LinearMap.range f) := by
    by_contra h0
    have hzero : Module.finrank ℚ (LinearMap.range f) = 0 := by omega
    exact hrange_ne ((Submodule.finrank_eq_zero).mp hzero)
  have hle : Module.finrank ℚ (LinearMap.range f) ≤ Module.finrank ℚ B :=
    Submodule.finrank_le _
  have hrange_one : Module.finrank ℚ (LinearMap.range f) = 1 := by omega
  have hrn := f.finrank_range_add_finrank_ker
  have hker_zero : Module.finrank ℚ (LinearMap.ker f) = 0 := by omega
  have hinj : Function.Injective f :=
    LinearMap.ker_eq_bot.mp ((Submodule.finrank_eq_zero).mp hker_zero)
  have htop : LinearMap.range f = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp htop
  exact ⟨hinj, hsurj⟩

private lemma mvDiff_surjective_of_left_surjective {U V L : Type}
    [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V]
    [AddCommGroup L] [Module ℚ L]
    (iMap : U →ₗ[ℚ] L) (jMap : V →ₗ[ℚ] L) (hi : Function.Surjective iMap) :
    Function.Surjective (mvDiff iMap jMap) := by
  intro l
  rcases hi l with ⟨u, hu⟩
  refine ⟨(u, 0), ?_⟩
  simp [mvDiff, hu]

private lemma range_mvDiff_eq_range_right_of_finrank_zero {U V L : Type}
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V]
    [AddCommGroup L] [Module ℚ L]
    (iMap : U →ₗ[ℚ] L) (jMap : V →ₗ[ℚ] L) (hU : Module.finrank ℚ U = 0) :
    LinearMap.range (mvDiff iMap jMap) = LinearMap.range jMap := by
  have : Subsingleton U := (Module.finrank_zero_iff (R := ℚ) (M := U)).mp hU
  ext l
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩
    have hu : u = 0 := Subsingleton.elim u 0
    refine ⟨-v, ?_⟩
    simp [mvDiff, hu]
  · rintro ⟨v, rfl⟩
    refine ⟨(0, -v), ?_⟩
    simp [mvDiff]

private lemma mv_betti_zero {HU HV HL HY : GradedRatSpace}
    (mv : MayerVietorisData HU HV HL HY)
    (hU0 : Function.Bijective (mv.resU 0)) :
    betti HY 0 = betti HV 0 := by
  have hsurj : Function.Surjective (mvDiff (mv.resU 0) (mv.resV 0)) :=
    mvDiff_surjective_of_left_surjective _ _ hU0.2
  have hmid := finrank_middle_of_exact (mv.exact_at_sum 0)
  rw [Module.finrank_prod,
      finrank_range_eq_of_injective _ mv.resY_zero_injective,
      finrank_range_eq_of_surjective _ hsurj] at hmid
  have hUL : betti HU 0 = betti HL 0 := finrank_eq_of_bijective (mv.resU 0) hU0
  change Module.finrank ℚ (HY.space 0) = Module.finrank ℚ (HV.space 0)
  change Module.finrank ℚ (HU.space 0) = Module.finrank ℚ (HL.space 0) at hUL
  omega

private lemma mv_betti_succ_both_bij {HU HV HL HY : GradedRatSpace}
    (mv : MayerVietorisData HU HV HL HY) (k : ℕ)
    (hUk : Function.Bijective (mv.resU k))
    (hUk1 : Function.Bijective (mv.resU (k + 1))) :
    betti HY (k + 1) = betti HV (k + 1) := by
  have hsurj_k : Function.Surjective (mvDiff (mv.resU k) (mv.resV k)) :=
    mvDiff_surjective_of_left_surjective _ _ hUk.2
  have hsurj_k1 : Function.Surjective (mvDiff (mv.resU (k + 1)) (mv.resV (k + 1))) :=
    mvDiff_surjective_of_left_surjective _ _ hUk1.2
  have hY := finrank_middle_of_exact (mv.exact_at_Y k)
  have hL := finrank_middle_of_exact (mv.exact_at_link k)
  have hS := finrank_middle_of_exact (mv.exact_at_sum (k + 1))
  rw [finrank_range_eq_of_surjective _ hsurj_k] at hL
  rw [Module.finrank_prod, finrank_range_eq_of_surjective _ hsurj_k1] at hS
  have hUL1 : betti HU (k + 1) = betti HL (k + 1) :=
    finrank_eq_of_bijective (mv.resU (k + 1)) hUk1
  change Module.finrank ℚ (HY.space (k + 1)) = Module.finrank ℚ (HV.space (k + 1))
  change Module.finrank ℚ (HU.space (k + 1)) = Module.finrank ℚ (HL.space (k + 1)) at hUL1
  omega

private lemma mv_betti_succ_bij_zero {HU HV HL HY : GradedRatSpace}
    (mv : MayerVietorisData HU HV HL HY) (k : ℕ)
    (hUk : Function.Bijective (mv.resU k))
    (hUk1 : betti HU (k + 1) = 0) :
    betti HY (k + 1) = Module.finrank ℚ (LinearMap.ker (mv.resV (k + 1))) := by
  have hsurj_k : Function.Surjective (mvDiff (mv.resU k) (mv.resV k)) :=
    mvDiff_surjective_of_left_surjective _ _ hUk.2
  have hY := finrank_middle_of_exact (mv.exact_at_Y k)
  have hL := finrank_middle_of_exact (mv.exact_at_link k)
  have hS := finrank_middle_of_exact (mv.exact_at_sum (k + 1))
  rw [finrank_range_eq_of_surjective _ hsurj_k] at hL
  rw [Module.finrank_prod,
      range_mvDiff_eq_range_right_of_finrank_zero _ _ hUk1] at hS
  have hrn := (mv.resV (k + 1)).finrank_range_add_finrank_ker
  change Module.finrank ℚ (HU.space (k + 1)) = 0 at hUk1
  change Module.finrank ℚ (HY.space (k + 1)) = _
  omega

private lemma mv_betti_succ_both_zero {HX HL HU HY : GradedRatSpace}
    (gysin : GysinData HX HL)
    (mv : MayerVietorisData HU HX HL HY)
    (hresV : mv.resV = gysin.pullback) (j : ℕ)
    (hUj1 : betti HU (j + 1) = 0)
    (hUj2 : betti HU (j + 2) = 0) :
    betti HY (j + 2) = betti HX j := by
  have hY := finrank_middle_of_exact (mv.exact_at_Y (j + 1))
  change Module.finrank ℚ (HY.space (j + 2)) = Module.finrank ℚ (LinearMap.range (mv.delta (j + 1))) + Module.finrank ℚ (LinearMap.range (mv.resY (j + 2))) at hY
  have hL := finrank_middle_of_exact (mv.exact_at_link (j + 1))
  have hS := finrank_middle_of_exact (mv.exact_at_sum (j + 2))
  rw [range_mvDiff_eq_range_right_of_finrank_zero _ _ hUj1, hresV] at hL
  rw [Module.finrank_prod,
      range_mvDiff_eq_range_right_of_finrank_zero _ _ hUj2, hresV] at hS
  have hGL := finrank_middle_of_exact (gysin.exact_at_link j)
  have hGG := finrank_middle_of_exact (gysin.exact_at_gysin j)
  have hGB := finrank_middle_of_exact (gysin.exact_at_base j)
  have hrn_p2 := (gysin.pullback (j + 2)).finrank_range_add_finrank_ker
  rw [← gysin.exact_at_base j] at hrn_p2
  change Module.finrank ℚ (HU.space (j + 2)) = 0 at hUj2
  change Module.finrank ℚ (HY.space (j + 2)) = Module.finrank ℚ (HX.space j)
  omega

lemma part4_general_ordinary
    (HX HL HU HY : GradedRatSpace)
    (gysin : GysinData HX HL) (mv : MayerVietorisData HU HX HL HY)
    (hresV : mv.resV = gysin.pullback)
    (hU : IsContractibleLocalCohomology HU HL mv.resU) :
    betti HY 0 = betti HX 0 ∧ betti HY 1 = 0 ∧
      ∀ k, 2 ≤ k → betti HY k = betti HX (k - 2) := by
  refine ⟨mv_betti_zero mv hU.1, ?_, ?_⟩
  · have h1 := mv_betti_succ_bij_zero mv 0 hU.1 (hU.2 1 (le_refl 1))
    rw [hresV, finrank_ker_eq_zero_of_injective _ gysin.pullback_one_injective] at h1
    exact h1
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simpa using mv_betti_succ_both_zero gysin mv hresV j (hU.2 (j + 1) (by omega))
      (hU.2 (j + 2) (by omega))

lemma part5_general_intersection
    (m : ℕ) (HX HL IHU IHY : GradedRatSpace)
    (gysin : GysinData HX HL) (mv : MayerVietorisData IHU HX HL IHY)
    (hm : 1 ≤ m) (hresV : mv.resV = gysin.pullback)
    (hIH : IsMiddlePerversityLocalCohomology m IHU HL mv.resU) :
    (∀ k, k ≤ m → betti IHY k = betti HX k) ∧
    betti IHY (m + 1) = Module.finrank ℚ (LinearMap.range (gysin.euler (m - 1))) ∧
    (∀ k, m + 2 ≤ k → betti IHY k = betti HX (k - 2)) ∧
    (SatisfiesPoincareDuality HX (2 * m) → SatisfiesPoincareDuality IHY (2 * m + 2)) := by
  have hlow : ∀ k, k ≤ m → betti IHY k = betti HX k := by
    intro k hk
    cases k with
    | zero => exact mv_betti_zero mv (hIH.1 0 (Nat.zero_le m))
    | succ j =>
      exact mv_betti_succ_both_bij mv j (hIH.1 j (by omega)) (hIH.1 (j + 1) hk)
  have hmid : betti IHY (m + 1) = Module.finrank ℚ (LinearMap.range (gysin.euler (m - 1))) := by
    have h1 := mv_betti_succ_bij_zero mv m (hIH.1 m (le_refl m)) (hIH.2 (m + 1) (le_refl _))
    rw [hresV] at h1
    have hsub : m + 1 = (m - 1) + 2 := by omega
    rw [hsub] at h1
    rw [← gysin.exact_at_base (m - 1)] at h1
    simpa [hsub] using h1
  have hhigh : ∀ k, m + 2 ≤ k → betti IHY k = betti HX (k - 2) := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simpa using mv_betti_succ_both_zero gysin mv hresV j
      (hIH.2 (j + 1) (by omega)) (hIH.2 (j + 2) (by omega))
  refine ⟨hlow, hmid, hhigh, ?_⟩
  intro hPD
  refine ⟨?_, ?_⟩
  · intro k hk
    by_cases h1 : k ≤ m
    · have h2 : m + 2 ≤ 2 * m + 2 - k := by omega
      rw [hlow k h1, hhigh (2 * m + 2 - k) h2]
      have hsub : 2 * m + 2 - k - 2 = 2 * m - k := by omega
      rw [hsub]
      exact hPD.1 k (by omega)
    · by_cases h2 : k = m + 1
      · subst h2
        have hself : 2 * m + 2 - (m + 1) = m + 1 := by omega
        rw [hself]
      · have h3 : m + 2 ≤ k := by omega
        have h4 : 2 * m + 2 - k ≤ m := by omega
        rw [hhigh k h3, hlow (2 * m + 2 - k) h4]
        have h5 : 2 * m + 2 - k = 2 * m - (k - 2) := by omega
        rw [h5]
        exact hPD.1 (k - 2) (by omega)
  · intro k hk
    rw [hhigh k (by omega)]
    exact hPD.2 (k - 2) (by omega)

lemma part1_curve_link
    (g : ℕ) (HC HL : GradedRatSpace) (gysin : GysinData HC HL)
    (hC : IsSmoothCurveCohomology HC g) (he : gysin.euler 0 ≠ 0) :
    Function.Bijective (gysin.euler 0) ∧
    Function.Bijective (gysin.pullback 1) ∧
    gysin.pullback 2 = 0 ∧
    betti HL 0 = 1 ∧ betti HL 1 = 2 * g ∧ betti HL 2 = 2 * g ∧
    betti HL 3 = 1 ∧ (∀ k, 4 ≤ k → betti HL k = 0) := by
  rcases hC with ⟨hC0, hC1, hC2, hC3⟩
  have he0 : Function.Bijective (gysin.euler 0) :=
    bijective_of_nonzero_finrank_one (gysin.euler 0) hC0 hC2 he
  have hL0 : betti HL 0 = 1 := by
    unfold betti
    rw [← finrank_eq_of_bijective (gysin.pullback 0) gysin.pullback_zero_bijective]
    exact hC0
  have hg0_zero : gysin.gysin 0 = 0 := by
    have hker : LinearMap.ker (gysin.euler 0) = ⊥ := LinearMap.ker_eq_bot.mpr he0.1
    have hrange : LinearMap.range (gysin.gysin 0) = ⊥ := by
      rw [gysin.exact_at_gysin 0, hker]
    ext x
    have hx : gysin.gysin 0 x ∈ LinearMap.range (gysin.gysin 0) := ⟨x, rfl⟩
    rw [hrange] at hx
    exact hx
  have hp1_surj : Function.Surjective (gysin.pullback 1) := by
    rw [← LinearMap.range_eq_top, gysin.exact_at_link 0, hg0_zero]
    exact LinearMap.ker_zero
  have hp1 : Function.Bijective (gysin.pullback 1) :=
    ⟨gysin.pullback_one_injective, hp1_surj⟩
  have hL1 : betti HL 1 = 2 * g := by
    unfold betti
    rw [← finrank_eq_of_bijective (gysin.pullback 1) hp1]
    exact hC1
  have hp2_zero : gysin.pullback 2 = 0 := by
    have hker : LinearMap.ker (gysin.pullback 2) = ⊤ := by
      rw [← gysin.exact_at_base 0, LinearMap.range_eq_top.mpr he0.2]
    ext x
    have hx : x ∈ LinearMap.ker (gysin.pullback 2) := by
      rw [hker]
      trivial
    exact hx
  have hL2 : betti HL 2 = 2 * g := by
    have hmid := finrank_middle_of_exact (gysin.exact_at_link 1)
    change Module.finrank ℚ (HL.space 2) = Module.finrank ℚ (LinearMap.range (gysin.pullback 2)) + Module.finrank ℚ (LinearMap.range (gysin.gysin 1)) at hmid
    have hmidG := finrank_middle_of_exact (gysin.exact_at_gysin 1)
    have hC3_0 : Module.finrank ℚ (HC.space 3) = 0 := hC3 3 (le_refl 3)
    have he1_le : Module.finrank ℚ (LinearMap.range (gysin.euler 1)) ≤ Module.finrank ℚ (HC.space 3) :=
      Submodule.finrank_le _
    have hp2_r : Module.finrank ℚ (LinearMap.range (gysin.pullback 2)) = 0 := by
      rw [hp2_zero, LinearMap.range_zero, finrank_bot]
    change Module.finrank ℚ (HL.space 2) = 2 * g
    change Module.finrank ℚ (HC.space 1) = 2 * g at hC1
    omega
  have hL3 : betti HL 3 = 1 := by
    have hmid := finrank_middle_of_exact (gysin.exact_at_link 2)
    change Module.finrank ℚ (HL.space 3) = Module.finrank ℚ (LinearMap.range (gysin.pullback 3)) + Module.finrank ℚ (LinearMap.range (gysin.gysin 2)) at hmid
    have hmidG := finrank_middle_of_exact (gysin.exact_at_gysin 2)
    have hC3_0 : Module.finrank ℚ (HC.space 3) = 0 := hC3 3 (le_refl 3)
    have hC4_0 : Module.finrank ℚ (HC.space 4) = 0 := hC3 4 (by omega)
    have hp3_le : Module.finrank ℚ (LinearMap.range (gysin.pullback 3)) ≤ Module.finrank ℚ (HC.space 3) := by
      have hrn := (gysin.pullback 3).finrank_range_add_finrank_ker
      omega
    have he2_le : Module.finrank ℚ (LinearMap.range (gysin.euler 2)) ≤ Module.finrank ℚ (HC.space 4) :=
      Submodule.finrank_le _
    change Module.finrank ℚ (HL.space 3) = 1
    change Module.finrank ℚ (HC.space 2) = 1 at hC2
    omega
  have hL4 : ∀ k, 4 ≤ k → betti HL k = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    have hmid := finrank_middle_of_exact (gysin.exact_at_link (j + 3))
    change Module.finrank ℚ (HL.space (j + 4)) = Module.finrank ℚ (LinearMap.range (gysin.pullback (j + 4))) + Module.finrank ℚ (LinearMap.range (gysin.gysin (j + 3))) at hmid
    have hC_j4 : Module.finrank ℚ (HC.space (j + 4)) = 0 := hC3 (j + 4) (by omega)
    have hC_j3 : Module.finrank ℚ (HC.space (j + 3)) = 0 := hC3 (j + 3) (by omega)
    have hp_le : Module.finrank ℚ (LinearMap.range (gysin.pullback (j + 4))) ≤
        Module.finrank ℚ (HC.space (j + 4)) := by
      have hrn := (gysin.pullback (j + 4)).finrank_range_add_finrank_ker
      omega
    have hg_le : Module.finrank ℚ (LinearMap.range (gysin.gysin (j + 3))) ≤
        Module.finrank ℚ (HC.space (j + 3)) :=
      Submodule.finrank_le _
    change Module.finrank ℚ (HL.space (j + 4)) = 0
    omega
  exact ⟨he0, hp1, hp2_zero, hL0, hL1, hL2, hL3, hL4⟩

private def finGraded (d : ℕ → ℕ) : GradedRatSpace where
  space k := Fin (d k) → ℚ
  addCommGroup _ := inferInstance
  moduleRat _ := inferInstance
  finiteDim _ := inferInstance

private def diagMap (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) × (Fin n → ℚ) :=
  LinearMap.prod LinearMap.id LinearMap.id

private def inrMap (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin 0 → ℚ) × (Fin n → ℚ) :=
  LinearMap.prod 0 LinearMap.id

private lemma exact_of_eq_zero_mid {A B C : Type}
    [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (hB : ∀ x : B, x = 0) : IsExactAt f g := by
  ext x
  rw [hB x]
  simp

private lemma exact_diag_mvDiff_id (n : ℕ) :
    IsExactAt (diagMap n) (mvDiff (LinearMap.id (R := ℚ) (M := Fin n → ℚ)) LinearMap.id) := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨x, hx⟩
    have h1 : u = x := (Prod.mk.inj hx).1.symm
    have h2 : v = x := (Prod.mk.inj hx).2.symm
    simp [mvDiff, h1, h2]
  · intro h
    have huv : u - v = 0 := by simpa [mvDiff] using h
    have heq : u = v := sub_eq_zero.mp huv
    exact ⟨v, by simp [diagMap, heq]⟩

private lemma exact_zero_mvDiff_zero_id (n : ℕ) :
    IsExactAt (0 : (Fin 0 → ℚ) →ₗ[ℚ] (Fin 0 → ℚ) × (Fin n → ℚ))
      (mvDiff (0 : (Fin 0 → ℚ) →ₗ[ℚ] (Fin n → ℚ)) LinearMap.id) := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨x, hx⟩
    have h2 : v = 0 := (Prod.mk.inj hx).2.symm
    simp [mvDiff, h2]
  · intro h
    have hv : -v = 0 := by simpa [mvDiff] using h
    have hv0 : v = 0 := neg_eq_zero.mp hv
    refine ⟨0, ?_⟩
    exact Prod.ext (Subsingleton.elim _ _) hv0.symm

private lemma exact_mvDiff_zero_id_zero (n : ℕ) :
    IsExactAt (mvDiff (0 : (Fin 0 → ℚ) →ₗ[ℚ] (Fin n → ℚ)) LinearMap.id)
      (0 : (Fin n → ℚ) →ₗ[ℚ] (Fin 1 → ℚ)) := by
  ext l
  constructor
  · intro _
    simp
  · intro _
    refine ⟨(0, -l), ?_⟩
    simp [mvDiff]

private lemma exact_mvDiff_id_id_zero {B : Type} [AddCommGroup B] [Module ℚ B] (n : ℕ) :
    IsExactAt (mvDiff (LinearMap.id (R := ℚ) (M := Fin n → ℚ)) LinearMap.id)
      (0 : (Fin n → ℚ) →ₗ[ℚ] B) := by
  ext l
  constructor
  · intro _
    simp
  · intro _
    refine ⟨(l, 0), ?_⟩
    simp [mvDiff]

private lemma exact_mvDiff_zero_zero_id (m n : ℕ) :
    IsExactAt (mvDiff (0 : (Fin 0 → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (0 : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)))
      (LinearMap.id (R := ℚ) (M := Fin n → ℚ)) := by
  ext l
  simp [mvDiff]

lemma part6_realization (g : ℕ) :
    ∃ (HC HL HU HY IHU IHY : GradedRatSpace)
      (gysin : GysinData HC HL)
      (mvOrd : MayerVietorisData HU HC HL HY)
      (mvIH : MayerVietorisData IHU HC HL IHY),
      IsSmoothCurveCohomology HC g ∧
      gysin.euler 0 ≠ 0 ∧
      mvOrd.resV = gysin.pullback ∧
      IsContractibleLocalCohomology HU HL mvOrd.resU ∧
      mvIH.resV = gysin.pullback ∧
      IsMiddlePerversityLocalCohomology 1 IHU HL mvIH.resU := by
  let dC : ℕ → ℕ
    | 0 => 1
    | 1 => 2 * g
    | 2 => 1
    | _ + 3 => 0
  let dL : ℕ → ℕ
    | 0 => 1
    | 1 => 2 * g
    | 2 => 2 * g
    | 3 => 1
    | _ + 4 => 0
  let dU : ℕ → ℕ
    | 0 => 1
    | _ + 1 => 0
  let dY : ℕ → ℕ
    | 0 => 1
    | 1 => 0
    | 2 => 1
    | 3 => 2 * g
    | 4 => 1
    | _ + 5 => 0
  let dIHU : ℕ → ℕ
    | 0 => 1
    | 1 => 2 * g
    | _ + 2 => 0
  let dIHY : ℕ → ℕ
    | 0 => 1
    | 1 => 2 * g
    | 2 => 1
    | 3 => 2 * g
    | 4 => 1
    | _ + 5 => 0
  let HC := finGraded dC
  let HL := finGraded dL
  let HU := finGraded dU
  let HY := finGraded dY
  let IHU := finGraded dIHU
  let IHY := finGraded dIHY
  let pb : ∀ k, HC.space k →ₗ[ℚ] HL.space k
    | 0 => LinearMap.id
    | 1 => LinearMap.id
    | _ + 2 => 0
  let gy : ∀ k, HL.space (k + 1) →ₗ[ℚ] HC.space k
    | 0 => 0
    | 1 => LinearMap.id
    | 2 => LinearMap.id
    | _ + 3 => 0
  let eu : ∀ k, HC.space k →ₗ[ℚ] HC.space (k + 2)
    | 0 => LinearMap.id
    | _ + 1 => 0
  let gysin : GysinData HC HL :=
    { pullback := pb
      gysin := gy
      euler := eu
      pullback_zero_bijective := Function.bijective_id
      pullback_one_injective := Function.injective_id
      exact_at_base := fun k => by
        cases k with
        | zero =>
          show IsExactAt (LinearMap.id (R := ℚ) (M := Fin 1 → ℚ)) (0 : (Fin 1 → ℚ) →ₗ[ℚ] (Fin (2 * g) → ℚ))
          ext x
          simp
        | succ k' => exact exact_of_eq_zero_mid _ _ (fun x => funext fun i => Fin.elim0 i)
      exact_at_link := fun k => by
        match k with
        | 0 =>
          show IsExactAt (LinearMap.id (R := ℚ) (M := Fin (2 * g) → ℚ)) (0 : (Fin (2 * g) → ℚ) →ₗ[ℚ] (Fin 1 → ℚ))
          ext x
          simp
        | 1 =>
          show IsExactAt (0 : (Fin 1 → ℚ) →ₗ[ℚ] (Fin (2 * g) → ℚ)) (LinearMap.id (R := ℚ) (M := Fin (2 * g) → ℚ))
          ext x
          simp
        | 2 =>
          show IsExactAt (0 : (Fin 0 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ)) (LinearMap.id (R := ℚ) (M := Fin 1 → ℚ))
          ext x
          simp
        | k' + 3 => exact exact_of_eq_zero_mid _ _ (fun x => funext fun i => Fin.elim0 i)
      exact_at_gysin := fun k => by
        match k with
        | 0 =>
          show IsExactAt (0 : (Fin (2 * g) → ℚ) →ₗ[ℚ] (Fin 1 → ℚ)) (LinearMap.id (R := ℚ) (M := Fin 1 → ℚ))
          ext x
          simp
        | 1 =>
          show IsExactAt (LinearMap.id (R := ℚ) (M := Fin (2 * g) → ℚ)) (0 : (Fin (2 * g) → ℚ) →ₗ[ℚ] (Fin 0 → ℚ))
          ext x
          simp
        | 2 =>
          show IsExactAt (LinearMap.id (R := ℚ) (M := Fin 1 → ℚ)) (0 : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 0 → ℚ))
          ext x
          simp
        | k' + 3 => exact exact_of_eq_zero_mid _ _ (fun x => funext fun i => Fin.elim0 i) }
  let rUOrd : ∀ k, HU.space k →ₗ[ℚ] HL.space k
    | 0 => LinearMap.id
    | _ + 1 => 0
  let rYOrd : ∀ k, HY.space k →ₗ[ℚ] HU.space k × HC.space k
    | 0 => diagMap 1
    | 1 => 0
    | 2 => inrMap 1
    | _ + 3 => 0
  let dOrd : ∀ k, HL.space k →ₗ[ℚ] HY.space (k + 1)
    | 0 => 0
    | 1 => 0
    | 2 => LinearMap.id
    | 3 => LinearMap.id
    | _ + 4 => 0
  let mvOrd : MayerVietorisData HU HC HL HY :=
    { resU := rUOrd
      resV := pb
      resY := rYOrd
      delta := dOrd
      resY_zero_injective := fun x y h => (Prod.mk.inj h).1
      exact_at_sum := fun k => by
        match k with
        | 0 => exact exact_diag_mvDiff_id 1
        | 1 => exact exact_zero_mvDiff_zero_id (2 * g)
        | 2 =>
          show IsExactAt (inrMap 1)
            (mvDiff (0 : (Fin 0 → ℚ) →ₗ[ℚ] (Fin (2 * g) → ℚ)) (0 : (Fin 1 → ℚ) →ₗ[ℚ] (Fin (2 * g) → ℚ)))
          ext ⟨u, v⟩
          constructor
          · intro _
            simp [mvDiff]
          · intro _
            have hu0 : u = 0 := Subsingleton.elim u 0
            exact ⟨v, by simp [inrMap, hu0]⟩
        | k' + 3 => exact exact_of_eq_zero_mid _ _ (fun x => Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i))
      exact_at_link := fun k => by
        match k with
        | 0 => exact exact_mvDiff_id_id_zero 1
        | 1 => exact exact_mvDiff_zero_id_zero (2 * g)
        | 2 => exact exact_mvDiff_zero_zero_id 1 (2 * g)
        | 3 => exact exact_mvDiff_zero_zero_id 0 1
        | k' + 4 => exact exact_of_eq_zero_mid _ _ (fun x => funext fun i => Fin.elim0 i)
      exact_at_Y := fun k => by
        match k with
        | 0 => exact exact_of_eq_zero_mid _ _ (fun x => funext fun i => Fin.elim0 i)
        | 1 =>
          show IsExactAt (0 : (Fin (2 * g) → ℚ) →ₗ[ℚ] (Fin 1 → ℚ)) (inrMap 1)
          ext x
          simp [inrMap]
        | 2 =>
          show IsExactAt (LinearMap.id (R := ℚ) (M := Fin (2 * g) → ℚ))
            (0 : (Fin (2 * g) → ℚ) →ₗ[ℚ] (Fin 0 → ℚ) × (Fin 0 → ℚ))
          ext x
          simp
        | 3 =>
          show IsExactAt (LinearMap.id (R := ℚ) (M := Fin 1 → ℚ))
            (0 : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 0 → ℚ) × (Fin 0 → ℚ))
          ext x
          simp
        | k' + 4 => exact exact_of_eq_zero_mid _ _ (fun x => funext fun i => Fin.elim0 i) }
  let rUIH : ∀ k, IHU.space k →ₗ[ℚ] HL.space k
    | 0 => LinearMap.id
    | 1 => LinearMap.id
    | _ + 2 => 0
  let rYIH : ∀ k, IHY.space k →ₗ[ℚ] IHU.space k × HC.space k
    | 0 => diagMap 1
    | 1 => diagMap (2 * g)
    | 2 => inrMap 1
    | _ + 3 => 0
  let dIH : ∀ k, HL.space k →ₗ[ℚ] IHY.space (k + 1)
    | 0 => 0
    | 1 => 0
    | 2 => LinearMap.id
    | 3 => LinearMap.id
    | _ + 4 => 0
  let mvIH : MayerVietorisData IHU HC HL IHY :=
    { resU := rUIH
      resV := pb
      resY := rYIH
      delta := dIH
      resY_zero_injective := fun x y h => (Prod.mk.inj h).1
      exact_at_sum := fun k => by
        match k with
        | 0 => exact exact_diag_mvDiff_id 1
        | 1 => exact exact_diag_mvDiff_id (2 * g)
        | 2 =>
          show IsExactAt (inrMap 1)
            (mvDiff (0 : (Fin 0 → ℚ) →ₗ[ℚ] (Fin (2 * g) → ℚ)) (0 : (Fin 1 → ℚ) →ₗ[ℚ] (Fin (2 * g) → ℚ)))
          ext ⟨u, v⟩
          constructor
          · intro _
            simp [mvDiff]
          · intro _
            have hu0 : u = 0 := Subsingleton.elim u 0
            exact ⟨v, by simp [inrMap, hu0]⟩
        | k' + 3 => exact exact_of_eq_zero_mid _ _ (fun x => Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i))
      exact_at_link := fun k => by
        match k with
        | 0 => exact exact_mvDiff_id_id_zero 1
        | 1 => exact exact_mvDiff_id_id_zero (2 * g)
        | 2 => exact exact_mvDiff_zero_zero_id 1 (2 * g)
        | 3 => exact exact_mvDiff_zero_zero_id 0 1
        | k' + 4 => exact exact_of_eq_zero_mid _ _ (fun x => funext fun i => Fin.elim0 i)
      exact_at_Y := fun k => by
        match k with
        | 0 =>
          show IsExactAt (0 : (Fin 1 → ℚ) →ₗ[ℚ] (Fin (2 * g) → ℚ)) (diagMap (2 * g))
          ext x
          simp [diagMap]
        | 1 =>
          show IsExactAt (0 : (Fin (2 * g) → ℚ) →ₗ[ℚ] (Fin 1 → ℚ)) (inrMap 1)
          ext x
          simp [inrMap]
        | 2 =>
          show IsExactAt (LinearMap.id (R := ℚ) (M := Fin (2 * g) → ℚ))
            (0 : (Fin (2 * g) → ℚ) →ₗ[ℚ] (Fin 0 → ℚ) × (Fin 0 → ℚ))
          ext x
          simp
        | 3 =>
          show IsExactAt (LinearMap.id (R := ℚ) (M := Fin 1 → ℚ))
            (0 : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 0 → ℚ) × (Fin 0 → ℚ))
          ext x
          simp
        | k' + 4 => exact exact_of_eq_zero_mid _ _ (fun x => funext fun i => Fin.elim0 i) }
  refine ⟨HC, HL, HU, HY, IHU, IHY, gysin, mvOrd, mvIH, ?_, ?_, rfl, ?_, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact Module.finrank_fin_fun ℚ
    · exact Module.finrank_fin_fun ℚ
    · exact Module.finrank_fin_fun ℚ
    · intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      exact Module.finrank_fin_fun ℚ
  · intro h0
    have hval : (LinearMap.id : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ)) (fun _ => 1) 0 = (0 : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ)) (fun _ => 1) 0 := congrArg (fun f => f (fun _ => (1 : ℚ)) 0) h0
    simp at hval
  · refine ⟨Function.bijective_id, ?_⟩
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Module.finrank_fin_fun ℚ
  · refine ⟨?_, ?_⟩
    · intro k hk
      match k with
      | 0 => exact Function.bijective_id
      | 1 => exact Function.bijective_id
      | _ + 2 => omega
    · intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      exact Module.finrank_fin_fun ℚ

end OMA.P_mo_316000

open OMA.S_mo_316000 OMA.P_mo_316000 in
theorem OMA.solution : type_of% @OMA.S_mo_316000.main := by
  refine ⟨part1_curve_link, ?_, ?_, part4_general_ordinary, part5_general_intersection,
    part6_realization⟩
  · intro g HC HL HU HY gysin mv hC _ hresV hU
    rcases part4_general_ordinary HC HL HU HY gysin mv hresV hU with ⟨hY0, hY1, hYk⟩
    rcases hC with ⟨hC0, hC1, hC2, hC3⟩
    have hb0 : betti HY 0 = 1 := by rw [hY0, hC0]
    have hb2 : betti HY 2 = 1 := by rw [hYk 2 (by omega)]; exact hC0
    have hb3 : betti HY 3 = 2 * g := by rw [hYk 3 (by omega)]; exact hC1
    have hb4 : betti HY 4 = 1 := by rw [hYk 4 (by omega)]; exact hC2
    have hb5 : ∀ k, 5 ≤ k → betti HY k = 0 := by
      intro k hk
      rw [hYk k (by omega)]
      exact hC3 (k - 2) (by omega)
    refine ⟨hb0, hY1, hb2, hb3, hb4, hb5, ?_⟩
    constructor
    · intro hPD
      have h13 := hPD.1 1 (by omega)
      rw [hY1, hb3] at h13
      omega
    · intro hg0
      subst hg0
      refine ⟨?_, ?_⟩
      · intro k hk
        match k with
        | 0 => simp [hb0, hb4]
        | 1 => simp [hY1, hb3]
        | 2 => rfl
        | 3 => simp [hb3, hY1]
        | 4 => simp [hb4, hb0]
        | _ + 5 => omega
      · intro k hk
        exact hb5 k (by omega)
  · intro g HC HL IHU IHY gysin mv hC he hresV hIH
    rcases part5_general_intersection 1 HC HL IHU IHY gysin mv (le_refl 1) hresV hIH with
      ⟨hlow, hmid, hhigh, hPD⟩
    have hlink := part1_curve_link g HC HL gysin hC he
    rcases hC with ⟨hC0, hC1, hC2, hC3⟩
    have hb0 : betti IHY 0 = 1 := by rw [hlow 0 (by omega), hC0]
    have hb1 : betti IHY 1 = 2 * g := by rw [hlow 1 (by omega), hC1]
    have hb2 : betti IHY 2 = 1 := by
      rw [hmid]
      rw [finrank_range_eq_of_surjective _ hlink.1.2]
      exact hC2
    have hb3 : betti IHY 3 = 2 * g := by rw [hhigh 3 (by omega)]; exact hC1
    have hb4 : betti IHY 4 = 1 := by rw [hhigh 4 (by omega)]; exact hC2
    have hb5 : ∀ k, 5 ≤ k → betti IHY k = 0 := by
      intro k hk
      rw [hhigh k (by omega)]
      exact hC3 (k - 2) (by omega)
    have hPDC : SatisfiesPoincareDuality HC 2 := by
      refine ⟨?_, ?_⟩
      · intro k hk
        match k with
        | 0 => simp [hC0, hC2]
        | 1 => rfl
        | 2 => simp [hC2, hC0]
        | _ + 3 => omega
      · intro k hk
        exact hC3 k (by omega)
    exact ⟨hb0, hb1, hb2, hb3, hb4, hb5, hPD hPDC⟩

