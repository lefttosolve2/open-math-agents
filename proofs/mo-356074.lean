import OMAStatements.S_mo_356074

namespace MO356074Proof

open OMA.S_mo_356074
open scoped Manifold

/-! ### Part 1: Shared polynomial-perturbation and compactness helpers -/

private lemma exists_pos_lower_bound_on_compact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {h : X → ℝ} (hcont : Continuous h) (hpos : ∀ x ∈ K, 0 < h x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ h x := by
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  exact ⟨h x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

private lemma exists_abs_upper_bound_on_compact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {h : X → ℝ} (hcont : Continuous h) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ K, |h x| ≤ M := by
  obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn hne hcont.abs.continuousOn
  exact ⟨max 1 |h x₀|, le_max_left _ _, fun x hx => (hmax hx).trans (le_max_right _ _)⟩

private lemma poly_perturb_roots_countable {X : Type*} {L : ℕ}
    (u₀ : X → ℝ) (ψ : Fin L → X → ℝ) (a b : X) (i₀ : Fin L)
    (hsep : ψ i₀ a ≠ ψ i₀ b) :
    Set.Countable
      {t : ℝ | u₀ a + ∑ i : Fin L, t ^ (i.val + 1) * ψ i a =
               u₀ b + ∑ i : Fin L, t ^ (i.val + 1) * ψ i b} := by
  let P : Polynomial ℝ :=
    Polynomial.C (u₀ a - u₀ b) +
      ∑ i : Fin L, Polynomial.C (ψ i a - ψ i b) * Polynomial.X ^ (i.val + 1)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc : P.coeff (i₀.val + 1) = 0 := by simp [h0]
    have hcoeff : P.coeff (i₀.val + 1) = ψ i₀ a - ψ i₀ b := by
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C,
        Nat.succ_ne_zero, ↓reduceIte, zero_add, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji
        have hne : i₀.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    exact hsep (sub_eq_zero.mp (hcoeff ▸ hc))
  have hsub :
      {t : ℝ | u₀ a + ∑ i : Fin L, t ^ (i.val + 1) * ψ i a =
               u₀ b + ∑ i : Fin L, t ^ (i.val + 1) * ψ i b} ⊆
      (P.roots.toFinset : Set ℝ) := by
    intro t ht
    change u₀ a + ∑ i : Fin L, t ^ (i.val + 1) * ψ i a =
      u₀ b + ∑ i : Fin L, t ^ (i.val + 1) * ψ i b at ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
      Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hsum :
        ∑ i : Fin L, (ψ i a - ψ i b) * t ^ (i.val + 1) =
        (∑ i : Fin L, t ^ (i.val + 1) * ψ i a) -
        (∑ i : Fin L, t ^ (i.val + 1) * ψ i b) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    linarith [ht]
  exact (P.roots.toFinset.countable_toSet).mono hsub

private lemma exists_nonlocally_constant_param {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {L : ℕ} (u₀ : X → ℝ) (ψ : Fin L → X → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ a ∈ U, ∃ b ∈ U, ∃ i : Fin L, ψ i a ≠ ψ i b) :
    ∃ t ∈ Set.Ioo (0 : ℝ) ε,
      ¬ IsConstantOnNonemptyOpen
          (fun x => u₀ x + ∑ i : Fin L, t ^ (i.val + 1) * ψ i x) := by
  obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis X
  let ℬ' : Set (Set X) := {V ∈ ℬ | V.Nonempty}
  have hℬ'_count : ℬ'.Countable := hℬ_count.mono (fun _ h => h.1)
  let bad : Set X → Set ℝ := fun V =>
    {t : ℝ | ∃ c : ℝ, ∀ x ∈ V, u₀ x + ∑ i : Fin L, t ^ (i.val + 1) * ψ i x = c}
  have hbad_count : ∀ V ∈ ℬ', (bad V).Countable := by
    intro V hV
    have hV_open : IsOpen V := hℬ_basis.isOpen hV.1
    obtain ⟨a, ha, b, hb, i₀, hi₀⟩ := hsep V hV_open hV.2
    refine (poly_perturb_roots_countable u₀ ψ a b i₀ hi₀).mono ?_
    rintro t ⟨c, hc⟩
    exact (hc a ha).trans (hc b hb).symm
  have hunion_count : (⋃ V ∈ ℬ', bad V).Countable := hℬ'_count.biUnion hbad_count
  have hIoo_uncount : ¬ (Set.Ioo (0 : ℝ) ε).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hε]
    exact not_le_of_gt Cardinal.aleph0_lt_continuum
  have hnot_sub : ¬ Set.Ioo (0 : ℝ) ε ⊆ ⋃ V ∈ ℬ', bad V := fun hsub =>
    hIoo_uncount (hunion_count.mono hsub)
  obtain ⟨t, ht_Ioo, ht_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨t, ht_Ioo, ?_⟩
  rintro ⟨U, hU_open, ⟨x, hxU⟩, c, hc⟩
  obtain ⟨V, hVℬ, hxV, hVU⟩ := hℬ_basis.mem_nhds_iff.mp (hU_open.mem_nhds hxU)
  have hV' : V ∈ ℬ' := ⟨hVℬ, ⟨x, hxV⟩⟩
  exact ht_not (Set.mem_biUnion hV' ⟨c, fun y hy => hc y (hVU hy)⟩)

/-! ### Part 2: Euclidean Laplacian properties and disproof on `ℝ^N` -/

private lemma contDiff_partialDeriv {N : ℕ} (i : Fin N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i u) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
    hu.fderiv_right (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff).comp hf

private lemma contDiff_euclideanLaplacian {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (euclideanLaplacian u) := by
  unfold euclideanLaplacian
  exact ContDiff.sum fun i _ => contDiff_partialDeriv i (contDiff_partialDeriv i hu)

private lemma partialDeriv_add {N : ℕ} (i : Fin N)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (x : EuclideanSpace ℝ (Fin N)) :
    partialDeriv i (fun y => u y + v y) x = partialDeriv i u x + partialDeriv i v x := by
  unfold partialDeriv
  have hdu : DifferentiableAt ℝ u x := (hu.differentiable (by simp)).differentiableAt
  have hdv : DifferentiableAt ℝ v x := (hv.differentiable (by simp)).differentiableAt
  rw [show (fun y => u y + v y) = u + v from rfl, fderiv_add hdu hdv]
  rfl

private lemma partialDeriv_const_mul {N : ℕ} (i : Fin N) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (x : EuclideanSpace ℝ (Fin N)) :
    partialDeriv i (fun y => c * u y) x = c * partialDeriv i u x := by
  unfold partialDeriv
  have hdu : DifferentiableAt ℝ u x := (hu.differentiable (by simp)).differentiableAt
  rw [show (fun y => c * u y) = c • u from rfl, fderiv_const_smul hdu c]
  rfl

private lemma euclideanLaplacian_add {N : ℕ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (x : EuclideanSpace ℝ (Fin N)) :
    euclideanLaplacian (fun y => u y + v y) x =
      euclideanLaplacian u x + euclideanLaplacian v x := by
  unfold euclideanLaplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : partialDeriv i (fun y => u y + v y) =
      fun y => partialDeriv i u y + partialDeriv i v y :=
    funext fun y => partialDeriv_add i hu hv y
  rw [hfun]
  exact partialDeriv_add i (contDiff_partialDeriv i hu) (contDiff_partialDeriv i hv) x

private lemma euclideanLaplacian_const_mul {N : ℕ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (x : EuclideanSpace ℝ (Fin N)) :
    euclideanLaplacian (fun y => c * u y) x = c * euclideanLaplacian u x := by
  unfold euclideanLaplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : partialDeriv i (fun y => c * u y) =
      fun y => c * partialDeriv i u y :=
    funext fun y => partialDeriv_const_mul i c hu y
  rw [hfun]
  exact partialDeriv_const_mul i c (contDiff_partialDeriv i hu) x

private lemma euclideanLaplacian_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    euclideanLaplacian (fun _ => (0 : ℝ)) x = 0 := by
  have h := euclideanLaplacian_const_mul (0 : ℝ) (contDiff_const (c := (0 : ℝ))) x
  simpa using h

private lemma euclideanLaplacian_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin N) → ℝ)
    (hg : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (g i))
    (x : EuclideanSpace ℝ (Fin N)) :
    euclideanLaplacian (fun y => ∑ i ∈ s, g i y) x =
      ∑ i ∈ s, euclideanLaplacian (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using euclideanLaplacian_zero x
  | @insert a t hat ih =>
    have ha : ContDiff ℝ (⊤ : ℕ∞) (g a) := hg a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, ContDiff ℝ (⊤ : ℕ∞) (g i) := fun i hi =>
      hg i (Finset.mem_insert_of_mem hi)
    have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ i ∈ t, g i y) :=
      ContDiff.sum fun i hi => ht i hi
    have heq : (fun y => ∑ i ∈ insert a t, g i y) =
        fun y => g a y + ∑ i ∈ t, g i y :=
      funext fun y => Finset.sum_insert hat
    rw [heq, euclideanLaplacian_add ha hsum x, ih ht, Finset.sum_insert hat]

private lemma partialDeriv_congr_nhds {N : ℕ} (i : Fin N)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (h : u =ᶠ[nhds x] v) :
    partialDeriv i u x = partialDeriv i v x := by
  unfold partialDeriv
  rw [h.fderiv_eq]

private lemma euclideanLaplacian_congr_nhds {N : ℕ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (h : u =ᶠ[nhds x] v) :
    euclideanLaplacian u x = euclideanLaplacian v x := by
  unfold euclideanLaplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi : partialDeriv i u =ᶠ[nhds x] partialDeriv i v :=
    h.eventually_nhds.mono fun y hy => partialDeriv_congr_nhds i hy
  exact partialDeriv_congr_nhds i hpi

private def normSq {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, (x i) ^ 2

private lemma normSq_eq_norm_sq {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    normSq x = ‖x‖ ^ 2 := by
  unfold normSq
  exact (EuclideanSpace.real_norm_sq_eq x).symm

private lemma normSq_nonneg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ normSq x := by
  rw [normSq_eq_norm_sq]
  positivity

private lemma contDiff_normSq {N : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (normSq (N := N)) := by
  unfold normSq
  exact ContDiff.sum fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2

private noncomputable def bump1D (n : ℕ) : ContDiffBump (n : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := one_half_pos
  rIn_lt_rOut := one_half_lt_one

private noncomputable def radialBump {N : ℕ} (n : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (bump1D n) (normSq x)

private lemma contDiff_radialBump {N : ℕ} (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialBump (N := N) n) :=
  (bump1D n).contDiff.comp contDiff_normSq

private lemma radialBump_nonneg {N : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ radialBump n x :=
  (bump1D n).nonneg

private lemma radialBump_zero_of_ge {N : ℕ} {n : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (h : (1 : ℝ) ≤ |normSq x - n|) :
    radialBump n x = 0 := by
  unfold radialBump
  exact (bump1D n).zero_of_le_dist (by simpa [Real.dist_eq, bump1D] using h)

private lemma radialBump_eq_one_floor {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    radialBump (Nat.floor (normSq x + 1 / 2)) x = 1 := by
  unfold radialBump
  apply (bump1D _).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  have hnn : 0 ≤ normSq x + 1 / 2 := by linarith [normSq_nonneg x]
  have hlo : (Nat.floor (normSq x + 1 / 2) : ℝ) ≤ normSq x + 1 / 2 := Nat.floor_le hnn
  have hhi : normSq x + 1 / 2 < (Nat.floor (normSq x + 1 / 2) : ℝ) + 1 := Nat.lt_floor_add_one _
  change |normSq x - (Nat.floor (normSq x + 1 / 2) : ℝ)| ≤ 1 / 2
  rw [abs_le]
  constructor <;> linarith

private lemma geom_sum_half_lt (M : ℕ) :
    ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 2) < 1 / 2 := by
  have h : ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 2) =
      1 / 2 - (1 / 2 : ℝ) ^ (M + 1) := by
    induction M with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (M + 1) := by positivity
  linarith

private lemma not_existsSufficientEuclidean : ¬ ExistsSufficientEuclidean := by
  rintro ⟨N, hN, f, hf, _, ⟨u₀, B₀, hu₀, hB₀, hu₀_neg, hB₀_pos, hEq₀⟩, hall⟩
  let i0 : Fin N := ⟨0, hN⟩
  let coord0 : EuclideanSpace ℝ (Fin N) → ℝ := fun x => x i0
  have hcoord0 : ContDiff ℝ (⊤ : ℕ∞) coord0 := (EuclideanSpace.proj (𝕜 := ℝ) i0).contDiff
  have hK_bounds : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ x : EuclideanSpace ℝ (Fin N), normSq x ≤ (n : ℝ) + 2 →
        c * (|radialBump n x| + |coord0 x * radialBump n x|) ≤
          (-u₀ x) * (1 / 2 : ℝ) ^ (n + 2) ∧
        c * (|euclideanLaplacian (radialBump n) x + f x * radialBump n x| +
             |euclideanLaplacian (fun y => coord0 y * radialBump n y) x +
               f x * (coord0 x * radialBump n x)|) ≤
          B₀ x * (1 / 2 : ℝ) ^ (n + 2) := by
    intro n
    let K : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 (Real.sqrt ((n : ℝ) + 2))
    have hK_comp : IsCompact K := isCompact_closedBall _ _
    have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (Real.sqrt_nonneg _)⟩
    have hK_mem : ∀ x, normSq x ≤ (n : ℝ) + 2 → x ∈ K := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt ((n : ℝ) + 2)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), ← normSq_eq_norm_sq]
        exact hx
      nlinarith [norm_nonneg x, Real.sqrt_nonneg ((n : ℝ) + 2)]
    obtain ⟨μu, hμu_pos, hμu⟩ := exists_pos_lower_bound_on_compact hK_comp hK_ne
      hu₀.continuous.neg (fun x _ => neg_pos.mpr (hu₀_neg x))
    obtain ⟨μB, hμB_pos, hμB⟩ := exists_pos_lower_bound_on_compact hK_comp hK_ne
      hB₀.continuous (fun x _ => hB₀_pos x)
    let μ : ℝ := min μu μB
    have hμ_pos : 0 < μ := lt_min hμu_pos hμB_pos
    have hρ : ContDiff ℝ (⊤ : ℕ∞) (radialBump (N := N) n) := contDiff_radialBump n
    have hxρ : ContDiff ℝ (⊤ : ℕ∞) (fun y => coord0 y * radialBump n y) := hcoord0.mul hρ
    obtain ⟨M1, hM1_ge, hM1⟩ := exists_abs_upper_bound_on_compact hK_comp hK_ne hρ.continuous
    obtain ⟨M2, hM2_ge, hM2⟩ := exists_abs_upper_bound_on_compact hK_comp hK_ne hxρ.continuous
    obtain ⟨M3, hM3_ge, hM3⟩ := exists_abs_upper_bound_on_compact hK_comp hK_ne
      ((contDiff_euclideanLaplacian hρ).continuous.add (hf.continuous.mul hρ.continuous))
    obtain ⟨M4, hM4_ge, hM4⟩ := exists_abs_upper_bound_on_compact hK_comp hK_ne
      ((contDiff_euclideanLaplacian hxρ).continuous.add (hf.continuous.mul hxρ.continuous))
    let M : ℝ := max (max M1 M2) (max M3 M4)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one
      (le_trans hM1_ge (le_trans (le_max_left _ _) (le_max_left _ _)))
    let c : ℝ := μ * (1 / 2 : ℝ) ^ (n + 3) / M
    have hc_pos : 0 < c := by positivity
    refine ⟨c, hc_pos, fun x hx => ?_⟩
    have hxK : x ∈ K := hK_mem x hx
    have h1 : |radialBump n x| ≤ M :=
      (hM1 x hxK).trans ((le_max_left _ _).trans (le_max_left _ _))
    have h2 : |coord0 x * radialBump n x| ≤ M :=
      (hM2 x hxK).trans ((le_max_right _ _).trans (le_max_left _ _))
    have h3 : |euclideanLaplacian (radialBump n) x + f x * radialBump n x| ≤ M :=
      (hM3 x hxK).trans ((le_max_left _ _).trans (le_max_right _ _))
    have h4 : |euclideanLaplacian (fun y => coord0 y * radialBump n y) x +
        f x * (coord0 x * radialBump n x)| ≤ M :=
      (hM4 x hxK).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hkey : c * (2 * M) = μ * (1 / 2 : ℝ) ^ (n + 2) := by
      dsimp only [c]
      have hM_ne : M ≠ 0 := hM_pos.ne'
      field_simp [hM_ne]
      ring
    constructor
    · calc c * (|radialBump n x| + |coord0 x * radialBump n x|)
          ≤ c * (M + M) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc_pos.le
        _ = c * (2 * M) := by ring
        _ = μ * (1 / 2 : ℝ) ^ (n + 2) := hkey
        _ ≤ (-u₀ x) * (1 / 2 : ℝ) ^ (n + 2) :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hμu x hxK)) (by positivity)
    · calc c * (|euclideanLaplacian (radialBump n) x + f x * radialBump n x| +
                |euclideanLaplacian (fun y => coord0 y * radialBump n y) x +
                  f x * (coord0 x * radialBump n x)|)
          ≤ c * (M + M) := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hc_pos.le
        _ = c * (2 * M) := by ring
        _ = μ * (1 / 2 : ℝ) ^ (n + 2) := hkey
        _ ≤ B₀ x * (1 / 2 : ℝ) ^ (n + 2) :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (hμB x hxK)) (by positivity)
  choose c hc_pos hc_bound using hK_bounds
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x =>
    ∑ n ∈ Finset.range (Nat.floor (normSq x) + 2), c n * radialBump n x
  have hg_local : ∀ x : EuclideanSpace ℝ (Fin N),
      ∃ M : ℕ, g =ᶠ[nhds x] fun y => ∑ n ∈ Finset.range M, c n * radialBump n y := by
    intro x
    let M : ℕ := Nat.floor (normSq x) + 4
    refine ⟨M, ?_⟩
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin N) |
        normSq y < (Nat.floor (normSq x) : ℝ) + 2} :=
      isOpen_lt contDiff_normSq.continuous continuous_const
    have hx_mem : x ∈ {y : EuclideanSpace ℝ (Fin N) |
        normSq y < (Nat.floor (normSq x) : ℝ) + 2} := by
      show normSq x < (Nat.floor (normSq x) : ℝ) + 2
      have := Nat.lt_floor_add_one (normSq x)
      linarith
    filter_upwards [hopen.mem_nhds hx_mem] with y hy
    have hle : Nat.floor (normSq y) + 2 ≤ M := by
      have hfl : Nat.floor (normSq y) < Nat.floor (normSq x) + 2 := by
        rw [Nat.floor_lt (normSq_nonneg y)]
        push_cast
        exact hy
      omega
    dsimp only [g]
    refine Finset.sum_subset (Finset.range_mono hle) fun n _ hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    have hny : (n : ℝ) ≥ normSq y + 1 := by
      have h1 : normSq y < (Nat.floor (normSq y) : ℝ) + 1 := Nat.lt_floor_add_one (normSq y)
      have h2 : (Nat.floor (normSq y) + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hzero : radialBump n y = 0 := by
      apply radialBump_zero_of_ge
      rw [abs_of_nonpos (by linarith)]
      linarith
    simp [hzero]
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨M, hM⟩ := hg_local x
    have hfin : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin N) => ∑ n ∈ Finset.range M, c n * radialBump n y) :=
      ContDiff.sum fun n _ => contDiff_const.mul (contDiff_radialBump n)
    exact hfin.contDiffAt.congr_of_eventuallyEq hM
  have hg_pos : ∀ x : EuclideanSpace ℝ (Fin N), 0 < g x := by
    intro x
    let n₀ : ℕ := Nat.floor (normSq x + 1 / 2)
    have hn₀_mem : n₀ ∈ Finset.range (Nat.floor (normSq x) + 2) := by
      rw [Finset.mem_range]
      dsimp only [n₀]
      rw [Nat.floor_lt (by linarith [normSq_nonneg x])]
      have := Nat.lt_floor_add_one (normSq x)
      push_cast
      linarith
    have hterm_pos : 0 < c n₀ * radialBump n₀ x := by
      rw [radialBump_eq_one_floor x, mul_one]
      exact hc_pos n₀
    have hle : c n₀ * radialBump n₀ x ≤ g x :=
      Finset.single_le_sum (fun n _ => mul_nonneg (hc_pos n).le (radialBump_nonneg n x)) hn₀_mem
    linarith
  have hxg_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => coord0 x * g x) := hcoord0.mul hg_smooth
  have hg_bounds : ∀ x : EuclideanSpace ℝ (Fin N),
      |g x| + |coord0 x * g x| < -u₀ x ∧
      |euclideanLaplacian g x + f x * g x| +
        |euclideanLaplacian (fun y => coord0 y * g y) x + f x * (coord0 x * g x)| < B₀ x := by
    intro x
    obtain ⟨M, hM⟩ := hg_local x
    have hgx : g x = ∑ n ∈ Finset.range M, c n * radialBump n x := hM.eq_of_nhds
    have hxM : (fun y => coord0 y * g y) =ᶠ[nhds x]
        fun y => ∑ n ∈ Finset.range M, c n * (coord0 y * radialBump n y) := by
      filter_upwards [hM] with y hy
      rw [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hxgx : coord0 x * g x = ∑ n ∈ Finset.range M, c n * (coord0 x * radialBump n x) :=
      hxM.eq_of_nhds
    have hLap_g : euclideanLaplacian g x =
        ∑ n ∈ Finset.range M, c n * euclideanLaplacian (radialBump n) x := by
      rw [euclideanLaplacian_congr_nhds hM,
        euclideanLaplacian_sum _ _ (fun n _ => contDiff_const.mul (contDiff_radialBump n)) x]
      refine Finset.sum_congr rfl fun n _ =>
        euclideanLaplacian_const_mul (c n) (contDiff_radialBump n) x
    have hLap_xg : euclideanLaplacian (fun y => coord0 y * g y) x =
        ∑ n ∈ Finset.range M, c n *
          euclideanLaplacian (fun y => coord0 y * radialBump n y) x := by
      rw [euclideanLaplacian_congr_nhds hxM,
        euclideanLaplacian_sum _ _
          (fun n _ => contDiff_const.mul (hcoord0.mul (contDiff_radialBump n))) x]
      refine Finset.sum_congr rfl fun n _ =>
        euclideanLaplacian_const_mul (c n) (hcoord0.mul (contDiff_radialBump n)) x
    have hterm_bound : ∀ n : ℕ,
        c n * (|radialBump n x| + |coord0 x * radialBump n x|) ≤
          (-u₀ x) * (1 / 2 : ℝ) ^ (n + 2) ∧
        c n * (|euclideanLaplacian (radialBump n) x + f x * radialBump n x| +
               |euclideanLaplacian (fun y => coord0 y * radialBump n y) x +
                 f x * (coord0 x * radialBump n x)|) ≤
          B₀ x * (1 / 2 : ℝ) ^ (n + 2) := by
      intro n
      by_cases hxle : normSq x ≤ (n : ℝ) + 2
      · exact hc_bound n x hxle
      · have hxgt : (n : ℝ) + 2 < normSq x := lt_of_not_ge hxle
        have hopen : IsOpen {y : EuclideanSpace ℝ (Fin N) | (n : ℝ) + 1 < normSq y} :=
          isOpen_lt continuous_const contDiff_normSq.continuous
        have hxmem : x ∈ {y : EuclideanSpace ℝ (Fin N) | (n : ℝ) + 1 < normSq y} := by
          show (n : ℝ) + 1 < normSq x
          linarith
        have hρ0 : radialBump n =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hxmem] with y hy
          apply radialBump_zero_of_ge
          rw [abs_of_nonneg (by linarith)]
          linarith
        have hxρ0 : (fun y => coord0 y * radialBump n y) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          filter_upwards [hρ0] with y hy
          simp [hy]
        have h1 : radialBump n x = 0 := hρ0.eq_of_nhds
        have h2 : euclideanLaplacian (radialBump n) x = 0 := by
          rw [euclideanLaplacian_congr_nhds hρ0, euclideanLaplacian_zero]
        have h3 : euclideanLaplacian (fun y => coord0 y * radialBump n y) x = 0 := by
          rw [euclideanLaplacian_congr_nhds hxρ0, euclideanLaplacian_zero]
        simp only [h1, h2, h3, mul_zero, add_zero, abs_zero]
        constructor
        · have : 0 < -u₀ x := neg_pos.mpr (hu₀_neg x)
          positivity
        · have : 0 < B₀ x := hB₀_pos x
          positivity
    constructor
    · have h1 : |g x| ≤ ∑ n ∈ Finset.range M, c n * |radialBump n x| := by
        rw [hgx]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [abs_mul, abs_of_pos (hc_pos n)]
      have h2 : |coord0 x * g x| ≤
          ∑ n ∈ Finset.range M, c n * |coord0 x * radialBump n x| := by
        rw [hxgx]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [abs_mul, abs_of_pos (hc_pos n)]
      have h3 : |g x| + |coord0 x * g x| ≤
          ∑ n ∈ Finset.range M, (-u₀ x) * (1 / 2 : ℝ) ^ (n + 2) := by
        calc |g x| + |coord0 x * g x|
            ≤ (∑ n ∈ Finset.range M, c n * |radialBump n x|) +
              (∑ n ∈ Finset.range M, c n * |coord0 x * radialBump n x|) := add_le_add h1 h2
          _ = ∑ n ∈ Finset.range M,
                c n * (|radialBump n x| + |coord0 x * radialBump n x|) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun n _ => by ring
          _ ≤ ∑ n ∈ Finset.range M, (-u₀ x) * (1 / 2 : ℝ) ^ (n + 2) :=
              Finset.sum_le_sum fun n _ => (hterm_bound n).1
      rw [← Finset.mul_sum] at h3
      have hneg : 0 < -u₀ x := neg_pos.mpr (hu₀_neg x)
      nlinarith [geom_sum_half_lt M]
    · have hA : euclideanLaplacian g x + f x * g x =
          ∑ n ∈ Finset.range M,
            c n * (euclideanLaplacian (radialBump n) x + f x * radialBump n x) := by
        rw [hLap_g, hgx, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      have hB : euclideanLaplacian (fun y => coord0 y * g y) x + f x * (coord0 x * g x) =
          ∑ n ∈ Finset.range M,
            c n * (euclideanLaplacian (fun y => coord0 y * radialBump n y) x +
              f x * (coord0 x * radialBump n x)) := by
        rw [hLap_xg, hxgx, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      have h1 : |euclideanLaplacian g x + f x * g x| ≤
          ∑ n ∈ Finset.range M,
            c n * |euclideanLaplacian (radialBump n) x + f x * radialBump n x| := by
        rw [hA]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [abs_mul, abs_of_pos (hc_pos n)]
      have h2 : |euclideanLaplacian (fun y => coord0 y * g y) x + f x * (coord0 x * g x)| ≤
          ∑ n ∈ Finset.range M,
            c n * |euclideanLaplacian (fun y => coord0 y * radialBump n y) x +
              f x * (coord0 x * radialBump n x)| := by
        rw [hB]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [abs_mul, abs_of_pos (hc_pos n)]
      have h3 : |euclideanLaplacian g x + f x * g x| +
          |euclideanLaplacian (fun y => coord0 y * g y) x + f x * (coord0 x * g x)| ≤
          ∑ n ∈ Finset.range M, B₀ x * (1 / 2 : ℝ) ^ (n + 2) := by
        calc _ ≤ (∑ n ∈ Finset.range M,
                    c n * |euclideanLaplacian (radialBump n) x + f x * radialBump n x|) +
                 (∑ n ∈ Finset.range M,
                    c n * |euclideanLaplacian (fun y => coord0 y * radialBump n y) x +
                      f x * (coord0 x * radialBump n x)|) := add_le_add h1 h2
          _ = ∑ n ∈ Finset.range M,
                c n * (|euclideanLaplacian (radialBump n) x + f x * radialBump n x| +
                       |euclideanLaplacian (fun y => coord0 y * radialBump n y) x +
                         f x * (coord0 x * radialBump n x)|) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun n _ => by ring
          _ ≤ ∑ n ∈ Finset.range M, B₀ x * (1 / 2 : ℝ) ^ (n + 2) :=
              Finset.sum_le_sum fun n _ => (hterm_bound n).2
      rw [← Finset.mul_sum] at h3
      have hpos : 0 < B₀ x := hB₀_pos x
      nlinarith [geom_sum_half_lt M]
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin N) → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => g
    | ⟨1, _⟩ => fun x => coord0 x * g x
  have hsep : ∀ U : Set (EuclideanSpace ℝ (Fin N)), IsOpen U → U.Nonempty →
      ∃ a ∈ U, ∃ b ∈ U, ∃ i : Fin 2, ψ i a ≠ ψ i b := by
    intro U hU ⟨a, ha⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU a ha
    let b : EuclideanSpace ℝ (Fin N) := a + (r / 2) • EuclideanSpace.single i0 (1 : ℝ)
    have hb : b ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : b - a = (r / 2) • EuclideanSpace.single i0 (1 : ℝ) := by
        dsimp only [b]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith),
        show ‖EuclideanSpace.single i0 (1 : ℝ)‖ = 1 by
          simp [PiLp.norm_single],
        mul_one]
      linarith
    have hb_coord : coord0 b ≠ coord0 a := by
      dsimp only [coord0, b]
      have hval : (a + (r / 2) • EuclideanSpace.single i0 (1 : ℝ)) i0 = a i0 + r / 2 := by
        change (a + (r / 2) • PiLp.single 2 i0 (1 : ℝ)).ofLp i0 = a.ofLp i0 + r / 2
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        simp
      rw [hval]
      linarith
    by_cases hga : g a = g b
    · refine ⟨a, ha, b, hb, ⟨1, by omega⟩, ?_⟩
      dsimp only [ψ]
      rw [hga]
      intro heq
      exact hb_coord ((mul_right_cancel₀ (hg_pos b).ne' heq).symm)
    · exact ⟨a, ha, b, hb, ⟨0, by omega⟩, hga⟩
  obtain ⟨t, ht_Ioo, ht_nconst⟩ :=
    exists_nonlocally_constant_param u₀ ψ zero_lt_one hsep
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x =>
    u₀ x + ∑ i : Fin 2, t ^ (i.val + 1) * ψ i x
  let B : EuclideanSpace ℝ (Fin N) → ℝ := fun x =>
    euclideanLaplacian u x + f x * u x
  have hu_eq : ∀ x, u x = u₀ x + t * g x + t ^ 2 * (coord0 x * g x) := by
    intro x
    dsimp only [u, ψ]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    ring
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := by
    have : u = fun x => u₀ x + t * g x + t ^ 2 * (coord0 x * g x) := funext hu_eq
    rw [this]
    exact (hu₀.add (contDiff_const.mul hg_smooth)).add (contDiff_const.mul hxg_smooth)
  have hB_smooth : ContDiff ℝ (⊤ : ℕ∞) B :=
    (contDiff_euclideanLaplacian hu_smooth).add (hf.mul hu_smooth)
  have ht0 : 0 < t := ht_Ioo.1
  have ht1 : t < 1 := ht_Ioo.2
  have hu_neg : ∀ x, u x < 0 := by
    intro x
    rw [hu_eq x]
    have h1 : t * g x ≤ |g x| := by
      have : t * g x ≤ t * |g x| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le
      nlinarith [abs_nonneg (g x)]
    have h2 : t ^ 2 * (coord0 x * g x) ≤ |coord0 x * g x| := by
      have hsq : t ^ 2 ≤ 1 := by nlinarith
      have : t ^ 2 * (coord0 x * g x) ≤ t ^ 2 * |coord0 x * g x| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)
      nlinarith [abs_nonneg (coord0 x * g x)]
    linarith [(hg_bounds x).1]
  have hB_pos : ∀ x, 0 < B x := by
    intro x
    have hu_fun : u = fun y => (u₀ y + t * g y) + t ^ 2 * (coord0 y * g y) := funext hu_eq
    have hLap : euclideanLaplacian u x =
        euclideanLaplacian u₀ x + t * euclideanLaplacian g x +
          t ^ 2 * euclideanLaplacian (fun y => coord0 y * g y) x := by
      rw [hu_fun,
        euclideanLaplacian_add (hu₀.add (contDiff_const.mul hg_smooth))
          (contDiff_const.mul hxg_smooth) x,
        euclideanLaplacian_add hu₀ (contDiff_const.mul hg_smooth) x,
        euclideanLaplacian_const_mul t hg_smooth x,
        euclideanLaplacian_const_mul (t ^ 2) hxg_smooth x]
    have hBx : B x = B₀ x + t * (euclideanLaplacian g x + f x * g x) +
        t ^ 2 * (euclideanLaplacian (fun y => coord0 y * g y) x + f x * (coord0 x * g x)) := by
      dsimp only [B]
      rw [hLap, hu_eq x]
      linarith [hEq₀ x]
    rw [hBx]
    have h1 : -(t * (euclideanLaplacian g x + f x * g x)) ≤
        |euclideanLaplacian g x + f x * g x| := by
      have : -(euclideanLaplacian g x + f x * g x) ≤
          |euclideanLaplacian g x + f x * g x| := neg_le_abs _
      nlinarith [abs_nonneg (euclideanLaplacian g x + f x * g x)]
    have h2 : -(t ^ 2 * (euclideanLaplacian (fun y => coord0 y * g y) x +
        f x * (coord0 x * g x))) ≤
        |euclideanLaplacian (fun y => coord0 y * g y) x + f x * (coord0 x * g x)| := by
      have hsq : t ^ 2 ≤ 1 := by nlinarith
      have : -(euclideanLaplacian (fun y => coord0 y * g y) x +
          f x * (coord0 x * g x)) ≤
          |euclideanLaplacian (fun y => coord0 y * g y) x + f x * (coord0 x * g x)| :=
        neg_le_abs _
      nlinarith [abs_nonneg (euclideanLaplacian (fun y => coord0 y * g y) x +
        f x * (coord0 x * g x))]
    linarith [(hg_bounds x).2]
  have hsol : IsEuclideanSolution f u B :=
    ⟨hu_smooth, hB_smooth, hu_neg, hB_pos, fun x => by dsimp only [B]; ring⟩
  exact ht_nconst (hall u B hsol)

/-! ### Part 3: Smooth linear operators on closed manifolds and disproof -/

private lemma smoothLinearOp_zero {N : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin N)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (⊤ : ℕ∞) M]
    {L : (M → ℝ) → (M → ℝ)} (hL : IsSmoothLinearOp N L) (x : M) :
    L (fun _ => (0 : ℝ)) x = 0 := by
  have h := hL.2.2 0 (fun _ => (0 : ℝ)) contMDiff_const x
  simpa using h

private lemma contMDiff_finset_sum {N : ℕ} {M : Type} {ι : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin N)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (⊤ : ℕ∞) M]
    (s : Finset ι) (g : ι → M → ℝ)
    (hg : ∀ i ∈ s, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (g i)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
      (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using contMDiff_const (c := (0 : ℝ))
  | @insert a t hat ih =>
    have ha := hg a (Finset.mem_insert_self a t)
    have ht := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a t, g i x) = fun x => g a x + ∑ i ∈ t, g i x :=
      funext fun x => Finset.sum_insert hat
    rw [heq]
    exact ha.add ht

private lemma smoothLinearOp_finset_sum {N : ℕ} {M : Type} {ι : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin N)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (⊤ : ℕ∞) M]
    {L : (M → ℝ) → (M → ℝ)} (hL : IsSmoothLinearOp N L)
    (s : Finset ι) (g : ι → M → ℝ)
    (hg : ∀ i ∈ s, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (g i))
    (x : M) :
    L (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, L (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using smoothLinearOp_zero hL x
  | @insert a t hat ih =>
    have ha := hg a (Finset.mem_insert_self a t)
    have ht_all : ∀ i ∈ t,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (g i) :=
      fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have ht := contMDiff_finset_sum t g ht_all
    have heq : (fun y => ∑ i ∈ insert a t, g i y) = g a + (fun y => ∑ i ∈ t, g i y) :=
      funext fun y => Finset.sum_insert hat
    rw [heq, hL.2.1 (g a) _ ha ht x, ih ht_all, Finset.sum_insert hat]

private lemma not_existsSufficientClosedManifold : ¬ ExistsSufficientClosedManifold := by
  rintro ⟨N, hN, M, _, _, _, _, _, _, L, hL, f, hf, ⟨x₀, _⟩,
    ⟨u₀, B₀, hu₀, hB₀, hu₀_neg, hB₀_pos, hEq₀⟩, hall⟩
  let E := EuclideanSpace ℝ (Fin N)
  let I := 𝓘(ℝ, E)
  let i0 : Fin N := ⟨0, hN⟩
  have hM_ne : (Set.univ : Set M).Nonempty := ⟨x₀, Set.mem_univ x₀⟩
  let bumpAt : ∀ c : M, SmoothBumpFunction I c := fun c => Classical.arbitrary _
  have hcover : (Set.univ : Set M) ⊆ ⋃ c : M, Function.support (bumpAt c) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, (bumpAt x).c_mem_support⟩
  obtain ⟨S, hScover⟩ := isCompact_univ.elim_finite_subcover
    (fun c : M => Function.support (bumpAt c))
    (fun c => (bumpAt c).isOpen_support) hcover
  let m : ℕ := S.card
  let eS : Fin m ≃ S := S.equivFin.symm
  let centers : Fin m → M := fun j => (eS j).val
  let ψ : Fin (m + m) → M → ℝ := fun k =>
    if h : k.val < m then
      fun x => bumpAt (centers ⟨k.val, h⟩) x
    else
      fun x =>
        bumpAt (centers ⟨k.val - m, by omega⟩) x *
          (extChartAt I (centers ⟨k.val - m, by omega⟩) x) i0
  have hψ_smooth : ∀ k : Fin (m + m), ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (ψ k) := by
    intro k
    dsimp only [ψ]
    split_ifs with hk
    · exact (bumpAt (centers ⟨k.val, hk⟩)).contMDiff
    · let c := centers ⟨k.val - m, by omega⟩
      have hcoord : ContMDiffOn I 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
          (fun x => (extChartAt I c x) i0) (chartAt E c).source := by
        have h1 : ContMDiffOn I 𝓘(ℝ, E) (⊤ : ℕ∞) (extChartAt I c) (chartAt E c).source := by
          simpa [I, extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := c)
        exact ((EuclideanSpace.proj i0).contDiff.contMDiff).comp_contMDiffOn h1
      simpa [smul_eq_mul] using (bumpAt c).contMDiff_smul hcoord
  have hsep : ∀ U : Set M, IsOpen U → U.Nonempty →
      ∃ a ∈ U, ∃ b ∈ U, ∃ k : Fin (m + m), ψ k a ≠ ψ k b := by
    intro U hU ⟨a, ha⟩
    have ha_cov : a ∈ ⋃ c ∈ S, Function.support (bumpAt c) := hScover (Set.mem_univ a)
    obtain ⟨c, hcS, hac⟩ := Set.mem_iUnion₂.mp ha_cov
    let j : Fin m := eS.symm ⟨c, hcS⟩
    have hcj : centers j = c := by
      dsimp only [centers, j]
      simp
    let φ := bumpAt c
    have hφa_pos : 0 < φ a := lt_of_le_of_ne φ.nonneg (Ne.symm hac)
    let W : Set M := U ∩ Function.support φ
    have hW_open : IsOpen W := hU.inter φ.isOpen_support
    have haW : a ∈ W := ⟨ha, hac⟩
    have hW_sub : W ⊆ (chartAt E c).source :=
      Set.inter_subset_right.trans φ.support_subset_source
    have hW_sub_ext : W ⊆ (extChartAt I c).source := by
      simpa [I, extChartAt_source] using hW_sub
    have himg_open : IsOpen ((extChartAt I c) '' W) := by
      have hchart := (chartAt E c).isOpen_image_of_subset_source hW_open hW_sub
      simpa [I, extChartAt] using hchart
    let y : EuclideanSpace ℝ (Fin N) := extChartAt I c a
    have hy_mem : y ∈ (extChartAt I c) '' W := ⟨a, haW, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp himg_open y hy_mem
    let y' : EuclideanSpace ℝ (Fin N) := y + (r / 2) • EuclideanSpace.single i0 (1 : ℝ)
    have hy'_mem : y' ∈ (extChartAt I c) '' W := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y' - y = (r / 2) • EuclideanSpace.single i0 (1 : ℝ) := by
        dsimp only [y']
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith),
        show ‖EuclideanSpace.single i0 (1 : ℝ)‖ = 1 by
          simp [PiLp.norm_single],
        mul_one]
      linarith
    obtain ⟨b, hbW, hy'b⟩ := hy'_mem
    have hbU : b ∈ U := hbW.1
    have hcoord_ne : (extChartAt I c b) i0 ≠ (extChartAt I c a) i0 := by
      rw [hy'b]
      have hval : y' i0 = y i0 + r / 2 := by
        change (y + (r / 2) • PiLp.single 2 i0 (1 : ℝ)).ofLp i0 = y.ofLp i0 + r / 2
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        simp
      rw [hval]
      change y i0 + r / 2 ≠ y i0
      linarith
    by_cases hφab : φ a = φ b
    · let k1 : Fin (m + m) := ⟨j.val + m, by omega⟩
      refine ⟨a, ha, b, hbU, k1, ?_⟩
      have hnot : ¬ k1.val < m := by dsimp only [k1]; omega
      have hidx : (⟨k1.val - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only [k1]; omega)
      dsimp only [ψ]
      rw [dif_neg hnot, hidx, hcj]
      change φ a * (extChartAt I c a) i0 ≠ φ b * (extChartAt I c b) i0
      rw [← hφab]
      intro heq
      exact hcoord_ne ((mul_left_cancel₀ hφa_pos.ne' heq).symm)
    · let k0 : Fin (m + m) := ⟨j.val, by omega⟩
      refine ⟨a, ha, b, hbU, k0, ?_⟩
      have hlt : k0.val < m := j.isLt
      have hidx : (⟨k0.val, hlt⟩ : Fin m) = j := Fin.ext rfl
      dsimp only [ψ]
      rw [dif_pos hlt, hidx, hcj]
      exact hφab
  obtain ⟨μu, hμu_pos, hμu⟩ := exists_pos_lower_bound_on_compact isCompact_univ hM_ne
    hu₀.continuous.neg (fun x _ => neg_pos.mpr (hu₀_neg x))
  obtain ⟨μB, hμB_pos, hμB⟩ := exists_pos_lower_bound_on_compact isCompact_univ hM_ne
    hB₀.continuous (fun x _ => hB₀_pos x)
  have hC_each : ∀ k : Fin (m + m), ∃ C : ℝ, 1 ≤ C ∧
      ∀ x : M, |ψ k x| ≤ C ∧ |L (ψ k) x + f x * ψ k x| ≤ C := by
    intro k
    obtain ⟨C1, hC1_ge, hC1⟩ := exists_abs_upper_bound_on_compact isCompact_univ hM_ne
      (hψ_smooth k).continuous
    obtain ⟨C2, hC2_ge, hC2⟩ := exists_abs_upper_bound_on_compact isCompact_univ hM_ne
      ((hL.1 (ψ k) (hψ_smooth k)).continuous.add (hf.continuous.mul (hψ_smooth k).continuous))
    exact ⟨max C1 C2, hC1_ge.trans (le_max_left _ _), fun x =>
      ⟨(hC1 x (Set.mem_univ x)).trans (le_max_left _ _),
       (hC2 x (Set.mem_univ x)).trans (le_max_right _ _)⟩⟩
  choose Ck hCk_ge hCk using hC_each
  let C : ℝ := 1 + ∑ k : Fin (m + m), Ck k
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ k : Fin (m + m), Ck k :=
      Finset.sum_nonneg fun k _ => by linarith [hCk_ge k]
    linarith
  have hC_bound : ∀ k : Fin (m + m), ∀ x : M,
      |ψ k x| ≤ C ∧ |L (ψ k) x + f x * ψ k x| ≤ C := by
    intro k x
    have hkC : Ck k ≤ C := by
      have hle : Ck k ≤ ∑ j : Fin (m + m), Ck j :=
        Finset.single_le_sum (fun j _ => by linarith [hCk_ge j]) (Finset.mem_univ k)
      linarith
    exact ⟨(hCk k x).1.trans hkC, (hCk k x).2.trans hkC⟩
  let denom : ℝ := 2 * ((m + m : ℕ) + 1 : ℝ) * C
  have hdenom_pos : 0 < denom := by positivity
  let ε : ℝ := min (1 / 2) (min (μu / denom) (μB / denom))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (div_pos hμu_pos hdenom_pos)
    (div_pos hμB_pos hdenom_pos))
  obtain ⟨t, ht_Ioo, ht_nconst⟩ :=
    exists_nonlocally_constant_param u₀ ψ hε_pos hsep
  have ht0 : 0 < t := ht_Ioo.1
  have ht_lt_ε : t < ε := ht_Ioo.2
  have ht_lt_1 : t < 1 := lt_of_lt_of_le ht_lt_ε ((min_le_left _ _).trans (by norm_num))
  have ht_pow_le : ∀ k : Fin (m + m), t ^ (k.val + 1) ≤ ε := by
    intro k
    have hpow : t ^ (k.val + 1) ≤ t := by
      rw [pow_succ']
      have hle1 : t ^ k.val ≤ 1 := pow_le_one₀ ht0.le ht_lt_1.le
      nlinarith
    exact hpow.trans ht_lt_ε.le
  let u : M → ℝ := fun x => u₀ x + ∑ k : Fin (m + m), t ^ (k.val + 1) * ψ k x
  let B : M → ℝ := fun x => L u x + f x * u x
  have hterm_smooth : ∀ k ∈ (Finset.univ : Finset (Fin (m + m))),
      ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (fun x => t ^ (k.val + 1) * ψ k x) :=
    fun k _ => contMDiff_const.mul (hψ_smooth k)
  have hsum_smooth : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
      (fun x => ∑ k : Fin (m + m), t ^ (k.val + 1) * ψ k x) :=
    contMDiff_finset_sum Finset.univ _ hterm_smooth
  have hu_smooth : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) u := hu₀.add hsum_smooth
  have hB_smooth : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) B :=
    (hL.1 u hu_smooth).add (hf.mul hu_smooth)
  have hu_neg : ∀ x : M, u x < 0 := by
    intro x
    have hsum_le : ∑ k : Fin (m + m), t ^ (k.val + 1) * ψ k x ≤
        ((m + m : ℕ) : ℝ) * (ε * C) := by
      calc ∑ k : Fin (m + m), t ^ (k.val + 1) * ψ k x
          ≤ ∑ _k : Fin (m + m), ε * C := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 : t ^ (k.val + 1) * ψ k x ≤ t ^ (k.val + 1) * |ψ k x| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg ht0.le _)
            have h2 : t ^ (k.val + 1) * |ψ k x| ≤ ε * C :=
              mul_le_mul (ht_pow_le k) (hC_bound k x).1 (abs_nonneg _) hε_pos.le
            exact h1.trans h2
        _ = ((m + m : ℕ) : ℝ) * (ε * C) := by simp
    have hε_u : ε ≤ μu / denom := (min_le_right _ _).trans (min_le_left _ _)
    have hmul_u : ε * denom ≤ μu := (le_div_iff₀ hdenom_pos).mp hε_u
    have hcard_le : ((m + m : ℕ) : ℝ) * (ε * C) < μu := by
      dsimp only [denom] at hmul_u
      have hεC_pos : 0 < ε * C := mul_pos hε_pos hC_pos
      nlinarith
    have hu₀x : μu ≤ -u₀ x := hμu x (Set.mem_univ x)
    dsimp only [u]
    linarith
  have hB_pos : ∀ x : M, 0 < B x := by
    intro x
    have hLu : L u x = L u₀ x +
        ∑ k : Fin (m + m), t ^ (k.val + 1) * L (ψ k) x := by
      have hu_add : u = u₀ + fun y => ∑ k : Fin (m + m), t ^ (k.val + 1) * ψ k y := rfl
      rw [hu_add, hL.2.1 u₀ _ hu₀ hsum_smooth x,
        smoothLinearOp_finset_sum hL Finset.univ _ hterm_smooth x]
      congr 1
      refine Finset.sum_congr rfl fun k _ => hL.2.2 _ (ψ k) (hψ_smooth k) x
    have hBx : B x = B₀ x +
        ∑ k : Fin (m + m), t ^ (k.val + 1) * (L (ψ k) x + f x * ψ k x) := by
      dsimp only [B]
      rw [hLu]
      dsimp only [u]
      rw [mul_add, Finset.mul_sum]
      have hcomb : (∑ k : Fin (m + m), t ^ (k.val + 1) * L (ψ k) x) +
          (∑ k : Fin (m + m), f x * (t ^ (k.val + 1) * ψ k x)) =
          ∑ k : Fin (m + m), t ^ (k.val + 1) * (L (ψ k) x + f x * ψ k x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith [hEq₀ x]
    rw [hBx]
    have hsum_ge : -(((m + m : ℕ) : ℝ) * (ε * C)) ≤
        ∑ k : Fin (m + m), t ^ (k.val + 1) * (L (ψ k) x + f x * ψ k x) := by
      have hneg_le : -(∑ k : Fin (m + m), t ^ (k.val + 1) * (L (ψ k) x + f x * ψ k x)) ≤
          ((m + m : ℕ) : ℝ) * (ε * C) := by
        rw [← Finset.sum_neg_distrib]
        calc ∑ k : Fin (m + m), -(t ^ (k.val + 1) * (L (ψ k) x + f x * ψ k x))
            ≤ ∑ _k : Fin (m + m), ε * C := by
              refine Finset.sum_le_sum fun k _ => ?_
              have h1 : -(t ^ (k.val + 1) * (L (ψ k) x + f x * ψ k x)) ≤
                  t ^ (k.val + 1) * |L (ψ k) x + f x * ψ k x| := by
                rw [← mul_neg]
                exact mul_le_mul_of_nonneg_left (neg_le_abs _) (pow_nonneg ht0.le _)
              have h2 : t ^ (k.val + 1) * |L (ψ k) x + f x * ψ k x| ≤ ε * C :=
                mul_le_mul (ht_pow_le k) (hC_bound k x).2 (abs_nonneg _) hε_pos.le
              exact h1.trans h2
          _ = ((m + m : ℕ) : ℝ) * (ε * C) := by simp
      linarith
    have hε_B : ε ≤ μB / denom := (min_le_right _ _).trans (min_le_right _ _)
    have hmul_B : ε * denom ≤ μB := (le_div_iff₀ hdenom_pos).mp hε_B
    have hcard_le : ((m + m : ℕ) : ℝ) * (ε * C) < μB := by
      dsimp only [denom] at hmul_B
      have hεC_pos : 0 < ε * C := mul_pos hε_pos hC_pos
      nlinarith
    have hB₀x : μB ≤ B₀ x := hμB x (Set.mem_univ x)
    linarith
  have hsol : IsManifoldSolution N L f u B :=
    ⟨hu_smooth, hB_smooth, hu_neg, hB_pos, fun x => by dsimp only [B]; ring⟩
  exact ht_nconst (hall u B hsol)

private lemma main_disproof :
    ¬ (ExistsSufficientEuclidean ∨ ExistsSufficientClosedManifold) := by
  rintro (hE | hM)
  · exact not_existsSufficientEuclidean hE
  · exact not_existsSufficientClosedManifold hM

end MO356074Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356074.main) :=
  MO356074Proof.main_disproof
