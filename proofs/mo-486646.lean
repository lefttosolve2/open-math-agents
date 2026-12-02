import OMAStatements.S_mo_486646

open scoped ENNReal

namespace OMA.S_mo_486646_proof

open OMA.S_mo_486646

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-! Basic closure properties of bounded functions and left-invariant means. -/

private lemma isBoundedFun_const {G : Type} (c : ℝ) : IsBoundedFun (fun _ : G => c) :=
  ⟨|c|, fun _ => le_rfl⟩

private lemma isBoundedFun_add {G : Type} {f g : G → ℝ}
    (hf : IsBoundedFun f) (hg : IsBoundedFun g) : IsBoundedFun (f + g) := by
  rcases hf with ⟨Cf, hCf⟩
  rcases hg with ⟨Cg, hCg⟩
  exact ⟨Cf + Cg, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))⟩

private lemma isBoundedFun_neg {G : Type} {f : G → ℝ} (hf : IsBoundedFun f) :
    IsBoundedFun (-f) := by
  rcases hf with ⟨C, hC⟩
  exact ⟨C, fun x => by simpa using hC x⟩

private lemma isBoundedFun_sub {G : Type} {f g : G → ℝ}
    (hf : IsBoundedFun f) (hg : IsBoundedFun g) : IsBoundedFun (f - g) := by
  rw [sub_eq_add_neg]
  exact isBoundedFun_add hf (isBoundedFun_neg hg)

private lemma isBoundedFun_leftShift {G : Type} [Group G] (g : G) {f : G → ℝ}
    (hf : IsBoundedFun f) : IsBoundedFun (leftShift g f) := by
  rcases hf with ⟨C, hC⟩
  exact ⟨C, fun x => hC (g⁻¹ * x)⟩

private lemma isBoundedFun_sum {G : Type} {ι : Type*} (s : Finset ι) {f : ι → G → ℝ}
    (hf : ∀ i ∈ s, IsBoundedFun (f i)) :
    IsBoundedFun (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isBoundedFun_const (G := G) 0
  | @insert a s has ih =>
    have h1 : IsBoundedFun (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : IsBoundedFun (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert has]
    rw [heq]
    exact isBoundedFun_add h1 h2

private lemma mean_const {G : Type} {m : (G → ℝ) → ℝ}
    (hm_smul : ∀ (c : ℝ) f, IsBoundedFun f → m (c • f) = c * m f)
    (hm_one : m (fun _ => 1) = 1) (c : ℝ) :
    m (fun _ => c) = c := by
  have heq : c • (fun _ : G => (1 : ℝ)) = fun _ : G => c := by
    ext x
    simp
  rw [← heq, hm_smul c _ (isBoundedFun_const 1), hm_one, mul_one]

private lemma mean_sub {G : Type} {m : (G → ℝ) → ℝ}
    (hm_add : ∀ f g, IsBoundedFun f → IsBoundedFun g → m (f + g) = m f + m g)
    (hm_smul : ∀ (c : ℝ) f, IsBoundedFun f → m (c • f) = c * m f)
    {f g : G → ℝ} (hf : IsBoundedFun f) (hg : IsBoundedFun g) :
    m (f - g) = m f - m g := by
  have hneg : (-1 : ℝ) • g = -g := by
    ext x
    simp
  have hm_neg : m (-g) = -m g := by
    rw [← hneg, hm_smul (-1) g hg, neg_one_mul]
  rw [sub_eq_add_neg, hm_add f (-g) hf (isBoundedFun_neg hg), hm_neg, sub_eq_add_neg]

private lemma mean_mono {G : Type} {m : (G → ℝ) → ℝ}
    (hm_add : ∀ f g, IsBoundedFun f → IsBoundedFun g → m (f + g) = m f + m g)
    (hm_smul : ∀ (c : ℝ) f, IsBoundedFun f → m (c • f) = c * m f)
    (hm_nonneg : ∀ f, IsBoundedFun f → (∀ x, 0 ≤ f x) → 0 ≤ m f)
    {f g : G → ℝ} (hf : IsBoundedFun f) (hg : IsBoundedFun g)
    (hfg : ∀ x, f x ≤ g x) :
    m f ≤ m g := by
  have h0 : 0 ≤ m (g - f) :=
    hm_nonneg (g - f) (isBoundedFun_sub hg hf) fun x => sub_nonneg.mpr (hfg x)
  rw [mean_sub hm_add hm_smul hg hf] at h0
  linarith

private lemma mean_sum {G : Type} {ι : Type*} {m : (G → ℝ) → ℝ}
    (hm_add : ∀ f g, IsBoundedFun f → IsBoundedFun g → m (f + g) = m f + m g)
    (hm_smul : ∀ (c : ℝ) f, IsBoundedFun f → m (c • f) = c * m f)
    (s : Finset ι) {f : ι → G → ℝ} (hf : ∀ i ∈ s, IsBoundedFun (f i)) :
    m (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero_eq : (0 : ℝ) • (fun _ : G => (1 : ℝ)) = fun _ : G => (0 : ℝ) := by
      ext x
      simp
    have hm0 : m (fun _ : G => (0 : ℝ)) = 0 := by
      rw [← hzero_eq, hm_smul 0 _ (isBoundedFun_const 1), zero_mul]
    simpa using hm0
  | @insert a s has ih =>
    have h1 : IsBoundedFun (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : IsBoundedFun (fun x => ∑ i ∈ s, f i x) :=
      isBoundedFun_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert has]
    rw [heq, hm_add _ _ h1 h2, Finset.sum_insert has,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! Finitely supported functions, left shifts, and embedding into `ℓ¹(G)`. -/

private noncomputable def shiftFinsupp {G : Type} [Group G] (g : G) (φ : G →₀ ℝ) : G →₀ ℝ :=
  Finsupp.equivMapDomain (Equiv.mulLeft g) φ

@[simp]
private lemma shiftFinsupp_apply {G : Type} [Group G] (g : G) (φ : G →₀ ℝ) (x : G) :
    shiftFinsupp g φ x = φ (g⁻¹ * x) :=
  rfl

private lemma shiftFinsupp_single {G : Type} [Group G] (g x : G) (r : ℝ) :
    shiftFinsupp g (Finsupp.single x r) = Finsupp.single (g * x) r := by
  rw [shiftFinsupp, Finsupp.equivMapDomain_single, Equiv.coe_mulLeft]

private noncomputable def toLp1 {G : Type} [DecidableEq G] (φ : G →₀ ℝ) :
    lp (fun _ : G => ℝ) 1 :=
  ∑ x ∈ φ.support, lp.single 1 x (φ x)

@[simp]
private lemma toLp1_apply {G : Type} [DecidableEq G] (φ : G →₀ ℝ) (x : G) :
    toLp1 φ x = φ x := by
  rw [toLp1, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Finset.sum_pi_single]
  by_cases hx : x ∈ φ.support
  · rw [if_pos hx]
  · rw [if_neg hx, Finsupp.notMem_support_iff.mp hx]

private lemma toLp1_add {G : Type} [DecidableEq G] (φ ψ : G →₀ ℝ) :
    toLp1 (φ + ψ) = toLp1 φ + toLp1 ψ := by
  ext x
  simp [toLp1_apply]

private lemma toLp1_sub {G : Type} [DecidableEq G] (φ ψ : G →₀ ℝ) :
    toLp1 (φ - ψ) = toLp1 φ - toLp1 ψ := by
  ext x
  simp [toLp1_apply]

private lemma toLp1_smul {G : Type} [DecidableEq G] (c : ℝ) (φ : G →₀ ℝ) :
    toLp1 (c • φ) = c • toLp1 φ := by
  ext x
  simp [toLp1_apply]

private lemma toLp1_single {G : Type} [DecidableEq G] (x : G) (r : ℝ) :
    toLp1 (Finsupp.single x r) = lp.single 1 x r := by
  ext y
  rw [toLp1_apply, lp.single_apply, Finsupp.single_apply, Pi.single_apply]
  by_cases h : y = x
  · subst h
    simp
  · simp [h, Ne.symm h]

private lemma norm_toLp1 {G : Type} [DecidableEq G] (φ : G →₀ ℝ) :
    ‖toLp1 φ‖ = ∑ x ∈ φ.support, |φ x| := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  have h := lp.norm_sum_single (E := fun _ : G => ℝ) hp (fun x => φ x) φ.support
  simpa [toLp1, Real.norm_eq_abs] using h

private noncomputable def l1ShiftDiff {G : Type} [Group G] [DecidableEq G]
    (g : G) (φ : G →₀ ℝ) : ℝ :=
  ∑ x ∈ (φ - shiftFinsupp g φ).support, |φ x - φ (g⁻¹ * x)|

private lemma l1ShiftDiff_eq_norm_toLp1 {G : Type} [Group G] [DecidableEq G]
    (g : G) (φ : G →₀ ℝ) :
    l1ShiftDiff g φ = ‖toLp1 (φ - shiftFinsupp g φ)‖ := by
  rw [l1ShiftDiff, norm_toLp1]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sub_apply, shiftFinsupp_apply]

private lemma l1ShiftDiff_eq_sum_of_subset {G : Type} [Group G] [DecidableEq G]
    {g : G} {φ : G →₀ ℝ} {s : Finset G}
    (hs : (φ - shiftFinsupp g φ).support ⊆ s) :
    l1ShiftDiff g φ = ∑ x ∈ s, |φ x - φ (g⁻¹ * x)| := by
  rw [l1ShiftDiff]
  refine Finset.sum_subset hs fun x _ hx => ?_
  have hx0 : (φ - shiftFinsupp g φ) x = 0 := Finsupp.notMem_support_iff.mp hx
  rw [Finsupp.sub_apply, shiftFinsupp_apply] at hx0
  rw [hx0, abs_zero]

private lemma support_sub_shiftFinsupp_subset {G : Type} [Group G] [DecidableEq G]
    (g : G) (φ : G →₀ ℝ) :
    (φ - shiftFinsupp g φ).support ⊆ φ.support ∪ φ.support.image (g * ·) := by
  intro x hx
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, shiftFinsupp_apply] at hx
  rw [Finset.mem_union, Finset.mem_image]
  by_cases h1 : φ x ≠ 0
  · exact Or.inl (Finsupp.mem_support_iff.mpr h1)
  · push_neg at h1
    refine Or.inr ⟨g⁻¹ * x, ?_, by simp⟩
    rw [Finsupp.mem_support_iff]
    intro h2
    exact hx (by rw [h1, h2, sub_self])

private def IsProbFinsupp {G : Type} (φ : G →₀ ℝ) : Prop :=
  (∀ x : G, 0 ≤ φ x) ∧ ∑ x ∈ φ.support, φ x = 1

/-! Step 1: Reiter condition via Hahn-Banach separation in `S → ℓ¹(G)`. -/

lemma exists_small_l1_shift {G : Type} [Group G] [DecidableEq G]
    (m : (G → ℝ) → ℝ)
    (hm_add : ∀ f g, IsBoundedFun f → IsBoundedFun g → m (f + g) = m f + m g)
    (hm_smul : ∀ (c : ℝ) f, IsBoundedFun f → m (c • f) = c * m f)
    (hm_nonneg : ∀ f, IsBoundedFun f → (∀ x, 0 ≤ f x) → 0 ≤ m f)
    (hm_one : m (fun _ => 1) = 1)
    (hm_inv : ∀ (g : G) f, IsBoundedFun f → m (leftShift g f) = m f)
    (S : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : G →₀ ℝ, (∀ x : G, 0 ≤ φ x) ∧
      (∑ g ∈ S, l1ShiftDiff g φ) < ε * ∑ x ∈ φ.support, φ x := by
  let E := ↥S → lp (fun _ : G => ℝ) 1
  let C : Set E :=
    { y : E | ∃ φ : G →₀ ℝ, IsProbFinsupp φ ∧
        ∀ g : ↥S, y g = toLp1 (φ - shiftFinsupp g.1 φ) }
  have hC : Convex ℝ C := by
    rintro y₁ ⟨φ₁, hφ₁, hy₁⟩ y₂ ⟨φ₂, hφ₂, hy₂⟩ a b ha hb hab
    refine ⟨a • φ₁ + b • φ₂, ?_, ?_⟩
    · refine ⟨fun x => ?_, ?_⟩
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hφ₁.1 x)) (mul_nonneg hb (hφ₂.1 x))
      · let U : Finset G := φ₁.support ∪ φ₂.support
        have hU : (a • φ₁ + b • φ₂).support ⊆ U := by
          intro x hx
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
            Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hx
          rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
          by_contra hnot
          push_neg at hnot
          exact hx (by rw [hnot.1, hnot.2, mul_zero, mul_zero, add_zero])
        have hsum_U : ∀ ψ : G →₀ ℝ, ψ.support ⊆ U → ∑ x ∈ ψ.support, ψ x = ∑ x ∈ U, ψ x :=
          fun ψ hsub => Finset.sum_subset hsub fun x _ hx => Finsupp.notMem_support_iff.mp hx
        rw [hsum_U _ hU]
        calc
          ∑ x ∈ U, (a • φ₁ + b • φ₂) x
              = ∑ x ∈ U, (a * φ₁ x + b * φ₂ x) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                simp [smul_eq_mul]
          _ = a * (∑ x ∈ U, φ₁ x) + b * (∑ x ∈ U, φ₂ x) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = a * (∑ x ∈ φ₁.support, φ₁ x) + b * (∑ x ∈ φ₂.support, φ₂ x) := by
                rw [hsum_U φ₁ Finset.subset_union_left, hsum_U φ₂ Finset.subset_union_right]
          _ = 1 := by
                rw [hφ₁.2, hφ₂.2, mul_one, mul_one, hab]
    · intro g
      have hlin :
          a • (φ₁ - shiftFinsupp g.1 φ₁) + b • (φ₂ - shiftFinsupp g.1 φ₂) =
            (a • φ₁ + b • φ₂) - shiftFinsupp g.1 (a • φ₁ + b • φ₂) := by
        ext x
        simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
          shiftFinsupp_apply, smul_eq_mul]
        ring
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hy₁ g, hy₂ g,
        ← toLp1_smul, ← toLp1_smul, ← toLp1_add, hlin]
  have h0_mem : (0 : E) ∈ closure C := by
    by_contra h0
    obtain ⟨L, u, hLu0, hLC⟩ :=
      geometric_hahn_banach_point_closed hC.closure isClosed_closure h0
    have hu_pos : 0 < u := by simpa using hLu0
    let h : ↥S → G → ℝ := fun g x =>
      L (Pi.single (M := fun _ : ↥S => lp (fun _ : G => ℝ) 1) g (lp.single 1 x (1 : ℝ)))
    have hbound : ∀ g : ↥S, IsBoundedFun (h g) := by
      intro g
      refine ⟨‖(L : E →L[ℝ] ℝ)‖, fun x => ?_⟩
      have h1 := (L : E →L[ℝ] ℝ).le_opNorm
        (Pi.single (M := fun _ : ↥S => lp (fun _ : G => ℝ) 1) g (lp.single 1 x (1 : ℝ)))
      rw [Real.norm_eq_abs, Pi.norm_single, lp.norm_single zero_lt_one, norm_one, mul_one] at h1
      exact h1
    let F_fun : G → ℝ := fun x => ∑ g : ↥S, (h g x - h g (g.1 * x))
    have hF_ge : ∀ x₀ : G, u ≤ F_fun x₀ := by
      intro x₀
      let y₀ : E := fun g =>
        toLp1 (Finsupp.single x₀ (1 : ℝ) - shiftFinsupp g.1 (Finsupp.single x₀ (1 : ℝ)))
      have hy₀_mem : y₀ ∈ C := by
        refine ⟨Finsupp.single x₀ (1 : ℝ), ?_, fun _ => rfl⟩
        refine ⟨fun x => ?_, ?_⟩
        · rw [Finsupp.single_apply]
          split_ifs <;> linarith
        · rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same]
      have hLy₀_gt : u < L y₀ := hLC y₀ (subset_closure hy₀_mem)
      have hLy₀_eq : L y₀ = F_fun x₀ := by
        have hdecomp : y₀ =
            ∑ g : ↥S, Pi.single (M := fun _ : ↥S => lp (fun _ : G => ℝ) 1) g (y₀ g) :=
          (Finset.univ_sum_single y₀).symm
        conv_lhs => rw [hdecomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        have hyg : y₀ g = lp.single 1 x₀ (1 : ℝ) - lp.single 1 (g.1 * x₀) (1 : ℝ) := by
          change toLp1 (Finsupp.single x₀ (1 : ℝ) -
            shiftFinsupp g.1 (Finsupp.single x₀ (1 : ℝ))) = _
          rw [toLp1_sub, shiftFinsupp_single, toLp1_single, toLp1_single]
        rw [hyg, Pi.single_sub, map_sub]
      linarith
    have hterm_bdd : ∀ g ∈ (Finset.univ : Finset ↥S),
        IsBoundedFun (fun x => h g x - h g (g.1 * x)) := by
      intro g _
      have hshift_eq : (fun x => h g (g.1 * x)) = leftShift g.1⁻¹ (h g) := by
        ext x
        simp [leftShift]
      have hshift_bdd : IsBoundedFun (fun x => h g (g.1 * x)) := by
        rw [hshift_eq]
        exact isBoundedFun_leftShift g.1⁻¹ (hbound g)
      exact isBoundedFun_sub (hbound g) hshift_bdd
    have hF_bdd : IsBoundedFun F_fun := isBoundedFun_sum Finset.univ hterm_bdd
    have hmF_zero : m F_fun = 0 := by
      rw [show F_fun = fun x => ∑ g ∈ (Finset.univ : Finset ↥S), (h g x - h g (g.1 * x)) from rfl,
        mean_sum hm_add hm_smul Finset.univ hterm_bdd]
      refine Finset.sum_eq_zero fun g _ => ?_
      have hshift_eq : (fun x => h g (g.1 * x)) = leftShift g.1⁻¹ (h g) := by
        ext x
        simp [leftShift]
      have hshift_bdd : IsBoundedFun (fun x => h g (g.1 * x)) := by
        rw [hshift_eq]
        exact isBoundedFun_leftShift g.1⁻¹ (hbound g)
      change m (h g - fun x => h g (g.1 * x)) = 0
      rw [mean_sub hm_add hm_smul (hbound g) hshift_bdd, hshift_eq, hm_inv g.1⁻¹ (h g) (hbound g),
        sub_self]
    have hu_le : u ≤ m F_fun := by
      rw [← mean_const hm_smul hm_one u]
      exact mean_mono hm_add hm_smul hm_nonneg (isBoundedFun_const u) hF_bdd hF_ge
    linarith
  let δ : ℝ := ε / ((S.card : ℝ) + 1)
  have hdenom_pos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := div_pos hε hdenom_pos
  obtain ⟨y, hyC, hdist⟩ := Metric.mem_closure_iff.mp h0_mem δ hδ_pos
  rw [dist_zero_left] at hdist
  rcases hyC with ⟨φ, hφ, hyφ⟩
  refine ⟨φ, hφ.1, ?_⟩
  have hsum_le : ∑ g ∈ S, l1ShiftDiff g φ ≤ (S.card : ℝ) * δ := by
    calc
      ∑ g ∈ S, l1ShiftDiff g φ
          ≤ ∑ _g ∈ S, δ := by
            refine Finset.sum_le_sum fun g hg => ?_
            rw [l1ShiftDiff_eq_norm_toLp1, ← hyφ ⟨g, hg⟩]
            exact (norm_le_pi_norm y ⟨g, hg⟩).trans hdist.le
      _ = (S.card : ℝ) * δ := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_lt : (S.card : ℝ) * δ < ε := by
    have hmul : δ * ((S.card : ℝ) + 1) = ε := div_mul_cancel₀ ε hdenom_pos.ne'
    have h1 : (S.card : ℝ) * δ * ((S.card : ℝ) + 1) < ε * ((S.card : ℝ) + 1) := by
      calc
        (S.card : ℝ) * δ * ((S.card : ℝ) + 1)
            = (S.card : ℝ) * (δ * ((S.card : ℝ) + 1)) := by ring
        _ = (S.card : ℝ) * ε := by rw [hmul]
        _ < ε * ((S.card : ℝ) + 1) := by
            rw [mul_add, mul_one, mul_comm (S.card : ℝ) ε]
            linarith
    exact lt_of_mul_lt_mul_right h1 hdenom_pos.le
  rw [hφ.2, mul_one]
  exact lt_of_le_of_lt hsum_le hcard_lt

/-! Step 2: Discrete Namioka layer-cake argument via strong induction on support cardinality. -/

private lemma abs_ind_sub_shift_eq_ind_symmDiff {G : Type} [Group G] [DecidableEq G]
    (g : G) (F : Finset G) (x : G) :
    |(if x ∈ F then (1 : ℝ) else 0) - (if g⁻¹ * x ∈ F then 1 else 0)| =
      if x ∈ symmDiff F (F.image (g * ·)) then 1 else 0 := by
  have hmem : g⁻¹ * x ∈ F ↔ x ∈ F.image (g * ·) := by
    rw [Finset.mem_image]
    constructor
    · intro h
      exact ⟨g⁻¹ * x, h, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  by_cases hx1 : x ∈ F <;> by_cases hx2 : g⁻¹ * x ∈ F <;>
    simp [Finset.mem_symmDiff, ← hmem, hx1, hx2]

private lemma sum_abs_ind_sub_shift_eq_card_symmDiff {G : Type} [Group G] [DecidableEq G]
    (g : G) (F : Finset G) :
    ∑ x ∈ F ∪ F.image (g * ·),
      |(if x ∈ F then (1 : ℝ) else 0) - (if g⁻¹ * x ∈ F then 1 else 0)| =
      ((symmDiff F (F.image (g * ·))).card : ℝ) := by
  simp_rw [abs_ind_sub_shift_eq_ind_symmDiff]
  rw [← Finset.sum_subset Finset.symmDiff_subset_union (fun x _ hx => if_neg hx)]
  rw [Finset.sum_congr rfl (fun x hx => if_pos hx), Finset.sum_const, nsmul_eq_mul, mul_one]

lemma folner_of_small_l1_shift {G : Type} [Group G] [DecidableEq G]
    (S : Finset G) (ε : ℝ) :
    ∀ (n : ℕ) (φ : G →₀ ℝ),
      φ.support.card = n →
      (∀ x : G, 0 ≤ φ x) →
      (∑ g ∈ S, l1ShiftDiff g φ) < ε * ∑ x ∈ φ.support, φ x →
      ∃ F : Finset G, F.Nonempty ∧
        ∀ g ∈ S, ((symmDiff F (F.image (g * ·))).card : ℝ) < ε * (F.card : ℝ) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro φ hcard hnonneg hlt
    rcases φ.support.eq_empty_or_nonempty with hemp | hne
    · exfalso
      have hφ0 : φ = 0 := Finsupp.support_eq_empty.mp hemp
      subst hφ0
      have hsum0 : ∑ g ∈ S, l1ShiftDiff g (0 : G →₀ ℝ) = 0 := by
        refine Finset.sum_eq_zero fun g _ => ?_
        unfold l1ShiftDiff
        exact Finset.sum_eq_zero fun x _ => by simp
      rw [hsum0, Finsupp.support_zero, Finset.sum_empty, mul_zero] at hlt
      exact lt_irrefl (0 : ℝ) hlt
    · let F : Finset G := φ.support
      let mval : ℝ := F.inf' hne φ
      have hmval_pos : 0 < mval := by
        rw [Finset.lt_inf'_iff hne]
        intro x hx
        exact lt_of_le_of_ne (hnonneg x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
      have hmval_le : ∀ x ∈ F, mval ≤ φ x := (Finset.le_inf'_iff hne φ).mp le_rfl
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_inf' hne φ
      let ψ : G →₀ ℝ :=
        Finsupp.onFinset F (fun x => if x ∈ F then φ x - mval else 0) (fun x hx => by
          by_contra hnot
          exact hx (if_neg hnot))
      have hψ_apply : ∀ x : G, ψ x = if x ∈ F then φ x - mval else 0 := fun _ =>
        Finsupp.onFinset_apply
      have hψ_nonneg : ∀ x : G, 0 ≤ ψ x := by
        intro x
        rw [hψ_apply]
        split_ifs with hx
        · linarith [hmval_le x hx]
        · exact le_rfl
      have hψ_supp_sub : ψ.support ⊆ F := Finsupp.support_onFinset_subset
      have hx₀_notMem : x₀ ∉ ψ.support := by
        rw [Finsupp.notMem_support_iff, hψ_apply, if_pos hx₀, ← hx₀_eq, sub_self]
      have hψ_sub_erase : ψ.support ⊆ F.erase x₀ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hx₀_notMem (h ▸ hx), hψ_supp_sub hx⟩
      have hψ_card_lt : ψ.support.card < n := by
        rw [← hcard]
        exact (Finset.card_le_card hψ_sub_erase).trans_lt (Finset.card_erase_lt_of_mem hx₀)
      have hsum_mass :
          ∑ x ∈ φ.support, φ x = (∑ x ∈ ψ.support, ψ x) + mval * (F.card : ℝ) := by
        have h1 : ∑ x ∈ F, φ x = ∑ x ∈ F, (ψ x + mval) :=
          Finset.sum_congr rfl fun x hx => by
            rw [hψ_apply, if_pos hx]
            ring
        rw [show φ.support = F from rfl, h1, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_comm (F.card : ℝ) mval]
        congr 1
        exact (Finset.sum_subset hψ_supp_sub fun x _ hx => Finsupp.notMem_support_iff.mp hx).symm
      have habs_decomp : ∀ x y : G,
          |φ x - φ y| =
            |ψ x - ψ y| + mval * |(if x ∈ F then (1 : ℝ) else 0) - (if y ∈ F then 1 else 0)| := by
        intro x y
        by_cases hx : x ∈ F <;> by_cases hy : y ∈ F
        · simp only [hψ_apply, if_pos hx, if_pos hy, sub_self, abs_zero, mul_zero, add_zero]
          congr 1
          ring
        · have hφy : φ y = 0 := Finsupp.notMem_support_iff.mp hy
          have hφx_ge : mval ≤ φ x := hmval_le x hx
          simp only [hψ_apply, if_pos hx, if_neg hy, hφy, sub_zero, abs_one, mul_one]
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          ring
        · have hφx : φ x = 0 := Finsupp.notMem_support_iff.mp hx
          have hφy_ge : mval ≤ φ y := hmval_le y hy
          simp only [hψ_apply, if_neg hx, if_pos hy, hφx, zero_sub, abs_neg, abs_one, mul_one]
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          ring
        · have hφx : φ x = 0 := Finsupp.notMem_support_iff.mp hx
          have hφy : φ y = 0 := Finsupp.notMem_support_iff.mp hy
          simp [hψ_apply, hx, hy, hφx, hφy]
      have hl1_decomp : ∀ g : G,
          l1ShiftDiff g φ =
            l1ShiftDiff g ψ + mval * ((symmDiff F (F.image (g * ·))).card : ℝ) := by
        intro g
        set T : Finset G := F ∪ F.image (g * ·)
        have hφ_sub : (φ - shiftFinsupp g φ).support ⊆ T :=
          support_sub_shiftFinsupp_subset g φ
        have hψ_sub : (ψ - shiftFinsupp g ψ).support ⊆ T :=
          (support_sub_shiftFinsupp_subset g ψ).trans
            (Finset.union_subset_union hψ_supp_sub (Finset.image_subset_image hψ_supp_sub))
        rw [l1ShiftDiff_eq_sum_of_subset hφ_sub, l1ShiftDiff_eq_sum_of_subset hψ_sub]
        calc
          ∑ x ∈ T, |φ x - φ (g⁻¹ * x)|
              = ∑ x ∈ T,
                  (|ψ x - ψ (g⁻¹ * x)| +
                    mval * |(if x ∈ F then (1 : ℝ) else 0) - (if g⁻¹ * x ∈ F then 1 else 0)|) :=
                Finset.sum_congr rfl fun x _ => habs_decomp x (g⁻¹ * x)
          _ = (∑ x ∈ T, |ψ x - ψ (g⁻¹ * x)|) +
                mval * ∑ x ∈ T,
                  |(if x ∈ F then (1 : ℝ) else 0) - (if g⁻¹ * x ∈ F then 1 else 0)| := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (∑ x ∈ T, |ψ x - ψ (g⁻¹ * x)|) +
                mval * ((symmDiff F (F.image (g * ·))).card : ℝ) := by
                rw [sum_abs_ind_sub_shift_eq_card_symmDiff g F]
      have hS_decomp :
          ∑ g ∈ S, l1ShiftDiff g φ =
            (∑ g ∈ S, l1ShiftDiff g ψ) +
              mval * ∑ g ∈ S, ((symmDiff F (F.image (g * ·))).card : ℝ) := by
        calc
          ∑ g ∈ S, l1ShiftDiff g φ
              = ∑ g ∈ S, (l1ShiftDiff g ψ + mval * ((symmDiff F (F.image (g * ·))).card : ℝ)) :=
                Finset.sum_congr rfl fun g _ => hl1_decomp g
          _ = (∑ g ∈ S, l1ShiftDiff g ψ) +
                mval * ∑ g ∈ S, ((symmDiff F (F.image (g * ·))).card : ℝ) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      by_cases hF_good :
          ∑ g ∈ S, ((symmDiff F (F.image (g * ·))).card : ℝ) < ε * (F.card : ℝ)
      · refine ⟨F, hne, fun g hg => ?_⟩
        have hterm_le : ((symmDiff F (F.image (g * ·))).card : ℝ) ≤
            ∑ g' ∈ S, ((symmDiff F (F.image (g' * ·))).card : ℝ) :=
          Finset.single_le_sum (f := fun g' => ((symmDiff F (F.image (g' * ·))).card : ℝ))
            (fun g' _ => Nat.cast_nonneg _) hg
        exact lt_of_le_of_lt hterm_le hF_good
      · push_neg at hF_good
        have hmval_le_prod :
            mval * (ε * (F.card : ℝ)) ≤
              mval * ∑ g ∈ S, ((symmDiff F (F.image (g * ·))).card : ℝ) :=
          mul_le_mul_of_nonneg_left hF_good hmval_pos.le
        have hrhs_eq :
            ε * ((∑ x ∈ ψ.support, ψ x) + mval * (F.card : ℝ)) =
              ε * (∑ x ∈ ψ.support, ψ x) + mval * (ε * (F.card : ℝ)) := by
          ring
        have hψ_lt : ∑ g ∈ S, l1ShiftDiff g ψ < ε * ∑ x ∈ ψ.support, ψ x := by
          rw [hS_decomp, hsum_mass, hrhs_eq] at hlt
          linarith
        exact ih ψ.support.card hψ_card_lt ψ rfl hψ_nonneg hψ_lt

end OMA.S_mo_486646_proof

theorem OMA.solution : type_of% @OMA.S_mo_486646.main := by
  intro G _ _ ⟨m, hm_add, hm_smul, hm_nonneg, hm_one, hm_inv⟩ S ε hε
  obtain ⟨φ, hφ_nonneg, hφ_lt⟩ :=
    OMA.S_mo_486646_proof.exists_small_l1_shift m hm_add hm_smul hm_nonneg hm_one hm_inv S hε
  exact OMA.S_mo_486646_proof.folner_of_small_l1_shift S ε φ.support.card φ rfl hφ_nonneg hφ_lt
