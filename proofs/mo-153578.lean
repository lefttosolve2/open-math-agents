import OMAStatements.S_mo_153578

open UniformSpace

namespace OMA.S_mo_153578
variable {G : Type*} [Group G]

lemma adjoint_single (g : G) (z : ℂ) :
    adjoint (MonoidAlgebra.single g z) = MonoidAlgebra.single g⁻¹ (star z) := by
  unfold adjoint
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

lemma adjoint_add (a b : MonoidAlgebra ℂ G) : adjoint (a + b) = adjoint a + adjoint b := by
  unfold adjoint
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro g; simp
  · intro g z w; simp [MonoidAlgebra.single_add]

lemma adjoint_zero : adjoint (0 : MonoidAlgebra ℂ G) = 0 := by
  unfold adjoint; simp

lemma adjoint_smul (z : ℂ) (a : MonoidAlgebra ℂ G) : adjoint (z • a) = star z • adjoint a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [adjoint_zero]
  | add a b ha hb => rw [smul_add, adjoint_add, adjoint_add, ha, hb, smul_add]
  | single g w => rw [MonoidAlgebra.smul_single', adjoint_single, adjoint_single,
      MonoidAlgebra.smul_single', star_mul, mul_comm]

lemma adjoint_adjoint (a : MonoidAlgebra ℂ G) : adjoint (adjoint a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [adjoint_zero]
  | add a b ha hb => rw [adjoint_add, adjoint_add, ha, hb]
  | single g w => rw [adjoint_single, adjoint_single]; simp

lemma adjoint_mul (a b : MonoidAlgebra ℂ G) : adjoint (a * b) = adjoint b * adjoint a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [adjoint_zero]
  | add a a' ha ha' => rw [add_mul, adjoint_add, adjoint_add, ha, ha', mul_add]
  | single g w =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp [adjoint_zero]
    | add b b' hb hb' => rw [mul_add, adjoint_add, adjoint_add, hb, hb', add_mul]
    | single h v =>
      rw [MonoidAlgebra.single_mul_single, adjoint_single, adjoint_single, adjoint_single,
        MonoidAlgebra.single_mul_single, mul_inv_rev, star_mul]

lemma adjoint_one : adjoint (1 : MonoidAlgebra ℂ G) = 1 := by
  rw [MonoidAlgebra.one_def, adjoint_single]; simp


lemma scalar_bound (t : ℝ) (ht : 1/2 ≤ t) : |1 - (Real.sqrt t)⁻¹| ≤ |t - 1| := by
  set s := Real.sqrt t with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hss : s * s = t := Real.mul_self_sqrt (by linarith)
  have h1 : 1 ≤ s * (s + 1) := by nlinarith
  rw [show 1 - s⁻¹ = (s - 1) / s by field_simp, abs_div, abs_of_pos hs,
    show t - 1 = (s - 1) * (s + 1) by rw [← hss]; ring, abs_mul, abs_of_pos (by linarith : 0 < s + 1),
    div_le_iff₀ hs]
  nlinarith [abs_nonneg (s - 1)]

lemma polar_approx {A : Type*} [CStarAlgebra A] (x : A) (η : ℝ) (hη : η ≤ 1/2)
    (h1 : ‖star x * x - 1‖ < η) (h2 : ‖x * star x - 1‖ < η) :
    ∃ u ∈ unitary A, ‖x - u‖ ≤ 2 * η := by
  set a := star x * x with ha_def
  have ha : IsSelfAdjoint a := IsSelfAdjoint.star_mul_self x
  have hcs : cfc (fun t : ℝ => t - 1) a = a - 1 := by
    rw [cfc_sub (fun t : ℝ => t) (fun _ => (1:ℝ)) a, cfc_id' ℝ a, cfc_const_one ℝ a]
  have hspec : ∀ t ∈ spectrum ℝ a, |t - 1| ≤ η := by
    intro t ht
    have := norm_apply_le_norm_cfc (fun t : ℝ => t - 1) a ht
    rw [hcs] at this
    simp only [Real.norm_eq_abs] at this
    linarith
  have hpos : ∀ t ∈ spectrum ℝ a, 1/2 ≤ t := by
    intro t ht; have := hspec t ht; rw [abs_le] at this; linarith
  set f : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹ with hf_def
  have hfc : ContinuousOn f (spectrum ℝ a) := by
    apply ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn
    intro t ht; exact (Real.sqrt_pos.2 (by linarith [hpos t ht])).ne'
  have hidc : ContinuousOn (fun t : ℝ => t) (spectrum ℝ a) := continuousOn_id
  set b := cfc f a with hb_def
  have hbsa : IsSelfAdjoint b := cfc_predicate f a
  have hff : ∀ t ∈ spectrum ℝ a, f t * f t * t = 1 := by
    intro t ht
    have h0 : 0 < Real.sqrt t := Real.sqrt_pos.2 (by linarith [hpos t ht])
    have := Real.mul_self_sqrt (by linarith [hpos t ht] : (0:ℝ) ≤ t)
    simp only [hf_def]
    field_simp
    linarith
  have key1 : b * b * a = 1 := by
    have e : cfc (fun t => f t * f t * t) a = b * b * a := by
      rw [cfc_mul (fun t => f t * f t) (fun t => t) a (hfc.mul hfc) hidc,
        cfc_mul f f a hfc hfc, cfc_id' ℝ a]
    rw [← e, cfc_congr (g := fun _ => (1:ℝ)) (fun t ht => hff t ht), cfc_const_one ℝ a]
  have hc : a * b = b * a := by
    have := cfc_commute_cfc (fun t : ℝ => t) f a
    rwa [cfc_id' ℝ a] at this
  have key2 : b * a * b = 1 := by rw [mul_assoc, hc, ← mul_assoc, key1]
  have hsb : star b = b := hbsa
  set u := x * b with hu_def
  have hxsx : IsUnit (x * star x) := by
    have := isUnit_one_sub_of_norm_lt_one (x := 1 - x * star x)
      (by rw [← norm_neg]; simp only [neg_sub]; linarith)
    simpa using this
  obtain ⟨w, hw⟩ : ∃ w, x * star x * w = 1 := hxsx.exists_right_inv
  have hy : b * b * star x * x = 1 := by rw [mul_assoc (b*b), ← ha_def, key1]
  have hxy : x * (b * b * star x) = 1 := by
    have hz : x * (star x * w) = 1 := by rw [← mul_assoc, hw]
    have : b * b * star x = star x * w := by
      calc b * b * star x = b * b * star x * (x * (star x * w)) := by rw [hz, mul_one]
        _ = (b * b * star x * x) * (star x * w) := by noncomm_ring
        _ = star x * w := by rw [hy, one_mul]
    rw [this, hz]
  refine ⟨u, ?_, ?_⟩
  · rw [Unitary.mem_iff]
    constructor
    · rw [hu_def, star_mul, hsb]
      calc b * star x * (x * b) = b * a * b := by rw [ha_def]; noncomm_ring
        _ = 1 := key2
    · rw [hu_def, star_mul, hsb]
      calc x * b * (b * star x) = x * (b * b * star x) := by noncomm_ring
        _ = 1 := hxy
  · have hnb : ‖1 - b‖ ≤ η := by
      have e : cfc (fun t => 1 - f t) a = 1 - b := by
        rw [cfc_sub (fun _ => (1:ℝ)) f a, cfc_const_one ℝ a]
      rw [← e]
      apply norm_cfc_le (by linarith [h1, norm_nonneg (star x * x - 1)])
      intro t ht
      rw [Real.norm_eq_abs]
      exact (scalar_bound t (hpos t ht)).trans (hspec t ht)
    have hn1 : ‖(1:A)‖ ≤ 1 := by
      have : ‖(1:A)‖ * ‖(1:A)‖ = ‖(1:A)‖ := by
        rw [← CStarRing.norm_star_mul_self, star_one, one_mul]
      nlinarith [norm_nonneg (1:A)]
    have hx : ‖x‖ ≤ 2 := by
      have e : ‖x‖ * ‖x‖ = ‖star x * x‖ := CStarRing.norm_star_mul_self.symm
      have : ‖star x * x‖ ≤ ‖star x * x - 1‖ + ‖(1:A)‖ := by
        calc ‖star x * x‖ = ‖(star x * x - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      nlinarith [norm_nonneg x]
    calc ‖x - u‖ = ‖x * (1 - b)‖ := by rw [hu_def, mul_sub, mul_one]
      _ ≤ ‖x‖ * ‖1 - b‖ := norm_mul_le _ _
      _ ≤ 2 * η := by
        apply mul_le_mul hx hnb (norm_nonneg _) (by norm_num)

lemma unitary_isClosed {A : Type*} [CStarAlgebra A] : IsClosed (unitary A : Set A) := by
  have : (unitary A : Set A) = {x | star x * x = 1} ∩ {x | x * star x = 1} := by
    ext x; simp [Unitary.mem_iff]
  rw [this]
  exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)

theorem forward {G : Type*} [Group G] [TopologicalSpace G] (A : Type*) [CStarAlgebra A]
    (e : G ≃ₜ* unitary A) : admitsUnitarySeminorm (G := G) := by
  let F : G →* A :=
    { toFun := fun g => ((e g : unitary A) : A)
      map_one' := by simp
      map_mul' := by intro x y; simp }
  have hF : ∀ g, F g = ((e g : unitary A) : A) := fun g => rfl
  let φ := MonoidAlgebra.lift ℂ A G F
  have hsym : ∀ g, φ (symbol g) = F g := by
    intro g; simp [φ, symbol, MonoidAlgebra.lift_single]
  have hadj : ∀ a, φ (adjoint a) = star (φ a) := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [adjoint_zero]
    | add a b ha hb => rw [adjoint_add, map_add, map_add, ha, hb, star_add]
    | single g z =>
      rw [adjoint_single]
      simp only [φ, MonoidAlgebra.lift_single, star_smul, hF, map_inv]
      rw [← Unitary.star_eq_inv, Unitary.coe_star]
  let p : RingSeminorm (MonoidAlgebra ℂ G) :=
    { toFun := fun a => ‖φ a‖
      map_zero' := by simp
      add_le' := fun a b => by simp only [map_add]; exact norm_add_le _ _
      neg' := fun a => by simp
      mul_le' := fun a b => by simp only [map_mul]; exact norm_mul_le _ _ }
  have hp : ∀ a, p a = ‖φ a‖ := fun a => rfl
  have hd : ∀ g h, symbolDist p g h = ‖F g - F h‖ := by
    intro g h; simp only [symbolDist, hp, map_sub, hsym]
  have heF : ∀ x : unitary A, F (e.symm x) = x := by intro x; simp [hF]
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z a; simp [hp, norm_smul]
  · intro a; simp [hp, hadj]
  · intro a; rw [hp, hp, map_mul, hadj, CStarRing.norm_star_mul_self, sq]
  · intro g h hgh
    rw [hd, norm_eq_zero, sub_eq_zero, hF, hF] at hgh
    exact e.injective (Subtype.ext hgh)
  · intro s hs
    have hc : CauchySeq (fun n => F (s n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hs ε hε
      exact ⟨N, fun m hm n hn => by rw [dist_eq_norm, ← hd]; exact hN m hm n hn⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hmem : L ∈ unitary A :=
      unitary_isClosed.mem_of_tendsto hL (Filter.Eventually.of_forall fun n => (e (s n)).2)
    refine ⟨e.symm ⟨L, hmem⟩, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hL ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [hd, heF]
    have := hN n hn
    rwa [dist_eq_norm] at this
  · intro ε hε
    refine ⟨min (1/2) (ε/3), by positivity, fun a h1 h2 => ?_⟩
    have h1' : ‖star (φ a) * φ a - 1‖ < min (1/2) (ε/3) := by
      rwa [hp, map_sub, map_mul, hadj, map_one] at h1
    have h2' : ‖φ a * star (φ a) - 1‖ < min (1/2) (ε/3) := by
      rwa [hp, map_sub, map_mul, hadj, map_one] at h2
    obtain ⟨u, hu, hau⟩ := polar_approx (φ a) _ (min_le_left _ _) h1' h2'
    refine ⟨e.symm ⟨u, hu⟩, ?_⟩
    rw [hp, map_sub, hsym, heF]
    have := min_le_right (1/2 : ℝ) (ε/3)
    simp only at hau ⊢
    linarith
  · intro S
    rw [← e.symm.toHomeomorph.isOpen_preimage, Metric.isOpen_iff]
    constructor
    · intro H g hg
      have hx : e g ∈ e.symm.toHomeomorph ⁻¹' S := by
        show e.symm.toHomeomorph (e g) ∈ S
        convert hg using 1; exact e.symm_apply_apply g
      obtain ⟨ε, hε, hball⟩ := H _ hx
      refine ⟨ε, hε, fun h hh => ?_⟩
      have hmem : e h ∈ Metric.ball (e g) ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
        rwa [hd] at hh
      have := hball hmem
      have h' : e.symm.toHomeomorph (e h) ∈ S := this
      convert h' using 1; exact (e.symm_apply_apply h).symm
    · intro H x hx
      have hg : e.symm x ∈ S := hx
      obtain ⟨ε, hε, hball⟩ := H _ hg
      refine ⟨ε, hε, fun y hy => ?_⟩
      have := hball (e.symm y) (by
        rw [hd, heF, heF, norm_sub_rev, ← dist_eq_norm, ← Subtype.dist_eq]
        exact hy)
      exact this

section Conv

variable (p : RingSeminorm (MonoidAlgebra ℂ G))

def Good : Prop :=
  (∀ (z : ℂ) a, p (z • a) = ‖z‖ * p a) ∧ (∀ a, p (adjoint a) = p a) ∧
    (∀ a, p (adjoint a * a) = (p a) ^ 2)

abbrev W (_p : RingSeminorm (MonoidAlgebra ℂ G)) : Type _ := MonoidAlgebra ℂ G

noncomputable instance instSRW : SeminormedRing (W p) :=
  @RingSeminorm.toSeminormedRing (MonoidAlgebra ℂ G) _ p

lemma W_norm (a : W p) : ‖a‖ = p a := rfl

variable [hG : Fact (Good p)]

noncomputable instance : NormedSpace ℂ (W p) :=
  { Algebra.toModule with
    norm_smul_le := fun z a => by rw [W_norm, W_norm]; exact (hG.out.1 z a).le }

noncomputable def adjW : W p →+ W p where
  toFun := fun a => (adjoint (a : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G)
  map_zero' := adjoint_zero
  map_add' := adjoint_add

lemma adjW_norm (a : W p) : ‖adjW p a‖ = ‖a‖ := hG.out.2.1 a

lemma adjW_uc : UniformContinuous (adjW p) :=
  AddMonoidHomClass.uniformContinuous_of_bound (adjW p) 1 (fun x => by rw [adjW_norm, one_mul])


omit hG in
lemma cmap : Continuous (Completion.map (⇑(adjW p))) := Completion.continuous_map

abbrev B (p : RingSeminorm (MonoidAlgebra ℂ G)) := Completion (W p)

noncomputable instance : NormedAlgebra ℂ (B p) where
  norm_smul_le := norm_smul_le

noncomputable instance : StarRing (B p) where
  star := Completion.map (adjW p)
  star_involutive x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq ((cmap p).comp (cmap p)) continuous_id
    | ih a =>
      simp only [Completion.map_coe (adjW_uc p)]
      congr 1
      exact adjoint_adjoint a
  star_mul x y := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq ((cmap p).comp (continuous_id.mul continuous_const))
                  ((continuous_const).mul (cmap p))
    | ih a =>
      induction y using Completion.induction_on with
      | hp => exact isClosed_eq ((cmap p).comp (continuous_const.mul continuous_id))
                  ((cmap p).mul continuous_const)
      | ih b =>
        rw [← Completion.coe_mul (α := W p)]
        simp only [Completion.map_coe (adjW_uc p)]
        rw [← Completion.coe_mul (α := W p)]
        congr 1
        exact adjoint_mul a b
  star_add x y := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq ((cmap p).comp (continuous_id.add continuous_const))
                  ((cmap p).add continuous_const)
    | ih a =>
      induction y using Completion.induction_on with
      | hp => exact isClosed_eq ((cmap p).comp (continuous_const.add continuous_id))
                  (continuous_const.add (cmap p))
      | ih b =>
        rw [← Completion.coe_add (α := W p)]
        simp only [Completion.map_coe (adjW_uc p)]
        rw [← Completion.coe_add (α := W p), map_add]

lemma star_coe (a : W p) : star (a : B p) = ((adjW p a : W p) : B p) :=
  Completion.map_coe (adjW_uc p) a

noncomputable instance : StarModule ℂ (B p) where
  star_smul r x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq ((cmap p).comp (continuous_const_smul r)) ((continuous_const_smul (star r)).comp (cmap p))
    | ih a =>
      rw [← Completion.coe_smul, star_coe, star_coe, ← Completion.coe_smul]
      congr 1
      exact adjoint_smul r a

noncomputable instance : CStarRing (B p) where
  norm_mul_self_le x := by
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_le (continuous_norm.mul continuous_norm)
        (continuous_norm.comp ((cmap p).mul continuous_id))
    | ih a =>
      rw [star_coe, ← Completion.coe_mul (α := W p), Completion.norm_coe, Completion.norm_coe, W_norm, W_norm]
      have := hG.out.2.2 a
      exact le_of_eq (by rw [sq] at this; exact this.symm)

noncomputable instance : CStarAlgebra (B p) := {}

omit hG in
lemma norm_coe_sub (a b : W p) : ‖(a : B p) - (b : B p)‖ = p (a - b) := by
  rw [← Completion.coe_sub (α := W p), Completion.norm_coe, W_norm]

omit hG in
lemma norm_coe_W (a : W p) : ‖(a : B p)‖ = p a := by
  rw [Completion.norm_coe, W_norm]

lemma adjoint_symbol (g : G) : adjoint (symbol g) = symbol g⁻¹ := by
  unfold symbol; rw [adjoint_single]; simp

lemma symbol_mul (g h : G) : (symbol (g * h) : MonoidAlgebra ℂ G) = symbol g * symbol h := by
  unfold symbol; rw [MonoidAlgebra.single_mul_single, one_mul]

lemma symbol_one : (symbol (1 : G) : MonoidAlgebra ℂ G) = 1 := by
  unfold symbol; rw [MonoidAlgebra.one_def]

lemma coe_symbol_mem (g : G) : ((symbol g : W p) : B p) ∈ unitary (B p) := by
  rw [Unitary.mem_iff]
  constructor
  · rw [star_coe, ← Completion.coe_mul (α := W p), ← Completion.coe_one (α := W p)]
    congr 1
    show adjoint (symbol g) * symbol g = 1
    rw [adjoint_symbol, ← symbol_mul, inv_mul_cancel, symbol_one]
  · rw [star_coe, ← Completion.coe_mul (α := W p), ← Completion.coe_one (α := W p)]
    congr 1
    show symbol g * adjoint (symbol g) = 1
    rw [adjoint_symbol, ← symbol_mul, mul_inv_cancel, symbol_one]

noncomputable def ψ : G →* unitary (B p) where
  toFun g := ⟨((symbol g : W p) : B p), coe_symbol_mem p g⟩
  map_one' := by
    apply Subtype.ext
    show (((symbol (1:G) : W p)) : B p) = 1
    rw [symbol_one, ← Completion.coe_one (α := W p)]
  map_mul' g h := by
    apply Subtype.ext
    show (((symbol (g * h) : W p)) : B p) = _
    rw [show (symbol (g * h) : W p) = (symbol g : W p) * (symbol h : W p) from symbol_mul g h,
      Completion.coe_mul (α := W p)]
    rfl

lemma ψ_coe (g : G) : ((ψ p g : unitary (B p)) : B p) = ((symbol g : W p) : B p) := rfl

lemma ψ_dist (g h : G) : ‖((ψ p g : unitary (B p)) : B p) - ψ p h‖ = symbolDist p g h := by
  rw [ψ_coe, ψ_coe, norm_coe_sub]; rfl

lemma ψ_injective (hsep : ∀ g h : G, symbolDist p g h = 0 → g = h) :
    Function.Injective (ψ p) := by
  intro g h hgh
  apply hsep
  rw [← ψ_dist, hgh, sub_self, norm_zero]

lemma approx (hround : roundsToSymbols p) (u : unitary (B p)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : G, ‖(u : B p) - ψ p g‖ < ε := by
  obtain ⟨η, hη, hr⟩ := hround (ε/2) (by linarith)
  set U : Set (B p) := {x | ‖star x * x - 1‖ < η ∧ ‖x * star x - 1‖ < η ∧ ‖x - u‖ < ε/2}
  have hsc : Continuous (fun x : B p => star x) := cmap p
  have hU : IsOpen U := by
    have o1 : IsOpen {x : B p | ‖star x * x - 1‖ < η} :=
      isOpen_lt (continuous_norm.comp ((hsc.mul continuous_id).sub continuous_const)) continuous_const
    have o2 : IsOpen {x : B p | ‖x * star x - 1‖ < η} :=
      isOpen_lt (continuous_norm.comp ((continuous_id.mul hsc).sub continuous_const)) continuous_const
    have o3 : IsOpen {x : B p | ‖x - u‖ < ε/2} :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    exact o1.inter (o2.inter o3)
  have huU : (u : B p) ∈ U := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Unitary.star_mul_self_of_mem u.2, sub_self, norm_zero]; exact hη
    · rw [Unitary.mul_star_self_of_mem u.2, sub_self, norm_zero]; exact hη
    · rw [sub_self, norm_zero]; linarith
  obtain ⟨a, ha⟩ := Completion.denseRange_coe.exists_mem_open hU ⟨_, huU⟩
  obtain ⟨h1, h2, h3⟩ := ha
  rw [star_coe, ← Completion.coe_mul (α := W p), ← Completion.coe_one (α := W p),
    norm_coe_sub] at h1 h2
  obtain ⟨g, hg⟩ := hr a h1 h2
  refine ⟨g, ?_⟩
  have : ‖((a : W p) : B p) - ψ p g‖ < ε/2 := by rw [ψ_coe, norm_coe_sub]; exact hg
  calc ‖(u : B p) - ψ p g‖ = ‖((a : B p) - ψ p g) - ((a : B p) - u)‖ := by congr 1; abel
    _ ≤ ‖(a : B p) - ψ p g‖ + ‖(a : B p) - u‖ := norm_sub_le _ _
    _ < ε := by linarith

lemma ψ_surjective (hround : roundsToSymbols p) (hcomp : completeSymbols p) :
    Function.Surjective (ψ p) := by
  intro u
  choose s hs using fun n : ℕ => approx p hround u (1 / ((n:ℝ) + 1)) (by positivity)
  have hcs : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, symbolDist p (s m) (s n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 2)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm' : 1 / ((m:ℝ) + 1) ≤ 1 / ((N:ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hn' : 1 / ((n:ℝ) + 1) ≤ 1 / ((N:ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    rw [← ψ_dist]
    calc ‖((ψ p (s m) : unitary (B p)) : B p) - ψ p (s n)‖
        = ‖((u : B p) - ψ p (s n)) - ((u : B p) - ψ p (s m))‖ := by congr 1; abel
      _ ≤ ‖(u : B p) - ψ p (s n)‖ + ‖(u : B p) - ψ p (s m)‖ := norm_sub_le _ _
      _ < ε := by linarith [hs m, hs n]
  obtain ⟨g, hg⟩ := hcomp s hcs
  refine ⟨g, ?_⟩
  apply Subtype.ext
  have key : ∀ δ : ℝ, 0 < δ → ‖(u : B p) - ψ p g‖ < δ := by
    intro δ hδ
    obtain ⟨N1, hN1⟩ := hg (δ/2) (by linarith)
    obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt (by linarith : 0 < δ / 2)
    set n := max N1 N2
    have hn' : 1 / ((n:ℝ) + 1) ≤ 1 / ((N2:ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right N1 N2) 1)
    have h1 := hN1 n (le_max_left _ _)
    rw [← ψ_dist] at h1
    calc ‖(u : B p) - ψ p g‖ = ‖((u : B p) - ψ p (s n)) + (((ψ p (s n) : unitary (B p)) : B p) - ψ p g)‖ := by
          congr 1; abel
      _ ≤ ‖(u : B p) - ψ p (s n)‖ + ‖((ψ p (s n) : unitary (B p)) : B p) - ψ p g‖ := norm_add_le _ _
      _ < δ := by linarith [hs n]
  have : ‖(u : B p) - ψ p g‖ = 0 :=
    le_antisymm (le_of_forall_pos_lt_add (fun δ hδ => by simpa using key δ hδ)) (norm_nonneg _)
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this.symm

end Conv

universe u in
theorem converse {G : Type u} [Group G] [TopologicalSpace G] (h : admitsUnitarySeminorm (G := G)) :
    ∃ (A : Type u) (_ : CStarAlgebra A), Nonempty (G ≃ₜ* unitary A) := by
  obtain ⟨p, hsm, hadj, hC, hsep, hcomp, hround, htop⟩ := h
  have : Fact (Good p) := ⟨⟨hsm, hadj, hC⟩⟩
  let e : G ≃* unitary (B p) :=
    MulEquiv.ofBijective (ψ p) ⟨ψ_injective p hsep, ψ_surjective p hround hcomp⟩
  have he : ∀ g, e g = ψ p g := fun g => rfl
  refine ⟨B p, inferInstance, ⟨{ e with continuous_toFun := ?_, continuous_invFun := ?_ }⟩⟩
  · rw [continuous_def]
    intro V hV
    rw [htop]
    intro g hg
    rw [Metric.isOpen_iff] at hV
    obtain ⟨ε, hε, hb⟩ := hV _ hg
    refine ⟨ε, hε, fun h hh => hb ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
    rw [← ψ_dist] at hh
    exact hh
  · rw [continuous_def]
    intro S hS
    rw [htop] at hS
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨ε, hε, hb⟩ := hS _ hx
    refine ⟨ε, hε, fun y hy => hb _ ?_⟩
    rw [← ψ_dist]
    have h1 : ψ p (e.symm x) = x := e.apply_symm_apply x
    have h2 : ψ p (e.symm y) = y := e.apply_symm_apply y
    show ‖((ψ p (e.symm x) : unitary (B p)) : B p) - ψ p (e.symm y)‖ < ε
    rw [h1, h2, ← dist_eq_norm, ← Subtype.dist_eq, dist_comm]
    exact hy

end OMA.S_mo_153578

theorem OMA.solution : type_of% @OMA.S_mo_153578.main := by
  intro G _ _ _
  constructor
  · rintro ⟨A, _, ⟨e⟩⟩
    exact OMA.S_mo_153578.forward A e
  · exact OMA.S_mo_153578.converse
