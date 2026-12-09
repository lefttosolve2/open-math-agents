import OMAStatements.S_mo_393036
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Homotopy.Lifting

noncomputable section Proof_mo_393036

open Set Real Filter Topology
open scoped unitInterval

/-! ### Module 1: Fundamental group equivalences and Seifert-van Kampen -/

private def fundamentalGroupCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) := by
  let f : C(X, Y) := ⟨e, e.continuous⟩
  let g : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  refine MulEquiv.mk'
    { toFun := FundamentalGroup.map f x
      invFun := FundamentalGroup.mapOfEq g (e.symm_apply_apply x)
      left_inv := fun p ↦ ?_
      right_inv := fun q ↦ ?_ }
    (map_mul (FundamentalGroup.map f x))
  · refine Quotient.inductionOn p fun γ ↦ ?_
    change FundamentalGroup.mapOfEq g (e.symm_apply_apply x)
      (FundamentalGroup.fromPath ⟦γ.map f.continuous⟧) = FundamentalGroup.fromPath ⟦γ⟧
    rw [FundamentalGroup.mapOfEq_apply]
    apply Quotient.sound
    have heq : ((γ.map f.continuous).map g.continuous).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm = γ := by
      ext t; exact e.symm_apply_apply (γ t)
    dsimp only; rw [heq]
  · refine Quotient.inductionOn q fun γ ↦ ?_
    change FundamentalGroup.map f x
      (FundamentalGroup.mapOfEq g (e.symm_apply_apply x) (FundamentalGroup.fromPath ⟦γ⟧)) =
      FundamentalGroup.fromPath ⟦γ⟧
    rw [FundamentalGroup.mapOfEq_apply]
    change FundamentalGroup.fromPath
      ⟦(((γ.map g.continuous).cast (e.symm_apply_apply x).symm
        (e.symm_apply_apply x).symm).map f.continuous)⟧ = FundamentalGroup.fromPath ⟦γ⟧
    apply Quotient.sound
    have heq : (((γ.map g.continuous).cast (e.symm_apply_apply x).symm
        (e.symm_apply_apply x).symm).map f.continuous) = γ := by
      ext t; exact e.apply_symm_apply (γ t)
    rw [heq]

private def fundamentalGroupProd {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (a₀ : A) (b₀ : B) :
    FundamentalGroup (A × B) (a₀, b₀) ≃* FundamentalGroup A a₀ × FundamentalGroup B b₀ := by
  let p₁ : C(A × B, A) := ⟨Prod.fst, continuous_fst⟩
  let p₂ : C(A × B, B) := ⟨Prod.snd, continuous_snd⟩
  let φ : FundamentalGroup (A × B) (a₀, b₀) →*
      FundamentalGroup A a₀ × FundamentalGroup B b₀ :=
    MonoidHom.prod (FundamentalGroup.map p₁ (a₀, b₀)) (FundamentalGroup.map p₂ (a₀, b₀))
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro g₁ g₂ h
    revert g₁ g₂
    intro g₁ g₂
    refine Quotient.inductionOn₂ g₁ g₂ fun γ₁ γ₂ h ↦ ?_
    have h1 : Path.Homotopic (γ₁.map continuous_fst) (γ₂.map continuous_fst) :=
      Quotient.exact (congr_arg Prod.fst h)
    have h2 : Path.Homotopic (γ₁.map continuous_snd) (γ₂.map continuous_snd) :=
      Quotient.exact (congr_arg Prod.snd h)
    obtain ⟨H₁⟩ := h1
    obtain ⟨H₂⟩ := h2
    apply Quotient.sound
    exact ⟨{
      toFun := fun st ↦ (H₁ st, H₂ st)
      continuous_toFun := H₁.continuous.prodMk H₂.continuous
      map_zero_left := fun t ↦ Prod.ext (H₁.map_zero_left t) (H₂.map_zero_left t)
      map_one_left := fun t ↦ Prod.ext (H₁.map_one_left t) (H₂.map_one_left t)
      prop' := fun s t ht ↦ Prod.ext (H₁.prop' s t ht) (H₂.prop' s t ht) }⟩
  · rintro ⟨ga, gb⟩
    refine Quotient.inductionOn₂ ga gb fun γa γb ↦ ?_
    refine ⟨FundamentalGroup.fromPath ⟦γa.prod γb⟧, Prod.ext ?_ ?_⟩
    · apply Quotient.sound
      have : (γa.prod γb).map continuous_fst = γa := by ext t; rfl
      dsimp only; rw [this]
    · apply Quotient.sound
      have : (γa.prod γb).map continuous_snd = γb := by ext t; rfl
      dsimp only; rw [this]

private lemma simplyConnected_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) : SimplyConnectedSpace s := by
  obtain ⟨x₀, hx₀⟩ := hne
  have : PathConnectedSpace s := by
    refine PathConnectedSpace.mk ⟨⟨x₀, hx₀⟩⟩ fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
    refine ⟨{
      toFun := fun t ↦ ⟨(1 - (t : ℝ)) • x + (t : ℝ) • y,
        hs hx hy (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 _)⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := by ext; simp
      target' := by ext; simp }⟩
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun ⟨x, hx⟩ γ ↦ ?_⟩
  exact ⟨{
    toFun := fun ut ↦ ⟨(1 - (ut.1 : ℝ)) • (γ ut.2).1 + (ut.1 : ℝ) • x,
      hs (γ ut.2).2 hx (sub_nonneg.mpr ut.1.2.2) ut.1.2.1 (sub_add_cancel 1 _)⟩
    continuous_toFun := Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)) _
    map_zero_left := fun t ↦ by ext; simp
    map_one_left := fun t ↦ by ext; simp
    prop' := fun u t ht ↦ by
      rcases ht with rfl | rfl
      · ext; simp [γ.source, sub_smul, one_smul]
      · ext; simp [γ.target, sub_smul, one_smul] }⟩

private lemma affine_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (s : I) :
    (1 - (s : ℝ)) * a + (s : ℝ) * b ∈ Icc (0 : ℝ) 1 := by
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  exact ⟨by nlinarith, by nlinarith⟩

private lemma affine_mem_sub {a b : ℝ} (hab : a ≤ b) (s : I) :
    (1 - (s : ℝ)) * a + (s : ℝ) * b ∈ Icc a b := by
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  exact ⟨by nlinarith, by nlinarith⟩

private def subPath {Z : Type*} [TopologicalSpace Z] (γ : I → Z) (hγ : Continuous γ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    Path (γ ⟨a, ha, hab.trans hb⟩) (γ ⟨b, ha.trans hab, hb⟩) where
  toFun s := γ ⟨(1 - (s : ℝ)) * a + (s : ℝ) * b, affine_mem_Icc ha hb hab s⟩
  continuous_toFun := hγ.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := by congr 1; ext; simp
  target' := by congr 1; ext; simp

private def liftPathToSet {Z : Type*} [TopologicalSpace Z] {V : Set Z} {x y : Z}
    (p : Path x y) (hx : x ∈ V) (hy : y ∈ V) (hp : ∀ t : I, p t ∈ V) :
    Path (⟨x, hx⟩ : V) ⟨y, hy⟩ where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := Continuous.subtype_mk p.continuous _
  source' := by ext; exact p.source
  target' := by ext; exact p.target

private lemma subPath_eq_refl {Z : Type*} [TopologicalSpace Z] (γ : I → Z) (hγ : Continuous γ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    subPath γ hγ ha0 ha1 (le_refl a) = Path.refl (γ ⟨a, ha0, ha1⟩) := by
  ext s; simp [subPath]; congr 1; ext; ring

private lemma subPath_split_in {Z : Type*} [TopologicalSpace Z] {V : Set Z}
    (γ : I → Z) (hγ : Continuous γ) {a c b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hac : a ≤ c) (hcb : c ≤ b)
    (hV : ∀ t : I, (t : ℝ) ∈ Icc a b → γ t ∈ V) :
    Path.Homotopic
      ((liftPathToSet (subPath γ hγ ha (hcb.trans hb) hac)
          (hV _ ⟨le_refl a, hac.trans hcb⟩) (hV _ ⟨hac, hcb⟩)
          (fun s ↦ hV _ ⟨(affine_mem_sub hac s).1, (affine_mem_sub hac s).2.trans hcb⟩)).trans
        (liftPathToSet (subPath γ hγ (ha.trans hac) hb hcb)
          (hV _ ⟨hac, hcb⟩) (hV _ ⟨hac.trans hcb, le_refl b⟩)
          (fun s ↦ hV _ ⟨hac.trans (affine_mem_sub hcb s).1, (affine_mem_sub hcb s).2⟩)))
      (liftPathToSet (subPath γ hγ ha hb (hac.trans hcb))
        (hV _ ⟨le_refl a, hac.trans hcb⟩) (hV _ ⟨hac.trans hcb, le_refl b⟩)
        (fun s ↦ hV _ (affine_mem_sub (hac.trans hcb) s))) := by
  let q₀ : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then (1 - 2 * s) * a + (2 * s) * c
    else (1 - (2 * s - 1)) * c + (2 * s - 1) * b
  have hq₀_cont : Continuous q₀ := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro s hs; rw [hs]; ring
  let φ : I × I → ℝ := fun us ↦
    (1 - (us.1 : ℝ)) * q₀ (us.2 : ℝ) + (us.1 : ℝ) * ((1 - (us.2 : ℝ)) * a + (us.2 : ℝ) * b)
  have hφ_cont : Continuous φ :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hq₀_cont.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul (by fun_prop))
  have hq₀_mem : ∀ s : I, q₀ (s : ℝ) ∈ Icc a b := by
    intro s
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    dsimp [q₀]; split_ifs with h
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have hφ_sub : ∀ us : I × I, φ us ∈ Icc a b := by
    intro ⟨u, s⟩
    have hu0 : 0 ≤ (u : ℝ) := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have h1 := hq₀_mem s
    have h2 := affine_mem_sub (hac.trans hcb) s
    dsimp [φ]
    exact ⟨by nlinarith [h1.1, h2.1], by nlinarith [h1.2, h2.2]⟩
  have hφ_I : ∀ us : I × I, φ us ∈ Icc (0 : ℝ) 1 := fun us ↦
    ⟨ha.trans (hφ_sub us).1, (hφ_sub us).2.trans hb⟩
  refine ⟨{
    toFun := fun us ↦ ⟨γ ⟨φ us, hφ_I us⟩, hV ⟨φ us, hφ_I us⟩ (hφ_sub us)⟩
    continuous_toFun := Continuous.subtype_mk (hγ.comp (Continuous.subtype_mk hφ_cont _)) _
    map_zero_left := fun s ↦ by
      let pL := liftPathToSet (subPath γ hγ ha (hcb.trans hb) hac)
        (hV _ ⟨le_refl a, hac.trans hcb⟩) (hV _ ⟨hac, hcb⟩)
        (fun s ↦ hV _ ⟨(affine_mem_sub hac s).1, (affine_mem_sub hac s).2.trans hcb⟩)
      let pR := liftPathToSet (subPath γ hγ (ha.trans hac) hb hcb)
        (hV _ ⟨hac, hcb⟩) (hV _ ⟨hac.trans hcb, le_refl b⟩)
        (fun s ↦ hV _ ⟨hac.trans (affine_mem_sub hcb s).1, (affine_mem_sub hcb s).2⟩)
      apply Subtype.ext
      change γ ⟨φ (0, s), hφ_I (0, s)⟩ = ((pL.trans pR) s).1
      rw [Path.trans_apply]
      split_ifs with h
      · change γ ⟨φ (0, s), hφ_I (0, s)⟩ = γ ⟨_, _⟩; congr 1; ext
        simp only [φ, q₀, Icc.coe_zero, if_pos h]; ring
      · change γ ⟨φ (0, s), hφ_I (0, s)⟩ = γ ⟨_, _⟩; congr 1; ext
        simp only [φ, q₀, Icc.coe_zero, if_neg h]; ring
    map_one_left := fun s ↦ by
      apply Subtype.ext
      change γ ⟨φ (1, s), hφ_I (1, s)⟩ = _
      dsimp [liftPathToSet, subPath]; congr 1; ext
      simp only [φ, Icc.coe_one]; ring
    prop' := fun u s hs ↦ by
      let pL := liftPathToSet (subPath γ hγ ha (hcb.trans hb) hac)
        (hV _ ⟨le_refl a, hac.trans hcb⟩) (hV _ ⟨hac, hcb⟩)
        (fun s ↦ hV _ ⟨(affine_mem_sub hac s).1, (affine_mem_sub hac s).2.trans hcb⟩)
      let pR := liftPathToSet (subPath γ hγ (ha.trans hac) hb hcb)
        (hV _ ⟨hac, hcb⟩) (hV _ ⟨hac.trans hcb, le_refl b⟩)
        (fun s ↦ hV _ ⟨hac.trans (affine_mem_sub hcb s).1, (affine_mem_sub hcb s).2⟩)
      rcases hs with rfl | rfl
      · change (⟨γ ⟨φ (u, 0), hφ_I (u, 0)⟩, _⟩ : V) = (pL.trans pR) 0
        rw [Path.source]; apply Subtype.ext
        change γ ⟨φ (u, 0), hφ_I (u, 0)⟩ = γ ⟨a, ha, hac.trans (hcb.trans hb)⟩
        congr 1; ext
        have h0 : q₀ (0 : ℝ) = a := by dsimp [q₀]; rw [if_pos (by norm_num)]; ring
        simp only [φ, Icc.coe_zero, h0]; ring
      · change (⟨γ ⟨φ (u, 1), hφ_I (u, 1)⟩, _⟩ : V) = (pL.trans pR) 1
        rw [Path.target]; apply Subtype.ext
        change γ ⟨φ (u, 1), hφ_I (u, 1)⟩ = γ ⟨b, (ha.trans hac).trans hcb, hb⟩
        congr 1; ext
        have h1 : q₀ (1 : ℝ) = b := by dsimp [q₀]; rw [if_neg (by norm_num)]; ring
        simp only [φ, Icc.coe_one, h1]; ring }⟩

private lemma square_homotopic_in {Z : Type*} [TopologicalSpace Z] {V : Set Z}
    (H : I × I → Z) (hH : Continuous H) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 1) (ha : a₁ ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : b₂ ≤ 1) (hb : b₁ ≤ b₂)
    (hV : ∀ u v : I, (u : ℝ) ∈ Icc a₁ a₂ → (v : ℝ) ∈ Icc b₁ b₂ → H (u, v) ∈ V) :
    let bot := subPath (fun v ↦ H (⟨a₁, ha₁, ha.trans ha₂⟩, v)) (by fun_prop) hb₁ hb₂ hb
    let top := subPath (fun v ↦ H (⟨a₂, ha₁.trans ha, ha₂⟩, v)) (by fun_prop) hb₁ hb₂ hb
    let lft := subPath (fun u ↦ H (u, ⟨b₁, hb₁, hb.trans hb₂⟩)) (by fun_prop) ha₁ ha₂ ha
    let rgt := subPath (fun u ↦ H (u, ⟨b₂, hb₁.trans hb, hb₂⟩)) (by fun_prop) ha₁ ha₂ ha
    Path.Homotopic
      ((liftPathToSet bot (hV _ _ ⟨le_refl _, ha⟩ ⟨le_refl _, hb⟩)
          (hV _ _ ⟨le_refl _, ha⟩ ⟨hb, le_refl _⟩)
          (fun s ↦ hV _ _ ⟨le_refl _, ha⟩ (affine_mem_sub hb s))).trans
        (liftPathToSet rgt (hV _ _ ⟨le_refl _, ha⟩ ⟨hb, le_refl _⟩)
          (hV _ _ ⟨ha, le_refl _⟩ ⟨hb, le_refl _⟩)
          (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨hb, le_refl _⟩)))
      ((liftPathToSet lft (hV _ _ ⟨le_refl _, ha⟩ ⟨le_refl _, hb⟩)
          (hV _ _ ⟨ha, le_refl _⟩ ⟨le_refl _, hb⟩)
          (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨le_refl _, hb⟩)).trans
        (liftPathToSet top (hV _ _ ⟨ha, le_refl _⟩ ⟨le_refl _, hb⟩)
          (hV _ _ ⟨ha, le_refl _⟩ ⟨hb, le_refl _⟩)
          (fun s ↦ hV _ _ ⟨ha, le_refl _⟩ (affine_mem_sub hb s)))) := by
  intro bot top lft rgt
  let p₀u : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then a₁ else (1 - (2 * s - 1)) * a₁ + (2 * s - 1) * a₂
  let p₀v : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then (1 - 2 * s) * b₁ + (2 * s) * b₂ else b₂
  let p₁u : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then (1 - 2 * s) * a₁ + (2 * s) * a₂ else a₂
  let p₁v : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then b₁ else (1 - (2 * s - 1)) * b₁ + (2 * s - 1) * b₂
  have hp₀u : Continuous p₀u := Continuous.if_le (by fun_prop) (by fun_prop) continuous_id
    continuous_const fun s hs ↦ by rw [hs]; ring
  have hp₀v : Continuous p₀v := Continuous.if_le (by fun_prop) (by fun_prop) continuous_id
    continuous_const fun s hs ↦ by rw [hs]; ring
  have hp₁u : Continuous p₁u := Continuous.if_le (by fun_prop) (by fun_prop) continuous_id
    continuous_const fun s hs ↦ by rw [hs]; ring
  have hp₁v : Continuous p₁v := Continuous.if_le (by fun_prop) (by fun_prop) continuous_id
    continuous_const fun s hs ↦ by rw [hs]; ring
  let fu : I × I → ℝ := fun ts ↦ (1 - (ts.1 : ℝ)) * p₀u (ts.2 : ℝ) + (ts.1 : ℝ) * p₁u (ts.2 : ℝ)
  let fv : I × I → ℝ := fun ts ↦ (1 - (ts.1 : ℝ)) * p₀v (ts.2 : ℝ) + (ts.1 : ℝ) * p₁v (ts.2 : ℝ)
  have hfu_sub : ∀ ts : I × I, fu ts ∈ Icc a₁ a₂ := by
    rintro ⟨t, s⟩
    have ht0 := t.2.1; have ht1 := t.2.2; have hs0 := s.2.1; have hs1 := s.2.2
    have h0 : p₀u (s : ℝ) ∈ Icc a₁ a₂ := by
      dsimp [p₀u]; split_ifs with h <;> exact ⟨by nlinarith, by nlinarith⟩
    have h1 : p₁u (s : ℝ) ∈ Icc a₁ a₂ := by
      dsimp [p₁u]; split_ifs with h <;> exact ⟨by nlinarith, by nlinarith⟩
    dsimp [fu]; exact ⟨by nlinarith [h0.1, h1.1], by nlinarith [h0.2, h1.2]⟩
  have hfv_sub : ∀ ts : I × I, fv ts ∈ Icc b₁ b₂ := by
    rintro ⟨t, s⟩
    have ht0 := t.2.1; have ht1 := t.2.2; have hs0 := s.2.1; have hs1 := s.2.2
    have h0 : p₀v (s : ℝ) ∈ Icc b₁ b₂ := by
      dsimp [p₀v]; split_ifs with h <;> exact ⟨by nlinarith, by nlinarith⟩
    have h1 : p₁v (s : ℝ) ∈ Icc b₁ b₂ := by
      dsimp [p₁v]; split_ifs with h <;> exact ⟨by nlinarith, by nlinarith⟩
    dsimp [fv]; exact ⟨by nlinarith [h0.1, h1.1], by nlinarith [h0.2, h1.2]⟩
  have hfu_c : Continuous fu :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hp₀u.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (hp₁u.comp (continuous_subtype_val.comp continuous_snd)))
  have hfv_c : Continuous fv :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hp₀v.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (hp₁v.comp (continuous_subtype_val.comp continuous_snd)))
  refine ⟨{
    toFun := fun ts ↦
      ⟨H (⟨fu ts, ha₁.trans (hfu_sub ts).1, (hfu_sub ts).2.trans ha₂⟩,
          ⟨fv ts, hb₁.trans (hfv_sub ts).1, (hfv_sub ts).2.trans hb₂⟩),
        hV _ _ (hfu_sub ts) (hfv_sub ts)⟩
    continuous_toFun := Continuous.subtype_mk
      (hH.comp ((Continuous.subtype_mk hfu_c _).prodMk (Continuous.subtype_mk hfv_c _))) _
    map_zero_left := fun s ↦ by
      let bV := liftPathToSet bot (hV _ _ ⟨le_refl _, ha⟩ ⟨le_refl _, hb⟩)
        (hV _ _ ⟨le_refl _, ha⟩ ⟨hb, le_refl _⟩)
        (fun s ↦ hV _ _ ⟨le_refl _, ha⟩ (affine_mem_sub hb s))
      let rV := liftPathToSet rgt (hV _ _ ⟨le_refl _, ha⟩ ⟨hb, le_refl _⟩)
        (hV _ _ ⟨ha, le_refl _⟩ ⟨hb, le_refl _⟩)
        (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨hb, le_refl _⟩)
      apply Subtype.ext
      change H (⟨fu (0, s), _⟩, ⟨fv (0, s), _⟩) = ((bV.trans rV) s).1
      rw [Path.trans_apply]; split_ifs with h
      · change H _ = H _; congr 1; apply Prod.ext <;> ext
        · simp only [fu, p₀u, Icc.coe_zero, if_pos h]; ring
        · simp only [fv, p₀v, Icc.coe_zero, if_pos h]; ring
      · change H _ = H _; congr 1; apply Prod.ext <;> ext
        · simp only [fu, p₀u, Icc.coe_zero, if_neg h]; ring
        · simp only [fv, p₀v, Icc.coe_zero, if_neg h]; ring
    map_one_left := fun s ↦ by
      let lV := liftPathToSet lft (hV _ _ ⟨le_refl _, ha⟩ ⟨le_refl _, hb⟩)
        (hV _ _ ⟨ha, le_refl _⟩ ⟨le_refl _, hb⟩)
        (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨le_refl _, hb⟩)
      let tV := liftPathToSet top (hV _ _ ⟨ha, le_refl _⟩ ⟨le_refl _, hb⟩)
        (hV _ _ ⟨ha, le_refl _⟩ ⟨hb, le_refl _⟩)
        (fun s ↦ hV _ _ ⟨ha, le_refl _⟩ (affine_mem_sub hb s))
      apply Subtype.ext
      change H (⟨fu (1, s), _⟩, ⟨fv (1, s), _⟩) = ((lV.trans tV) s).1
      rw [Path.trans_apply]; split_ifs with h
      · change H _ = H _; congr 1; apply Prod.ext <;> ext
        · simp only [fu, p₁u, Icc.coe_one, if_pos h]; ring
        · simp only [fv, p₁v, Icc.coe_one, if_pos h]; ring
      · change H _ = H _; congr 1; apply Prod.ext <;> ext
        · simp only [fu, p₁u, Icc.coe_one, if_neg h]; ring
        · simp only [fv, p₁v, Icc.coe_one, if_neg h]; ring
    prop' := fun t s hs ↦ by
      let bV := liftPathToSet bot (hV _ _ ⟨le_refl _, ha⟩ ⟨le_refl _, hb⟩)
        (hV _ _ ⟨le_refl _, ha⟩ ⟨hb, le_refl _⟩)
        (fun s ↦ hV _ _ ⟨le_refl _, ha⟩ (affine_mem_sub hb s))
      let rV := liftPathToSet rgt (hV _ _ ⟨le_refl _, ha⟩ ⟨hb, le_refl _⟩)
        (hV _ _ ⟨ha, le_refl _⟩ ⟨hb, le_refl _⟩)
        (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨hb, le_refl _⟩)
      rcases hs with rfl | rfl
      · change (⟨H (⟨fu (t, 0), _⟩, ⟨fv (t, 0), _⟩), _⟩ : V) = (bV.trans rV) 0
        rw [Path.source]; apply Subtype.ext; change H _ = H _
        congr 1; apply Prod.ext <;> ext
        · have h0 : p₀u 0 = a₁ := by dsimp [p₀u]; rw [if_pos (by norm_num)]
          have h1 : p₁u 0 = a₁ := by dsimp [p₁u]; rw [if_pos (by norm_num)]; ring
          simp only [fu, Icc.coe_zero, h0, h1]; ring
        · have h0 : p₀v 0 = b₁ := by dsimp [p₀v]; rw [if_pos (by norm_num)]; ring
          have h1 : p₁v 0 = b₁ := by dsimp [p₁v]; rw [if_pos (by norm_num)]
          simp only [fv, Icc.coe_zero, h0, h1]; ring
      · change (⟨H (⟨fu (t, 1), _⟩, ⟨fv (t, 1), _⟩), _⟩ : V) = (bV.trans rV) 1
        rw [Path.target]; apply Subtype.ext; change H _ = H _
        congr 1; apply Prod.ext <;> ext
        · have h0 : p₀u 1 = a₂ := by dsimp [p₀u]; rw [if_neg (by norm_num)]; ring
          have h1 : p₁u 1 = a₂ := by dsimp [p₁u]; rw [if_neg (by norm_num)]
          simp only [fu, Icc.coe_one, h0, h1]; ring
        · have h0 : p₀v 1 = b₂ := by dsimp [p₀v]; rw [if_neg (by norm_num)]
          have h1 : p₁v 1 = b₂ := by dsimp [p₁v]; rw [if_neg (by norm_num)]; ring
          simp only [fv, Icc.coe_one, h0, h1]; ring }⟩

section SVK

variable {Z : Type*} [TopologicalSpace Z] {U₁ U₂ : Set Z} {z₀ : Z}

private def mkWhisker (hcov : U₁ ∪ U₂ = univ) (hz₀ : z₀ ∈ U₁ ∩ U₂)
    (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂) (h₁₂ : IsPathConnected (U₁ ∩ U₂))
    (z : Z) : Path z₀ z := by
  classical
  exact if hz : z = z₀ then (Path.refl z₀).cast rfl hz
    else if hz12 : z ∈ U₁ ∩ U₂ then (h₁₂.joinedIn z₀ hz₀ z hz12).somePath
    else if hz1 : z ∈ U₁ then (h₁.joinedIn z₀ hz₀.1 z hz1).somePath
    else (h₂.joinedIn z₀ hz₀.2 z
      ((mem_union z U₁ U₂).mp (hcov.symm ▸ mem_univ z) |>.resolve_left hz1)).somePath

private lemma mkWhisker_base (hcov : U₁ ∪ U₂ = univ) (hz₀ : z₀ ∈ U₁ ∩ U₂)
    (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂) (h₁₂ : IsPathConnected (U₁ ∩ U₂)) :
    mkWhisker hcov hz₀ h₁ h₂ h₁₂ z₀ = Path.refl z₀ := by
  simp [mkWhisker]

private lemma mkWhisker_mem_inter (hcov : U₁ ∪ U₂ = univ) (hz₀ : z₀ ∈ U₁ ∩ U₂)
    (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂) (h₁₂ : IsPathConnected (U₁ ∩ U₂))
    {z : Z} (hz : z ∈ U₁ ∩ U₂) (t : I) :
    mkWhisker hcov hz₀ h₁ h₂ h₁₂ z t ∈ U₁ ∩ U₂ := by
  dsimp [mkWhisker]
  split_ifs with h0
  · exact hz₀
  · exact (h₁₂.joinedIn z₀ hz₀ z hz).somePath_mem t

private lemma mkWhisker_mem_left (hcov : U₁ ∪ U₂ = univ) (hz₀ : z₀ ∈ U₁ ∩ U₂)
    (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂) (h₁₂ : IsPathConnected (U₁ ∩ U₂))
    {z : Z} (hz : z ∈ U₁) (t : I) :
    mkWhisker hcov hz₀ h₁ h₂ h₁₂ z t ∈ U₁ := by
  dsimp [mkWhisker]
  split_ifs with h0 h12
  · exact hz₀.1
  · exact ((h₁₂.joinedIn z₀ hz₀ z h12).somePath_mem t).1
  · exact (h₁.joinedIn z₀ hz₀.1 z hz).somePath_mem t

private lemma mkWhisker_mem_right (hcov : U₁ ∪ U₂ = univ) (hz₀ : z₀ ∈ U₁ ∩ U₂)
    (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂) (h₁₂ : IsPathConnected (U₁ ∩ U₂))
    {z : Z} (hz : z ∈ U₂) (t : I) :
    mkWhisker hcov hz₀ h₁ h₂ h₁₂ z t ∈ U₂ := by
  dsimp [mkWhisker]
  split_ifs with h0 h12 h1
  · exact hz₀.2
  · exact ((h₁₂.joinedIn z₀ hz₀ z h12).somePath_mem t).2
  · exact absurd ⟨h1, hz⟩ h12
  · exact (h₂.joinedIn z₀ hz₀.2 z hz).somePath_mem t

private def wLoop (w : ∀ z : Z, Path z₀ z) (V : Set Z) (hz₀ : z₀ ∈ V)
    {x y : Z} (p : Path x y) (hx : x ∈ V) (hy : y ∈ V) (hp : ∀ t, p t ∈ V)
    (hwx : ∀ t, w x t ∈ V) (hwy : ∀ t, w y t ∈ V) :
    FundamentalGroup V ⟨z₀, hz₀⟩ :=
  FundamentalGroup.fromPath
    ⟦(liftPathToSet (w x) hz₀ hx hwx).trans
      ((liftPathToSet p hx hy hp).trans (liftPathToSet (w y) hz₀ hy hwy).symm)⟧

private lemma wLoop_refl (w : ∀ z : Z, Path z₀ z) (V : Set Z) (hz₀ : z₀ ∈ V)
    {x : Z} (hx : x ∈ V) (hwx : ∀ t, w x t ∈ V) :
    wLoop w V hz₀ (Path.refl x) hx hx (fun _ ↦ hx) hwx hwx = 1 := by
  apply Quotient.sound
  have h1 : liftPathToSet (Path.refl x) hx hx (fun _ ↦ hx) = Path.refl (⟨x, hx⟩ : V) := by
    ext t; rfl
  rw [h1]
  exact ((Path.Homotopic.refl _).hcomp (Path.Homotopic.refl_trans _)).trans
    (Path.Homotopic.trans_symm _)

private lemma wLoop_trans (w : ∀ z : Z, Path z₀ z) (V : Set Z) (hz₀ : z₀ ∈ V)
    {x y u : Z} (p : Path x y) (q : Path y u)
    (hx : x ∈ V) (hy : y ∈ V) (hu : u ∈ V)
    (hp : ∀ t, p t ∈ V) (hq : ∀ t, q t ∈ V)
    (hwx : ∀ t, w x t ∈ V) (hwy : ∀ t, w y t ∈ V) (hwu : ∀ t, w u t ∈ V) :
    wLoop w V hz₀ (p.trans q) hx hu
      (fun t ↦ by rw [Path.trans_apply]; split_ifs <;> [exact hp _; exact hq _]) hwx hwu =
      wLoop w V hz₀ q hy hu hq hwy hwu * wLoop w V hz₀ p hx hy hp hwx hwy := by
  rw [FundamentalGroup.mul_def]
  apply Quotient.sound
  let wx := liftPathToSet (w x) hz₀ hx hwx
  let wy := liftPathToSet (w y) hz₀ hy hwy
  let wu := liftPathToSet (w u) hz₀ hu hwu
  let pV := liftPathToSet p hx hy hp
  let qV := liftPathToSet q hy hu hq
  have hpq : liftPathToSet (p.trans q) hx hu
      (fun t ↦ by rw [Path.trans_apply]; split_ifs <;> [exact hp _; exact hq _]) =
      pV.trans qV := by
    ext t; simp only [liftPathToSet, Path.trans_apply, Path.coe_mk_mk]; split_ifs <;> rfl
  rw [hpq]
  have step1 : Path.Homotopic
      ((wx.trans (pV.trans wy.symm)).trans (wy.trans (qV.trans wu.symm)))
      (wx.trans ((pV.trans wy.symm).trans (wy.trans (qV.trans wu.symm)))) :=
    Path.Homotopic.trans_assoc _ _ _
  have step2 : Path.Homotopic
      ((pV.trans wy.symm).trans (wy.trans (qV.trans wu.symm)))
      (pV.trans (wy.symm.trans (wy.trans (qV.trans wu.symm)))) :=
    Path.Homotopic.trans_assoc _ _ _
  have step3 : Path.Homotopic
      (wy.symm.trans (wy.trans (qV.trans wu.symm)))
      ((wy.symm.trans wy).trans (qV.trans wu.symm)) :=
    (Path.Homotopic.trans_assoc _ _ _).symm
  have step4 : Path.Homotopic
      ((wy.symm.trans wy).trans (qV.trans wu.symm))
      (qV.trans wu.symm) :=
    ((Path.Homotopic.symm_trans wy).hcomp (Path.Homotopic.refl _)).trans
      (Path.Homotopic.refl_trans _)
  have step5 : Path.Homotopic
      (pV.trans (qV.trans wu.symm)) ((pV.trans qV).trans wu.symm) :=
    (Path.Homotopic.trans_assoc _ _ _).symm
  exact (step1.trans ((Path.Homotopic.refl wx).hcomp
    (step2.trans ((Path.Homotopic.refl pV).hcomp (step3.trans step4)) |>.trans step5))).symm

private lemma wLoop_of_homotopic (w : ∀ z : Z, Path z₀ z) (V : Set Z) (hz₀ : z₀ ∈ V)
    {x y : Z} (p q : Path x y) (hx : x ∈ V) (hy : y ∈ V)
    (hp : ∀ t, p t ∈ V) (hq : ∀ t, q t ∈ V)
    (hwx : ∀ t, w x t ∈ V) (hwy : ∀ t, w y t ∈ V)
    (hh : Path.Homotopic (liftPathToSet p hx hy hp) (liftPathToSet q hx hy hq)) :
    wLoop w V hz₀ p hx hy hp hwx hwy = wLoop w V hz₀ q hx hy hq hwx hwy := by
  apply Quotient.sound
  exact (Path.Homotopic.refl _).hcomp (hh.hcomp (Path.Homotopic.refl _))

private lemma exists_lebesgue_N (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ)
    (γ : I → Z) (hγ : Continuous γ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ j < N,
      (∀ t : I, (t : ℝ) ∈ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) → γ t ∈ U₁) ∨
      (∀ t : I, (t : ℝ) ∈ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) → γ t ∈ U₂) := by
  let c : Bool → Set I := fun b ↦ if b then γ ⁻¹' U₁ else γ ⁻¹' U₂
  have hc : ∀ b, IsOpen (c b) := fun b ↦ by cases b <;> [exact hU₂.preimage hγ; exact hU₁.preimage hγ]
  have hcu : (univ : Set I) ⊆ ⋃ b, c b := by
    intro t _
    rcases (mem_union (γ t) U₁ U₂).mp (hcov.symm ▸ mem_univ _) with h | h
    · exact mem_iUnion.mpr ⟨true, h⟩
    · exact mem_iUnion.mpr ⟨false, h⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc hcu
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, by omega, fun j hj ↦ ?_⟩
  have hNp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hj0 : 0 ≤ (j : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
  have hj1 : (j : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hNp]; exact_mod_cast (show j ≤ N + 1 by omega)
  obtain ⟨b, hb⟩ := hball ⟨(j : ℝ) / ((N + 1 : ℕ) : ℝ), hj0, hj1⟩ (mem_univ _)
  have hmem : ∀ t : I, (t : ℝ) ∈ Icc ((j : ℝ) / ((N + 1 : ℕ) : ℝ))
      (((j + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) → t ∈ c b := by
    intro t ht
    apply hb
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hstep : (t : ℝ) - (j : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
      have : (((j + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) - (j : ℝ) / ((N + 1 : ℕ) : ℝ) =
          1 / ((N + 1 : ℕ) : ℝ) := by push_cast; ring
      linarith [ht.2]
    exact hstep.trans_lt (by simpa [Nat.cast_succ] using hN)
  cases b
  · exact Or.inr hmem
  · exact Or.inl hmem

private lemma exists_lebesgue_grid (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ)
    (H : I × I → Z) (hH : Continuous H) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ i < N, ∀ j < N,
      (∀ u v : I, (u : ℝ) ∈ Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N) →
        (v : ℝ) ∈ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) → H (u, v) ∈ U₁) ∨
      (∀ u v : I, (u : ℝ) ∈ Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N) →
        (v : ℝ) ∈ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) → H (u, v) ∈ U₂) := by
  let c : Bool → Set (I × I) := fun b ↦ if b then H ⁻¹' U₁ else H ⁻¹' U₂
  have hc : ∀ b, IsOpen (c b) := fun b ↦ by cases b <;> [exact hU₂.preimage hH; exact hU₁.preimage hH]
  have hcu : (univ : Set (I × I)) ⊆ ⋃ b, c b := by
    intro p _
    rcases (mem_union (H p) U₁ U₂).mp (hcov.symm ▸ mem_univ _) with h | h
    · exact mem_iUnion.mpr ⟨true, h⟩
    · exact mem_iUnion.mpr ⟨false, h⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc hcu
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, by omega, fun i hi j hj ↦ ?_⟩
  have hNp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hi_mem : (i : ℝ) / ((N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hNp).mpr (by exact_mod_cast (show i ≤ N + 1 by omega))⟩
  have hj_mem : (j : ℝ) / ((N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hNp).mpr (by exact_mod_cast (show j ≤ N + 1 by omega))⟩
  obtain ⟨b, hb⟩ := hball (⟨_, hi_mem⟩, ⟨_, hj_mem⟩) (mem_univ _)
  have hmem : ∀ u v : I,
      (u : ℝ) ∈ Icc ((i : ℝ) / ((N + 1 : ℕ) : ℝ)) (((i + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) →
      (v : ℝ) ∈ Icc ((j : ℝ) / ((N + 1 : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) →
      (u, v) ∈ c b := by
    intro u v hu hv
    apply hb
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      have : (((i + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) - (i : ℝ) / ((N + 1 : ℕ) : ℝ) =
          1 / ((N + 1 : ℕ) : ℝ) := by push_cast; ring
      exact (show (u : ℝ) - (i : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) by
        linarith [hu.2]).trans_lt (by simpa [Nat.cast_succ] using hN)
    · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
      have : (((j + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) - (j : ℝ) / ((N + 1 : ℕ) : ℝ) =
          1 / ((N + 1 : ℕ) : ℝ) := by push_cast; ring
      exact (show (v : ℝ) - (j : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) by
        linarith [hv.2]).trans_lt (by simpa [Nat.cast_succ] using hN)
  cases b
  · exact Or.inr hmem
  · exact Or.inl hmem

private lemma div_le_one_of_le {m N : ℕ} (h : m ≤ N) : (m : ℝ) / (N : ℝ) ≤ 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN
  · simp
  · exact (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast h)

private lemma div_le_div_nat {m₁ m₂ N : ℕ} (h : m₁ ≤ m₂) :
    (m₁ : ℝ) / (N : ℝ) ≤ (m₂ : ℝ) / (N : ℝ) :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)

private lemma prefix_subPath_factor (w : ∀ z : Z, Path z₀ z) (V : Set Z) (hz₀ : z₀ ∈ V)
    (γ : I → Z) (hγ : Continuous γ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hV : ∀ t : I, (t : ℝ) ∈ Icc a b → γ t ∈ V)
    (hw : ∀ x ∈ V, ∀ t : I, w x t ∈ V) :
    ∀ (k m : ℕ) (hm : m ≤ k) (hk : 1 ≤ k),
      let pt : ℕ → ℝ := fun r ↦ a + ((r : ℝ) / (k : ℝ)) * (b - a)
      have hpt0 : ∀ r ≤ k, 0 ≤ pt r := fun r _ ↦
        add_nonneg ha (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
      have hpt1 : ∀ r ≤ k, pt r ≤ 1 := fun r hr ↦ by
        have h1 : (r : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le hr
        have : pt r ≤ b := by dsimp [pt]; nlinarith
        exact this.trans hb
      have hpt_sub : ∀ r ≤ k, pt r ∈ Icc a b := fun r hr ↦ by
        have h1 : (r : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le hr
        have h0 : 0 ≤ (r : ℝ) / (k : ℝ) := by positivity
        dsimp [pt]; exact ⟨by nlinarith, by nlinarith⟩
      have hpt_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → pt r₁ ≤ pt r₂ := fun h ↦
        add_le_add_right (mul_le_mul_of_nonneg_right (div_le_div_nat h) (sub_nonneg.mpr hab)) a
      wLoop w V hz₀ (subPath γ hγ (hpt0 0 (Nat.zero_le k)) (hpt1 m hm) (hpt_mono (Nat.zero_le m)))
        (hV _ (hpt_sub 0 (Nat.zero_le k))) (hV _ (hpt_sub m hm))
        (fun s ↦ hV _ ⟨(hpt_sub 0 (Nat.zero_le k)).1.trans
            (affine_mem_sub (hpt_mono (Nat.zero_le m)) s).1,
          (affine_mem_sub (hpt_mono (Nat.zero_le m)) s).2.trans (hpt_sub m hm).2⟩)
        (hw _ (hV _ (hpt_sub 0 (Nat.zero_le k)))) (hw _ (hV _ (hpt_sub m hm))) =
      ((List.range m).reverse.map fun r ↦
        if hr : r + 1 ≤ m then
          wLoop w V hz₀
            (subPath γ hγ (hpt0 r (by omega)) (hpt1 (r + 1) (hr.trans hm))
              (hpt_mono (Nat.le_succ r)))
            (hV _ (hpt_sub r (by omega))) (hV _ (hpt_sub (r + 1) (hr.trans hm)))
            (fun s ↦ hV _ ⟨(hpt_sub r (by omega)).1.trans
                (affine_mem_sub (hpt_mono (Nat.le_succ r)) s).1,
              (affine_mem_sub (hpt_mono (Nat.le_succ r)) s).2.trans
                (hpt_sub (r + 1) (hr.trans hm)).2⟩)
            (hw _ (hV _ (hpt_sub r (by omega))))
            (hw _ (hV _ (hpt_sub (r + 1) (hr.trans hm))))
        else 1).prod := by
  intro k m hm hk pt hpt0 hpt1 hpt_sub hpt_mono
  induction m with
  | zero =>
    simp only [List.range_zero, List.reverse_nil, List.map_nil, List.prod_nil]
    have heq := subPath_eq_refl γ hγ (hpt0 0 (Nat.zero_le k)) (hpt1 0 (Nat.zero_le k))
    refine (wLoop_of_homotopic w V hz₀ _ (Path.refl _)
      (hV _ (hpt_sub 0 (Nat.zero_le k))) (hV _ (hpt_sub 0 (Nat.zero_le k)))
      _ (fun _ ↦ hV _ (hpt_sub 0 (Nat.zero_le k))) _ _ ?_).trans (wLoop_refl _ _ _ _ _)
    have : liftPathToSet (subPath γ hγ (hpt0 0 (Nat.zero_le k)) (hpt1 0 (Nat.zero_le k))
        (hpt_mono (Nat.zero_le 0))) (hV _ (hpt_sub 0 (Nat.zero_le k)))
        (hV _ (hpt_sub 0 (Nat.zero_le k)))
        (fun s ↦ hV _ ⟨(hpt_sub 0 (Nat.zero_le k)).1.trans
            (affine_mem_sub (hpt_mono (Nat.zero_le 0)) s).1,
          (affine_mem_sub (hpt_mono (Nat.zero_le 0)) s).2.trans (hpt_sub 0 (Nat.zero_le k)).2⟩) =
      liftPathToSet (Path.refl _) (hV _ (hpt_sub 0 (Nat.zero_le k)))
        (hV _ (hpt_sub 0 (Nat.zero_le k))) (fun _ ↦ hV _ (hpt_sub 0 (Nat.zero_le k))) := by
      ext s; exact congr_arg (fun q : Path _ _ ↦ q s) heq
    rw [this]
  | succ m ih =>
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    have hsplit := subPath_split_in γ hγ (hpt0 0 (Nat.zero_le k)) (hpt1 (m + 1) hm)
      (hpt_mono (Nat.zero_le m)) (hpt_mono (Nat.le_succ m))
      (fun t ht ↦ hV t ⟨(hpt_sub 0 (Nat.zero_le k)).1.trans ht.1,
        ht.2.trans (hpt_sub (m + 1) hm).2⟩)
    have htr : liftPathToSet
        ((subPath γ hγ (hpt0 0 (Nat.zero_le k)) (hpt1 m hm') (hpt_mono (Nat.zero_le m))).trans
          (subPath γ hγ (hpt0 m hm') (hpt1 (m + 1) hm) (hpt_mono (Nat.le_succ m))))
        (hV _ (hpt_sub 0 (Nat.zero_le k))) (hV _ (hpt_sub (m + 1) hm))
        (fun s ↦ by
          rw [Path.trans_apply]; split_ifs
          · exact hV _ ⟨(hpt_sub 0 (Nat.zero_le k)).1.trans
                (affine_mem_sub (hpt_mono (Nat.zero_le m)) _).1,
              (affine_mem_sub (hpt_mono (Nat.zero_le m)) _).2.trans (hpt_sub m hm').2⟩
          · exact hV _ ⟨(hpt_sub m hm').1.trans
                (affine_mem_sub (hpt_mono (Nat.le_succ m)) _).1,
              (affine_mem_sub (hpt_mono (Nat.le_succ m)) _).2.trans (hpt_sub (m + 1) hm).2⟩) =
      (liftPathToSet (subPath γ hγ (hpt0 0 (Nat.zero_le k)) (hpt1 m hm')
          (hpt_mono (Nat.zero_le m)))
          (hV _ (hpt_sub 0 (Nat.zero_le k))) (hV _ (hpt_sub m hm'))
          (fun s ↦ hV _ ⟨(hpt_sub 0 (Nat.zero_le k)).1.trans
              (affine_mem_sub (hpt_mono (Nat.zero_le m)) s).1,
            (affine_mem_sub (hpt_mono (Nat.zero_le m)) s).2.trans (hpt_sub m hm').2⟩)).trans
        (liftPathToSet (subPath γ hγ (hpt0 m hm') (hpt1 (m + 1) hm)
          (hpt_mono (Nat.le_succ m)))
          (hV _ (hpt_sub m hm')) (hV _ (hpt_sub (m + 1) hm))
          (fun s ↦ hV _ ⟨(hpt_sub m hm').1.trans
              (affine_mem_sub (hpt_mono (Nat.le_succ m)) s).1,
            (affine_mem_sub (hpt_mono (Nat.le_succ m)) s).2.trans (hpt_sub (m + 1) hm).2⟩)) := by
      ext s; simp only [liftPathToSet, Path.trans_apply, Path.coe_mk_mk]; split_ifs <;> rfl
    have hhom_step := (wLoop_of_homotopic w V hz₀
      ((subPath γ hγ (hpt0 0 (Nat.zero_le k)) (hpt1 m hm') (hpt_mono (Nat.zero_le m))).trans
        (subPath γ hγ (hpt0 m hm') (hpt1 (m + 1) hm) (hpt_mono (Nat.le_succ m))))
      (subPath γ hγ (hpt0 0 (Nat.zero_le k)) (hpt1 (m + 1) hm) (hpt_mono (Nat.zero_le (m + 1))))
      (hV _ (hpt_sub 0 (Nat.zero_le k))) (hV _ (hpt_sub (m + 1) hm)) _
      (fun s ↦ hV _ ⟨(hpt_sub 0 (Nat.zero_le k)).1.trans
          (affine_mem_sub (hpt_mono (Nat.zero_le (m + 1))) s).1,
        (affine_mem_sub (hpt_mono (Nat.zero_le (m + 1))) s).2.trans (hpt_sub (m + 1) hm).2⟩)
      (hw _ (hV _ (hpt_sub 0 (Nat.zero_le k)))) (hw _ (hV _ (hpt_sub (m + 1) hm)))
      (htr ▸ hsplit)).symm
    refine hhom_step.trans ?_
    rw [wLoop_trans w V hz₀ _ _
        (hV _ (hpt_sub 0 (Nat.zero_le k))) (hV _ (hpt_sub m hm')) (hV _ (hpt_sub (m + 1) hm))
        (fun s ↦ hV _ ⟨(hpt_sub 0 (Nat.zero_le k)).1.trans
            (affine_mem_sub (hpt_mono (Nat.zero_le m)) s).1,
          (affine_mem_sub (hpt_mono (Nat.zero_le m)) s).2.trans (hpt_sub m hm').2⟩)
        (fun s ↦ hV _ ⟨(hpt_sub m hm').1.trans
            (affine_mem_sub (hpt_mono (Nat.le_succ m)) s).1,
          (affine_mem_sub (hpt_mono (Nat.le_succ m)) s).2.trans (hpt_sub (m + 1) hm).2⟩)
        (hw _ (hV _ (hpt_sub 0 (Nat.zero_le k))))
        (hw _ (hV _ (hpt_sub m hm')))
        (hw _ (hV _ (hpt_sub (m + 1) hm))),
      ih hm', List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton, dif_pos (le_refl (m + 1))]
    congr 1; congr 1
    refine List.map_congr_left fun r hr ↦ ?_
    have hrm : r < m := List.mem_range.mp (List.mem_reverse.mp hr)
    rw [dif_pos (by omega), dif_pos (by omega)]

private lemma svk_closure (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ)
    (hz₀ : z₀ ∈ U₁ ∩ U₂) (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂)
    (h₁₂ : IsPathConnected (U₁ ∩ U₂)) :
    let i₁ : C(U₁, Z) := ⟨Subtype.val, continuous_subtype_val⟩
    let i₂ : C(U₂, Z) := ⟨Subtype.val, continuous_subtype_val⟩
    Subgroup.closure
      (((FundamentalGroup.map i₁ ⟨z₀, hz₀.1⟩).range ⊔
        (FundamentalGroup.map i₂ ⟨z₀, hz₀.2⟩).range : Subgroup (FundamentalGroup Z z₀)) :
        Set (FundamentalGroup Z z₀)) = ⊤ := by
  intro i₁ i₂
  let Hsub : Subgroup (FundamentalGroup Z z₀) :=
    (FundamentalGroup.map i₁ ⟨z₀, hz₀.1⟩).range ⊔ (FundamentalGroup.map i₂ ⟨z₀, hz₀.2⟩).range
  rw [Subgroup.closure_eq Hsub, eq_top_iff]
  intro g _
  refine Quotient.inductionOn g fun p ↦ ?_
  let w := mkWhisker hcov hz₀ h₁ h₂ h₁₂
  have hw0 : w z₀ = Path.refl z₀ := mkWhisker_base hcov hz₀ h₁ h₂ h₁₂
  obtain ⟨N, hN, hseg⟩ := exists_lebesgue_N hU₁ hU₂ hcov p p.continuous
  have hfac := prefix_subPath_factor w univ (mem_univ z₀) p p.continuous
    (le_refl (0 : ℝ)) (le_refl (1 : ℝ)) zero_le_one (fun _ _ ↦ mem_univ _)
    (fun _ _ _ ↦ mem_univ _) N N (le_refl N) hN
  have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  let eU : FundamentalGroup (univ : Set Z) ⟨z₀, mem_univ z₀⟩ →* FundamentalGroup Z z₀ :=
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨z₀, mem_univ z₀⟩
  have hmap_wloop : ∀ {x y : Z} (q : Path x y) (V : Set Z) (hzV : z₀ ∈ V)
      (hx : x ∈ V) (hy : y ∈ V) (hq : ∀ t, q t ∈ V)
      (hwx : ∀ t, w x t ∈ V) (hwy : ∀ t, w y t ∈ V),
      eU (wLoop w univ (mem_univ z₀) q (mem_univ x) (mem_univ y) (fun _ ↦ mem_univ _)
        (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _)) =
      FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨z₀, hzV⟩
        (wLoop w V hzV q hx hy hq hwx hwy) := by
    intro x y q V hzV hx hy hq hwx hwy
    apply Quotient.sound
    have heq : ((liftPathToSet (w x) (mem_univ z₀) (mem_univ x) (fun _ ↦ mem_univ _)).trans
        ((liftPathToSet q (mem_univ x) (mem_univ y) (fun _ ↦ mem_univ _)).trans
          (liftPathToSet (w y) (mem_univ z₀) (mem_univ y) (fun _ ↦ mem_univ _)).symm)).map
        continuous_subtype_val =
      ((liftPathToSet (w x) hzV hx hwx).trans
        ((liftPathToSet q hx hy hq).trans (liftPathToSet (w y) hzV hy hwy).symm)).map
        continuous_subtype_val := by
      ext t; simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply,
        liftPathToSet, Path.coe_mk_mk]
      split_ifs <;> rfl
    dsimp only; rw [heq]
  have h0eq : (0 : ℝ) + ((0 : ℝ) / (N : ℝ)) * (1 - 0) = 0 := by simp
  have h1eq : (0 : ℝ) + ((N : ℝ) / (N : ℝ)) * (1 - 0) = 1 := by simp [div_self hNp]
  have hlhs : eU (wLoop w univ (mem_univ z₀)
      (subPath p p.continuous
        (show 0 ≤ (0 : ℝ) + (((0 : ℕ) : ℝ) / (N : ℝ)) * (1 - 0) by positivity)
        (show (0 : ℝ) + ((N : ℝ) / (N : ℝ)) * (1 - 0) ≤ 1 by rw [h1eq])
        (show (0 : ℝ) + (((0 : ℕ) : ℝ) / (N : ℝ)) * (1 - 0) ≤
          (0 : ℝ) + ((N : ℝ) / (N : ℝ)) * (1 - 0) by rw [Nat.cast_zero, h0eq, h1eq]; exact zero_le_one))
      (mem_univ _) (mem_univ _) (fun _ ↦ mem_univ _)
      (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _)) = FundamentalGroup.fromPath ⟦p⟧ := by
    let t0 : I := ⟨(0 : ℝ) + (((0 : ℕ) : ℝ) / (N : ℝ)) * (1 - 0),
      by rw [Nat.cast_zero, h0eq], by rw [Nat.cast_zero, h0eq]; exact zero_le_one⟩
    let t1 : I := ⟨(0 : ℝ) + ((N : ℝ) / (N : ℝ)) * (1 - 0),
      by rw [h1eq]; exact zero_le_one, by rw [h1eq]⟩
    have ht0 : t0 = 0 := by ext; change (0 : ℝ) + (((0 : ℕ) : ℝ) / (N : ℝ)) * (1 - 0) = 0; simp
    have ht1 : t1 = 1 := by ext; exact h1eq
    have hp0 : p t0 = z₀ := by rw [ht0]; exact p.source
    have hp1 : p t1 = z₀ := by rw [ht1]; exact p.target
    apply Quotient.sound
    dsimp only
    let q0 : Path (p t0) (p t1) := subPath p p.continuous
      (by positivity) (by rw [h1eq]) (by rw [Nat.cast_zero, h0eq, h1eq]; exact zero_le_one)
    have hq0 : ∀ s : I, q0 s = p s := fun s ↦ by
      change p ⟨_, _⟩ = p s; congr 1; ext
      change (1 - (s : ℝ)) * ((0 : ℝ) + (((0 : ℕ) : ℝ) / (N : ℝ)) * (1 - 0)) +
        (s : ℝ) * ((0 : ℝ) + ((N : ℝ) / (N : ℝ)) * (1 - 0)) = (s : ℝ)
      rw [Nat.cast_zero, h0eq, h1eq]; ring
    have hw_s : ∀ s : I, w (p t0) s = z₀ := fun s ↦ by rw [hp0, hw0]; rfl
    have hw_t : ∀ s : I, w (p t1) s = z₀ := fun s ↦ by rw [hp1, hw0]; rfl
    have hpath : ((liftPathToSet (w (p t0)) (mem_univ z₀) (mem_univ _) (fun _ ↦ mem_univ _)).trans
        ((liftPathToSet q0 (mem_univ _) (mem_univ _) (fun _ ↦ mem_univ _)).trans
          (liftPathToSet (w (p t1)) (mem_univ z₀) (mem_univ _) (fun _ ↦ mem_univ _)).symm)).map
        continuous_subtype_val =
      (Path.refl z₀).trans (p.trans (Path.refl z₀).symm) := by
      ext t
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply,
        liftPathToSet, Path.coe_mk_mk, hw_s, hw_t, Path.refl_apply, hq0]
      split_ifs <;> rfl
    rw [hpath]; simp only [Path.refl_symm]
    exact (Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl _)
  have hprod : FundamentalGroup.fromPath ⟦p⟧ =
      (((List.range N).reverse.map fun r ↦
        if hr : r + 1 ≤ N then
          eU (wLoop w univ (mem_univ z₀)
            (subPath p p.continuous
              (show 0 ≤ (0 : ℝ) + ((r : ℝ) / (N : ℝ)) * (1 - 0) by positivity)
              (show (0 : ℝ) + (((r + 1 : ℕ) : ℝ) / (N : ℝ)) * (1 - 0) ≤ 1 by
                simpa using div_le_one_of_le hr)
              (show (0 : ℝ) + ((r : ℝ) / (N : ℝ)) * (1 - 0) ≤
                (0 : ℝ) + (((r + 1 : ℕ) : ℝ) / (N : ℝ)) * (1 - 0) by
                simpa using div_le_div_nat (Nat.le_succ r)))
            (mem_univ _) (mem_univ _) (fun _ ↦ mem_univ _)
            (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _))
        else 1).prod) := by
    refine hlhs.symm.trans ((congr_arg eU hfac).trans ?_)
    rw [map_list_prod, List.map_map]; congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    dsimp [Function.comp]; split_ifs with hr
    · rfl
    · exact map_one eU
  change FundamentalGroup.fromPath ⟦p⟧ ∈ Hsub
  rw [hprod]
  refine Hsub.list_prod_mem fun x hx ↦ ?_
  obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hx
  have hrN : r < N := List.mem_range.mp (List.mem_reverse.mp hr_mem)
  rw [dif_pos (by omega : r + 1 ≤ N)]
  have hsub_eq : ∀ t : I,
      (t : ℝ) ∈ Icc ((0 : ℝ) + ((r : ℝ) / (N : ℝ)) * (1 - 0))
        ((0 : ℝ) + (((r + 1 : ℕ) : ℝ) / (N : ℝ)) * (1 - 0)) →
      (t : ℝ) ∈ Icc ((r : ℝ) / (N : ℝ)) (((r + 1 : ℕ) : ℝ) / (N : ℝ)) := by
    intro t ht; simpa using ht
  have hl_mem : ((r : ℝ) / (N : ℝ)) ∈
      Icc ((r : ℝ) / (N : ℝ)) (((r + 1 : ℕ) : ℝ) / (N : ℝ)) :=
    ⟨le_refl _, div_le_div_nat (Nat.le_succ r)⟩
  have hr_mem' : (((r + 1 : ℕ) : ℝ) / (N : ℝ)) ∈
      Icc ((r : ℝ) / (N : ℝ)) (((r + 1 : ℕ) : ℝ) / (N : ℝ)) :=
    ⟨div_le_div_nat (Nat.le_succ r), le_refl _⟩
  have hlI : (0 : ℝ) + ((r : ℝ) / (N : ℝ)) * (1 - 0) ∈ I :=
    ⟨by positivity, by simpa using div_le_one_of_le (Nat.le_of_lt hrN)⟩
  have hrI : (0 : ℝ) + (((r + 1 : ℕ) : ℝ) / (N : ℝ)) * (1 - 0) ∈ I :=
    ⟨by positivity, by simpa using div_le_one_of_le (Nat.succ_le_of_lt hrN)⟩
  have hlr : (0 : ℝ) + ((r : ℝ) / (N : ℝ)) * (1 - 0) ≤
      (0 : ℝ) + (((r + 1 : ℕ) : ℝ) / (N : ℝ)) * (1 - 0) := by
    simpa using div_le_div_nat (Nat.le_succ r)
  rcases hseg r hrN with hU | hU
  · have hx1 : p ⟨(0 : ℝ) + ((r : ℝ) / (N : ℝ)) * (1 - 0), hlI⟩ ∈ U₁ :=
      hU _ (by simpa using hl_mem)
    have hy1 : p ⟨(0 : ℝ) + (((r + 1 : ℕ) : ℝ) / (N : ℝ)) * (1 - 0), hrI⟩ ∈ U₁ :=
      hU _ (by simpa using hr_mem')
    rw [hmap_wloop _ U₁ hz₀.1 hx1 hy1
      (fun s ↦ hU _ (hsub_eq _ (affine_mem_sub hlr s)))
      (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ hx1)
      (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ hy1)]
    exact Subgroup.mem_sup_left ⟨_, rfl⟩
  · have hx2 : p ⟨(0 : ℝ) + ((r : ℝ) / (N : ℝ)) * (1 - 0), hlI⟩ ∈ U₂ :=
      hU _ (by simpa using hl_mem)
    have hy2 : p ⟨(0 : ℝ) + (((r + 1 : ℕ) : ℝ) / (N : ℝ)) * (1 - 0), hrI⟩ ∈ U₂ :=
      hU _ (by simpa using hr_mem')
    rw [hmap_wloop _ U₂ hz₀.2 hx2 hy2
      (fun s ↦ hU _ (hsub_eq _ (affine_mem_sub hlr s)))
      (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ hx2)
      (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ hy2)]
    exact Subgroup.mem_sup_right ⟨_, rfl⟩

private lemma svk_subsingleton (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ)
    (hz₀ : z₀ ∈ U₁ ∩ U₂) (h₁ : SimplyConnectedSpace U₁) (h₂ : SimplyConnectedSpace U₂)
    (h₁₂ : IsPathConnected (U₁ ∩ U₂)) :
    Subsingleton (FundamentalGroup Z z₀) := by
  have hp₁ : IsPathConnected U₁ := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hp₂ : IsPathConnected U₂ := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hcl := svk_closure hU₁ hU₂ hcov hz₀ hp₁ hp₂ h₁₂
  let i₁ : C(U₁, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let i₂ : C(U₂, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  have hr₁ : (FundamentalGroup.map i₁ ⟨z₀, hz₀.1⟩).range = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a 1, map_one]; exact Subgroup.one_mem ⊥
  have hr₂ : (FundamentalGroup.map i₂ ⟨z₀, hz₀.2⟩).range = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a 1, map_one]; exact Subgroup.one_mem ⊥
  have hbot : (⊤ : Subgroup (FundamentalGroup Z z₀)) = ⊥ := by
    rw [← hcl, hr₁, hr₂, bot_sup_eq, Subgroup.closure_eq]
  refine ⟨fun a b ↦ ?_⟩
  have ha : a = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top a)
  have hb : b = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top b)
  rw [ha, hb]

private def edgeEval {G : Type*} [Group G] (hcov : U₁ ∪ U₂ = univ) (hz₀ : z₀ ∈ U₁ ∩ U₂)
    (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂) (h₁₂ : IsPathConnected (U₁ ∩ U₂))
    (ψ₁ : FundamentalGroup U₁ ⟨z₀, hz₀.1⟩ →* G)
    (ψ₂ : FundamentalGroup U₂ ⟨z₀, hz₀.2⟩ →* G)
    {x y : Z} (p : Path x y) : G := by
  classical
  let w := mkWhisker hcov hz₀ h₁ h₂ h₁₂
  exact if hp₁ : ∀ t : I, p t ∈ U₁ then
    ψ₁ (wLoop w U₁ hz₀.1 p (p.source ▸ hp₁ 0) (p.target ▸ hp₁ 1) hp₁
      (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ (p.source ▸ hp₁ 0))
      (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ (p.target ▸ hp₁ 1)))
  else if hp₂ : ∀ t : I, p t ∈ U₂ then
    ψ₂ (wLoop w U₂ hz₀.2 p (p.source ▸ hp₂ 0) (p.target ▸ hp₂ 1) hp₂
      (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ (p.source ▸ hp₂ 0))
      (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ (p.target ▸ hp₂ 1)))
  else 1

private lemma edgeEval_eq_left {G : Type*} [Group G] (hcov : U₁ ∪ U₂ = univ)
    (hz₀ : z₀ ∈ U₁ ∩ U₂) (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂)
    (h₁₂ : IsPathConnected (U₁ ∩ U₂))
    (ψ₁ : FundamentalGroup U₁ ⟨z₀, hz₀.1⟩ →* G)
    (ψ₂ : FundamentalGroup U₂ ⟨z₀, hz₀.2⟩ →* G)
    {x y : Z} (p : Path x y) (hp₁ : ∀ t : I, p t ∈ U₁) :
    edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ p =
      ψ₁ (wLoop (mkWhisker hcov hz₀ h₁ h₂ h₁₂) U₁ hz₀.1 p
        (p.source ▸ hp₁ 0) (p.target ▸ hp₁ 1) hp₁
        (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ (p.source ▸ hp₁ 0))
        (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ (p.target ▸ hp₁ 1))) := by
  simp only [edgeEval, dif_pos hp₁]

private lemma edgeEval_eq_right {G : Type*} [Group G] (hcov : U₁ ∪ U₂ = univ)
    (hz₀ : z₀ ∈ U₁ ∩ U₂) (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂)
    (hsc : SimplyConnectedSpace (U₁ ∩ U₂ : Set Z))
    (ψ₁ : FundamentalGroup U₁ ⟨z₀, hz₀.1⟩ →* G)
    (ψ₂ : FundamentalGroup U₂ ⟨z₀, hz₀.2⟩ →* G)
    {x y : Z} (p : Path x y) (hp₂ : ∀ t : I, p t ∈ U₂) :
    let h₁₂ : IsPathConnected (U₁ ∩ U₂) :=
      isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ p =
      ψ₂ (wLoop (mkWhisker hcov hz₀ h₁ h₂ h₁₂) U₂ hz₀.2 p
        (p.source ▸ hp₂ 0) (p.target ▸ hp₂ 1) hp₂
        (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ (p.source ▸ hp₂ 0))
        (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ (p.target ▸ hp₂ 1))) := by
  intro h₁₂
  let w := mkWhisker hcov hz₀ h₁ h₂ h₁₂
  by_cases hp₁ : ∀ t : I, p t ∈ U₁
  · rw [edgeEval_eq_left hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ p hp₁]
    have hp12 : ∀ t : I, p t ∈ U₁ ∩ U₂ := fun t ↦ ⟨hp₁ t, hp₂ t⟩
    have hx12 : x ∈ U₁ ∩ U₂ := p.source ▸ hp12 0
    have hy12 : y ∈ U₁ ∩ U₂ := p.target ▸ hp12 1
    let g12 : FundamentalGroup (U₁ ∩ U₂ : Set Z) ⟨z₀, hz₀⟩ :=
      wLoop w (U₁ ∩ U₂) hz₀ p hx12 hy12 hp12
        (mkWhisker_mem_inter hcov hz₀ h₁ h₂ h₁₂ hx12)
        (mkWhisker_mem_inter hcov hz₀ h₁ h₂ h₁₂ hy12)
    have hg12 : g12 = 1 := Subsingleton.elim g12 1
    let inc₁ : C((U₁ ∩ U₂ : Set Z), U₁) := ⟨fun u ↦ ⟨u.1, u.2.1⟩, by fun_prop⟩
    let inc₂ : C((U₁ ∩ U₂ : Set Z), U₂) := ⟨fun u ↦ ⟨u.1, u.2.2⟩, by fun_prop⟩
    have heq₁ : wLoop w U₁ hz₀.1 p hx12.1 hy12.1 hp₁
        (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ hx12.1)
        (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ hy12.1) =
        FundamentalGroup.map inc₁ ⟨z₀, hz₀⟩ g12 := by
      apply Quotient.sound
      dsimp only
      have : ((liftPathToSet (w x) hz₀ hx12
          (mkWhisker_mem_inter hcov hz₀ h₁ h₂ h₁₂ hx12)).trans
          ((liftPathToSet p hx12 hy12 hp12).trans
            (liftPathToSet (w y) hz₀ hy12
              (mkWhisker_mem_inter hcov hz₀ h₁ h₂ h₁₂ hy12)).symm)).map inc₁.continuous =
        (liftPathToSet (w x) hz₀.1 hx12.1
          (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ hx12.1)).trans
          ((liftPathToSet p hx12.1 hy12.1 hp₁).trans
            (liftPathToSet (w y) hz₀.1 hy12.1
              (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ hy12.1)).symm) := by
        ext t; simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply,
          liftPathToSet, Path.coe_mk_mk, inc₁, ContinuousMap.coe_mk]
        split_ifs <;> rfl
      rw [this]
    have heq₂ : wLoop w U₂ hz₀.2 p hx12.2 hy12.2 hp₂
        (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ hx12.2)
        (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ hy12.2) =
        FundamentalGroup.map inc₂ ⟨z₀, hz₀⟩ g12 := by
      apply Quotient.sound
      dsimp only
      have : ((liftPathToSet (w x) hz₀ hx12
          (mkWhisker_mem_inter hcov hz₀ h₁ h₂ h₁₂ hx12)).trans
          ((liftPathToSet p hx12 hy12 hp12).trans
            (liftPathToSet (w y) hz₀ hy12
              (mkWhisker_mem_inter hcov hz₀ h₁ h₂ h₁₂ hy12)).symm)).map inc₂.continuous =
        (liftPathToSet (w x) hz₀.2 hx12.2
          (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ hx12.2)).trans
          ((liftPathToSet p hx12.2 hy12.2 hp₂).trans
            (liftPathToSet (w y) hz₀.2 hy12.2
              (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ hy12.2)).symm) := by
        ext t; simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply,
          liftPathToSet, Path.coe_mk_mk, inc₂, ContinuousMap.coe_mk]
        split_ifs <;> rfl
      rw [this]
    rw [heq₁, heq₂, hg12, map_one, map_one, map_one, map_one]
  · simp only [edgeEval, dif_neg hp₁, dif_pos hp₂]

private lemma edgeEval_congr {G : Type*} [Group G] (hcov : U₁ ∪ U₂ = univ)
    (hz₀ : z₀ ∈ U₁ ∩ U₂) (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂)
    (h₁₂ : IsPathConnected (U₁ ∩ U₂))
    (ψ₁ : FundamentalGroup U₁ ⟨z₀, hz₀.1⟩ →* G)
    (ψ₂ : FundamentalGroup U₂ ⟨z₀, hz₀.2⟩ →* G)
    {x₁ y₁ x₂ y₂ : Z} (π₁ : Path x₁ y₁) (π₂ : Path x₂ y₂)
    (hpt : ∀ s : I, π₁ s = π₂ s) :
    edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ π₁ = edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ π₂ := by
  have hx : x₁ = x₂ := by rw [← π₁.source, ← π₂.source, hpt 0]
  have hy : y₁ = y₂ := by rw [← π₁.target, ← π₂.target, hpt 1]
  subst hx; subst hy
  have : π₁ = π₂ := by ext s; exact hpt s
  rw [this]

private lemma edgeEval_square {G : Type*} [Group G] (hcov : U₁ ∪ U₂ = univ)
    (hz₀ : z₀ ∈ U₁ ∩ U₂) (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂)
    (hsc : SimplyConnectedSpace (U₁ ∩ U₂ : Set Z))
    (ψ₁ : FundamentalGroup U₁ ⟨z₀, hz₀.1⟩ →* G)
    (ψ₂ : FundamentalGroup U₂ ⟨z₀, hz₀.2⟩ →* G)
    (H : I × I → Z) (hH : Continuous H) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 1) (ha : a₁ ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : b₂ ≤ 1) (hb : b₁ ≤ b₂)
    (hUV : (∀ u v : I, (u : ℝ) ∈ Icc a₁ a₂ → (v : ℝ) ∈ Icc b₁ b₂ → H (u, v) ∈ U₁) ∨
           (∀ u v : I, (u : ℝ) ∈ Icc a₁ a₂ → (v : ℝ) ∈ Icc b₁ b₂ → H (u, v) ∈ U₂)) :
    let h₁₂ : IsPathConnected (U₁ ∩ U₂) :=
      isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂
        (subPath (fun u ↦ H (u, ⟨b₂, hb₁.trans hb, hb₂⟩)) (by fun_prop) ha₁ ha₂ ha) *
      edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂
        (subPath (fun v ↦ H (⟨a₁, ha₁, ha.trans ha₂⟩, v)) (by fun_prop) hb₁ hb₂ hb) =
    edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂
        (subPath (fun v ↦ H (⟨a₂, ha₁.trans ha, ha₂⟩, v)) (by fun_prop) hb₁ hb₂ hb) *
      edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂
        (subPath (fun u ↦ H (u, ⟨b₁, hb₁, hb.trans hb₂⟩)) (by fun_prop) ha₁ ha₂ ha) := by
  intro h₁₂
  let w := mkWhisker hcov hz₀ h₁ h₂ h₁₂
  let bot := subPath (fun v ↦ H (⟨a₁, ha₁, ha.trans ha₂⟩, v)) (by fun_prop) hb₁ hb₂ hb
  let top := subPath (fun v ↦ H (⟨a₂, ha₁.trans ha, ha₂⟩, v)) (by fun_prop) hb₁ hb₂ hb
  let lft := subPath (fun u ↦ H (u, ⟨b₁, hb₁, hb.trans hb₂⟩)) (by fun_prop) ha₁ ha₂ ha
  let rgt := subPath (fun u ↦ H (u, ⟨b₂, hb₁.trans hb, hb₂⟩)) (by fun_prop) ha₁ ha₂ ha
  rcases hUV with hV | hV
  · have hh := square_homotopic_in H hH ha₁ ha₂ ha hb₁ hb₂ hb hV
    have h00 : H (⟨a₁, ha₁, ha.trans ha₂⟩, ⟨b₁, hb₁, hb.trans hb₂⟩) ∈ U₁ :=
      hV _ _ ⟨le_refl _, ha⟩ ⟨le_refl _, hb⟩
    have h01 : H (⟨a₁, ha₁, ha.trans ha₂⟩, ⟨b₂, hb₁.trans hb, hb₂⟩) ∈ U₁ :=
      hV _ _ ⟨le_refl _, ha⟩ ⟨hb, le_refl _⟩
    have h10 : H (⟨a₂, ha₁.trans ha, ha₂⟩, ⟨b₁, hb₁, hb.trans hb₂⟩) ∈ U₁ :=
      hV _ _ ⟨ha, le_refl _⟩ ⟨le_refl _, hb⟩
    have h11 : H (⟨a₂, ha₁.trans ha, ha₂⟩, ⟨b₂, hb₁.trans hb, hb₂⟩) ∈ U₁ :=
      hV _ _ ⟨ha, le_refl _⟩ ⟨hb, le_refl _⟩
    rw [edgeEval_eq_left hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ rgt
          (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨hb, le_refl _⟩),
        edgeEval_eq_left hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ bot
          (fun s ↦ hV _ _ ⟨le_refl _, ha⟩ (affine_mem_sub hb s)),
        edgeEval_eq_left hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ top
          (fun s ↦ hV _ _ ⟨ha, le_refl _⟩ (affine_mem_sub hb s)),
        edgeEval_eq_left hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ lft
          (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨le_refl _, hb⟩),
        ← map_mul, ← map_mul]
    congr 1
    have ht1 := wLoop_trans w U₁ hz₀.1 bot rgt h00 h01 h11
      (fun s ↦ hV _ _ ⟨le_refl _, ha⟩ (affine_mem_sub hb s))
      (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨hb, le_refl _⟩)
      (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ h00)
      (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ h01)
      (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ h11)
    have ht2 := wLoop_trans w U₁ hz₀.1 lft top h00 h10 h11
      (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨le_refl _, hb⟩)
      (fun s ↦ hV _ _ ⟨ha, le_refl _⟩ (affine_mem_sub hb s))
      (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ h00)
      (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ h10)
      (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ h11)
    have hbr : ∀ s, (bot.trans rgt) s ∈ U₁ := fun s ↦ by
      rw [Path.trans_apply]; split_ifs
      · exact hV _ _ ⟨le_refl _, ha⟩ (affine_mem_sub hb _)
      · exact hV _ _ (affine_mem_sub ha _) ⟨hb, le_refl _⟩
    have hlt : ∀ s, (lft.trans top) s ∈ U₁ := fun s ↦ by
      rw [Path.trans_apply]; split_ifs
      · exact hV _ _ (affine_mem_sub ha _) ⟨le_refl _, hb⟩
      · exact hV _ _ ⟨ha, le_refl _⟩ (affine_mem_sub hb _)
    refine ht1.symm.trans ((wLoop_of_homotopic w U₁ hz₀.1 (bot.trans rgt) (lft.trans top)
      h00 h11 hbr hlt _ _ ?_).trans ht2)
    have he1 : liftPathToSet (bot.trans rgt) h00 h11 hbr =
        (liftPathToSet bot h00 h01 (fun s ↦ hV _ _ ⟨le_refl _, ha⟩ (affine_mem_sub hb s))).trans
          (liftPathToSet rgt h01 h11 (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨hb, le_refl _⟩)) := by
      ext s; simp only [liftPathToSet, Path.trans_apply, Path.coe_mk_mk]; split_ifs <;> rfl
    have he2 : liftPathToSet (lft.trans top) h00 h11 hlt =
        (liftPathToSet lft h00 h10 (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨le_refl _, hb⟩)).trans
          (liftPathToSet top h10 h11 (fun s ↦ hV _ _ ⟨ha, le_refl _⟩ (affine_mem_sub hb s))) := by
      ext s; simp only [liftPathToSet, Path.trans_apply, Path.coe_mk_mk]; split_ifs <;> rfl
    rw [he1, he2]; exact hh
  · have hh := square_homotopic_in H hH ha₁ ha₂ ha hb₁ hb₂ hb hV
    have h00 : H (⟨a₁, ha₁, ha.trans ha₂⟩, ⟨b₁, hb₁, hb.trans hb₂⟩) ∈ U₂ :=
      hV _ _ ⟨le_refl _, ha⟩ ⟨le_refl _, hb⟩
    have h01 : H (⟨a₁, ha₁, ha.trans ha₂⟩, ⟨b₂, hb₁.trans hb, hb₂⟩) ∈ U₂ :=
      hV _ _ ⟨le_refl _, ha⟩ ⟨hb, le_refl _⟩
    have h10 : H (⟨a₂, ha₁.trans ha, ha₂⟩, ⟨b₁, hb₁, hb.trans hb₂⟩) ∈ U₂ :=
      hV _ _ ⟨ha, le_refl _⟩ ⟨le_refl _, hb⟩
    have h11 : H (⟨a₂, ha₁.trans ha, ha₂⟩, ⟨b₂, hb₁.trans hb, hb₂⟩) ∈ U₂ :=
      hV _ _ ⟨ha, le_refl _⟩ ⟨hb, le_refl _⟩
    rw [edgeEval_eq_right hcov hz₀ h₁ h₂ hsc ψ₁ ψ₂ rgt
          (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨hb, le_refl _⟩),
        edgeEval_eq_right hcov hz₀ h₁ h₂ hsc ψ₁ ψ₂ bot
          (fun s ↦ hV _ _ ⟨le_refl _, ha⟩ (affine_mem_sub hb s)),
        edgeEval_eq_right hcov hz₀ h₁ h₂ hsc ψ₁ ψ₂ top
          (fun s ↦ hV _ _ ⟨ha, le_refl _⟩ (affine_mem_sub hb s)),
        edgeEval_eq_right hcov hz₀ h₁ h₂ hsc ψ₁ ψ₂ lft
          (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨le_refl _, hb⟩),
        ← map_mul, ← map_mul]
    congr 1
    have ht1 := wLoop_trans w U₂ hz₀.2 bot rgt h00 h01 h11
      (fun s ↦ hV _ _ ⟨le_refl _, ha⟩ (affine_mem_sub hb s))
      (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨hb, le_refl _⟩)
      (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ h00)
      (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ h01)
      (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ h11)
    have ht2 := wLoop_trans w U₂ hz₀.2 lft top h00 h10 h11
      (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨le_refl _, hb⟩)
      (fun s ↦ hV _ _ ⟨ha, le_refl _⟩ (affine_mem_sub hb s))
      (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ h00)
      (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ h10)
      (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ h11)
    have hbr : ∀ s, (bot.trans rgt) s ∈ U₂ := fun s ↦ by
      rw [Path.trans_apply]; split_ifs
      · exact hV _ _ ⟨le_refl _, ha⟩ (affine_mem_sub hb _)
      · exact hV _ _ (affine_mem_sub ha _) ⟨hb, le_refl _⟩
    have hlt : ∀ s, (lft.trans top) s ∈ U₂ := fun s ↦ by
      rw [Path.trans_apply]; split_ifs
      · exact hV _ _ (affine_mem_sub ha _) ⟨le_refl _, hb⟩
      · exact hV _ _ ⟨ha, le_refl _⟩ (affine_mem_sub hb _)
    refine ht1.symm.trans ((wLoop_of_homotopic w U₂ hz₀.2 (bot.trans rgt) (lft.trans top)
      h00 h11 hbr hlt _ _ ?_).trans ht2)
    have he1 : liftPathToSet (bot.trans rgt) h00 h11 hbr =
        (liftPathToSet bot h00 h01 (fun s ↦ hV _ _ ⟨le_refl _, ha⟩ (affine_mem_sub hb s))).trans
          (liftPathToSet rgt h01 h11 (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨hb, le_refl _⟩)) := by
      ext s; simp only [liftPathToSet, Path.trans_apply, Path.coe_mk_mk]; split_ifs <;> rfl
    have he2 : liftPathToSet (lft.trans top) h00 h11 hlt =
        (liftPathToSet lft h00 h10 (fun s ↦ hV _ _ (affine_mem_sub ha s) ⟨le_refl _, hb⟩)).trans
          (liftPathToSet top h10 h11 (fun s ↦ hV _ _ ⟨ha, le_refl _⟩ (affine_mem_sub hb s))) := by
      ext s; simp only [liftPathToSet, Path.trans_apply, Path.coe_mk_mk]; split_ifs <;> rfl
    rw [he1, he2]; exact hh

private def isGoodSubdiv (U₁ U₂ : Set Z) (γ : I → Z) (N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ j < N,
    (∀ t : I, (t : ℝ) ∈ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) → γ t ∈ U₁) ∨
    (∀ t : I, (t : ℝ) ∈ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) → γ t ∈ U₂)

private def svkChain {G : Type*} [Group G] (hcov : U₁ ∪ U₂ = univ)
    (hz₀ : z₀ ∈ U₁ ∩ U₂) (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂)
    (h₁₂ : IsPathConnected (U₁ ∩ U₂))
    (ψ₁ : FundamentalGroup U₁ ⟨z₀, hz₀.1⟩ →* G)
    (ψ₂ : FundamentalGroup U₂ ⟨z₀, hz₀.2⟩ →* G)
    (γ : I → Z) (hγ : Continuous γ) (N : ℕ) : G :=
  ((List.range N).reverse.map fun j ↦
    if hj : j + 1 ≤ N then
      edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂
        (subPath γ hγ (by positivity) (div_le_one_of_le hj) (div_le_div_nat (Nat.le_succ j)))
    else 1).prod

private lemma svkChain_refine {G : Type*} [Group G] (hcov : U₁ ∪ U₂ = univ)
    (hz₀ : z₀ ∈ U₁ ∩ U₂) (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂)
    (hsc : SimplyConnectedSpace (U₁ ∩ U₂ : Set Z))
    (ψ₁ : FundamentalGroup U₁ ⟨z₀, hz₀.1⟩ →* G)
    (ψ₂ : FundamentalGroup U₂ ⟨z₀, hz₀.2⟩ →* G)
    (γ : I → Z) (hγ : Continuous γ) {N k : ℕ}
    (hg : isGoodSubdiv U₁ U₂ γ N) (hk : 1 ≤ k) :
    let h₁₂ : IsPathConnected (U₁ ∩ U₂) :=
      isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    svkChain hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ γ hγ N =
      svkChain hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ γ hγ (N * k) := by
  intro h₁₂
  let w := mkWhisker hcov hz₀ h₁ h₂ h₁₂
  let ev : ∀ {x y : Z}, Path x y → G := fun p ↦ edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ p
  have hkp : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hev_sub : ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b),
      ((∀ t : I, (t : ℝ) ∈ Icc a b → γ t ∈ U₁) ∨ (∀ t : I, (t : ℝ) ∈ Icc a b → γ t ∈ U₂)) →
      ev (subPath γ hγ ha hb hab) =
        ((List.range k).reverse.map fun r ↦
          if hr : r + 1 ≤ k then
            ev (subPath γ hγ
              (add_nonneg ha (mul_nonneg (by positivity) (sub_nonneg.mpr hab)))
              (by have := div_le_one_of_le hr; nlinarith)
              (add_le_add_right (mul_le_mul_of_nonneg_right (div_le_div_nat (Nat.le_succ r))
                (sub_nonneg.mpr hab)) a))
          else 1).prod := by
    intro a b ha hb hab hU
    have h0eq : a + (((0 : ℕ) : ℝ) / (k : ℝ)) * (b - a) = a := by simp
    have h1eq : a + ((k : ℝ) / (k : ℝ)) * (b - a) = b := by simp [div_self hkp]
    have hp0k_le : a + (((0 : ℕ) : ℝ) / (k : ℝ)) * (b - a) ≤
        a + ((k : ℝ) / (k : ℝ)) * (b - a) := by rw [h0eq, h1eq]; exact hab
    let p0k := subPath γ hγ
      (show 0 ≤ a + (((0 : ℕ) : ℝ) / (k : ℝ)) * (b - a) by rw [h0eq]; exact ha)
      (show a + ((k : ℝ) / (k : ℝ)) * (b - a) ≤ 1 by rw [h1eq]; exact hb)
      hp0k_le
    have h0m : a + (((0 : ℕ) : ℝ) / (k : ℝ)) * (b - a) ∈ Icc a b := by
      rw [h0eq]; exact ⟨le_refl a, hab⟩
    have h1m : a + ((k : ℝ) / (k : ℝ)) * (b - a) ∈ Icc a b := by
      rw [h1eq]; exact ⟨hab, le_refl b⟩
    have hp0k_sub : ∀ s : I,
        (1 - (s : ℝ)) * (a + (((0 : ℕ) : ℝ) / (k : ℝ)) * (b - a)) +
          (s : ℝ) * (a + ((k : ℝ) / (k : ℝ)) * (b - a)) ∈ Icc a b := fun s ↦ by
      have hm := affine_mem_sub hp0k_le s
      exact ⟨h0m.1.trans hm.1, hm.2.trans h1m.2⟩
    have hcongr : ev (subPath γ hγ ha hb hab) = ev p0k :=
      edgeEval_congr hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ _ _ fun s ↦ by
        change γ ⟨_, _⟩ = γ ⟨_, _⟩; congr 1; ext
        change (1 - (s : ℝ)) * a + (s : ℝ) * b =
          (1 - (s : ℝ)) * (a + (((0 : ℕ) : ℝ) / (k : ℝ)) * (b - a)) +
            (s : ℝ) * (a + ((k : ℝ) / (k : ℝ)) * (b - a))
        rw [h0eq, h1eq]
    rw [hcongr]
    rcases hU with hV | hV
    · have hfac := congr_arg ψ₁ (prefix_subPath_factor w U₁ hz₀.1 γ hγ ha hb hab hV
        (fun _ hx ↦ mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ hx) k k (le_refl k) hk)
      rw [map_list_prod, List.map_map] at hfac
      have hl : ev p0k = ψ₁ (wLoop w U₁ hz₀.1 p0k
          (hV _ h0m) (hV _ h1m) (fun s ↦ hV _ (hp0k_sub s))
          (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ (hV _ h0m))
          (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ (hV _ h1m))) :=
        edgeEval_eq_left hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ p0k (fun s ↦ hV _ (hp0k_sub s))
      refine hl.trans (hfac.trans ?_); congr 1
      refine List.map_congr_left fun r _ ↦ ?_
      dsimp [Function.comp]
      split_ifs with hr
      · symm; refine edgeEval_eq_left hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ _ fun s ↦ hV _ ?_
        have h1 := affine_mem_sub (add_le_add_right
          (mul_le_mul_of_nonneg_right (div_le_div_nat (N := k) (Nat.le_succ r))
            (sub_nonneg.mpr hab)) a) s
        have h2 : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) := by positivity
        have h3 : ((r + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le hr
        exact ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
      · exact map_one ψ₁
    · have hfac := congr_arg ψ₂ (prefix_subPath_factor w U₂ hz₀.2 γ hγ ha hb hab hV
        (fun _ hx ↦ mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ hx) k k (le_refl k) hk)
      rw [map_list_prod, List.map_map] at hfac
      have hl : ev p0k = ψ₂ (wLoop w U₂ hz₀.2 p0k
          (hV _ h0m) (hV _ h1m) (fun s ↦ hV _ (hp0k_sub s))
          (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ (hV _ h0m))
          (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ (hV _ h1m))) :=
        edgeEval_eq_right hcov hz₀ h₁ h₂ hsc ψ₁ ψ₂ p0k (fun s ↦ hV _ (hp0k_sub s))
      refine hl.trans (hfac.trans ?_); congr 1
      refine List.map_congr_left fun r _ ↦ ?_
      dsimp [Function.comp]
      split_ifs with hr
      · symm; refine edgeEval_eq_right hcov hz₀ h₁ h₂ hsc ψ₁ ψ₂ _ fun s ↦ hV _ ?_
        have h1 := affine_mem_sub (add_le_add_right
          (mul_le_mul_of_nonneg_right (div_le_div_nat (N := k) (Nat.le_succ r))
            (sub_nonneg.mpr hab)) a) s
        have h2 : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) := by positivity
        have h3 : ((r + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le hr
        exact ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
      · exact map_one ψ₂
  obtain ⟨hN, hseg⟩ := hg
  have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  suffices ∀ m ≤ N,
      ((List.range m).reverse.map fun j ↦
        if hj : j + 1 ≤ N then
          ev (subPath γ hγ (by positivity) (div_le_one_of_le hj)
            (div_le_div_nat (Nat.le_succ j)))
        else 1).prod =
      ((List.range (m * k)).reverse.map fun q ↦
        if hq : q + 1 ≤ N * k then
          ev (subPath γ hγ (by positivity) (div_le_one_of_le hq)
            (div_le_div_nat (Nat.le_succ q)))
        else 1).prod from this N (le_refl N)
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hmN : m < N := Nat.lt_of_succ_le hm
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton, dif_pos hm,
      ih (Nat.le_of_lt hmN), Nat.succ_mul, List.range_add, List.reverse_append,
      List.map_append, List.prod_append]
    congr 1
    rw [hev_sub (by positivity) (div_le_one_of_le hm) (div_le_div_nat (Nat.le_succ m))
      (hseg m hmN), ← List.map_reverse, List.map_map]
    congr 1
    refine List.map_congr_left fun r hr_m ↦ ?_
    have hrk : r < k := List.mem_range.mp (List.mem_reverse.mp hr_m)
    have hmk : m * k + r + 1 ≤ N * k := by
      have := Nat.mul_le_mul_right k hm; linarith
    dsimp [Function.comp]
    rw [dif_pos (by omega : r + 1 ≤ k), dif_pos hmk]
    refine edgeEval_congr hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ _ _ fun s ↦ ?_
    dsimp [subPath]; congr 1; ext
    field_simp [hNp, hkp]; push_cast; ring

omit [TopologicalSpace Z] in
private lemma isGoodSubdiv_mul_right {γ : I → Z} {N₁ N₂ : ℕ}
    (h1 : isGoodSubdiv U₁ U₂ γ N₁) (hN₂ : 1 ≤ N₂) :
    isGoodSubdiv U₁ U₂ γ (N₁ * N₂) := by
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by have := h1.1; positivity), fun j hj ↦ ?_⟩
  have hdiv : j / N₂ < N₁ := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hN₁p : (0 : ℝ) < N₁ := by exact_mod_cast (show 0 < N₁ by linarith [h1.1])
  have hN₂p : (0 : ℝ) < N₂ := by exact_mod_cast (show 0 < N₂ by linarith)
  have hsub : Icc ((j : ℝ) / ((N₁ * N₂ : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((N₁ * N₂ : ℕ) : ℝ)) ⊆
      Icc (((j / N₂ : ℕ) : ℝ) / (N₁ : ℝ)) (((j / N₂ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) := by
    intro x hx
    have ha : ((j / N₂ : ℕ) : ℝ) * (N₂ : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self j N₂
    have hb : ((j + 1 : ℕ) : ℝ) ≤ ((j / N₂ + 1 : ℕ) : ℝ) * (N₂ : ℝ) := by
      exact_mod_cast (show j + 1 ≤ (j / N₂ + 1) * N₂ by
        rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hN₂)
    constructor
    · refine le_trans ?_ hx.1; push_cast
      rw [div_le_div_iff₀ hN₁p (mul_pos hN₁p hN₂p)]
      have := mul_le_mul_of_nonneg_right ha hN₁p.le; linarith
    · refine hx.2.trans ?_; rw [Nat.cast_mul]
      rw [div_le_div_iff₀ (mul_pos hN₁p hN₂p) hN₁p]
      calc ((j + 1 : ℕ) : ℝ) * (N₁ : ℝ)
          ≤ ((j / N₂ + 1 : ℕ) : ℝ) * (N₂ : ℝ) * (N₁ : ℝ) :=
            mul_le_mul_of_nonneg_right hb hN₁p.le
        _ = ((j / N₂ + 1 : ℕ) : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ)) := by ring
  exact (h1.2 (j / N₂) hdiv).imp (fun h t ht ↦ h t (hsub ht)) (fun h t ht ↦ h t (hsub ht))

private lemma svkChain_trans {G : Type*} [Group G] (hcov : U₁ ∪ U₂ = univ)
    (hz₀ : z₀ ∈ U₁ ∩ U₂) (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂)
    (h₁₂ : IsPathConnected (U₁ ∩ U₂))
    (ψ₁ : FundamentalGroup U₁ ⟨z₀, hz₀.1⟩ →* G)
    (ψ₂ : FundamentalGroup U₂ ⟨z₀, hz₀.2⟩ →* G)
    (p q : Path z₀ z₀) {M : ℕ}
    (hMp : isGoodSubdiv U₁ U₂ p M) (hMq : isGoodSubdiv U₁ U₂ q M) :
    isGoodSubdiv U₁ U₂ (q.trans p) (2 * M) ∧
    svkChain hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ (q.trans p) (q.trans p).continuous (2 * M) =
      svkChain hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ p p.continuous M *
      svkChain hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ q q.continuous M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by linarith [hMp.1])
  have hM0 : (M : ℝ) ≠ 0 := hMpos.ne'
  have h2t_le : ∀ {j : ℕ}, j < M → ∀ {t : I},
      (t : ℝ) ∈ Icc ((j : ℝ) / ((2 * M : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) →
      2 * (t : ℝ) ≤ 1 := by
    intro j hj t ht
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    have h2 : (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) := by simpa [Nat.cast_mul] using ht.2
    rw [le_div_iff₀ (by positivity)] at h2
    have : (t : ℝ) * (2 * (M : ℝ)) ≤ (M : ℝ) := h2.trans hj1
    nlinarith
  have h2t_ge : ∀ {j : ℕ} {t : I},
      (t : ℝ) ∈ Icc (((M + j : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))
        (((M + j + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) →
      0 ≤ 2 * (t : ℝ) - 1 := by
    intro j t ht
    have hmle : (M : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M j
    have h1 : ((M + j : ℕ) : ℝ) / (2 * (M : ℝ)) ≤ (t : ℝ) := by simpa [Nat.cast_mul] using ht.1
    rw [div_le_iff₀ (by positivity)] at h1
    have : (M : ℝ) ≤ (t : ℝ) * (2 * (M : ℝ)) := hmle.trans h1
    nlinarith
  have hleft : ∀ (j : ℕ) (hj : j < M) (t : I)
      (ht : (t : ℝ) ∈ Icc ((j : ℝ) / ((2 * M : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))),
      (q.trans p) t = q ⟨2 * (t : ℝ), mul_nonneg zero_le_two t.2.1, h2t_le hj ht⟩ := by
    intro j hj t ht
    have hle : (t : ℝ) ≤ 1 / 2 := by have := h2t_le hj ht; linarith
    rw [Path.trans_apply, dif_pos hle]
  have hright : ∀ (j : ℕ) (hj : j < M) (t : I)
      (ht : (t : ℝ) ∈ Icc (((M + j : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))
        (((M + j + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))),
      (q.trans p) t = p ⟨2 * (t : ℝ) - 1, h2t_ge ht, by linarith [t.2.2]⟩ := by
    intro j hj t ht
    have hge : 1 / 2 ≤ (t : ℝ) := by have := h2t_ge ht; linarith
    by_cases hle : (t : ℝ) ≤ 1 / 2
    · rw [Path.trans_apply, dif_pos hle]
      have h1' : (⟨2 * (t : ℝ), mul_nonneg zero_le_two t.2.1, by linarith⟩ : I) = 1 := by
        ext; change 2 * (t : ℝ) = 1; linarith
      have h0' : (⟨2 * (t : ℝ) - 1, h2t_ge ht, by linarith [t.2.2]⟩ : I) = 0 := by
        ext; change 2 * (t : ℝ) - 1 = 0; linarith
      rw [h1', h0', q.target, p.source]
    · rw [Path.trans_apply, dif_neg hle]
  refine ⟨⟨by have := hMp.1; omega, fun r hr ↦ ?_⟩, ?_⟩
  · by_cases hrM : r < M
    · have hmap : ∀ t : I,
          (t : ℝ) ∈ Icc ((r : ℝ) / ((2 * M : ℕ) : ℝ)) (((r + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) →
          2 * (t : ℝ) ∈ Icc ((r : ℝ) / (M : ℝ)) (((r + 1 : ℕ) : ℝ) / (M : ℝ)) := fun t ht ↦ by
        have h1 : (r : ℝ) / (2 * (M : ℝ)) ≤ (t : ℝ) := by simpa using ht.1
        have h2 : (t : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) := by simpa using ht.2
        rw [div_le_iff₀ (by positivity)] at h1; rw [le_div_iff₀ (by positivity)] at h2
        exact ⟨(div_le_iff₀ hMpos).mpr (by linarith), (le_div_iff₀ hMpos).mpr (by linarith)⟩
      exact (hMq.2 r hrM).imp
        (fun h t ht ↦ by rw [hleft r hrM t ht]; exact h _ (hmap t ht))
        (fun h t ht ↦ by rw [hleft r hrM t ht]; exact h _ (hmap t ht))
    · obtain ⟨j, rfl⟩ : ∃ j, r = M + j := ⟨r - M, by omega⟩
      have hjM : j < M := by omega
      have hmap : ∀ t : I,
          (t : ℝ) ∈ Icc (((M + j : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))
            (((M + j + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) →
          2 * (t : ℝ) - 1 ∈ Icc ((j : ℝ) / (M : ℝ)) (((j + 1 : ℕ) : ℝ) / (M : ℝ)) := fun t ht ↦ by
        have h1 : ((M + j : ℕ) : ℝ) / (2 * (M : ℝ)) ≤ (t : ℝ) := by simpa using ht.1
        have h2 : (t : ℝ) ≤ ((M + j + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) := by simpa using ht.2
        have h1' : (M : ℝ) + (j : ℝ) ≤ (t : ℝ) * (2 * (M : ℝ)) := by
          rw [div_le_iff₀ (by positivity)] at h1; push_cast at h1; linarith
        have h2' : (t : ℝ) * (2 * (M : ℝ)) ≤ (M : ℝ) + (j : ℝ) + 1 := by
          rw [le_div_iff₀ (by positivity)] at h2; push_cast at h2; linarith
        exact ⟨(div_le_iff₀ hMpos).mpr (by linarith),
          (le_div_iff₀ hMpos).mpr (by push_cast; linarith)⟩
      exact (hMp.2 j hjM).imp
        (fun h t ht ↦ by rw [hright j hjM t ht]; exact h _ (hmap t ht))
        (fun h t ht ↦ by rw [hright j hjM t ht]; exact h _ (hmap t ht))
  · dsimp [svkChain]
    rw [show 2 * M = M + M by omega, List.range_add, List.reverse_append, List.map_append,
      List.prod_append, ← List.map_reverse, List.map_map]
    congr 1
    · congr 1
      refine List.map_congr_left fun j hj_m ↦ ?_
      have hjM : j < M := List.mem_range.mp (List.mem_reverse.mp hj_m)
      dsimp [Function.comp]
      rw [dif_pos (by omega : M + j + 1 ≤ M + M), dif_pos (by omega : j + 1 ≤ M)]
      refine edgeEval_congr hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ _ _ fun s ↦ ?_
      have hmem := affine_mem_sub (div_le_div_nat (N := 2 * M) (Nat.le_succ (M + j))) s
      have hmem' : (1 - (s : ℝ)) * (((M + j : ℕ) : ℝ) / ((M + M : ℕ) : ℝ)) +
          (s : ℝ) * (((M + j + 1 : ℕ) : ℝ) / ((M + M : ℕ) : ℝ)) ∈
          Icc (((M + j : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))
            (((M + j + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) := by simpa [two_mul] using hmem
      dsimp [subPath]; rw [hright j hjM _ hmem']
      congr 1; ext; field_simp [hM0]; push_cast; ring
    · congr 1
      refine List.map_congr_left fun j hj_m ↦ ?_
      have hjM : j < M := List.mem_range.mp (List.mem_reverse.mp hj_m)
      rw [dif_pos (by omega : j + 1 ≤ M + M), dif_pos (by omega : j + 1 ≤ M)]
      refine edgeEval_congr hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ _ _ fun s ↦ ?_
      have hmem := affine_mem_sub (div_le_div_nat (N := 2 * M) (Nat.le_succ j)) s
      have hmem' : (1 - (s : ℝ)) * ((j : ℝ) / ((M + M : ℕ) : ℝ)) +
          (s : ℝ) * (((j + 1 : ℕ) : ℝ) / ((M + M : ℕ) : ℝ)) ∈
          Icc ((j : ℝ) / ((2 * M : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) := by
        simpa [two_mul] using hmem
      dsimp [subPath]; rw [hleft j hjM _ hmem']
      congr 1; ext; field_simp [hM0]; push_cast; ring

private lemma svk_lift {G : Type*} [Group G]
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ)
    (hz₀ : z₀ ∈ U₁ ∩ U₂) (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂)
    (hsc : SimplyConnectedSpace (U₁ ∩ U₂ : Set Z))
    (ψ₁ : FundamentalGroup U₁ ⟨z₀, hz₀.1⟩ →* G)
    (ψ₂ : FundamentalGroup U₂ ⟨z₀, hz₀.2⟩ →* G) :
    let i₁ : C(U₁, Z) := ⟨Subtype.val, continuous_subtype_val⟩
    let i₂ : C(U₂, Z) := ⟨Subtype.val, continuous_subtype_val⟩
    ∃ ψ : FundamentalGroup Z z₀ →* G,
      ψ.comp (FundamentalGroup.map i₁ ⟨z₀, hz₀.1⟩) = ψ₁ ∧
      ψ.comp (FundamentalGroup.map i₂ ⟨z₀, hz₀.2⟩) = ψ₂ := by
  intro i₁ i₂
  have h₁₂ : IsPathConnected (U₁ ∩ U₂) :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  let w := mkWhisker hcov hz₀ h₁ h₂ h₁₂
  have hw0 : w z₀ = Path.refl z₀ := mkWhisker_base hcov hz₀ h₁ h₂ h₁₂
  have hindep : ∀ (γ : I → Z) (hγ : Continuous γ) {N₁ N₂ : ℕ},
      isGoodSubdiv U₁ U₂ γ N₁ → isGoodSubdiv U₁ U₂ γ N₂ →
      svkChain hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ γ hγ N₁ =
        svkChain hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ γ hγ N₂ := fun γ hγ {_ _} h1 h2 ↦ by
    rw [svkChain_refine hcov hz₀ h₁ h₂ hsc ψ₁ ψ₂ γ hγ h1 h2.1,
        svkChain_refine hcov hz₀ h₁ h₂ hsc ψ₁ ψ₂ γ hγ h2 h1.1, mul_comm]
  have hev_const : ∀ (γ : I → Z) (hγ : Continuous γ) {a b : ℝ}
      (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b), (∀ t : I, γ t = z₀) →
      edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ (subPath γ hγ ha hb hab) = 1 := by
    intro γ hγ a b ha hb hab hc
    rw [edgeEval_congr hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ _ (Path.refl z₀) (fun s ↦ hc _),
        edgeEval_eq_left hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ (Path.refl z₀) (fun _ ↦ hz₀.1),
        wLoop_refl, map_one]
  let evalPath : Path z₀ z₀ → G := fun p ↦
    svkChain hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ p p.continuous
      (exists_lebesgue_N hU₁ hU₂ hcov p p.continuous).choose
  have hevalPath_eq : ∀ (p : Path z₀ z₀) {N : ℕ}, isGoodSubdiv U₁ U₂ p N →
      evalPath p = svkChain hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ p p.continuous N := fun p {_} hN ↦
    hindep p p.continuous (exists_lebesgue_N hU₁ hU₂ hcov p p.continuous).choose_spec hN
  have hhom : ∀ {p q : Path z₀ z₀}, Path.Homotopic p q → evalPath p = evalPath q := by
    rintro p q ⟨H⟩
    obtain ⟨N, hN, hgrid⟩ := exists_lebesgue_grid hU₁ hU₂ hcov H H.continuous
    have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    let ptI : ∀ m : ℕ, m ≤ N → I := fun m hm ↦
      ⟨(m : ℝ) / (N : ℝ), by positivity, div_le_one_of_le hm⟩
    let rowFn : ∀ i : ℕ, i ≤ N → I → Z := fun i hi v ↦ H (ptI i hi, v)
    let rowVal : ∀ i : ℕ, i ≤ N → G := fun i hi ↦
      svkChain hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ (rowFn i hi) (by dsimp [rowFn]; fun_prop) N
    have hrow_step : ∀ i (hi : i + 1 ≤ N), rowVal i (Nat.le_of_succ_le hi) = rowVal (i + 1) hi := by
      intro i hi
      have hpre : ∀ m (hm : m ≤ N),
          edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂
              (subPath (fun u ↦ H (u, ptI m hm)) (by fun_prop)
                (by positivity) (div_le_one_of_le hi) (div_le_div_nat (Nat.le_succ i))) *
            ((List.range m).reverse.map fun j ↦
              if hj : j + 1 ≤ N then
                edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂
                  (subPath (rowFn i (Nat.le_of_succ_le hi)) (by dsimp [rowFn]; fun_prop)
                    (by positivity) (div_le_one_of_le hj) (div_le_div_nat (Nat.le_succ j)))
              else 1).prod =
          ((List.range m).reverse.map fun j ↦
            if hj : j + 1 ≤ N then
              edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂
                (subPath (rowFn (i + 1) hi) (by dsimp [rowFn]; fun_prop)
                  (by positivity) (div_le_one_of_le hj) (div_le_div_nat (Nat.le_succ j)))
            else 1).prod *
            edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂
              (subPath (fun u ↦ H (u, ptI 0 (Nat.zero_le N))) (by fun_prop)
                (by positivity) (div_le_one_of_le hi) (div_le_div_nat (Nat.le_succ i))) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hsq := edgeEval_square hcov hz₀ h₁ h₂ hsc ψ₁ ψ₂ H H.continuous
            (a₁ := (i : ℝ) / N) (a₂ := ((i + 1 : ℕ) : ℝ) / N)
            (b₁ := (m : ℝ) / N) (b₂ := ((m + 1 : ℕ) : ℝ) / N)
            (by positivity) (div_le_one_of_le hi) (div_le_div_nat (Nat.le_succ i))
            (by positivity) (div_le_one_of_le hm) (div_le_div_nat (Nat.le_succ m))
            (hgrid i hi m hm)
          rw [List.range_succ, List.reverse_append, List.reverse_singleton,
            List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            dif_pos hm, dif_pos hm, ← mul_assoc, hsq, mul_assoc,
            ih (Nat.le_of_succ_le hm), ← mul_assoc]
      have hfull := hpre N (le_refl N)
      have hpt0 : ptI 0 (Nat.zero_le N) = 0 := by ext; simp [ptI]
      have hptN : ptI N (le_refl N) = 1 := by ext; simp [ptI, div_self hNp]
      have hv0 : edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂
          (subPath (fun u ↦ H (u, ptI 0 (Nat.zero_le N))) (by fun_prop)
            (by positivity) (div_le_one_of_le hi) (div_le_div_nat (Nat.le_succ i))) = 1 :=
        hev_const _ _ _ _ _ fun u ↦ by rw [hpt0]; exact (H.prop' u 0 (Or.inl rfl)).trans p.source
      have hvN : edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂
          (subPath (fun u ↦ H (u, ptI N (le_refl N))) (by fun_prop)
            (by positivity) (div_le_one_of_le hi) (div_le_div_nat (Nat.le_succ i))) = 1 :=
        hev_const _ _ _ _ _ fun u ↦ by rw [hptN]; exact (H.prop' u 1 (Or.inr rfl)).trans p.target
      rw [hv0, hvN, one_mul, mul_one] at hfull
      exact hfull
    have hrow_all : ∀ i (hi : i ≤ N), rowVal 0 (Nat.zero_le N) = rowVal i hi := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih => exact (ih (Nat.le_of_succ_le hi)).trans (hrow_step i hi)
    have hpt0 : ptI 0 (Nat.zero_le N) = 0 := by ext; simp [ptI]
    have hptN : ptI N (le_refl N) = 1 := by ext; simp [ptI, div_self hNp]
    have h0fn : rowFn 0 (Nat.zero_le N) = p := by
      ext v; dsimp [rowFn]; rw [hpt0]; exact H.map_zero_left v
    have hNfn : rowFn N (le_refl N) = q := by
      ext v; dsimp [rowFn]; rw [hptN]; exact H.map_one_left v
    have hp_g : isGoodSubdiv U₁ U₂ p N := by
      refine ⟨hN, fun j hj ↦ ?_⟩
      refine (hgrid 0 hN j hj).imp (fun h v hv ↦ ?_) (fun h v hv ↦ ?_)
      · have heq : p v = H (ptI 0 (Nat.zero_le N), v) := by
          rw [hpt0]; exact (H.map_zero_left v).symm
        rw [heq]; exact h (ptI 0 (Nat.zero_le N)) v ⟨le_refl _, div_le_div_nat (Nat.le_succ 0)⟩ hv
      · have heq : p v = H (ptI 0 (Nat.zero_le N), v) := by
          rw [hpt0]; exact (H.map_zero_left v).symm
        rw [heq]; exact h (ptI 0 (Nat.zero_le N)) v ⟨le_refl _, div_le_div_nat (Nat.le_succ 0)⟩ hv
    have hq_g : isGoodSubdiv U₁ U₂ q N := by
      refine ⟨hN, fun j hj ↦ ?_⟩
      refine (hgrid (N - 1) (by omega) j hj).imp (fun h v hv ↦ ?_) (fun h v hv ↦ ?_)
      · have heq : q v = H (ptI N (le_refl N), v) := by
          rw [hptN]; exact (H.map_one_left v).symm
        rw [heq]; exact h (ptI N (le_refl N)) v
          ⟨div_le_div_nat (by omega), by rw [Nat.sub_add_cancel hN]⟩ hv
      · have heq : q v = H (ptI N (le_refl N), v) := by
          rw [hptN]; exact (H.map_one_left v).symm
        rw [heq]; exact h (ptI N (le_refl N)) v
          ⟨div_le_div_nat (by omega), by rw [Nat.sub_add_cancel hN]⟩ hv
    have hr0 : rowVal 0 (Nat.zero_le N) = svkChain hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ p p.continuous N := by
      dsimp [rowVal]; congr 1
    have hrN : rowVal N (le_refl N) = svkChain hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ q q.continuous N := by
      dsimp [rowVal]; congr 1
    rw [hevalPath_eq p hp_g, hevalPath_eq q hq_g, ← hr0, ← hrN]
    exact hrow_all N (le_refl N)
  let ψFun : FundamentalGroup Z z₀ → G := Quotient.lift evalPath fun _ _ h ↦ hhom h
  have hmul : ∀ a b : FundamentalGroup Z z₀, ψFun (a * b) = ψFun a * ψFun b := by
    intro a b
    refine Quotient.inductionOn₂ a b fun p q ↦ ?_
    obtain ⟨N₁, hN₁⟩ := exists_lebesgue_N hU₁ hU₂ hcov p p.continuous
    obtain ⟨N₂, hN₂⟩ := exists_lebesgue_N hU₁ hU₂ hcov q q.continuous
    have hMp : isGoodSubdiv U₁ U₂ p (N₁ * N₂) := isGoodSubdiv_mul_right hN₁ hN₂.1
    have hMq : isGoodSubdiv U₁ U₂ q (N₁ * N₂) := by
      rw [mul_comm]; exact isGoodSubdiv_mul_right hN₂ hN₁.1
    obtain ⟨h2M, hch⟩ := svkChain_trans hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ p q hMp hMq
    change evalPath (q.trans p) = evalPath p * evalPath q
    rw [hevalPath_eq (q.trans p) h2M, hevalPath_eq p hMp, hevalPath_eq q hMq, hch]
  have hone : ψFun 1 = 1 := by
    change evalPath (Path.refl z₀) = 1
    rw [hevalPath_eq (Path.refl z₀) ⟨le_refl 1, fun _ _ ↦ Or.inl fun _ _ ↦ hz₀.1⟩]
    change (if hj : 0 + 1 ≤ 1 then edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ (subPath _ _ _ _ _) else 1) * 1 = _
    rw [dif_pos (le_refl 1), mul_one]
    exact hev_const _ _ _ _ _ fun _ ↦ rfl
  let ψ : FundamentalGroup Z z₀ →* G := { toFun := ψFun, map_one' := hone, map_mul' := hmul }
  refine ⟨ψ, MonoidHom.ext fun g ↦ ?_, MonoidHom.ext fun g ↦ ?_⟩
  · refine Quotient.inductionOn g fun α ↦ ?_
    let p : Path z₀ z₀ := α.map i₁.continuous
    change evalPath p = ψ₁ (FundamentalGroup.fromPath ⟦α⟧)
    rw [hevalPath_eq p ⟨le_refl 1, fun _ _ ↦ Or.inl fun t _ ↦ (α t).2⟩]
    change (if hj : 0 + 1 ≤ 1 then edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ (subPath _ _ _ _ _) else 1) * 1 = _
    rw [dif_pos (le_refl 1), mul_one]
    refine (edgeEval_congr hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ _ p
      (fun s ↦ by dsimp [subPath]; congr 1; ext; simp)).trans ?_
    rw [edgeEval_eq_left hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ p (fun s ↦ (α s).2)]
    congr 1; apply Quotient.sound
    have hw_z : ∀ s : I, w z₀ s = z₀ := fun s ↦ by rw [hw0]; rfl
    have heq : (liftPathToSet (w z₀) hz₀.1 hz₀.1
        (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ hz₀.1)).trans
        ((liftPathToSet p hz₀.1 hz₀.1 (fun s ↦ (α s).2)).trans
          (liftPathToSet (w z₀) hz₀.1 hz₀.1
            (mkWhisker_mem_left hcov hz₀ h₁ h₂ h₁₂ hz₀.1)).symm) =
      (Path.refl (⟨z₀, hz₀.1⟩ : U₁)).trans (α.trans (Path.refl (⟨z₀, hz₀.1⟩ : U₁)).symm) := by
      ext t
      simp only [Path.trans_apply, Path.symm_apply, liftPathToSet, Path.coe_mk_mk,
        hw_z, Path.refl_apply, p, Path.map_coe, Function.comp_apply, i₁, ContinuousMap.coe_mk]
    rw [heq]; simp only [Path.refl_symm]
    exact (Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl _)
  · refine Quotient.inductionOn g fun α ↦ ?_
    let p : Path z₀ z₀ := α.map i₂.continuous
    change evalPath p = ψ₂ (FundamentalGroup.fromPath ⟦α⟧)
    rw [hevalPath_eq p ⟨le_refl 1, fun _ _ ↦ Or.inr fun t _ ↦ (α t).2⟩]
    change (if hj : 0 + 1 ≤ 1 then edgeEval hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ (subPath _ _ _ _ _) else 1) * 1 = _
    rw [dif_pos (le_refl 1), mul_one]
    refine (edgeEval_congr hcov hz₀ h₁ h₂ h₁₂ ψ₁ ψ₂ _ p
      (fun s ↦ by dsimp [subPath]; congr 1; ext; simp)).trans ?_
    rw [edgeEval_eq_right hcov hz₀ h₁ h₂ hsc ψ₁ ψ₂ p (fun s ↦ (α s).2)]
    congr 1; apply Quotient.sound
    have hw_z : ∀ s : I, w z₀ s = z₀ := fun s ↦ by rw [hw0]; rfl
    have heq : (liftPathToSet (w z₀) hz₀.2 hz₀.2
        (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ hz₀.2)).trans
        ((liftPathToSet p hz₀.2 hz₀.2 (fun s ↦ (α s).2)).trans
          (liftPathToSet (w z₀) hz₀.2 hz₀.2
            (mkWhisker_mem_right hcov hz₀ h₁ h₂ h₁₂ hz₀.2)).symm) =
      (Path.refl (⟨z₀, hz₀.2⟩ : U₂)).trans (α.trans (Path.refl (⟨z₀, hz₀.2⟩ : U₂)).symm) := by
      ext t
      simp only [Path.trans_apply, Path.symm_apply, liftPathToSet, Path.coe_mk_mk,
        hw_z, Path.refl_apply, p, Path.map_coe, Function.comp_apply, i₂, ContinuousMap.coe_mk]
    rw [heq]; simp only [Path.refl_symm]
    exact (Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl _)

private lemma svk_freeGroup_succ {n : ℕ}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ)
    (hz₀ : z₀ ∈ U₁ ∩ U₂) (h₁ : IsPathConnected U₁) (h₂ : IsPathConnected U₂)
    (hsc : SimplyConnectedSpace (U₁ ∩ U₂ : Set Z))
    (e₁ : FundamentalGroup U₁ ⟨z₀, hz₀.1⟩ ≃* FreeGroup (Fin n))
    (e₂ : FundamentalGroup U₂ ⟨z₀, hz₀.2⟩ ≃* Multiplicative ℤ) :
    Nonempty (FundamentalGroup Z z₀ ≃* FreeGroup (Fin (n + 1))) := by
  let i₁ : C(U₁, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let i₂ : C(U₂, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let φ₁ := FundamentalGroup.map i₁ ⟨z₀, hz₀.1⟩
  let φ₂ := FundamentalGroup.map i₂ ⟨z₀, hz₀.2⟩
  let zHom : Multiplicative ℤ →* FreeGroup (Fin (n + 1)) :=
    { toFun := fun m ↦ (FreeGroup.of (Fin.last n)) ^ (Multiplicative.toAdd m)
      map_one' := zpow_zero _
      map_mul' := fun a b ↦ by rw [toAdd_mul, zpow_add] }
  let ψ₁ : FundamentalGroup U₁ ⟨z₀, hz₀.1⟩ →* FreeGroup (Fin (n + 1)) :=
    (FreeGroup.map Fin.castSucc).comp e₁.toMonoidHom
  let ψ₂ : FundamentalGroup U₂ ⟨z₀, hz₀.2⟩ →* FreeGroup (Fin (n + 1)) :=
    zHom.comp e₂.toMonoidHom
  obtain ⟨ψ, hψ₁, hψ₂⟩ := svk_lift hU₁ hU₂ hcov hz₀ h₁ h₂ hsc ψ₁ ψ₂
  let gen : Fin (n + 1) → FundamentalGroup Z z₀ :=
    Fin.lastCases (φ₂ (e₂.symm (Multiplicative.ofAdd 1)))
      (fun j ↦ φ₁ (e₁.symm (FreeGroup.of j)))
  let χ : FreeGroup (Fin (n + 1)) →* FundamentalGroup Z z₀ := FreeGroup.lift gen
  have hψχ : ψ.comp χ = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change ψ (χ (FreeGroup.of (Fin.last n))) = FreeGroup.of (Fin.last n)
      simp only [χ, FreeGroup.lift_apply_of, gen, Fin.lastCases_last]
      have h := DFunLike.congr_fun hψ₂ (e₂.symm (Multiplicative.ofAdd 1))
      simp only [MonoidHom.comp_apply, ψ₂, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply, zHom, MonoidHom.coe_mk, OneHom.coe_mk,
        toAdd_ofAdd, zpow_one] at h
      exact h
    · change ψ (χ (FreeGroup.of j.castSucc)) = FreeGroup.of j.castSucc
      simp only [χ, FreeGroup.lift_apply_of, gen, Fin.lastCases_castSucc]
      have h := DFunLike.congr_fun hψ₁ (e₁.symm (FreeGroup.of j))
      simp only [MonoidHom.comp_apply, ψ₁, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply, FreeGroup.map.of] at h
      exact h
  have hχψ₁ : (χ.comp ψ).comp φ₁ = φ₁ := by
    rw [MonoidHom.comp_assoc, hψ₁]
    suffices h : (χ.comp (FreeGroup.map Fin.castSucc)) = φ₁.comp e₁.symm.toMonoidHom by
      ext u
      have hu := DFunLike.congr_fun h (e₁ u)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hu
      exact hu
    apply FreeGroup.ext_hom; intro j
    simp [χ, gen]
  have hχψ₂ : (χ.comp ψ).comp φ₂ = φ₂ := by
    rw [MonoidHom.comp_assoc, hψ₂]
    ext u
    change χ ((FreeGroup.of (Fin.last n)) ^ Multiplicative.toAdd (e₂ u)) = φ₂ u
    rw [map_zpow]
    have hgen : χ (FreeGroup.of (Fin.last n)) = φ₂ (e₂.symm (Multiplicative.ofAdd 1)) := by
      simp [χ, gen]
    rw [hgen, ← map_zpow, ← map_zpow]
    have : (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd (e₂ u) = e₂ u := by
      change Multiplicative.ofAdd (Multiplicative.toAdd (e₂ u) • (1 : ℤ)) = e₂ u
      simp
    rw [this, e₂.symm_apply_apply]
  have hχψ : χ.comp ψ = MonoidHom.id _ := by
    have h₁₂ : IsPathConnected (U₁ ∩ U₂) :=
      isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    let eqS := MonoidHom.eqLocus (χ.comp ψ) (MonoidHom.id _)
    have hle : (φ₁.range ⊔ φ₂.range : Subgroup (FundamentalGroup Z z₀)) ≤ eqS := by
      refine sup_le ?_ ?_
      · rintro _ ⟨u, rfl⟩; exact DFunLike.congr_fun hχψ₁ u
      · rintro _ ⟨u, rfl⟩; exact DFunLike.congr_fun hχψ₂ u
    have hcl := svk_closure hU₁ hU₂ hcov hz₀ h₁ h₂ h₁₂
    dsimp only at hcl
    rw [Subgroup.closure_eq] at hcl
    refine MonoidHom.ext fun g ↦ ?_
    have hmem : g ∈ (φ₁.range ⊔ φ₂.range : Subgroup (FundamentalGroup Z z₀)) := by
      change g ∈ (FundamentalGroup.map i₁ ⟨z₀, hz₀.1⟩).range ⊔
        (FundamentalGroup.map i₂ ⟨z₀, hz₀.2⟩).range
      rw [hcl]; exact Subgroup.mem_top g
    exact hle hmem
  exact ⟨MulEquiv.mk'
    { toFun := ψ
      invFun := χ
      left_inv := fun g ↦ DFunLike.congr_fun hχψ g
      right_inv := fun w ↦ DFunLike.congr_fun hψχ w }
    (map_mul ψ)⟩

end SVK

/-! ### Module 2: Fundamental group of `Circle` and `ℂ \ {0}` -/

private lemma circle_exp_int_unique {m n : ℤ} (h : (m : ℝ) * (2 * π) = (n : ℝ) * (2 * π)) :
    m = n := by
  have h2 : (2 * π : ℝ) ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ h2 h

private def fundamentalGroupCircle :
    FundamentalGroup Circle (1 : Circle) ≃* Multiplicative ℤ := by
  have cov := Circle.isCoveringMap_exp
  have h0 : (1 : Circle) = Circle.exp 0 := Circle.exp_zero.symm
  let liftEnd : Path (1 : Circle) 1 → ℝ := fun γ ↦
    cov.liftPath γ.toContinuousMap 0 (γ.source.trans h0) 1
  have hliftEnd_int : ∀ γ : Path (1 : Circle) 1, ∃ n : ℤ, liftEnd γ = (n : ℝ) * (2 * π) := by
    intro γ
    apply Circle.exp_eq_one.mp
    have := congr_fun (cov.liftPath_lifts γ.toContinuousMap 0 (γ.source.trans h0)) 1
    exact this.trans γ.target
  let windPath : Path (1 : Circle) 1 → Multiplicative ℤ := fun γ ↦
    Multiplicative.ofAdd (hliftEnd_int γ).choose
  have hwindPath_spec : ∀ γ : Path (1 : Circle) 1,
      ((Multiplicative.toAdd (windPath γ) : ℤ) : ℝ) * (2 * π) = liftEnd γ := fun γ ↦
    (hliftEnd_int γ).choose_spec.symm
  let wind : FundamentalGroup Circle 1 → Multiplicative ℤ :=
    Quotient.lift windPath fun γ₁ γ₂ h ↦ by
      have heq : liftEnd γ₁ = liftEnd γ₂ :=
        cov.liftPath_apply_one_eq_of_homotopicRel h 0 (γ₁.source.trans h0) (γ₂.source.trans h0)
      have := (hwindPath_spec γ₁).trans (heq.trans (hwindPath_spec γ₂).symm)
      exact congr_arg Multiplicative.ofAdd (circle_exp_int_unique this)
  have hmul : ∀ a b : FundamentalGroup Circle 1, wind (a * b) = wind a * wind b := by
    intro a b
    refine Quotient.inductionOn₂ a b fun p q ↦ ?_
    change windPath (q.trans p) = windPath p * windPath q
    let c : ℝ := liftEnd q
    have hc : Circle.exp c = 1 := by
      dsimp only [c]; rw [← hwindPath_spec q]; exact Circle.exp_int_mul_two_pi _
    let shifted : C(I, ℝ) :=
      ⟨fun t ↦ cov.liftPath p.toContinuousMap 0 (p.source.trans h0) t + c, by fun_prop⟩
    have hsh : shifted = cov.liftPath p.toContinuousMap c (by simp [hc]) := by
      rw [cov.eq_liftPath_iff']
      refine ⟨funext fun t ↦ ?_, by simp [shifted, cov.liftPath_zero]⟩
      simp only [Function.comp_apply, shifted, ContinuousMap.coe_mk, Circle.exp_add, hc, mul_one]
      exact congr_fun (cov.liftPath_lifts p.toContinuousMap 0 (p.source.trans h0)) t
    have hend : liftEnd (q.trans p) = liftEnd p + liftEnd q := by
      have htr := congr_arg (fun f : C(I, ℝ) ↦ f 1) (cov.liftPath_trans h0 q p)
      dsimp only [liftEnd]
      refine htr.trans ?_
      change (_ : Path _ _) 1 = _
      rw [Path.target]
      exact congr_arg (fun f : C(I, ℝ) ↦ f 1) hsh.symm
    apply_fun Multiplicative.toAdd using Multiplicative.toAdd.injective
    rw [toAdd_mul]
    apply circle_exp_int_unique
    rw [Int.cast_add, add_mul, hwindPath_spec, hwindPath_spec, hwindPath_spec, hend]
  let loopOf : ℤ → Path (1 : Circle) 1 := fun n ↦
    { toFun := fun t ↦ Circle.exp ((t : ℝ) * ((n : ℝ) * (2 * π)))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hloop_lift : ∀ n : ℤ,
      (⟨fun t : I ↦ (t : ℝ) * ((n : ℝ) * (2 * π)), by fun_prop⟩ : C(I, ℝ)) =
      cov.liftPath (loopOf n).toContinuousMap 0 ((loopOf n).source.trans h0) := by
    intro n
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun _ ↦ rfl, by simp⟩
  let windHom : FundamentalGroup Circle 1 →* Multiplicative ℤ :=
    { toFun := wind
      map_one' := by
        change windPath (Path.refl 1) = 1
        have : liftEnd (Path.refl 1) = 0 :=
          congr_arg (fun f : C(I, ℝ) ↦ f 1) (cov.liftPath_const h0)
        apply_fun Multiplicative.toAdd using Multiplicative.toAdd.injective
        apply circle_exp_int_unique
        rw [hwindPath_spec, this]; simp
      map_mul' := hmul }
  refine MulEquiv.ofBijective windHom
    ⟨?_, ?_⟩
  · intro a b hab
    have h1 : wind (a * b⁻¹) = 1 := by
      have hφ : wind (a * b⁻¹) * wind b = wind a := by
        rw [← hmul, inv_mul_cancel_right]
      have hab' : wind a = wind b := hab
      rw [hab'] at hφ; exact mul_right_cancel (hφ.trans (one_mul _).symm)
    suffices ∀ g : FundamentalGroup Circle 1, wind g = 1 → g = 1 by
      exact eq_of_mul_inv_eq_one (this _ h1)
    intro g hg
    refine Quotient.inductionOn g (fun p hg ↦ ?_) hg
    have hend0 : liftEnd p = 0 := by
      have hsp := hwindPath_spec p
      change windPath p = 1 at hg
      rw [hg, toAdd_one, Int.cast_zero, zero_mul] at hsp
      exact hsp.symm
    let Γ := cov.liftPath p.toContinuousMap 0 (p.source.trans h0)
    have hΓ0 : Γ 0 = 0 := cov.liftPath_zero ..
    have hΓ1 : Γ 1 = 0 := hend0
    have hΓp : ∀ t : I, Circle.exp (Γ t) = p t :=
      fun t ↦ congr_fun (cov.liftPath_lifts p.toContinuousMap 0 (p.source.trans h0)) t
    apply Quotient.sound
    exact ⟨{
      toFun := fun st ↦ Circle.exp ((1 - (st.1 : ℝ)) * Γ st.2)
      continuous_toFun := Circle.exp.continuous.comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (Γ.continuous.comp continuous_snd))
      map_zero_left := fun t ↦ by simp [hΓp t]
      map_one_left := fun t ↦ by simp
      prop' := fun s t ht ↦ by
        rcases ht with rfl | rfl
        · simp [hΓ0]
        · simp [hΓ1] }⟩
  · intro m
    let n : ℤ := Multiplicative.toAdd m
    refine ⟨FundamentalGroup.fromPath ⟦loopOf n⟧, ?_⟩
    change windPath (loopOf n) = m
    apply_fun Multiplicative.toAdd using Multiplicative.toAdd.injective
    apply circle_exp_int_unique
    rw [hwindPath_spec]
    dsimp [liftEnd]
    rw [← hloop_lift n]; simp [n]

private lemma div_norm_mem_unitSphere {z : ℂ} (hz : z ≠ 0) :
    z / (‖z‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
  change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

private def complexNeZeroToCircle : C({z : ℂ // z ≠ 0}, Circle) where
  toFun z := ⟨z.1 / (‖z.1‖ : ℂ), div_norm_mem_unitSphere z.2⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
      (fun z ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.2)))
    (fun z ↦ div_norm_mem_unitSphere z.2)

private def complexNeZeroHomeomorph : {z : ℂ // z ≠ 0} ≃ₜ Ioi (0 : ℝ) × Circle where
  toFun z := (⟨‖z.1‖, norm_pos_iff.mpr z.2⟩, complexNeZeroToCircle z)
  invFun ru := ⟨((ru.1 : ℝ) : ℂ) * (ru.2 : ℂ),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ru.1.2)) (Circle.coe_ne_zero ru.2)⟩
  left_inv z := by
    ext; dsimp [complexNeZeroToCircle]
    exact mul_div_cancel₀ z.1 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.2))
  right_inv := fun ⟨r, u⟩ ↦ by
    have hr : 0 < (r : ℝ) := r.2
    have hnorm : ‖((r : ℝ) : ℂ) * (u : ℂ)‖ = (r : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
    apply Prod.ext
    · ext; exact hnorm
    · apply Subtype.ext
      change ((r : ℝ) : ℂ) * (u : ℂ) / (‖((r : ℝ) : ℂ) * (u : ℂ)‖ : ℂ) = (u : ℂ)
      rw [hnorm, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  continuous_toFun := (Continuous.subtype_mk (continuous_norm.comp continuous_subtype_val) _).prodMk
    complexNeZeroToCircle.continuous
  continuous_invFun := Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)) _

private instance pathConnected_circle : PathConnectedSpace Circle := by
  refine PathConnectedSpace.mk ⟨1⟩ fun u v ↦ ?_
  obtain ⟨a, rfl⟩ := Circle.exp_surjective u
  obtain ⟨b, rfl⟩ := Circle.exp_surjective v
  exact ⟨{
    toFun := fun t ↦ Circle.exp ((1 - (t : ℝ)) * a + (t : ℝ) * b)
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by simp }⟩

private instance pathConnected_complexNeZero : PathConnectedSpace {z : ℂ // z ≠ 0} := by
  have : SimplyConnectedSpace (Ioi (0 : ℝ)) :=
    simplyConnected_of_convex (convex_Ioi 0) ⟨1, mem_Ioi.mpr zero_lt_one⟩
  exact complexNeZeroHomeomorph.symm.surjective.pathConnectedSpace
    complexNeZeroHomeomorph.symm.continuous

private def fundamentalGroupComplexNeZero (z₀ : {z : ℂ // z ≠ 0}) :
    FundamentalGroup {z : ℂ // z ≠ 0} z₀ ≃* Multiplicative ℤ := by
  have : SimplyConnectedSpace (Ioi (0 : ℝ)) :=
    simplyConnected_of_convex (convex_Ioi 0) ⟨1, mem_Ioi.mpr zero_lt_one⟩
  let base : {z : ℂ // z ≠ 0} := ⟨1, one_ne_zero⟩
  let r1 : Ioi (0 : ℝ) := ⟨1, mem_Ioi.mpr zero_lt_one⟩
  let baseP : Ioi (0 : ℝ) × Circle := (r1, (1 : Circle))
  have hbase : complexNeZeroHomeomorph base = baseP := by
    apply Prod.ext
    · apply Subtype.ext; change ‖(1 : ℂ)‖ = (1 : ℝ); simp
    · apply Subtype.ext; change (1 : ℂ) / (‖(1 : ℂ)‖ : ℂ) = (1 : ℂ); simp
  let eProd : FundamentalGroup (Ioi (0 : ℝ)) ⟨1, mem_Ioi.mpr zero_lt_one⟩ ×
      FundamentalGroup Circle (1 : Circle) ≃* Multiplicative ℤ :=
    { toFun := fun p ↦ fundamentalGroupCircle p.2
      invFun := fun m ↦ (1, fundamentalGroupCircle.symm m)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext (Subsingleton.elim 1 a) (fundamentalGroupCircle.symm_apply_apply b)
      right_inv := fun m ↦ fundamentalGroupCircle.apply_symm_apply m
      map_mul' := fun p q ↦ map_mul fundamentalGroupCircle p.2 q.2 }
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z₀ base).trans
    ((fundamentalGroupCongr complexNeZeroHomeomorph base).trans
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl baseP).cast hbase rfl)).trans
        ((fundamentalGroupProd r1 (1 : Circle)).trans eProd)))

/-! ### Module 3: Punctured complex plane `ℂ \ {p₀, ..., p_{n-1}}` has `π₁ ≃* F_n` -/

private lemma pathConnected_compl_finite (S : Finset ℂ) :
    PathConnectedSpace {z : ℂ // z ∉ (S : Set ℂ)} := by
  have hM_not_mem : ∀ w ∈ S, w.im < (∑ u ∈ S, ‖u‖) + 1 := by
    intro w hw
    have h1 : w.im ≤ ‖w‖ := Complex.im_le_norm w
    have h2 : ‖w‖ ≤ ∑ u ∈ S, ‖u‖ :=
      Finset.single_le_sum (fun u _ ↦ norm_nonneg u) hw
    linarith
  let yTop : ℝ := (∑ u ∈ S, ‖u‖) + 1
  let base : {z : ℂ // z ∉ (S : Set ℂ)} :=
    ⟨(yTop : ℂ) * Complex.I, fun h ↦ by
      have := hM_not_mem _ h; simp [yTop] at this⟩
  have hjoin : ∀ z : {z : ℂ // z ∉ (S : Set ℂ)}, Joined z base := by
    intro ⟨z, hz⟩
    have hfin : {c : ℝ | ∃ t : I, t ≠ 0 ∧
        (1 - (t : ℝ)) * z + (t : ℝ) * ((c : ℂ) + (yTop : ℂ) * Complex.I) ∈ (S : Set ℂ)}.Finite := by
      refine (S.finite_toSet.image fun w : ℂ ↦
        z.re + (w.re - z.re) * (yTop - z.im) / (w.im - z.im)).subset ?_
      rintro c ⟨t, ht0, hmem⟩
      refine ⟨_, hmem, ?_⟩
      set w := (1 - (t : ℝ)) * z + (t : ℝ) * ((c : ℂ) + (yTop : ℂ) * Complex.I)
      have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
      have hwim : w.im = (1 - (t : ℝ)) * z.im + (t : ℝ) * yTop := by
        simp [w]
      have hwre : w.re = (1 - (t : ℝ)) * z.re + (t : ℝ) * c := by
        simp [w]
      have hne : w.im - z.im ≠ 0 := by
        have hlt : w.im < yTop := hM_not_mem w hmem
        intro h0
        have : (t : ℝ) * (yTop - z.im) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · linarith
      have hdiff : w.im - z.im = (t : ℝ) * (yTop - z.im) := by linarith
      have hrdiff : w.re - z.re = (t : ℝ) * (c - z.re) := by linarith
      dsimp only
      rw [hdiff, hrdiff]
      have hyz : yTop - z.im ≠ 0 := fun h ↦ hne (by rw [hdiff, h, mul_zero])
      have htp : (t : ℝ) ≠ 0 := ht_pos.ne'
      field_simp; ring
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c ∉ {c : ℝ | ∃ t : I, t ≠ 0 ∧
        (1 - (t : ℝ)) * z + (t : ℝ) * ((c : ℂ) + (yTop : ℂ) * Complex.I) ∈ (S : Set ℂ)} := by
      by_contra hall; push Not at hall
      exact Set.infinite_univ (hfin.subset fun c _ ↦ hall c)
    let mid : {z : ℂ // z ∉ (S : Set ℂ)} :=
      ⟨(c : ℂ) + (yTop : ℂ) * Complex.I, fun h ↦ by
        have := hM_not_mem _ h; simp [yTop] at this⟩
    have hp1 : Joined (⟨z, hz⟩ : {z : ℂ // z ∉ (S : Set ℂ)}) mid :=
      ⟨{ toFun := fun t ↦ ⟨(1 - (t : ℝ)) * z + (t : ℝ) * mid.1, fun h ↦ by
            by_cases ht0 : t = 0
            · subst ht0; simp at h; exact hz h
            · exact hc ⟨t, ht0, h⟩⟩
         continuous_toFun := Continuous.subtype_mk (by fun_prop) _
         source' := by ext; simp
         target' := by ext; simp }⟩
    have hp2 : Joined mid base :=
      ⟨{ toFun := fun t ↦ ⟨(((1 - (t : ℝ)) * c : ℝ) : ℂ) + (yTop : ℂ) * Complex.I, fun h ↦ by
            have := hM_not_mem _ h; simp [yTop] at this⟩
         continuous_toFun := Continuous.subtype_mk (by fun_prop) _
         source' := by ext; simp [mid]
         target' := by ext; simp [base] }⟩
    exact hp1.trans hp2
  exact PathConnectedSpace.mk ⟨base⟩ fun x y ↦ (hjoin x).trans (hjoin y).symm

private def stretchRightReal (m ε : ℝ) (hε : 0 < ε) : Iio (m + ε) ≃ₜ ℝ where
  toFun x := if (x : ℝ) ≤ m then (x : ℝ) else m + ε * ((x : ℝ) - m) / (m + ε - (x : ℝ))
  invFun y := ⟨if y ≤ m then y else m + ε * max 0 (y - m) / (ε + max 0 (y - m)), by
    change _ < m + ε
    split_ifs with h
    · linarith
    · have hy : 0 < y - m := by linarith
      rw [max_eq_right hy.le]
      have : ε * (y - m) / (ε + (y - m)) < ε := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      linarith⟩
  left_inv x := by
    ext; dsimp
    have hxlt : (x : ℝ) < m + ε := x.2
    split_ifs with h1 h2
    · rfl
    · have : 0 < ε * ((x : ℝ) - m) / (m + ε - (x : ℝ)) :=
        div_pos (mul_pos hε (by linarith)) (by linarith)
      linarith
    · have hpos : 0 < ε * ((x : ℝ) - m) / (m + ε - (x : ℝ)) :=
        div_pos (mul_pos hε (by linarith)) (by linarith)
      have hmx : max (0 : ℝ) (m + ε * ((x : ℝ) - m) / (m + ε - (x : ℝ)) - m) =
          ε * ((x : ℝ) - m) / (m + ε - (x : ℝ)) := by
        rw [add_sub_cancel_left, max_eq_right hpos.le]
      rw [hmx]
      have hd1 : m + ε - (x : ℝ) ≠ 0 := by linarith
      have hsum : ε + ε * ((x : ℝ) - m) / (m + ε - (x : ℝ)) = ε ^ 2 / (m + ε - (x : ℝ)) := by
        field_simp; ring
      rw [hsum]
      have hε0 : ε ≠ 0 := hε.ne'
      field_simp [hε0, hd1]; ring
  right_inv y := by
    dsimp
    by_cases h1 : y ≤ m
    · simp [if_pos h1]
    · have hy : 0 < y - m := by linarith
      simp only [h1, ↓reduceIte, max_eq_right hy.le]
      have hpos : 0 < ε * (y - m) / (ε + (y - m)) := div_pos (mul_pos hε hy) (by linarith)
      have hnot : ¬(m + ε * (y - m) / (ε + (y - m)) ≤ m) := by linarith
      simp only [hnot, ↓reduceIte]
      have hd1 : ε + (y - m) ≠ 0 := by linarith
      have hsub : m + ε - (m + ε * (y - m) / (ε + (y - m))) = ε ^ 2 / (ε + (y - m)) := by
        field_simp; ring
      rw [hsub]
      have hε0 : ε ≠ 0 := hε.ne'
      field_simp [hε0, hd1]; ring
  continuous_toFun := by
    refine Continuous.if_le continuous_subtype_val ?_ continuous_subtype_val continuous_const
      fun x hx ↦ by simp [hx]
    exact continuous_const.add
      ((continuous_const.mul (continuous_subtype_val.sub continuous_const)).div
        (continuous_const.sub continuous_subtype_val) (fun x ↦ by
          have hx : (x : ℝ) < m + ε := x.2; linarith))
  continuous_invFun := by
    have hmax : Continuous fun y : ℝ ↦ max (0 : ℝ) (y - m) :=
      continuous_const.max (continuous_id.sub continuous_const)
    refine Continuous.subtype_mk
      (Continuous.if_le continuous_id
        (continuous_const.add ((continuous_const.mul hmax).div
          (continuous_const.add hmax)
          (fun y ↦ ne_of_gt (add_pos_of_pos_of_nonneg hε (le_max_left 0 (y - m))))))
        continuous_id continuous_const fun y hy ↦ by
          have hym : y = m := hy
          change y = m + ε * max 0 (y - m) / (ε + max 0 (y - m))
          rw [hym]; simp) _

private def stretchLeftReal (m ε : ℝ) (hε : 0 < ε) : Ioi (m - ε) ≃ₜ ℝ where
  toFun x := 2 * m - stretchRightReal m ε hε ⟨2 * m - (x : ℝ),
    show 2 * m - (x : ℝ) < m + ε by have hx : m - ε < (x : ℝ) := x.2; linarith⟩
  invFun y := ⟨2 * m - ((stretchRightReal m ε hε).symm (2 * m - y) : ℝ),
    show m - ε < 2 * m - ((stretchRightReal m ε hε).symm (2 * m - y) : ℝ) by
      have hy : ((stretchRightReal m ε hε).symm (2 * m - y) : ℝ) < m + ε :=
        ((stretchRightReal m ε hε).symm (2 * m - y)).2
      linarith⟩
  left_inv x := by
    apply Subtype.ext
    let x' : Iio (m + ε) := ⟨2 * m - (x : ℝ), show 2 * m - (x : ℝ) < m + ε by
      have hx : m - ε < (x : ℝ) := x.2; linarith⟩
    change 2 * m - ((stretchRightReal m ε hε).symm
      (2 * m - (2 * m - stretchRightReal m ε hε x')) : ℝ) = (x : ℝ)
    rw [sub_sub_cancel, (stretchRightReal m ε hε).symm_apply_apply]
    change 2 * m - (2 * m - (x : ℝ)) = (x : ℝ); ring
  right_inv y := by
    dsimp only
    have heq : (⟨2 * m - (2 * m - ((stretchRightReal m ε hε).symm (2 * m - y) : ℝ)),
        show 2 * m - (2 * m - ((stretchRightReal m ε hε).symm (2 * m - y) : ℝ)) < m + ε by
          have hy : ((stretchRightReal m ε hε).symm (2 * m - y) : ℝ) < m + ε :=
            ((stretchRightReal m ε hε).symm (2 * m - y)).2
          linarith⟩ : Iio (m + ε)) =
        (stretchRightReal m ε hε).symm (2 * m - y) := by apply Subtype.ext; ring
    rw [heq, (stretchRightReal m ε hε).apply_symm_apply]; ring
  continuous_toFun := continuous_const.sub ((stretchRightReal m ε hε).continuous.comp
    (Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _))
  continuous_invFun := Continuous.subtype_mk (continuous_const.sub (continuous_subtype_val.comp
    ((stretchRightReal m ε hε).symm.continuous.comp (continuous_const.sub continuous_id)))) _

private lemma fundamentalGroup_compl_strictMono :
    ∀ (n : ℕ) (p : Fin (n + 1) → ℝ), StrictMono p →
      ∀ z₀ : {z : ℂ // ∀ i : Fin (n + 1), z ≠ (p i : ℂ)},
        Nonempty (FundamentalGroup {z : ℂ // ∀ i : Fin (n + 1), z ≠ (p i : ℂ)} z₀ ≃*
          FreeGroup (Fin (n + 1))) := by
  intro n
  induction n with
  | zero =>
    intro p _ z₀
    let e : {z : ℂ // ∀ i : Fin 1, z ≠ (p i : ℂ)} ≃ₜ {z : ℂ // z ≠ 0} :=
      { toFun := fun z ↦ ⟨z.1 - (p 0 : ℂ), sub_ne_zero.mpr (z.2 0)⟩
        invFun := fun w ↦ ⟨w.1 + (p 0 : ℂ), fun i ↦ by
          rw [Fin.eq_zero i]; intro h; exact w.2 (add_right_cancel (h.trans (zero_add _).symm))⟩
        left_inv := fun z ↦ by ext; simp
        right_inv := fun w ↦ by ext; simp
        continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _
        continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _ }
    let eF : Multiplicative ℤ ≃* FreeGroup (Fin 1) :=
      { toFun := fun m ↦ (FreeGroup.of 0) ^ (Multiplicative.toAdd m)
        invFun := FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd 1)
        left_inv := fun m ↦ by
          simp only [map_zpow, FreeGroup.lift_apply_of]
          change Multiplicative.ofAdd (Multiplicative.toAdd m • (1 : ℤ)) = m
          simp
        right_inv := fun w ↦ by
          let f : FreeGroup (Fin 1) →* FreeGroup (Fin 1) :=
            { toFun := fun x ↦ (FreeGroup.of 0) ^
                Multiplicative.toAdd (FreeGroup.lift (fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ℤ)) x)
              map_one' := by simp
              map_mul' := fun a b ↦ by rw [map_mul, toAdd_mul, zpow_add] }
          have : f = MonoidHom.id _ := by
            apply FreeGroup.ext_hom; intro i; rw [Fin.eq_zero i]; simp [f]
          exact DFunLike.congr_fun this w
        map_mul' := fun a b ↦ by rw [toAdd_mul, zpow_add] }
    exact ⟨(fundamentalGroupCongr e z₀).trans ((fundamentalGroupComplexNeZero (e z₀)).trans eF)⟩
  | succ n ih =>
    intro p hp z₀
    let W := {z : ℂ // ∀ i : Fin (n + 2), z ≠ (p i : ℂ)}
    let aL : ℝ := p ⟨n, by omega⟩
    let aR : ℝ := p ⟨n + 1, by omega⟩
    have haLR : aL < aR := hp (show (⟨n, by omega⟩ : Fin (n + 2)) < ⟨n + 1, by omega⟩ by
      simp [Fin.lt_def])
    let m : ℝ := (aL + aR) / 2
    let ε : ℝ := (aR - aL) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hp_left : ∀ j : Fin (n + 1), p j.castSucc ≤ aL := fun j ↦
      hp.monotone (by simp [Fin.le_def]; omega)
    have hm_not : ∀ i : Fin (n + 2), (m : ℂ) ≠ (p i : ℂ) := by
      intro i h
      have hre : m = p i := by exact_mod_cast h
      refine Fin.lastCases (fun hlast ↦ ?_) (fun j hj ↦ ?_) i hre
      · change m = aR at hlast; dsimp [m] at hlast; linarith
      · have := hp_left j; dsimp [m] at hj; linarith
    let w₀ : W := ⟨(m : ℂ), hm_not⟩
    let U₁ : Set W := {w | w.1.re < m + ε}
    let U₂ : Set W := {w | m - ε < w.1.re}
    have hU₁ : IsOpen U₁ := isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
    have hU₂ : IsOpen U₂ := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
    have hcov : U₁ ∪ U₂ = univ := by
      ext w; simp only [mem_union, mem_univ, iff_true, U₁, U₂]
      by_cases h : w.1.re < m + ε
      · exact Or.inl h
      · exact Or.inr (show m - ε < w.1.re by linarith)
    have hw₀ : w₀ ∈ U₁ ∩ U₂ :=
      ⟨by change m < m + ε; linarith, by change m - ε < m; linarith⟩
    have hstrip_not : ∀ z : ℂ, m - ε < z.re → z.re < m + ε → ∀ i : Fin (n + 2), z ≠ (p i : ℂ) := by
      intro z h1 h2 i hz
      rw [hz, Complex.ofReal_re] at h1 h2
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · have := hp_left j; dsimp [m, ε] at h1; linarith
      · change aR < m + ε at h2; dsimp [m, ε] at h2; linarith
    have hsc : SimplyConnectedSpace (U₁ ∩ U₂ : Set W) := by
      let strip : Set ℂ := {z | m - ε < z.re ∧ z.re < m + ε}
      have hconv : Convex ℝ strip := by
        intro x hx y hy c d hc hd hcd
        have hx1 : m - ε < x.re := hx.1; have hx2 : x.re < m + ε := hx.2
        have hy1 : m - ε < y.re := hy.1; have hy2 : y.re < m + ε := hy.2
        have hre : (c • x + d • y).re = c * x.re + d * y.re := by simp
        have hlo : m - ε < c * x.re + d * y.re := by
          rcases eq_or_lt_of_le hc with rfl | hc'
          · simp only [zero_add] at hcd; subst hcd; linarith
          · have h1 : c * (m - ε) < c * x.re := mul_lt_mul_of_pos_left hx1 hc'
            have h2 : d * (m - ε) ≤ d * y.re := mul_le_mul_of_nonneg_left hy1.le hd
            linarith [show (c + d) * (m - ε) = m - ε by rw [hcd, one_mul]]
        have hhi : c * x.re + d * y.re < m + ε := by
          rcases eq_or_lt_of_le hc with rfl | hc'
          · simp only [zero_add] at hcd; subst hcd; linarith
          · have h1 : c * x.re < c * (m + ε) := mul_lt_mul_of_pos_left hx2 hc'
            have h2 : d * y.re ≤ d * (m + ε) := mul_le_mul_of_nonneg_left hy2.le hd
            linarith [show (c + d) * (m + ε) = m + ε by rw [hcd, one_mul]]
        exact ⟨by rw [hre]; exact hlo, by rw [hre]; exact hhi⟩
      have hm_strip : (m : ℂ) ∈ strip := by
        change m - ε < ((m : ℂ)).re ∧ ((m : ℂ)).re < m + ε
        rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
      have hsc_strip : SimplyConnectedSpace strip :=
        simplyConnected_of_convex hconv ⟨(m : ℂ), hm_strip⟩
      let eS : strip ≃ₜ (U₁ ∩ U₂ : Set W) :=
        { toFun := fun z ↦ ⟨⟨z.1, hstrip_not z.1 z.2.1 z.2.2⟩, z.2.2, z.2.1⟩
          invFun := fun u ↦ ⟨u.1.1, u.2.2, u.2.1⟩
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ by ext; rfl
          continuous_toFun := Continuous.subtype_mk
            (Continuous.subtype_mk continuous_subtype_val _) _
          continuous_invFun := Continuous.subtype_mk
            (continuous_subtype_val.comp continuous_subtype_val) _ }
      exact @ContinuousMap.HomotopyEquiv.simplyConnectedSpace _ _ _ _ hsc_strip eS.symm.toHomotopyEquiv
    let sr := stretchRightReal m ε hε
    have hsr_fix : ∀ x : Iio (m + ε), (x : ℝ) ≤ m → sr x = (x : ℝ) := by
      intro x hx; dsimp [sr, stretchRightReal]; rw [if_pos hx]
    have hsr_inv_fix : ∀ y : ℝ, y ≤ m → (sr.symm y : ℝ) = y := by
      intro y hy; dsimp [sr, stretchRightReal]; rw [if_pos hy]
    let W₁ := {z : ℂ // ∀ j : Fin (n + 1), z ≠ (p j.castSucc : ℂ)}
    let eU₁ : U₁ ≃ₜ W₁ :=
      { toFun := fun u ↦
          ⟨((sr ⟨u.1.1.re, u.2⟩ : ℝ) : ℂ) + (u.1.1.im : ℂ) * Complex.I, fun j h ↦ by
            have him : u.1.1.im = 0 := by
              have := congr_arg Complex.im h; simpa using this
            have hre : sr ⟨u.1.1.re, u.2⟩ = p j.castSucc := by
              have := congr_arg Complex.re h; simpa using this
            have hpj : p j.castSucc ≤ m := by have := hp_left j; dsimp [m]; linarith
            have hux : u.1.1.re = p j.castSucc := by
              have := congr_arg (fun r ↦ (sr.symm r : ℝ)) hre
              simpa [hsr_inv_fix _ hpj] using this
            apply u.1.2 j.castSucc
            apply Complex.ext <;> simp [hux, him]⟩
        invFun := fun z ↦
          ⟨⟨((sr.symm z.1.re : ℝ) : ℂ) + (z.1.im : ℂ) * Complex.I, fun i h ↦ by
            have him : z.1.im = 0 := by
              have := congr_arg Complex.im h; simpa using this
            have hre : (sr.symm z.1.re : ℝ) = p i := by
              have := congr_arg Complex.re h; simpa using this
            refine Fin.lastCases (fun hlast ↦ ?_) (fun j hj ↦ ?_) i hre
            · have hlt : (sr.symm z.1.re : ℝ) < m + ε := (sr.symm z.1.re).2
              change (sr.symm z.1.re : ℝ) = aR at hlast
              dsimp [m, ε] at hlt; linarith
            · have hpj : p j.castSucc ≤ m := by have := hp_left j; dsimp [m]; linarith
              have hzx : z.1.re = p j.castSucc := by
                have hpj_lt : p j.castSucc < m + ε := by linarith
                have := congr_arg sr (show sr.symm z.1.re = ⟨p j.castSucc, hpj_lt⟩ from
                  Subtype.ext hj)
                simpa [hsr_fix ⟨p j.castSucc, hpj_lt⟩ hpj] using this
              apply z.2 j
              apply Complex.ext <;> simp [hzx, him]⟩,
            show (((sr.symm z.1.re : ℝ) : ℂ) + (z.1.im : ℂ) * Complex.I).re < m + ε by
              have hlt : (sr.symm z.1.re : ℝ) < m + ε := (sr.symm z.1.re).2
              simpa using hlt⟩
        left_inv := fun u ↦ by
          ext; dsimp
          simp [Complex.re_add_im]
        right_inv := fun z ↦ by
          ext; dsimp
          have h1 : sr ⟨(sr.symm z.1.re : ℝ), (sr.symm z.1.re).2⟩ = z.1.re :=
            sr.apply_symm_apply z.1.re
          simp [h1, Complex.re_add_im]
        continuous_toFun := Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp
              (sr.continuous.comp (Continuous.subtype_mk
                (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)) _))).add
            ((Complex.continuous_ofReal.comp
              (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val))).mul
              continuous_const)) _
        continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
              (sr.symm.continuous.comp (Complex.continuous_re.comp continuous_subtype_val)))).add
            ((Complex.continuous_ofReal.comp
              (Complex.continuous_im.comp continuous_subtype_val)).mul continuous_const)) _) _ }
    let sl := stretchLeftReal m ε hε
    have hsl_fix : ∀ x : Ioi (m - ε), m ≤ (x : ℝ) → sl x = (x : ℝ) := fun x hx ↦ by
      dsimp [sl, stretchLeftReal]
      rw [hsr_fix _ (by linarith)]; ring
    have hsl_inv_fix : ∀ y : ℝ, m ≤ y → (sl.symm y : ℝ) = y := fun y hy ↦ by
      dsimp [sl, stretchLeftReal]
      rw [hsr_inv_fix _ (by linarith)]; ring
    let W₂ := {z : ℂ // z ≠ (aR : ℂ)}
    have haR_ge : m ≤ aR := by dsimp [m]; linarith
    let eU₂ : U₂ ≃ₜ W₂ :=
      { toFun := fun u ↦
          ⟨((sl ⟨u.1.1.re, u.2⟩ : ℝ) : ℂ) + (u.1.1.im : ℂ) * Complex.I, fun h ↦ by
            have him : u.1.1.im = 0 := by simpa using congr_arg Complex.im h
            have hre : sl ⟨u.1.1.re, u.2⟩ = aR := by simpa using congr_arg Complex.re h
            have hux : u.1.1.re = aR := by
              have := congr_arg (fun r ↦ (sl.symm r : ℝ)) hre
              simpa [hsl_inv_fix aR haR_ge] using this
            exact u.1.2 (Fin.last (n + 1)) (Complex.ext (by simp [hux, aR, Fin.last]) (by simp [him]))⟩
        invFun := fun z ↦
          ⟨⟨((sl.symm z.1.re : ℝ) : ℂ) + (z.1.im : ℂ) * Complex.I, fun i h ↦ by
            have him : z.1.im = 0 := by simpa using congr_arg Complex.im h
            have hre : (sl.symm z.1.re : ℝ) = p i := by simpa using congr_arg Complex.re h
            refine Fin.lastCases (fun hlast ↦ ?_) (fun j hj ↦ ?_) i hre
            · change (sl.symm z.1.re : ℝ) = aR at hlast
              have haR_gt : m - ε < aR := by linarith
              have hzx : z.1.re = aR := by
                have := congr_arg sl (show sl.symm z.1.re = ⟨aR, haR_gt⟩ from Subtype.ext hlast)
                simpa [hsl_fix ⟨aR, haR_gt⟩ haR_ge] using this
              exact z.2 (Complex.ext (by simp [hzx]) (by simp [him]))
            · have hgt : m - ε < (sl.symm z.1.re : ℝ) := (sl.symm z.1.re).2
              have := hp_left j; dsimp [m, ε] at hgt; linarith⟩,
            show m - ε < (((sl.symm z.1.re : ℝ) : ℂ) + (z.1.im : ℂ) * Complex.I).re by
              have hgt : m - ε < (sl.symm z.1.re : ℝ) := (sl.symm z.1.re).2
              simpa using hgt⟩
        left_inv := fun u ↦ by
          apply Subtype.ext; apply Subtype.ext; dsimp; simp [Complex.re_add_im]
        right_inv := fun z ↦ by
          apply Subtype.ext; dsimp
          have h1 : sl ⟨(sl.symm z.1.re : ℝ), (sl.symm z.1.re).2⟩ = z.1.re :=
            sl.apply_symm_apply z.1.re
          simp [h1, Complex.re_add_im]
        continuous_toFun := Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp
              (sl.continuous.comp (Continuous.subtype_mk
                (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)) _))).add
            ((Complex.continuous_ofReal.comp
              (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val))).mul
              continuous_const)) _
        continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
              (sl.symm.continuous.comp (Complex.continuous_re.comp continuous_subtype_val)))).add
            ((Complex.continuous_ofReal.comp
              (Complex.continuous_im.comp continuous_subtype_val)).mul continuous_const)) _) _ }
    have hpW₁ : PathConnectedSpace W₁ := by
      let S₁ : Finset ℂ := Finset.univ.image (fun j : Fin (n + 1) ↦ (p j.castSucc : ℂ))
      have := pathConnected_compl_finite S₁
      let f : {z : ℂ // z ∉ (S₁ : Set ℂ)} → W₁ := fun z ↦
        ⟨z.1, fun j h ↦ z.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩))⟩
      have hsurj : Function.Surjective f := fun w ↦
        ⟨⟨w.1, fun h ↦ by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
          exact w.2 j hj.symm⟩, rfl⟩
      exact hsurj.pathConnectedSpace (Continuous.subtype_mk continuous_subtype_val _)
    have hpW₂ : PathConnectedSpace W₂ := by
      let S₂ : Finset ℂ := {(aR : ℂ)}
      have := pathConnected_compl_finite S₂
      let f : {z : ℂ // z ∉ (S₂ : Set ℂ)} → W₂ := fun z ↦
        ⟨z.1, fun h ↦ z.2 (by simp [S₂, h])⟩
      have hsurj : Function.Surjective f := fun w ↦ ⟨⟨w.1, by simpa [S₂] using w.2⟩, rfl⟩
      exact hsurj.pathConnectedSpace (Continuous.subtype_mk continuous_subtype_val _)
    have hpU₁ : IsPathConnected U₁ :=
      isPathConnected_iff_pathConnectedSpace.mpr
        (eU₁.symm.surjective.pathConnectedSpace eU₁.symm.continuous)
    have hpU₂ : IsPathConnected U₂ :=
      isPathConnected_iff_pathConnectedSpace.mpr
        (eU₂.symm.surjective.pathConnectedSpace eU₂.symm.continuous)
    have hp₁_mono : StrictMono (fun j : Fin (n + 1) ↦ p j.castSucc) :=
      fun _ _ h ↦ hp (Fin.castSucc_lt_castSucc_iff.mpr h)
    obtain ⟨eF₁⟩ := ih (fun j ↦ p j.castSucc) hp₁_mono (eU₁ ⟨w₀, hw₀.1⟩)
    let eShift : W₂ ≃ₜ {z : ℂ // z ≠ 0} :=
      { toFun := fun z ↦ ⟨z.1 - (aR : ℂ), sub_ne_zero.mpr z.2⟩
        invFun := fun z ↦ ⟨z.1 + (aR : ℂ), fun h ↦
          z.2 (add_right_cancel (h.trans (zero_add _).symm))⟩
        left_inv := fun _ ↦ by ext; simp
        right_inv := fun _ ↦ by ext; simp
        continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _
        continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _ }
    let e₁ : FundamentalGroup U₁ ⟨w₀, hw₀.1⟩ ≃* FreeGroup (Fin (n + 1)) :=
      (fundamentalGroupCongr eU₁ ⟨w₀, hw₀.1⟩).trans eF₁
    let e₂ : FundamentalGroup U₂ ⟨w₀, hw₀.2⟩ ≃* Multiplicative ℤ :=
      (fundamentalGroupCongr eU₂ ⟨w₀, hw₀.2⟩).trans
        ((fundamentalGroupCongr eShift _).trans (fundamentalGroupComplexNeZero _))
    obtain ⟨eW⟩ := svk_freeGroup_succ hU₁ hU₂ hcov hw₀ hpU₁ hpU₂ hsc e₁ e₂
    have hpW : PathConnectedSpace W := by
      let SW : Finset ℂ := Finset.univ.image (fun i : Fin (n + 2) ↦ (p i : ℂ))
      have := pathConnected_compl_finite SW
      let f : {z : ℂ // z ∉ (SW : Set ℂ)} → W := fun z ↦
        ⟨z.1, fun i h ↦ z.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))⟩
      have hsurj : Function.Surjective f := fun w ↦
        ⟨⟨w.1, fun h ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
          exact w.2 i hi.symm⟩, rfl⟩
      exact hsurj.pathConnectedSpace (Continuous.subtype_mk continuous_subtype_val _)
    exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z₀ w₀).trans eW⟩

/-! ### Module 4: Complex 2-sphere `S_ℂ` and quadratic map `q : Y_a → B_a` -/

private abbrev RealSphere2 : Type :=
  {u : Fin 3 → ℝ // u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1}

private abbrev ComplexSphere2 : Type :=
  {s : Fin 3 → ℂ // s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 1}

private def stereoNorth : {u : RealSphere2 // u.1 2 < 1} ≃ₜ ℝ × ℝ where
  toFun u := (u.1.1 0 / (1 - u.1.1 2), u.1.1 1 / (1 - u.1.1 2))
  invFun xy :=
    let d := xy.1 ^ 2 + xy.2 ^ 2 + 1
    ⟨⟨![2 * xy.1 / d, 2 * xy.2 / d, (xy.1 ^ 2 + xy.2 ^ 2 - 1) / d], by
      have hd : d ≠ 0 := by dsimp [d]; positivity
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp; dsimp [d]; ring⟩,
      by
        simp only [Matrix.cons_val]
        rw [div_lt_one (by dsimp [d]; positivity)]
        dsimp [d]; linarith⟩
  left_inv u := by
    have hne : 1 - u.1.1 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt u.2)
    have hsp : u.1.1 0 ^ 2 + u.1.1 1 ^ 2 + u.1.1 2 ^ 2 = 1 := u.1.2
    ext i; dsimp
    have hd : (u.1.1 0 / (1 - u.1.1 2)) ^ 2 + (u.1.1 1 / (1 - u.1.1 2)) ^ 2 + 1 =
        2 / (1 - u.1.1 2) := by
      field_simp; linarith
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hd]; field_simp [hne]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hd]
      field_simp [hne]
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, hd]
      have hnum : (u.1.1 0 / (1 - u.1.1 2)) ^ 2 + (u.1.1 1 / (1 - u.1.1 2)) ^ 2 - 1 =
          2 * u.1.1 2 / (1 - u.1.1 2) := by field_simp [hne]; linarith
      rw [hnum]; field_simp [hne]
  right_inv := fun ⟨x, y⟩ ↦ by
    have hd : x ^ 2 + y ^ 2 + 1 ≠ 0 := by positivity
    have h1z : 1 - (x ^ 2 + y ^ 2 - 1) / (x ^ 2 + y ^ 2 + 1) = 2 / (x ^ 2 + y ^ 2 + 1) := by
      field_simp; ring
    apply Prod.ext <;> dsimp <;> rw [h1z] <;> field_simp
  continuous_toFun := by
    have hc : ∀ i : Fin 3, Continuous fun u : {u : RealSphere2 // u.1 2 < 1} ↦ u.1.1 i :=
      fun i ↦ (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hd : ∀ u : {u : RealSphere2 // u.1 2 < 1}, 1 - u.1.1 2 ≠ 0 :=
      fun u ↦ sub_ne_zero.mpr (ne_of_gt u.2)
    exact ((hc 0).div (continuous_const.sub (hc 2)) hd).prodMk
      ((hc 1).div (continuous_const.sub (hc 2)) hd)
  continuous_invFun := by
    have hd : Continuous fun xy : ℝ × ℝ ↦ xy.1 ^ 2 + xy.2 ^ 2 + 1 := by fun_prop
    have hd0 : ∀ xy : ℝ × ℝ, xy.1 ^ 2 + xy.2 ^ 2 + 1 ≠ 0 := fun _ ↦ by positivity
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
    fin_cases i
    · exact ((continuous_const.mul continuous_fst).div hd hd0)
    · exact ((continuous_const.mul continuous_snd).div hd hd0)
    · exact (((continuous_fst.pow 2).add (continuous_snd.pow 2) |>.sub continuous_const).div hd hd0)

private lemma simplyConnected_realSphere2 : SimplyConnectedSpace RealSphere2 := by
  let U₁ : Set RealSphere2 := {u | u.1 2 < 1}
  let U₂ : Set RealSphere2 := {u | -1 < u.1 2}
  have hU₁ : IsOpen U₁ := isOpen_lt ((continuous_apply 2).comp continuous_subtype_val) continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const ((continuous_apply 2).comp continuous_subtype_val)
  have hcov : U₁ ∪ U₂ = univ := by
    ext u; simp only [mem_union, mem_univ, iff_true, U₁, U₂]
    by_cases h : u.1 2 < 1
    · exact Or.inl h
    · exact Or.inr (show -1 < u.1 2 by linarith)
  let s₀ : RealSphere2 := ⟨![1, 0, 0], by simp⟩
  have hs₀ : s₀ ∈ U₁ ∩ U₂ := ⟨by simp [U₁, s₀], by simp [U₂, s₀]⟩
  have hscP : SimplyConnectedSpace (ℝ × ℝ) :=
    @ContinuousMap.HomotopyEquiv.simplyConnectedSpace _ _ _ _
      (simplyConnected_of_convex (convex_univ : Convex ℝ (Set.univ : Set (ℝ × ℝ)))
        ⟨(0, 0), mem_univ _⟩)
      (Homeomorph.Set.univ (ℝ × ℝ)).toHomotopyEquiv.symm
  have hsc₁ : SimplyConnectedSpace U₁ :=
    @ContinuousMap.HomotopyEquiv.simplyConnectedSpace _ _ _ _ hscP
      stereoNorth.toHomotopyEquiv
  let flip : U₂ ≃ₜ U₁ :=
    { toFun := fun u ↦ ⟨⟨![u.1.1 0, u.1.1 1, -u.1.1 2], by
        simpa using u.1.2⟩, by change -u.1.1 2 < 1; have : -1 < u.1.1 2 := u.2; linarith⟩
      invFun := fun u ↦ ⟨⟨![u.1.1 0, u.1.1 1, -u.1.1 2], by
        simpa using u.1.2⟩, by change -1 < -u.1.1 2; have : u.1.1 2 < 1 := u.2; linarith⟩
      left_inv := fun u ↦ by ext i; fin_cases i <;> simp
      right_inv := fun u ↦ by ext i; fin_cases i <;> simp
      continuous_toFun := ((((continuous_pi fun i : Fin 3 ↦ by
        fin_cases i
        · exact ((continuous_apply (0 : Fin 3)).comp continuous_subtype_val).comp continuous_subtype_val
        · exact ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).comp continuous_subtype_val
        · exact (((continuous_apply (2 : Fin 3)).comp continuous_subtype_val).comp continuous_subtype_val).neg :
        Continuous fun u : U₂ ↦ ![u.1.1 0, u.1.1 1, -u.1.1 2]).subtype_mk
        fun u ↦ by simpa using u.1.2)).subtype_mk
        fun u ↦ show -u.1.1 2 < 1 by have : -1 < u.1.1 2 := u.2; linarith)
      continuous_invFun := ((((continuous_pi fun i : Fin 3 ↦ by
        fin_cases i
        · exact ((continuous_apply (0 : Fin 3)).comp continuous_subtype_val).comp continuous_subtype_val
        · exact ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).comp continuous_subtype_val
        · exact (((continuous_apply (2 : Fin 3)).comp continuous_subtype_val).comp continuous_subtype_val).neg :
        Continuous fun u : U₁ ↦ ![u.1.1 0, u.1.1 1, -u.1.1 2]).subtype_mk
        fun u ↦ by simpa using u.1.2)).subtype_mk
        fun u ↦ show -1 < -u.1.1 2 by have : u.1.1 2 < 1 := u.2; linarith) }
  have hsc₂ : SimplyConnectedSpace U₂ :=
    @ContinuousMap.HomotopyEquiv.simplyConnectedSpace _ _ _ _ hsc₁ flip.toHomotopyEquiv
  have h₁₂ : IsPathConnected (U₁ ∩ U₂) := by
    refine ⟨s₀, hs₀, fun u hu ↦ ?_⟩
    have hu1 : u.1 2 < 1 := hu.1
    have hu2' : -1 < u.1 2 := hu.2
    have hr2 : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 := by
      have : u.1 2 ^ 2 < 1 := by nlinarith
      linarith [u.2]
    let r : ℝ := √(u.1 0 ^ 2 + u.1 1 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hr2
    let eq_pt : RealSphere2 := ⟨![u.1 0 / r, u.1 1 / r, 0], by
      have hr0 : r ≠ 0 := hr.ne'
      have hrsq : r ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := Real.sq_sqrt hr2.le
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp; linarith⟩
    have heq_mem : eq_pt ∈ U₁ ∩ U₂ := ⟨by simp [U₁, eq_pt], by simp [U₂, eq_pt]⟩
    have hj1 : JoinedIn (U₁ ∩ U₂) eq_pt u := by
      let γ : Path eq_pt u :=
        { toFun := fun t ↦
            let z := (t : ℝ) * u.1 2
            let s := √(1 - z ^ 2)
            ⟨![s * (u.1 0 / r), s * (u.1 1 / r), z], by
              have hz2 : z ^ 2 ≤ 1 := by
                have ht0 := t.2.1; have ht1 := t.2.2
                have : (t : ℝ) ^ 2 ≤ 1 := by nlinarith
                have hu2 : u.1 2 ^ 2 < 1 := by nlinarith
                dsimp [z]; rw [mul_pow]; nlinarith
              have hssq : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hz2)
              have hrsq : r ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := Real.sq_sqrt hr2.le
              have hr0 : r ≠ 0 := hr.ne'
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              calc (s * (u.1 0 / r)) ^ 2 + (s * (u.1 1 / r)) ^ 2 + z ^ 2
                  = s ^ 2 * ((u.1 0 ^ 2 + u.1 1 ^ 2) / r ^ 2) + z ^ 2 := by ring
                _ = (1 - z ^ 2) * 1 + z ^ 2 := by rw [hssq, ← hrsq, div_self (pow_ne_zero 2 hr0)]
                _ = 1 := by ring⟩
          continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦ by
            fin_cases i <;> dsimp <;> fun_prop) _
          source' := by ext i; fin_cases i <;> simp [eq_pt]
          target' := by
            have hsr : √(1 - u.1 2 ^ 2) = r := by
              dsimp [r]; congr 1; linarith [u.2]
            ext i; fin_cases i <;> simp [hsr, mul_div_cancel₀ _ hr.ne'] }
      refine ⟨γ, fun t ↦ ?_⟩
      have ht0 := t.2.1; have ht1 := t.2.2
      have h1 : (t : ℝ) * u.1 2 < 1 := by
        by_cases hz : 0 ≤ u.1 2
        · nlinarith
        · nlinarith
      have h2 : -1 < (t : ℝ) * u.1 2 := by
        by_cases hz : 0 ≤ u.1 2
        · nlinarith
        · nlinarith
      exact ⟨h1, h2⟩
    let c : Circle := ⟨((u.1 0 / r : ℝ) : ℂ) + ((u.1 1 / r : ℝ) : ℂ) * Complex.I, by
      rw [show _ ∈ Submonoid.unitSphere ℂ ↔ _ from mem_sphere_zero_iff_norm]
      have hre : (((u.1 0 / r : ℝ) : ℂ) + ((u.1 1 / r : ℝ) : ℂ) * Complex.I).re = u.1 0 / r := by simp
      have him : (((u.1 0 / r : ℝ) : ℂ) + ((u.1 1 / r : ℝ) : ℂ) * Complex.I).im = u.1 1 / r := by simp
      have hsq1 : ‖(((u.1 0 / r : ℝ) : ℂ) + ((u.1 1 / r : ℝ) : ℂ) * Complex.I)‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hrsq : r ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := Real.sq_sqrt hr2.le
        have hr0 : r ≠ 0 := hr.ne'
        field_simp [hr0]; linarith
      nlinarith [norm_nonneg (((u.1 0 / r : ℝ) : ℂ) + ((u.1 1 / r : ℝ) : ℂ) * Complex.I)]⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective c
    have hj0 : JoinedIn (U₁ ∩ U₂) s₀ eq_pt := by
      let γ0 : Path s₀ eq_pt :=
        { toFun := fun t ↦ ⟨![Real.cos ((t : ℝ) * θ), Real.sin ((t : ℝ) * θ), 0], by
            simp [Real.cos_sq_add_sin_sq]⟩
          continuous_toFun := ((continuous_pi fun i : Fin 3 ↦ by
            fin_cases i <;> dsimp <;> fun_prop :
            Continuous fun t : I ↦ ![Real.cos ((t : ℝ) * θ), Real.sin ((t : ℝ) * θ), (0 : ℝ)]).subtype_mk
            fun t ↦ by simp [Real.cos_sq_add_sin_sq])
          source' := by ext i; fin_cases i <;> simp [s₀]
          target' := by
            have hc_eq := congr_arg Subtype.val hθ
            have hcos : Real.cos θ = u.1 0 / r := by
              have := congr_arg Complex.re hc_eq; simpa [Circle.coe_exp, c] using this
            have hsin : Real.sin θ = u.1 1 / r := by
              have := congr_arg Complex.im hc_eq; simpa [Circle.coe_exp, c] using this
            ext i; fin_cases i <;> simp [eq_pt, hcos, hsin] }
      exact ⟨γ0, fun t ↦ ⟨by simp [γ0, U₁], by simp [γ0, U₂]⟩⟩
    exact hj0.trans hj1
  have : Subsingleton (FundamentalGroup RealSphere2 s₀) :=
    svk_subsingleton hU₁ hU₂ hcov hs₀ hsc₁ hsc₂ h₁₂
  have : PathConnectedSpace RealSphere2 := by
    refine PathConnectedSpace.mk ⟨s₀⟩ fun x y ↦ ?_
    have hconn : ∀ u : RealSphere2, Joined s₀ u := by
      intro u
      rcases (mem_union u U₁ U₂).mp (hcov.symm ▸ mem_univ u) with h | h
      · have hp : IsPathConnected U₁ :=
          @isPathConnected_iff_pathConnectedSpace _ _ U₁ |>.mpr (@SimplyConnectedSpace.instPathConnectedSpace _ _ hsc₁)
        exact (hp.joinedIn s₀ hs₀.1 u h).joined_subtype.map continuous_subtype_val
      · have hp : IsPathConnected U₂ :=
          @isPathConnected_iff_pathConnectedSpace _ _ U₂ |>.mpr (@SimplyConnectedSpace.instPathConnectedSpace _ _ hsc₂)
        exact (hp.joinedIn s₀ hs₀.2 u h).joined_subtype.map continuous_subtype_val
    exact (hconn x).symm.trans (hconn y)
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x γ ↦ ?_⟩
  have : Subsingleton (FundamentalGroup RealSphere2 x) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x s₀).toEquiv.subsingleton
  exact Quotient.exact (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) 1)

private lemma complexSphere2_re_im (s : ComplexSphere2) :
    ((s.1 0).re ^ 2 + (s.1 1).re ^ 2 + (s.1 2).re ^ 2) -
      ((s.1 0).im ^ 2 + (s.1 1).im ^ 2 + (s.1 2).im ^ 2) = 1 ∧
    (s.1 0).re * (s.1 0).im + (s.1 1).re * (s.1 1).im + (s.1 2).re * (s.1 2).im = 0 := by
  have hre := congr_arg Complex.re s.2
  have him := congr_arg Complex.im s.2
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re,
    Complex.add_im, Complex.mul_im, Complex.one_im] at hre him
  exact ⟨by linarith, by linarith⟩

private lemma simplyConnected_complexSphere2 : SimplyConnectedSpace ComplexSphere2 := by
  have : SimplyConnectedSpace RealSphere2 := simplyConnected_realSphere2
  have hre_pos : ∀ s : ComplexSphere2,
      0 < (s.1 0).re ^ 2 + (s.1 1).re ^ 2 + (s.1 2).re ^ 2 := fun s ↦ by
    have h := (complexSphere2_re_im s).1
    have : 0 ≤ (s.1 0).im ^ 2 + (s.1 1).im ^ 2 + (s.1 2).im ^ 2 := by positivity
    linarith
  let nr : ComplexSphere2 → ℝ := fun s ↦ √((s.1 0).re ^ 2 + (s.1 1).re ^ 2 + (s.1 2).re ^ 2)
  have hnr_pos : ∀ s, 0 < nr s := fun s ↦ Real.sqrt_pos.mpr (hre_pos s)
  let toR : C(ComplexSphere2, RealSphere2) :=
    { toFun := fun s ↦ ⟨fun i ↦ (s.1 i).re / nr s, by
        have h0 : nr s ≠ 0 := (hnr_pos s).ne'
        have hsq : nr s ^ 2 = (s.1 0).re ^ 2 + (s.1 1).re ^ 2 + (s.1 2).re ^ 2 :=
          Real.sq_sqrt (hre_pos s).le
        field_simp; linarith⟩
      continuous_toFun := by
        have hnr_c : Continuous nr := Continuous.sqrt (by
          have hc : ∀ i, Continuous fun s : ComplexSphere2 ↦ (s.1 i).re :=
            fun i ↦ Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtype_val)
          exact ((hc 0).pow 2 |>.add ((hc 1).pow 2)).add ((hc 2).pow 2))
        refine Continuous.subtype_mk (continuous_pi fun i ↦
          (Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtype_val)).div
            hnr_c fun s ↦ (hnr_pos s).ne') _ }
  let fromR : C(RealSphere2, ComplexSphere2) :=
    { toFun := fun u ↦ ⟨fun i ↦ (u.1 i : ℂ), by dsimp only; exact_mod_cast u.2⟩
      continuous_toFun := (continuous_pi fun i : Fin 3 ↦
        Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk
        fun u ↦ show (u.1 0 : ℂ) ^ 2 + (u.1 1 : ℂ) ^ 2 + (u.1 2 : ℂ) ^ 2 = 1 by
          exact_mod_cast u.2 }
  have hcomp₁ : fromR.comp toR |>.Homotopic (ContinuousMap.id ComplexSphere2) := by
    let nv2 : ComplexSphere2 → ℝ := fun s ↦ (s.1 0).im ^ 2 + (s.1 1).im ^ 2 + (s.1 2).im ^ 2
    have hnv2_c : Continuous nv2 := by
      have hc : ∀ i, Continuous fun s : ComplexSphere2 ↦ (s.1 i).im :=
        fun i ↦ Complex.continuous_im.comp ((continuous_apply i).comp continuous_subtype_val)
      exact ((hc 0).pow 2 |>.add ((hc 1).pow 2)).add ((hc 2).pow 2)
    have hnr_c : Continuous nr := Continuous.sqrt (by
      have hc : ∀ i, Continuous fun s : ComplexSphere2 ↦ (s.1 i).re :=
        fun i ↦ Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtype_val)
      exact ((hc 0).pow 2 |>.add ((hc 1).pow 2)).add ((hc 2).pow 2))
    refine ⟨{
      toFun := fun ts ↦
        let t : ℝ := ts.1
        let s := ts.2
        let α : ℝ := √(1 + t ^ 2 * nv2 s) / nr s
        ⟨fun i ↦ ((α * (s.1 i).re : ℝ) : ℂ) + ((t * (s.1 i).im : ℝ) : ℂ) * Complex.I, by
          obtain ⟨h1, h2⟩ := complexSphere2_re_im s
          have hnr0 : nr s ≠ 0 := (hnr_pos s).ne'
          have hnrsq : nr s ^ 2 = (s.1 0).re ^ 2 + (s.1 1).re ^ 2 + (s.1 2).re ^ 2 :=
            Real.sq_sqrt (hre_pos s).le
          have hαsq : α ^ 2 * ((s.1 0).re ^ 2 + (s.1 1).re ^ 2 + (s.1 2).re ^ 2) =
              1 + t ^ 2 * nv2 s := by
            dsimp [α]; rw [div_pow, Real.sq_sqrt (by dsimp [nv2]; positivity), ← hnrsq,
              div_mul_cancel₀ _ (pow_ne_zero 2 hnr0)]
          have hci : ∀ j : Fin 3,
              ((((α * (s.1 j).re : ℝ) : ℂ) + ((t * (s.1 j).im : ℝ) : ℂ) * Complex.I) ^ 2).re =
                (α * (s.1 j).re) ^ 2 - (t * (s.1 j).im) ^ 2 ∧
              ((((α * (s.1 j).re : ℝ) : ℂ) + ((t * (s.1 j).im : ℝ) : ℂ) * Complex.I) ^ 2).im =
                2 * α * t * ((s.1 j).re * (s.1 j).im) := fun j ↦ by
            exact ⟨by simp [sq], by simp [sq]; ring⟩
          dsimp only
          apply Complex.ext
          · simp only [Complex.add_re, Complex.one_re, (hci 0).1, (hci 1).1, (hci 2).1]
            dsimp only [nv2] at hαsq; linarith
          · simp only [Complex.add_im, Complex.one_im, (hci 0).2, (hci 1).2, (hci 2).2]
            linear_combination 2 * α * t * h2⟩
      continuous_toFun := by
        have ht : Continuous fun ts : I × ComplexSphere2 ↦ (ts.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have hα : Continuous fun ts : I × ComplexSphere2 ↦
            √(1 + (ts.1 : ℝ) ^ 2 * nv2 ts.2) / nr ts.2 :=
          (Continuous.sqrt (continuous_const.add ((ht.pow 2).mul (hnv2_c.comp continuous_snd)))).div
            (hnr_c.comp continuous_snd) fun ts ↦ (hnr_pos ts.2).ne'
        refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
        have hri : Continuous fun ts : I × ComplexSphere2 ↦ (ts.2.1 i).re :=
          Complex.continuous_re.comp ((continuous_apply i).comp
            (continuous_subtype_val.comp continuous_snd))
        have hii : Continuous fun ts : I × ComplexSphere2 ↦ (ts.2.1 i).im :=
          Complex.continuous_im.comp ((continuous_apply i).comp
            (continuous_subtype_val.comp continuous_snd))
        exact (Complex.continuous_ofReal.comp (hα.mul hri)).add
          ((Complex.continuous_ofReal.comp (ht.mul hii)).mul continuous_const)
      map_zero_left := fun s ↦ by ext i; simp [fromR, toR, div_eq_inv_mul]
      map_one_left := fun s ↦ by
        obtain ⟨h1, _⟩ := complexSphere2_re_im s
        have heq : √(1 + 1 ^ 2 * nv2 s) = nr s := by
          dsimp [nr, nv2]; congr 1; linarith
        ext i; dsimp
        rw [heq, div_self (hnr_pos s).ne', one_mul, one_mul, Complex.re_add_im] }⟩
  have hcomp₂ : toR.comp fromR = ContinuousMap.id RealSphere2 := by
    ext u i; dsimp [toR, fromR, nr]
    rw [u.2, Real.sqrt_one, div_one]
  let hequiv : ContinuousMap.HomotopyEquiv ComplexSphere2 RealSphere2 :=
    { toFun := toR
      invFun := fromR
      left_inv := hcomp₁
      right_inv := by rw [hcomp₂] }
  exact hequiv.simplyConnectedSpace

private abbrev basePunctured {k : ℕ} (a : Fin k → ℝ) : Type :=
  {w : ℂ // w ≠ 0 ∧ ∀ i : Fin k, w ≠ (a i : ℂ)}

private abbrev quadricTotal {k : ℕ} (a : Fin k → ℝ) : Type :=
  {v : Fin 3 → ℂ //
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0 ∧ ∀ i : Fin k, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ (a i : ℂ)}

private lemma neg_one_mem_base {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    (-1 : ℂ) ≠ 0 ∧ ∀ i : Fin k, (-1 : ℂ) ≠ (a i : ℂ) :=
  ⟨by norm_num, fun i h ↦ by
    have : (-1 : ℝ) = a i := by exact_mod_cast h
    linarith [ha i]⟩

private lemma sqrt_lift_path (γ : C(I, {w : ℂ // w ≠ 0})) (hγ0 : (γ 0).1 = -1) :
    ∃ r : C(I, ℂ), r 0 = Complex.I ∧ ∀ t : I, r t ^ 2 = (γ t).1 := by
  have hpi : (complexNeZeroToCircle.comp γ) 0 = Circle.exp π := by
    apply Subtype.ext
    have hl : (((complexNeZeroToCircle.comp γ) 0 : Circle) : ℂ) = -1 := by
      change (γ 0).1 / (‖(γ 0).1‖ : ℂ) = -1; simp [hγ0]
    rw [hl, Circle.coe_exp, Complex.exp_pi_mul_I]
  let Θ := Circle.isCoveringMap_exp.liftPath (complexNeZeroToCircle.comp γ) π hpi
  have hΘ0 : Θ 0 = π := Circle.isCoveringMap_exp.liftPath_zero ..
  have hΘ : ∀ t : I, Circle.exp (Θ t) = complexNeZeroToCircle (γ t) :=
    fun t ↦ congr_fun (Circle.isCoveringMap_exp.liftPath_lifts (complexNeZeroToCircle.comp γ) π hpi) t
  refine ⟨⟨fun t ↦ ((√‖(γ t).1‖ : ℝ) : ℂ) * (Circle.exp (Θ t / 2) : ℂ),
    (Complex.continuous_ofReal.comp
      (Continuous.sqrt (continuous_norm.comp (continuous_subtype_val.comp γ.continuous)))).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp (Θ.continuous.div_const 2)))⟩,
    ?_, fun t ↦ ?_⟩
  · change ((√‖(γ 0).1‖ : ℝ) : ℂ) * (Circle.exp (Θ 0 / 2) : ℂ) = Complex.I
    rw [hγ0, hΘ0, norm_neg, norm_one, Real.sqrt_one, Complex.ofReal_one, one_mul, Circle.coe_exp]
    have : ((π / 2 : ℝ) : ℂ) * Complex.I = (π : ℂ) / 2 * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_div_two_mul_I]
  · change (((√‖(γ t).1‖ : ℝ) : ℂ) * (Circle.exp (Θ t / 2) : ℂ)) ^ 2 = (γ t).1
    have hcexp : ((Circle.exp (Θ t / 2) : ℂ)) ^ 2 = (Circle.exp (Θ t) : ℂ) := by
      rw [sq, ← Circle.coe_mul, ← Circle.exp_add, add_halves]
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), hcexp, hΘ t]
    dsimp [complexNeZeroToCircle]
    exact mul_div_cancel₀ (γ t).1 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (γ t).2))

private lemma eq_I_of_sq_eq_neg_one_path {f : I → ℂ} (hf : Continuous f)
    (hsq : ∀ t : I, f t ^ 2 = -1) {t₀ : I} (h0 : f t₀ = Complex.I) :
    ∀ t : I, f t = Complex.I := by
  have hdich : ∀ t : I, f t = Complex.I ∨ f t = -Complex.I := by
    intro t
    have : (f t - Complex.I) * (f t + Complex.I) = 0 := by
      linear_combination hsq t - Complex.I_sq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  let A : Set I := f ⁻¹' {Complex.I}
  have hcl : IsClosed A := isClosed_singleton.preimage hf
  have hop : IsOpen A := by
    have : A = (f ⁻¹' {-Complex.I})ᶜ := by
      ext t; simp only [A, mem_preimage, mem_singleton_iff, mem_compl_iff]
      rcases hdich t with h | h
      · simp [h, show Complex.I ≠ -Complex.I by
          intro hc; have := congr_arg Complex.im hc; norm_num at this]
      · simp [h, show -Complex.I ≠ Complex.I by
          intro hc; have := congr_arg Complex.im hc; norm_num at this]
    rw [this]; exact (isClosed_singleton.preimage hf).isOpen_compl
  have hsub := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨t₀, h0⟩
  intro t; exact Set.eq_univ_iff_forall.mp hsub t

private lemma pathConnected_basePunctured {k : ℕ} (a : Fin k → ℝ) :
    PathConnectedSpace (basePunctured a) := by
  let S : Finset ℂ := insert 0 (Finset.univ.image fun i : Fin k ↦ (a i : ℂ))
  have := pathConnected_compl_finite S
  let f : {z : ℂ // z ∉ (S : Set ℂ)} → basePunctured a := fun z ↦
    ⟨z.1, fun h ↦ z.2 (by simp [S, h]), fun i h ↦ z.2 (by
      simp only [S, Finset.coe_insert, mem_insert_iff, Finset.mem_coe, Finset.mem_image]
      exact Or.inr ⟨i, Finset.mem_univ i, h.symm⟩)⟩
  have hsurj : Function.Surjective f := fun w ↦
    ⟨⟨w.1, fun h ↦ by
      simp only [S, Finset.coe_insert, mem_insert_iff, Finset.mem_coe, Finset.mem_image] at h
      rcases h with h0 | ⟨i, _, hi⟩
      · exact w.2.1 h0
      · exact w.2.2 i hi.symm⟩, rfl⟩
  exact hsurj.pathConnectedSpace (Continuous.subtype_mk continuous_subtype_val _)

private lemma pathConnected_quadricTotal {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    PathConnectedSpace (quadricTotal a) := by
  have := pathConnected_basePunctured a
  have : SimplyConnectedSpace ComplexSphere2 := simplyConnected_complexSphere2
  let b₀ : basePunctured a := ⟨-1, neg_one_mem_base ha⟩
  let y₀ : quadricTotal a := ⟨![Complex.I, 0, 0], by
    simpa using neg_one_mem_base ha⟩
  let s₀ : ComplexSphere2 := ⟨![1, 0, 0], by simp⟩
  have hjoin : ∀ y : quadricTotal a, Joined y₀ y := by
    intro y
    let by_pt : basePunctured a := ⟨y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2, y.2⟩
    let γ : Path b₀ by_pt := PathConnectedSpace.somePath b₀ by_pt
    let γ' : C(I, {w : ℂ // w ≠ 0}) :=
      ⟨fun t ↦ ⟨(γ t).1, (γ t).2.1⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk fun t ↦ (γ t).2.1⟩
    obtain ⟨r, hr0, hrsq⟩ := sqrt_lift_path γ' (by simp [γ', γ.source, b₀])
    have hrsq' : ∀ t : I, r t ^ 2 = (γ t).1 := hrsq
    have hγ1 : (γ 1).1 = y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 := congr_arg Subtype.val γ.target
    have hr1_ne : r 1 ≠ 0 := fun h ↦ by
      have h1 := (hrsq' 1).trans hγ1; rw [h, zero_pow (by omega)] at h1
      exact y.2.1 h1.symm
    let s₁ : ComplexSphere2 := ⟨fun j ↦ y.1 j / r 1, by
      have h1 : r 1 ^ 2 = y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 := (hrsq' 1).trans hγ1
      dsimp only; field_simp [hr1_ne]; linear_combination -h1⟩
    let sp : Path s₀ s₁ := PathConnectedSpace.somePath s₀ s₁
    exact ⟨{
      toFun := fun t ↦ ⟨fun j ↦ r t * (sp t).1 j, by
        have hq : (r t * (sp t).1 0) ^ 2 + (r t * (sp t).1 1) ^ 2 + (r t * (sp t).1 2) ^ 2 =
            (γ t).1 := by
          calc (r t * (sp t).1 0) ^ 2 + (r t * (sp t).1 1) ^ 2 + (r t * (sp t).1 2) ^ 2
              = r t ^ 2 * ((sp t).1 0 ^ 2 + (sp t).1 1 ^ 2 + (sp t).1 2 ^ 2) := by ring
            _ = (γ t).1 := by rw [(sp t).2, mul_one, hrsq' t]
        rw [hq]; exact (γ t).2⟩
      continuous_toFun := (continuous_pi fun j : Fin 3 ↦
        r.continuous.mul (((continuous_apply j).comp continuous_subtype_val).comp sp.continuous)).subtype_mk
        fun t ↦ by
          have hq : (r t * (sp t).1 0) ^ 2 + (r t * (sp t).1 1) ^ 2 + (r t * (sp t).1 2) ^ 2 =
              (γ t).1 := by
            calc (r t * (sp t).1 0) ^ 2 + (r t * (sp t).1 1) ^ 2 + (r t * (sp t).1 2) ^ 2
                = r t ^ 2 * ((sp t).1 0 ^ 2 + (sp t).1 1 ^ 2 + (sp t).1 2 ^ 2) := by ring
              _ = (γ t).1 := by rw [(sp t).2, mul_one, hrsq' t]
          exact ⟨fun h0 ↦ (γ t).2.1 (hq.symm.trans (by simpa using h0)),
            fun i hi ↦ (γ t).2.2 i (hq.symm.trans (by simpa using hi))⟩
      source' := by
        ext j; change r 0 * (sp 0).1 j = y₀.1 j
        rw [hr0, sp.source]; fin_cases j <;> simp [s₀, y₀]
      target' := by
        ext j; change r 1 * (sp 1).1 j = y.1 j
        rw [sp.target]; dsimp [s₁]; exact mul_div_cancel₀ _ hr1_ne }⟩
  exact PathConnectedSpace.mk ⟨y₀⟩ fun x y ↦ (hjoin x).symm.trans (hjoin y)

private def fundamentalGroupQuadricEquivBase {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    let b₀ : basePunctured a := ⟨-1, neg_one_mem_base ha⟩
    let y₀ : quadricTotal a := ⟨![Complex.I, 0, 0], by simpa using neg_one_mem_base ha⟩
    FundamentalGroup (quadricTotal a) y₀ ≃* FundamentalGroup (basePunctured a) b₀ := by
  intro b₀ y₀
  have : SimplyConnectedSpace ComplexSphere2 := simplyConnected_complexSphere2
  let qMap : C(quadricTotal a, basePunctured a) :=
    { toFun := fun v ↦ ⟨v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2, v.2⟩
      continuous_toFun := by
        have hc : ∀ j, Continuous fun v : quadricTotal a ↦ v.1 j :=
          fun j ↦ (continuous_apply j).comp continuous_subtype_val
        exact (((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).subtype_mk fun v ↦ v.2) }
  have hqb : qMap y₀ = b₀ := by ext; simp [qMap, y₀, b₀]
  let φ : FundamentalGroup (quadricTotal a) y₀ →* FundamentalGroup (basePunctured a) b₀ :=
    FundamentalGroup.mapOfEq qMap hqb
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · suffices hker : ∀ g : FundamentalGroup (quadricTotal a) y₀, φ g = 1 → g = 1 by
      intro g₁ g₂ h
      exact eq_of_mul_inv_eq_one (hker _ (by rw [map_mul, map_inv, h, mul_inv_cancel]))
    intro g hg
    refine Quotient.inductionOn g (fun η hg ↦ ?_) hg
    have hnull : Path.Homotopic ((η.map qMap.continuous).cast hqb.symm hqb.symm) (Path.refl b₀) := by
      change FundamentalGroup.mapOfEq qMap hqb (FundamentalGroup.fromPath ⟦η⟧) = 1 at hg
      rw [FundamentalGroup.mapOfEq_apply] at hg
      exact Quotient.exact hg
    obtain ⟨K⟩ := hnull
    let toNe : C(basePunctured a, {w : ℂ // w ≠ 0}) :=
      ⟨fun w ↦ ⟨w.1, w.2.1⟩, continuous_subtype_val.subtype_mk fun w ↦ w.2.1⟩
    let γ₀ : C(I, {w : ℂ // w ≠ 0}) :=
      toNe.comp ((η.map qMap.continuous).cast hqb.symm hqb.symm).toContinuousMap
    have hpi : (complexNeZeroToCircle.comp γ₀) 0 = Circle.exp π := by
      apply Subtype.ext
      have hγ00 : (γ₀ 0).1 = -1 := by simp [γ₀, toNe, b₀]
      have hl : (((complexNeZeroToCircle.comp γ₀) 0 : Circle) : ℂ) = -1 := by
        change (γ₀ 0).1 / (‖(γ₀ 0).1‖ : ℂ) = -1; simp [hγ00]
      rw [hl, Circle.coe_exp, Complex.exp_pi_mul_I]
    let f₀' := Circle.isCoveringMap_exp.liftPath (complexNeZeroToCircle.comp γ₀) π hpi
    have hK0 : ∀ t : I, (complexNeZeroToCircle.comp (toNe.comp K.toContinuousMap)) (0, t) =
        Circle.exp (f₀' t) := fun t ↦ by
      have h1 : K (0, t) = ((η.map qMap.continuous).cast hqb.symm hqb.symm) t := K.map_zero_left t
      have h2 := congr_fun (Circle.isCoveringMap_exp.liftPath_lifts
        (complexNeZeroToCircle.comp γ₀) π hpi) t
      simpa [γ₀, h1] using h2.symm
    let Θ := Circle.isCoveringMap_exp.liftHomotopy
      (complexNeZeroToCircle.comp (toNe.comp K.toContinuousMap)) f₀' hK0
    let r : I × I → ℂ := fun st ↦
      ((√‖(K st).1‖ : ℝ) : ℂ) * (Circle.exp (Θ st / 2) : ℂ)
    have hr_c : Continuous r :=
      (Complex.continuous_ofReal.comp
        (Continuous.sqrt (continuous_norm.comp (continuous_subtype_val.comp K.continuous)))).mul
        (continuous_subtype_val.comp (Circle.exp.continuous.comp (Θ.continuous.div_const 2)))
    have hrsq : ∀ st : I × I, r st ^ 2 = (K st).1 := fun st ↦ by
      have hΘ : Circle.exp (Θ st) = complexNeZeroToCircle (toNe (K st)) :=
        congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts ..) st
      dsimp [r]
      have hcexp : ((Circle.exp (Θ st / 2) : ℂ)) ^ 2 =
          (complexNeZeroToCircle (toNe (K st)) : ℂ) := by
        rw [sq, ← Circle.coe_mul, ← Circle.exp_add, add_halves, hΘ]
      change (((√‖(K st).1‖ : ℝ) : ℂ) * (Circle.exp (Θ st / 2) : ℂ)) ^ 2 = (K st).1
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), hcexp]
      dsimp [complexNeZeroToCircle, toNe]
      exact mul_div_cancel₀ (K st).1 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (K st).2.1))
    have hr00 : r (0, 0) = Complex.I := by
      have hΘ00 : Θ (0, 0) = π := (Circle.isCoveringMap_exp.liftHomotopy_zero ..).trans
        (Circle.isCoveringMap_exp.liftPath_zero ..)
      have hK00 : (K (0, 0)).1 = -1 := by
        have h0 := K.map_zero_left 0; change K (0, 0) = _ at h0; rw [h0]; simp [b₀]
      have hn1 : ((√‖(K (0, 0)).1‖ : ℝ) : ℂ) = 1 := by rw [hK00]; simp
      have hce : (Circle.exp (Θ (0, 0) / 2) : ℂ) = Complex.I := by
        rw [hΘ00, Circle.coe_exp, show ((π / 2 : ℝ) : ℂ) * Complex.I = (π : ℂ) / 2 * Complex.I by
          push_cast; ring, Complex.exp_pi_div_two_mul_I]
      change ((√‖(K (0, 0)).1‖ : ℝ) : ℂ) * (Circle.exp (Θ (0, 0) / 2) : ℂ) = Complex.I
      rw [hn1, hce, one_mul]
    have hrs0 : ∀ s : I, r (s, 0) = Complex.I :=
      eq_I_of_sq_eq_neg_one_path (hr_c.comp (continuous_id.prodMk continuous_const))
        (fun s ↦ (hrsq (s, 0)).trans (by
          have h := K.prop' s 0 (Or.inl rfl); change K (s, 0) = _ at h; rw [h]; simp [b₀])) hr00
    have hr1t : ∀ t : I, r (1, t) = Complex.I :=
      eq_I_of_sq_eq_neg_one_path (hr_c.comp (continuous_const.prodMk continuous_id))
        (fun t ↦ (hrsq (1, t)).trans (by
          have h := K.map_one_left t; change K (1, t) = b₀ at h; rw [h])) (hrs0 1)
    have hrs1 : ∀ s : I, r (s, 1) = Complex.I :=
      eq_I_of_sq_eq_neg_one_path (hr_c.comp (continuous_id.prodMk continuous_const))
        (fun s ↦ (hrsq (s, 1)).trans (by
          have h := K.prop' s 1 (Or.inr rfl); change K (s, 1) = _ at h; rw [h]; simp [b₀])) (hr1t 1)
    have hr0_ne : ∀ t : I, r (0, t) ≠ 0 := fun t h ↦ by
      have := hrsq (0, t); rw [h, zero_pow (by omega)] at this
      exact (K (0, t)).2.1 this.symm
    let s₀ : ComplexSphere2 := ⟨![1, 0, 0], by simp⟩
    have hsp_mem : ∀ t : I,
        ((η t).1 0 / r (0, t)) ^ 2 + ((η t).1 1 / r (0, t)) ^ 2 + ((η t).1 2 / r (0, t)) ^ 2 = 1 :=
      fun t ↦ by
        have h0 : r (0, t) ≠ 0 := hr0_ne t
        have hq : r (0, t) ^ 2 = (η t).1 0 ^ 2 + (η t).1 1 ^ 2 + (η t).1 2 ^ 2 :=
          (hrsq (0, t)).trans (congr_arg Subtype.val (K.map_zero_left t))
        field_simp [h0]; linear_combination -hq
    let sp : Path s₀ s₀ :=
      { toFun := fun t ↦ ⟨fun j ↦ (η t).1 j / r (0, t), hsp_mem t⟩
        continuous_toFun := (continuous_pi fun j : Fin 3 ↦
          (((continuous_apply j).comp continuous_subtype_val).comp η.continuous).div
            (hr_c.comp (continuous_const.prodMk continuous_id)) hr0_ne).subtype_mk hsp_mem
        source' := by ext j; fin_cases j <;> simp [hrs0 0, η.source, y₀, s₀]
        target' := by ext j; fin_cases j <;> simp [hrs1 0, η.target, y₀, s₀] }
    have hsp_null : Path.Homotopic sp (Path.refl s₀) :=
      Quotient.exact (Subsingleton.elim (FundamentalGroup.fromPath ⟦sp⟧) 1)
    obtain ⟨L⟩ := hsp_null
    apply Quotient.sound
    exact ⟨{
      toFun := fun st ↦ ⟨fun j ↦ r st * (L st).1 j, by
        have hq : (r st * (L st).1 0) ^ 2 + (r st * (L st).1 1) ^ 2 + (r st * (L st).1 2) ^ 2 =
            (K st).1 := by
          calc (r st * (L st).1 0) ^ 2 + (r st * (L st).1 1) ^ 2 + (r st * (L st).1 2) ^ 2
              = r st ^ 2 * ((L st).1 0 ^ 2 + (L st).1 1 ^ 2 + (L st).1 2 ^ 2) := by ring
            _ = (K st).1 := by rw [(L st).2, mul_one, hrsq st]
        rw [hq]; exact (K st).2⟩
      continuous_toFun := (continuous_pi fun j : Fin 3 ↦
        hr_c.mul (((continuous_apply j).comp continuous_subtype_val).comp L.continuous)).subtype_mk
        fun st ↦ by
          have hq : (r st * (L st).1 0) ^ 2 + (r st * (L st).1 1) ^ 2 + (r st * (L st).1 2) ^ 2 =
              (K st).1 := by
            calc (r st * (L st).1 0) ^ 2 + (r st * (L st).1 1) ^ 2 + (r st * (L st).1 2) ^ 2
                = r st ^ 2 * ((L st).1 0 ^ 2 + (L st).1 1 ^ 2 + (L st).1 2 ^ 2) := by ring
              _ = (K st).1 := by rw [(L st).2, mul_one, hrsq st]
          exact ⟨fun h0 ↦ (K st).2.1 (hq.symm.trans (by simpa using h0)),
            fun i hi ↦ (K st).2.2 i (hq.symm.trans (by simpa using hi))⟩
      map_zero_left := fun t ↦ by
        ext j
        have hL : L (0, t) = sp t := L.map_zero_left t
        change r (0, t) * (L (0, t)).1 j = (η t).1 j
        rw [hL]; dsimp [sp]; exact mul_div_cancel₀ _ (hr0_ne t)
      map_one_left := fun t ↦ by
        ext j
        have hL : L (1, t) = s₀ := L.map_one_left t
        change r (1, t) * (L (1, t)).1 j = y₀.1 j
        rw [hr1t t, hL]; fin_cases j <;> simp [s₀, y₀]
      prop' := fun s t ht ↦ by
        rcases ht with rfl | rfl
        · ext j
          have hL : L (s, 0) = s₀ := (L.prop' s 0 (Or.inl rfl)).trans sp.source
          change r (s, 0) * (L (s, 0)).1 j = (η 0).1 j
          rw [hrs0 s, hL, η.source]; fin_cases j <;> simp [s₀, y₀]
        · ext j
          have hL : L (s, 1) = s₀ := (L.prop' s 1 (Or.inr rfl)).trans sp.target
          change r (s, 1) * (L (s, 1)).1 j = (η 1).1 j
          rw [hrs1 s, hL, η.target]; fin_cases j <;> simp [s₀, y₀] }⟩
  · intro gb
    refine Quotient.inductionOn gb fun γ ↦ ?_
    let γ' : C(I, {w : ℂ // w ≠ 0}) :=
      ⟨fun t ↦ ⟨(γ t).1, (γ t).2.1⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk fun t ↦ (γ t).2.1⟩
    obtain ⟨r, hr0, hrsq_raw⟩ := sqrt_lift_path γ' (by simp [γ', γ.source, b₀])
    have hrsq : ∀ t : I, r t ^ 2 = (γ t).1 := hrsq_raw
    have hr1 : r 1 = Complex.I ∨ r 1 = -Complex.I := by
      have h1 : r 1 ^ 2 = -1 := (hrsq 1).trans (by simp [γ.target, b₀])
      have : (r 1 - Complex.I) * (r 1 + Complex.I) = 0 := by
        linear_combination h1 - Complex.I_sq
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases hr1 with hpos | hneg
    · have hη1 : ∀ t : I,
          (![r t, (0 : ℂ), 0] : Fin 3 → ℂ) 0 ^ 2 + (![r t, (0 : ℂ), 0] : Fin 3 → ℂ) 1 ^ 2 +
            (![r t, (0 : ℂ), 0] : Fin 3 → ℂ) 2 ^ 2 ≠ 0 ∧
          ∀ i : Fin k,
            (![r t, (0 : ℂ), 0] : Fin 3 → ℂ) 0 ^ 2 + (![r t, (0 : ℂ), 0] : Fin 3 → ℂ) 1 ^ 2 +
              (![r t, (0 : ℂ), 0] : Fin 3 → ℂ) 2 ^ 2 ≠ (a i : ℂ) := fun t ↦ by
        simpa [hrsq t] using (γ t).2
      let η : Path y₀ y₀ :=
        { toFun := fun t ↦ ⟨![r t, 0, 0], hη1 t⟩
          continuous_toFun := ((continuous_pi fun j : Fin 3 ↦ by
            fin_cases j <;> dsimp <;> fun_prop :
            Continuous fun t : I ↦ (![r t, (0 : ℂ), 0] : Fin 3 → ℂ)).subtype_mk hη1)
          source' := by ext j; fin_cases j <;> simp [hr0, y₀]
          target' := by ext j; fin_cases j <;> simp [hpos, y₀] }
      refine ⟨FundamentalGroup.fromPath ⟦η⟧, ?_⟩
      change FundamentalGroup.mapOfEq qMap hqb (FundamentalGroup.fromPath ⟦η⟧) =
        FundamentalGroup.fromPath ⟦γ⟧
      rw [FundamentalGroup.mapOfEq_apply]
      apply Quotient.sound
      dsimp only
      have : ((η.map qMap.continuous).cast hqb.symm hqb.symm) = γ := by
        ext t; change (r t) ^ 2 + 0 ^ 2 + 0 ^ 2 = (γ t).1; simp [hrsq t]
      rw [this]
    · let ηRaw : I → Fin 3 → ℂ := fun t ↦
        ![r t * (Real.cos (π * (t : ℝ)) : ℂ), r t * (Real.sin (π * (t : ℝ)) : ℂ), 0]
      have hη2 : ∀ t : I, ηRaw t 0 ^ 2 + ηRaw t 1 ^ 2 + ηRaw t 2 ^ 2 ≠ 0 ∧
          ∀ i : Fin k, ηRaw t 0 ^ 2 + ηRaw t 1 ^ 2 + ηRaw t 2 ^ 2 ≠ (a i : ℂ) := fun t ↦ by
        have hcs : (Real.cos (π * (t : ℝ)) : ℂ) ^ 2 + (Real.sin (π * (t : ℝ)) : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq (π * (t : ℝ))
        have hq : ηRaw t 0 ^ 2 + ηRaw t 1 ^ 2 + ηRaw t 2 ^ 2 = (γ t).1 := by
          dsimp [ηRaw]
          calc (r t * (Real.cos (π * (t : ℝ)) : ℂ)) ^ 2 +
                (r t * (Real.sin (π * (t : ℝ)) : ℂ)) ^ 2 + 0 ^ 2
              = r t ^ 2 * ((Real.cos (π * (t : ℝ)) : ℂ) ^ 2 +
                  (Real.sin (π * (t : ℝ)) : ℂ) ^ 2) := by ring
            _ = (γ t).1 := by rw [hcs, mul_one, hrsq t]
        rw [hq]; exact (γ t).2
      let η : Path y₀ y₀ :=
        { toFun := fun t ↦ ⟨ηRaw t, hη2 t⟩
          continuous_toFun := ((continuous_pi fun j : Fin 3 ↦ by
            fin_cases j <;> dsimp [ηRaw] <;> fun_prop : Continuous ηRaw).subtype_mk hη2)
          source' := by ext j; fin_cases j <;> simp [ηRaw, hr0, y₀]
          target' := by ext j; fin_cases j <;> simp [ηRaw, hneg, y₀] }
      refine ⟨FundamentalGroup.fromPath ⟦η⟧, ?_⟩
      change FundamentalGroup.mapOfEq qMap hqb (FundamentalGroup.fromPath ⟦η⟧) =
        FundamentalGroup.fromPath ⟦γ⟧
      rw [FundamentalGroup.mapOfEq_apply]
      apply Quotient.sound
      dsimp only
      have : ((η.map qMap.continuous).cast hqb.symm hqb.symm) = γ := by
        ext t
        have hcs : (Real.cos (π * (t : ℝ)) : ℂ) ^ 2 +
            (Real.sin (π * (t : ℝ)) : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq (π * (t : ℝ))
        dsimp [η, ηRaw, qMap]
        calc (r t * (Real.cos (π * (t : ℝ)) : ℂ)) ^ 2 +
              (r t * (Real.sin (π * (t : ℝ)) : ℂ)) ^ 2 + 0 ^ 2
            = r t ^ 2 * ((Real.cos (π * (t : ℝ)) : ℂ) ^ 2 +
                (Real.sin (π * (t : ℝ)) : ℂ) ^ 2) := by ring
          _ = (γ t).1 := by rw [hcs, mul_one, hrsq t]
      rw [this]

/-! ### Module 5: Product decomposition of `X = F⁻¹(U)` and main theorem -/

private lemma mem_quadricConeComplement_iff {k : ℕ} (a : Fin k → ℝ)
    (z : OMA.S_mo_393036.omegaDomain) :
    z ∈ OMA.S_mo_393036.quadricConeComplement a ↔
      ∀ i : Fin k, z.1 1 ^ 2 + z.1 2 ^ 2 + z.1 3 ^ 2 ≠ (a i : ℂ) * z.1 0 ^ 2 := by
  have hz0 : z.1 0 ≠ 0 := (mul_ne_zero_iff.mp z.2).1
  have hzq : z.1 1 ^ 2 + z.1 2 ^ 2 + z.1 3 ^ 2 ≠ 0 := (mul_ne_zero_iff.mp z.2).2
  simp only [OMA.S_mo_393036.quadricConeComplement, OMA.S_mo_393036.puncturedLine,
    OMA.S_mo_393036.quadricMap, mem_preimage, mem_compl_iff, mem_union, mem_insert_iff,
    mem_singleton_iff, mem_range]
  constructor
  · intro h i heq
    apply h; right; refine ⟨i, ?_⟩
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 ((z.1 0 ^ 2)⁻¹) (inv_ne_zero (pow_ne_zero 2 hz0)), ?_⟩
    ext j; fin_cases j
    · simp [inv_mul_cancel₀ (pow_ne_zero 2 hz0)]
    · simp [heq, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 hz0)]
  · intro h hbad
    rcases hbad with (h10 | h01) | ⟨i, hi⟩
    · rw [Projectivization.mk_eq_mk_iff'] at h10
      obtain ⟨c, hc⟩ := h10
      have h1 := congr_fun hc 1; simp at h1; exact hzq h1.symm
    · rw [Projectivization.mk_eq_mk_iff'] at h01
      obtain ⟨c, hc⟩ := h01
      have h0 := congr_fun hc 0; simp at h0; exact pow_ne_zero 2 hz0 h0.symm
    · rw [Projectivization.mk_eq_mk_iff'] at hi
      obtain ⟨c, hc⟩ := hi
      have h0 := congr_fun hc 0; simp at h0
      have h1 := congr_fun hc 1; simp at h1
      exact h i (by
        linear_combination -h0 * (z.1 1 ^ 2 + z.1 2 ^ 2 + z.1 3 ^ 2) + h1 * z.1 0 ^ 2)

private def quadricConeHomeomorph {k : ℕ} (a : Fin k → ℝ) :
    OMA.S_mo_393036.quadricConeComplement a ≃ₜ {c : ℂ // c ≠ 0} × quadricTotal a where
  toFun x :=
    let z := x.1.1
    have hz0 : z 0 ≠ 0 := (mul_ne_zero_iff.mp x.1.2).1
    have hzq : z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≠ 0 := (mul_ne_zero_iff.mp x.1.2).2
    have hxa := (mem_quadricConeComplement_iff a x.1).mp x.2
    (⟨z 0, hz0⟩, ⟨![z 1 / z 0, z 2 / z 0, z 3 / z 0], by
      have hsum : (z 1 / z 0) ^ 2 + (z 2 / z 0) ^ 2 + (z 3 / z 0) ^ 2 =
          (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) / z 0 ^ 2 := by ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsum]
      refine ⟨div_ne_zero hzq (pow_ne_zero 2 hz0), fun i hi ↦ hxa i ?_⟩
      exact (div_eq_iff (pow_ne_zero 2 hz0)).mp hi⟩)
  invFun cv :=
    let c := cv.1.1
    let v := cv.2.1
    have hsum : (c * v 0) ^ 2 + (c * v 1) ^ 2 + (c * v 2) ^ 2 =
        c ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
    ⟨⟨![c, c * v 0, c * v 1, c * v 2], by
      change c * ((c * v 0) ^ 2 + (c * v 1) ^ 2 + (c * v 2) ^ 2) ≠ 0
      rw [hsum]
      exact mul_ne_zero cv.1.2 (mul_ne_zero (pow_ne_zero 2 cv.1.2) cv.2.2.1)⟩,
      (mem_quadricConeComplement_iff a _).mpr fun i hi ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi
        rw [hsum, mul_comm (a i : ℂ)] at hi
        exact cv.2.2.2 i (mul_left_cancel₀ (pow_ne_zero 2 cv.1.2) hi)⟩
  left_inv x := by
    have hz0 : x.1.1 0 ≠ 0 := (mul_ne_zero_iff.mp x.1.2).1
    ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hz0]
  right_inv := fun ⟨c, v⟩ ↦ by
    apply Prod.ext
    · ext; simp
    · ext j; fin_cases j <;> simp [mul_div_cancel_left₀ _ c.2]
  continuous_toFun := by
    have hc : ∀ i : Fin 4, Continuous fun x : OMA.S_mo_393036.quadricConeComplement a ↦ x.1.1 i :=
      fun i ↦ (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
    have h0 : ∀ x : OMA.S_mo_393036.quadricConeComplement a, x.1.1 0 ≠ 0 :=
      fun x ↦ (mul_ne_zero_iff.mp x.1.2).1
    refine (Continuous.subtype_mk (hc 0) _).prodMk (Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _)
    fin_cases j
    · exact (hc 1).div (hc 0) h0
    · exact (hc 2).div (hc 0) h0
    · exact (hc 3).div (hc 0) h0
  continuous_invFun := by
    have hc0 : Continuous fun cv : {c : ℂ // c ≠ 0} × quadricTotal a ↦ cv.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have hv : ∀ j : Fin 3, Continuous fun cv : {c : ℂ // c ≠ 0} × quadricTotal a ↦ cv.2.1 j :=
      fun j ↦ (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
    fin_cases i
    · exact hc0
    · exact hc0.mul (hv 0)
    · exact hc0.mul (hv 1)
    · exact hc0.mul (hv 2)

private lemma basePunctured_fundamentalGroup {k : ℕ} {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hinj : Function.Injective a) (b₀ : basePunctured a) :
    Nonempty (FundamentalGroup (basePunctured a) b₀ ≃* FreeGroup (Fin (k + 1))) := by
  let S : Finset ℝ := insert 0 (Finset.univ.image a)
  have h0_not : (0 : ℝ) ∉ Finset.univ.image a := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩; linarith [ha i]
  have hcard : S.card = k + 1 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
  let pEmb : Fin (k + 1) ↪o ℝ := S.orderEmbOfFin hcard
  have hp_mono : StrictMono pEmb := pEmb.strictMono
  have hp_range : Set.range pEmb = (S : Set ℝ) := Finset.range_orderEmbOfFin S hcard
  let e : basePunctured a ≃ₜ {z : ℂ // ∀ j : Fin (k + 1), z ≠ (pEmb j : ℂ)} :=
    { toFun := fun w ↦ ⟨w.1, fun j hj ↦ by
        have hmem : pEmb j ∈ (S : Set ℝ) := hp_range ▸ mem_range_self j
        simp only [S, Finset.coe_insert, mem_insert_iff, Finset.mem_coe, Finset.mem_image,
          Finset.mem_univ, true_and] at hmem
        rcases hmem with h0 | ⟨i, hi⟩
        · exact w.2.1 (by simpa [h0] using hj)
        · exact w.2.2 i (by simpa [hi] using hj)⟩
      invFun := fun z ↦ ⟨z.1, by
        have h0S : (0 : ℝ) ∈ Set.range pEmb := by rw [hp_range]; simp [S]
        obtain ⟨j₀, hj₀⟩ := h0S
        refine ⟨by simpa [hj₀] using z.2 j₀, fun i ↦ ?_⟩
        have hiS : a i ∈ Set.range pEmb := by rw [hp_range]; simp [S]
        obtain ⟨ji, hji⟩ := hiS
        simpa [hji] using z.2 ji⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val fun z ↦ by
        have h0S : (0 : ℝ) ∈ Set.range pEmb := by rw [hp_range]; simp [S]
        obtain ⟨j₀, hj₀⟩ := h0S
        refine ⟨by simpa [hj₀] using z.2 j₀, fun i ↦ ?_⟩
        have hiS : a i ∈ Set.range pEmb := by rw [hp_range]; simp [S]
        obtain ⟨ji, hji⟩ := hiS
        simpa [hji] using z.2 ji }
  obtain ⟨eF⟩ := fundamentalGroup_compl_strictMono k pEmb hp_mono (e b₀)
  exact ⟨(fundamentalGroupCongr e b₀).trans eF⟩

private theorem main_proof (k : ℕ) (a : Fin k → ℝ) (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective a) (x₀ : OMA.S_mo_393036.quadricConeComplement a) :
    Nonempty (FundamentalGroup (OMA.S_mo_393036.quadricConeComplement a) x₀ ≃*
      Multiplicative ℤ × FreeGroup (Fin (k + 1))) := by
  have : PathConnectedSpace (quadricTotal a) := pathConnected_quadricTotal ha
  let b₀ : basePunctured a := ⟨-1, neg_one_mem_base ha⟩
  let y₀ : quadricTotal a := ⟨![Complex.I, 0, 0], by simpa using neg_one_mem_base ha⟩
  let eX := quadricConeHomeomorph a
  obtain ⟨eB⟩ := basePunctured_fundamentalGroup ha hinj b₀
  let eY : FundamentalGroup (quadricTotal a) (eX x₀).2 ≃* FreeGroup (Fin (k + 1)) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (eX x₀).2 y₀).trans
      ((fundamentalGroupQuadricEquivBase ha).trans eB)
  let eC : FundamentalGroup {c : ℂ // c ≠ 0} (eX x₀).1 ≃* Multiplicative ℤ :=
    fundamentalGroupComplexNeZero (eX x₀).1
  exact ⟨(fundamentalGroupCongr eX x₀).trans
    ((fundamentalGroupProd (eX x₀).1 (eX x₀).2).trans (MulEquiv.prodCongr eC eY))⟩

end Proof_mo_393036

theorem OMA.solution : type_of% @OMA.S_mo_393036.main :=
  fun k a ha hinj x₀ ↦ main_proof k a ha hinj x₀
