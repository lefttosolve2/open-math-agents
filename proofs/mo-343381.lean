import OMAStatements.S_mo_343381

open OMA.S_mo_343381

namespace DD

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {A : Type} [Ring A] [Algebra ℂ A]

abbrev Rule (b : Module.Basis (G × G) ℂ A) : Prop :=
  ∀ h₁ g₁ h₂ g₂ : G,
      b (h₁, g₁) * b (h₂, g₂) = if h₁ = g₁ * h₂ * g₁⁻¹ then b (h₁, g₁ * g₂) else 0

variable {b : Module.Basis (G × G) ℂ A}

noncomputable def pp (b : Module.Basis (G × G) ℂ A) (h : G) : A := b (h, 1)
noncomputable def uu (b : Module.Basis (G × G) ℂ A) (g : G) : A := ∑ h, b (h, g)

omit [Fintype G] in
lemma pp_mul_b (hb : Rule b) (h k g : G) :
    pp b h * b (k, g) = if h = k then b (k, g) else 0 := by
  unfold pp
  rw [hb]
  simp only [one_mul, inv_one, mul_one]
  by_cases hh : h = k
  · subst hh; simp
  · simp [hh]

omit [Fintype G] in
lemma pp_mul_pp (hb : Rule b) (h k : G) :
    pp b h * pp b k = if h = k then pp b k else 0 := pp_mul_b hb h k 1

omit [Fintype G] in
lemma b_mul_pp (hb : Rule b) (h g k : G) :
    b (h, g) * pp b k = if h = g * k * g⁻¹ then b (h, g) else 0 := by
  unfold pp
  rw [hb]
  simp

lemma uu_mul_b (hb : Rule b) (g h g' : G) :
    uu b g * b (h, g') = b (g * h * g⁻¹, g * g') := by
  unfold uu
  rw [Finset.sum_mul]
  simp_rw [hb]
  simp

lemma b_mul_uu (hb : Rule b) (h g g' : G) :
    b (h, g) * uu b g' = b (h, g * g') := by
  unfold uu
  rw [Finset.mul_sum]
  simp_rw [hb]
  have e : ∀ h' : G, (h = g * h' * g⁻¹) ↔ (g⁻¹ * h * g = h') := by
    intro h'
    constructor <;> intro e <;> subst e <;> group
  simp_rw [e]
  simp

lemma sum_pp (hb : Rule b) : ∑ h, pp b h = 1 := by
  have key : ∀ x : A, (∑ h, pp b h) * x = x := by
    intro x
    have : (LinearMap.mulLeft ℂ (∑ h, pp b h)) = LinearMap.id := by
      apply b.ext
      rintro ⟨k, g⟩
      simp only [LinearMap.mulLeft_apply, LinearMap.id_apply]
      rw [Finset.sum_mul]
      simp_rw [pp_mul_b hb]
      simp
    exact LinearMap.congr_fun this x
  have := key 1
  simpa using this

lemma pp_mul_uu (hb : Rule b) (h g : G) : pp b h * uu b g = b (h, g) := by
  unfold uu
  rw [Finset.mul_sum]
  simp_rw [pp_mul_b hb]
  simp

lemma uu_mul_uu (hb : Rule b) (g g' : G) : uu b g * uu b g' = uu b (g * g') := by
  rw [show uu b g = ∑ h, b (h, g) from rfl, Finset.sum_mul]
  simp_rw [b_mul_uu hb]
  rfl

lemma uu_one (hb : Rule b) : uu b 1 = 1 := by
  rw [← sum_pp hb]; rfl

lemma uu_mul_pp (hb : Rule b) (g k : G) :
    uu b g * pp b k = pp b (g * k * g⁻¹) * uu b g := by
  rw [pp_mul_uu hb]
  unfold pp
  rw [uu_mul_b hb]
  simp

lemma b_eq (hb : Rule b) (h g : G) : b (h, g) = pp b h * uu b g := (pp_mul_uu hb h g).symm

omit [Fintype G] in
lemma pp_idem (hb : Rule b) (h : G) : pp b h * pp b h = pp b h := by
  simp [pp_mul_pp hb]

lemma uu_inv (hb : Rule b) (g : G) : uu b g * uu b g⁻¹ = 1 := by
  rw [uu_mul_uu hb]; simp [uu_one hb]

section Maschke

variable (hb : Rule b) (N : Submodule A A) (π0 : A →ₗ[ℂ] A)
  (hN : ∀ y, π0 y ∈ N) (hid : ∀ y ∈ N, π0 y = y)

noncomputable def L1 (b : Module.Basis (G × G) ℂ A) (π0 : A →ₗ[ℂ] A) : A →ₗ[ℂ] A :=
  ∑ h, (LinearMap.mulLeft ℂ (pp b h)) ∘ₗ π0 ∘ₗ (LinearMap.mulLeft ℂ (pp b h))

noncomputable def L2 (b : Module.Basis (G × G) ℂ A) (π0 : A →ₗ[ℂ] A) : A →ₗ[ℂ] A :=
  ∑ g, (LinearMap.mulLeft ℂ (uu b g)) ∘ₗ L1 b π0 ∘ₗ (LinearMap.mulLeft ℂ (uu b g⁻¹))

omit [DecidableEq G] in
lemma L1_apply (y : A) : L1 b π0 y = ∑ h, pp b h * π0 (pp b h * y) := by
  simp [L1, LinearMap.sum_apply]

omit [DecidableEq G] in
lemma L2_apply (y : A) : L2 b π0 y = ∑ g, uu b g * L1 b π0 (uu b g⁻¹ * y) := by
  simp [L2, LinearMap.sum_apply]

omit [DecidableEq G] in
include hN in
lemma L1_mem (y : A) : L1 b π0 y ∈ N := by
  rw [L1_apply]
  exact N.sum_mem fun h _ => N.smul_mem (pp b h) (hN _)

include hid hb in
lemma L1_id (y : A) (hy : y ∈ N) : L1 b π0 y = y := by
  rw [L1_apply]
  have : ∀ h, pp b h * π0 (pp b h * y) = pp b h * y := by
    intro h
    have hm : pp b h * y ∈ N := N.smul_mem (pp b h) hy
    rw [hid _ hm]
    rw [← mul_assoc, pp_idem hb]
  simp_rw [this]
  rw [← Finset.sum_mul, sum_pp hb, one_mul]

include hb in
lemma L1_comm (k : G) (y : A) : L1 b π0 (pp b k * y) = pp b k * L1 b π0 y := by
  rw [L1_apply, L1_apply, Finset.mul_sum]
  have h1 : ∀ h, pp b k * (pp b h * π0 (pp b h * y)) =
      if h = k then pp b k * π0 (pp b k * y) else 0 := by
    intro h
    rw [← mul_assoc, pp_mul_pp hb]
    by_cases e : k = h
    · subst e; simp
    · simp [e, Ne.symm e]
  have h2 : ∀ h, pp b h * π0 (pp b h * (pp b k * y)) =
      if h = k then pp b k * π0 (pp b k * y) else 0 := by
    intro h
    rw [← mul_assoc, pp_mul_pp hb]
    by_cases e : h = k
    · subst e; simp
    · simp [e]
  simp_rw [h1, h2]

omit [DecidableEq G] in
include hN in
lemma L2_mem (y : A) : L2 b π0 y ∈ N := by
  rw [L2_apply]
  exact N.sum_mem fun g _ => N.smul_mem (uu b g) (L1_mem N π0 hN _)

lemma uu_inv_mul (hb : Rule b) (g : G) : uu b g⁻¹ * uu b g = 1 := by
  rw [uu_mul_uu hb]; simp [uu_one hb]

include hid hb in
lemma L2_id (y : A) (hy : y ∈ N) : L2 b π0 y = (Fintype.card G : ℂ) • y := by
  rw [L2_apply]
  have : ∀ g, uu b g * L1 b π0 (uu b g⁻¹ * y) = y := by
    intro g
    have hm : uu b g⁻¹ * y ∈ N := N.smul_mem (uu b g⁻¹) hy
    rw [L1_id hb N π0 hid _ hm, ← mul_assoc, uu_inv hb, one_mul]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

include hb in
lemma L2_u (x : G) (y : A) : L2 b π0 (uu b x * y) = uu b x * L2 b π0 y := by
  rw [L2_apply, L2_apply, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun g => ?_)).symm
  simp only [Equiv.coe_mulLeft]
  have e1 : uu b (x * g)⁻¹ * (uu b x * y) = uu b g⁻¹ * y := by
    rw [mul_inv_rev, ← uu_mul_uu hb, mul_assoc, ← mul_assoc (uu b x⁻¹), uu_inv_mul hb, one_mul]
  rw [e1, ← mul_assoc, uu_mul_uu hb]

include hb in
lemma L2_p (k : G) (y : A) : L2 b π0 (pp b k * y) = pp b k * L2 b π0 y := by
  rw [L2_apply, L2_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_assoc (uu b g⁻¹), uu_mul_pp hb, mul_assoc, L1_comm hb, ← mul_assoc, ← mul_assoc,
    uu_mul_pp hb]
  have : g * (g⁻¹ * k * g⁻¹⁻¹) * g⁻¹ = k := by group
  rw [this]

end Maschke

lemma semisimple (hb : Rule b) : IsSemisimpleRing A := by
  refine (isSemisimpleModule_iff A A).mpr ⟨fun N => ?_⟩
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective
    (N.restrictScalars ℂ).subtype (by simp)
  let π0 : A →ₗ[ℂ] A := (N.restrictScalars ℂ).subtype ∘ₗ f
  have hN : ∀ y, π0 y ∈ N := fun y => (f y).2
  have hid : ∀ y ∈ N, π0 y = y := by
    intro y hy
    have := LinearMap.congr_fun hf ⟨y, hy⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at this
    have h2 : f y = ⟨y, hy⟩ := this
    show ((f y : ↥(N.restrictScalars ℂ)) : A) = y
    rw [h2]
  let π : A →ₗ[ℂ] A := ((Fintype.card G : ℂ)⁻¹) • L2 b π0
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hπ : ∀ a y, π (a * y) = a * π y := by
    intro a
    have ha : a ∈ Submodule.span ℂ (Set.range b) := by rw [b.span_eq]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨h, g⟩, rfl⟩ := hx
      intro y
      rw [b_eq hb, mul_assoc]
      simp only [π, LinearMap.smul_apply]
      rw [L2_p hb, L2_u hb]
      simp only [mul_smul_comm, mul_assoc]
    | zero => intro y; simp
    | add x y _ _ hx hy => intro z; rw [add_mul, map_add, hx z, hy z, add_mul]
    | smul c x _ hx => intro z; rw [smul_mul_assoc, map_smul, hx z, smul_mul_assoc]
  let T : A →ₗ[A] A :=
    { toFun := π
      map_add' := π.map_add
      map_smul' := fun a y => hπ a y }
  have hTN : ∀ y, T y ∈ N := by
    intro y
    exact N.smul_of_tower_mem _ (L2_mem N π0 hN y)
  have hTid : ∀ y ∈ N, T y = y := by
    intro y hy
    show π y = y
    simp only [π, LinearMap.smul_apply]
    rw [L2_id hb N π0 hid y hy, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  refine ⟨LinearMap.ker T, ?_⟩
  constructor
  · rw [Submodule.disjoint_def]
    intro y hy hy'
    rw [← hTid y hy]
    exact hy'
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    rw [Submodule.mem_sup]
    refine ⟨T y, hTN y, y - T y, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hTid _ (hTN y), sub_self]

section Coord

variable (hb : Rule b)

omit [Group G] [Fintype G] in
lemma repr_b (q q' : G × G) : b.repr (b q) q' = if q = q' then 1 else 0 := by
  rw [Module.Basis.repr_self, Finsupp.single_apply]

omit [Fintype G] in
include hb in
lemma coord_pp_mul (k h g : G) (x : A) :
    b.repr (pp b k * x) (h, g) = if h = k then b.repr x (h, g) else 0 := by
  have key : ∀ x : A, b.repr (pp b k * x) (h, g) = if h = k then b.repr x (h, g) else 0 := by
    intro x
    have : (b.coord (h, g)) ∘ₗ LinearMap.mulLeft ℂ (pp b k) =
        if h = k then b.coord (h, g) else 0 := by
      apply b.ext
      rintro ⟨h', g'⟩
      by_cases e : h = k
      · simp only [e, if_true, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
          Module.Basis.coord_apply, pp_mul_b hb]
        by_cases e' : k = h' <;> simp [e']
      · simp only [e, if_false, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
          Module.Basis.coord_apply, pp_mul_b hb]
        by_cases e' : k = h'
        · subst e'; simp [e]
        · simp [e']
    have := LinearMap.congr_fun this x
    by_cases e : h = k <;> simpa [e] using this
  exact key x

omit [Fintype G] in
include hb in
lemma coord_mul_pp (k h g : G) (x : A) :
    b.repr (x * pp b k) (h, g) = if h = g * k * g⁻¹ then b.repr x (h, g) else 0 := by
  have : (b.coord (h, g)) ∘ₗ LinearMap.mulRight ℂ (pp b k) =
      if h = g * k * g⁻¹ then b.coord (h, g) else 0 := by
    apply b.ext
    rintro ⟨h', g'⟩
    by_cases e : h = g * k * g⁻¹
    · simp only [e, if_true, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
        Module.Basis.coord_apply, b_mul_pp hb, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp_all
    · simp only [e, if_false, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
        Module.Basis.coord_apply, b_mul_pp hb]
      split_ifs with e1
      · rw [LinearMap.zero_apply, repr_b, if_neg]
        rintro e2
        apply e
        have := Prod.mk.inj e2
        rw [← this.1, ← this.2, e1]
      · simp
  have := LinearMap.congr_fun this x
  by_cases e : h = g * k * g⁻¹ <;> simpa [e] using this

include hb in
lemma coord_uu_mul (y h g : G) (x : A) :
    b.repr (uu b y * x) (h, g) = b.repr x (y⁻¹ * h * y, y⁻¹ * g) := by
  have : (b.coord (h, g)) ∘ₗ LinearMap.mulLeft ℂ (uu b y) =
      b.coord (y⁻¹ * h * y, y⁻¹ * g) := by
    apply b.ext
    rintro ⟨h', g'⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
        Module.Basis.coord_apply, uu_mul_b hb, Module.Basis.repr_self, Finsupp.single_apply]
    have e : ((y * h' * y⁻¹, y * g') = (h, g)) ↔ ((h', g') = (y⁻¹ * h * y, y⁻¹ * g)) := by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; constructor <;> group
      · rintro ⟨rfl, rfl⟩; constructor <;> group
    simp only [e]
  exact LinearMap.congr_fun this x

include hb in
lemma coord_mul_uu (y h g : G) (x : A) :
    b.repr (x * uu b y) (h, g) = b.repr x (h, g * y⁻¹) := by
  have : (b.coord (h, g)) ∘ₗ LinearMap.mulRight ℂ (uu b y) =
      b.coord (h, g * y⁻¹) := by
    apply b.ext
    rintro ⟨h', g'⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
        Module.Basis.coord_apply, b_mul_uu hb, Module.Basis.repr_self, Finsupp.single_apply]
    have e : ((h', g' * y) = (h, g)) ↔ ((h', g') = (h, g * y⁻¹)) := by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; simp
      · rintro ⟨rfl, rfl⟩; simp
    simp only [e]
  exact LinearMap.congr_fun this x

include hb in
lemma center_iff (x : A) : x ∈ Subalgebra.center ℂ A ↔
    ((∀ h g : G, b.repr x (h, g) ≠ 0 → g * h = h * g) ∧
      ∀ y h g : G, b.repr x (y * h * y⁻¹, y * g * y⁻¹) = b.repr x (h, g)) := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro hx
    constructor
    · intro h g hc
      have := congrArg (fun z => b.repr z (h, g)) (hx (pp b h))
      simp only [coord_pp_mul hb, coord_mul_pp hb, if_true] at this
      by_contra hne
      apply hc
      have : ¬ h = g * h * g⁻¹ := by
        intro e
        apply hne
        calc g * h = (g * h * g⁻¹) * g := by group
          _ = h * g := by rw [← e]
      rw [if_neg this] at *
      simpa using ‹_›
    · intro y h g
      have := congrArg (fun z => b.repr z (y * h * y⁻¹, y * g)) (hx (uu b y))
      simp only [coord_uu_mul hb, coord_mul_uu hb] at this
      have e1 : y⁻¹ * (y * h * y⁻¹) * y = h := by group
      have e2 : y⁻¹ * (y * g) = g := by group
      have e3 : y * g * y⁻¹ = y * g * y⁻¹ := rfl
      rw [e1, e2] at this
      exact this.symm
  · rintro ⟨hs, hi⟩
    have hp : ∀ k : G, pp b k * x = x * pp b k := by
      intro k
      apply b.repr.injective
      ext ⟨h, g⟩
      rw [coord_pp_mul hb, coord_mul_pp hb]
      by_cases hc : b.repr x (h, g) = 0
      · simp [hc]
      · have hg := hs h g hc
        have hh : h = k ↔ h = g * k * g⁻¹ := by
          constructor
          · intro e
            subst e
            rw [hg]; group
          · intro e
            calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
              _ = g⁻¹ * (h * g * g⁻¹) * g := by rw [hg]
              _ = g⁻¹ * (g * k * g⁻¹) * g := by rw [← e]; group
              _ = k := by group
        simp only [hh]
    have hu : ∀ y : G, uu b y * x = x * uu b y := by
      intro y
      apply b.repr.injective
      ext ⟨h, g⟩
      rw [coord_uu_mul hb, coord_mul_uu hb]
      have := hi y⁻¹ h (g * y⁻¹)
      have e : (y⁻¹ * h * y⁻¹⁻¹, y⁻¹ * (g * y⁻¹) * y⁻¹⁻¹) = (y⁻¹ * h * y, y⁻¹ * g) :=
        Prod.ext (by simp) (by group)
      rw [e] at this
      exact this
    intro a
    have ha : a ∈ Submodule.span ℂ (Set.range b) := by rw [b.span_eq]; trivial
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨h, g⟩, rfl⟩ := hz
      rw [b_eq hb, mul_assoc, hu, ← mul_assoc, hp, mul_assoc]
    | zero => simp
    | add u v _ _ hu' hv' => rw [add_mul, mul_add, hu', hv']
    | smul c u _ hu' => rw [smul_mul_assoc, mul_smul_comm, hu']

end Coord

section Orbits

variable (hb : Rule b)

abbrev Orb (G : Type) [Group G] : Type :=
  {s : Set (G × G) // ∃ p : G × G, p.1 * p.2 = p.2 * p.1 ∧ s = MulAction.orbit (ConjAct G) p}

omit [Fintype G] [DecidableEq G] in
lemma conj_smul (y : G) (p : G × G) :
    (ConjAct.toConjAct y • p) = (y * p.1 * y⁻¹, y * p.2 * y⁻¹) := by
  simp [Prod.smul_def, ConjAct.smul_def]

noncomputable def Lc : (Orb G → ℂ) →ₗ[ℂ] (G × G → ℂ) :=
  LinearMap.pi fun p => if h : p.1 * p.2 = p.2 * p.1 then
    LinearMap.proj (⟨MulAction.orbit (ConjAct G) p, p, h, rfl⟩ : Orb G) else 0

omit [Fintype G] in
lemma Lc_apply (f : Orb G → ℂ) (p : G × G) :
    Lc f p = if h : p.1 * p.2 = p.2 * p.1 then
      f ⟨MulAction.orbit (ConjAct G) p, p, h, rfl⟩ else 0 := by
  unfold Lc
  simp only [LinearMap.pi_apply]
  split_ifs <;> simp

noncomputable def Th (b : Module.Basis (G × G) ℂ A) : (Orb G → ℂ) →ₗ[ℂ] A :=
  (b.equivFun.symm : (G × G → ℂ) ≃ₗ[ℂ] A).toLinearMap ∘ₗ Lc

lemma repr_Th (f : Orb G → ℂ) (q : G × G) : b.repr (Th b f) q = Lc f q := by
  have := b.equivFun.apply_symm_apply (Lc f)
  rw [Module.Basis.equivFun_apply] at this
  exact congrFun this q

lemma Lc_conj (f : Orb G → ℂ) (y h g : G) :
    Lc f (y * h * y⁻¹, y * g * y⁻¹) = Lc f (h, g) := by
  rw [Lc_apply, Lc_apply]
  have hc : (y * h * y⁻¹) * (y * g * y⁻¹) = (y * g * y⁻¹) * (y * h * y⁻¹) ↔ h * g = g * h := by
    constructor
    · intro e
      have : y * (h * g) * y⁻¹ = y * (g * h) * y⁻¹ := by
        calc y * (h * g) * y⁻¹ = (y * h * y⁻¹) * (y * g * y⁻¹) := by group
          _ = (y * g * y⁻¹) * (y * h * y⁻¹) := e
          _ = y * (g * h) * y⁻¹ := by group
      simpa using this
    · intro e
      calc (y * h * y⁻¹) * (y * g * y⁻¹) = y * (h * g) * y⁻¹ := by group
        _ = y * (g * h) * y⁻¹ := by rw [e]
        _ = (y * g * y⁻¹) * (y * h * y⁻¹) := by group
  by_cases h1 : h * g = g * h
  · have h2 : (y * h * y⁻¹) * (y * g * y⁻¹) = (y * g * y⁻¹) * (y * h * y⁻¹) := hc.mpr h1
    simp only [dif_pos h1, dif_pos h2]
    congr 1
    apply Subtype.ext
    show MulAction.orbit (ConjAct G) (y * h * y⁻¹, y * g * y⁻¹) = MulAction.orbit (ConjAct G) (h, g)
    rw [← conj_smul y (h, g), MulAction.orbit_smul]
  · have h2 : ¬ (y * h * y⁻¹) * (y * g * y⁻¹) = (y * g * y⁻¹) * (y * h * y⁻¹) :=
      fun e => h1 (hc.mp e)
    simp only [dif_neg h1, dif_neg h2]

omit [Fintype G] in
lemma Lc_support (f : Orb G → ℂ) (h g : G) (hc : Lc f (h, g) ≠ 0) : g * h = h * g := by
  rw [Lc_apply] at hc
  by_cases e : h * g = g * h
  · exact e.symm
  · exfalso; apply hc; simp [e]

include hb in
lemma Th_mem (f : Orb G → ℂ) : Th b f ∈ Subalgebra.center ℂ A := by
  rw [center_iff hb]
  refine ⟨fun h g hc => ?_, fun y h g => ?_⟩
  · rw [repr_Th] at hc
    exact Lc_support f h g hc
  · rw [repr_Th, repr_Th]
    exact Lc_conj f y h g

omit hb in
lemma Th_inj : Function.Injective (Th b) := by
  rw [injective_iff_map_eq_zero]
  intro f h0
  funext s
  rcases s with ⟨s, p, hp, rfl⟩
  have := repr_Th (b := b) f p
  rw [h0, map_zero] at this
  rw [Lc_apply, dif_pos hp] at this
  exact this.symm

omit [Fintype G] [DecidableEq G] in
lemma exists_conj (s : Orb G) (q : G × G) (hq : q ∈ s.1) :
    ∃ y : G, (y * (Classical.choose s.2).1 * y⁻¹, y * (Classical.choose s.2).2 * y⁻¹) = q := by
  have he := (Classical.choose_spec s.2).2
  rw [he] at hq
  obtain ⟨c, hc⟩ := hq
  refine ⟨ConjAct.ofConjAct c, ?_⟩
  rw [← conj_smul]
  simpa using hc

include hb in
lemma range_Th : LinearMap.range (Th b) = (Subalgebra.center ℂ A).toSubmodule := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    exact Th_mem hb f
  · intro hx
    have hx' := (center_iff hb x).mp hx
    obtain ⟨hs, hi⟩ := hx'
    refine ⟨fun s => b.repr x (Classical.choose s.2), ?_⟩
    apply b.repr.injective
    ext ⟨h, g⟩
    rw [repr_Th, Lc_apply]
    by_cases hc : h * g = g * h
    · rw [dif_pos hc]
      obtain ⟨y, hy⟩ := exists_conj (⟨MulAction.orbit (ConjAct G) (h, g), (h, g), hc, rfl⟩ : Orb G)
        (h, g) (MulAction.mem_orbit_self _)
      have := hi y (Classical.choose (⟨MulAction.orbit (ConjAct G) (h, g), (h, g), hc, rfl⟩ :
        Orb G).2).1 (Classical.choose (⟨MulAction.orbit (ConjAct G) (h, g), (h, g), hc, rfl⟩ :
        Orb G).2).2
      rw [hy] at this
      exact this.symm
    · rw [dif_neg hc]
      by_contra hne
      exact hc (hs h g (Ne.symm hne)).symm

include hb in
lemma finrank_center_eq :
    Module.finrank ℂ (Subalgebra.center ℂ A) = Nat.card (Orb G) := by
  rw [← Subalgebra.finrank_toSubmodule, ← range_Th hb, LinearMap.finrank_range_of_inj Th_inj]
  have : Fintype (Orb G) := Fintype.ofFinite _
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end Orbits

section Wed

variable {n : ℕ} {d : Fin n → ℕ}

noncomputable def Psi (d : Fin n → ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
  LinearMap.pi fun i => (LinearMap.toSpanSingleton ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) 1) ∘ₗ
    LinearMap.proj i

lemma Psi_apply (c : Fin n → ℂ) (i : Fin n) : Psi d c i = c i • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  simp [Psi]

lemma Psi_inj (hd : ∀ i, 0 < d i) : Function.Injective (Psi d) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  funext i
  have h1 := congrFun hc i
  rw [Psi_apply] at h1
  have : Nonempty (Fin (d i)) := ⟨⟨0, hd i⟩⟩
  have h2 := congrFun (congrFun h1 ⟨0, hd i⟩) ⟨0, hd i⟩
  simpa using h2

lemma finrank_center_pi (hd : ∀ i, 0 < d i) (e : A ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Module.finrank ℂ (Subalgebra.center ℂ A) = n := by
  have key : LinearMap.range (Psi d) =
      (Subalgebra.center ℂ A).toSubmodule.map e.toLinearEquiv.toLinearMap := by
    ext z
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨e.symm (Psi d c), ?_, by simp⟩
      show _ ∈ Subalgebra.center ℂ A
      rw [Subalgebra.mem_center_iff]
      intro a
      apply e.injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
      funext i
      simp only [Pi.mul_apply, Psi_apply, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    · rintro ⟨a, ha, rfl⟩
      have ha' := ((Subalgebra.mem_center_iff (R := ℂ)).mp ha)
      have hz : ∀ i, ∃ r : ℂ, Matrix.scalar (Fin (d i)) r = e a i := by
        intro i
        have hc : e a i ∈ Set.center (Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
          rw [Semigroup.mem_center_iff]
          intro M
          have := congrArg (fun w => w i) (congrArg e (ha' (e.symm (Pi.single i M))))
          simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, Pi.single_eq_same] at this
          exact this
        rw [Matrix.center_eq_scalar_image] at hc
        obtain ⟨r, _, hr⟩ := hc
        exact ⟨r, hr⟩
      choose c hc using hz
      refine ⟨c, ?_⟩
      funext i
      rw [Psi_apply]
      show c i • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) = e a i
      rw [← hc i, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have h2 := LinearEquiv.finrank_map_eq e.toLinearEquiv (Subalgebra.center ℂ A).toSubmodule
  rw [← Subalgebra.finrank_toSubmodule, ← h2]
  show Module.finrank ℂ ((Subalgebra.center ℂ A).toSubmodule.map e.toLinearEquiv.toLinearMap) = n
  rw [← key, LinearMap.finrank_range_of_inj (Psi_inj hd), Module.finrank_fin_fun]

end Wed

end DD

theorem OMA.solution : type_of% @OMA.S_mo_343381.main := by
  intro G _ _ _ A _ _ b hb
  have hsem : IsSemisimpleRing A := DD.semisimple hb
  have hfin : Module.Finite ℂ A := Module.Finite.of_basis b
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  have hd' : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero (hd i).out
  refine ⟨n, d, hd', ⟨e⟩, ?_, ?_⟩
  · have h1 : Module.finrank ℂ A = Fintype.card G ^ 2 := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_prod, sq]
    have h2 := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_pi_fintype] at h2
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h2
    rw [← h1, h2]
    exact Finset.sum_congr rfl fun i _ => sq (d i)
  · rw [← DD.finrank_center_pi hd' e, DD.finrank_center_eq hb]
    exact Nat.card_coe_set_eq _
