import OMAStatements.S_mo_267277
import Mathlib

open OMA.S_mo_267277

def OMA.rmul {G : Type} [Group G] (H : Subgroup G) (a : G)
    (ha : a ∈ Subgroup.normalizer (H : Set G)) : G ⧸ H → G ⧸ H :=
  Quotient.map' (fun g => g * a) (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    have := (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (H : Set G)).inv_mem ha)
      (x⁻¹ * y)).mp hxy
    simpa [mul_assoc] using this)

theorem OMA.rmul_mk {G : Type} [Group G] (H : Subgroup G) (a : G)
    (ha : a ∈ Subgroup.normalizer (H : Set G)) (g : G) :
    OMA.rmul H a ha (g : G ⧸ H) = ((g * a : G) : G ⧸ H) := rfl

theorem OMA.rmul_rmul {G : Type} [Group G] (H : Subgroup G) (a b : G)
    (ha : a ∈ Subgroup.normalizer (H : Set G)) (hb : b ∈ Subgroup.normalizer (H : Set G))
    (x : G ⧸ H) :
    OMA.rmul H a ha (OMA.rmul H b hb x) = OMA.rmul H (b * a) (Subgroup.mul_mem _ hb ha) x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp only [OMA.rmul_mk, mul_assoc]

theorem OMA.rmul_one {G : Type} [Group G] (H : Subgroup G)
    (h1 : (1 : G) ∈ Subgroup.normalizer (H : Set G)) (x : G ⧸ H) :
    OMA.rmul H 1 h1 x = x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp only [OMA.rmul_mk, mul_one]

theorem OMA.rmul_smul {G : Type} [Group G] (H : Subgroup G) (a : G)
    (ha : a ∈ Subgroup.normalizer (H : Set G)) (k : G) (x : G ⧸ H) :
    OMA.rmul H a ha (k • x) = k • OMA.rmul H a ha x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [MulAction.Quotient.smul_mk, OMA.rmul_mk, OMA.rmul_mk, MulAction.Quotient.smul_mk]
    simp [smul_eq_mul, mul_assoc]

def OMA.mu {G : Type} [Group G] (H : Subgroup G) (n : Subgroup.normalizer (H : Set G)) :
    Equiv.Perm (G ⧸ H) where
  toFun := OMA.rmul H (n : G)⁻¹ ((Subgroup.normalizer (H : Set G)).inv_mem n.2)
  invFun := OMA.rmul H (n : G) n.2
  left_inv x := by
    rw [OMA.rmul_rmul]
    simp only [inv_mul_cancel]
    exact OMA.rmul_one H _ x
  right_inv x := by
    rw [OMA.rmul_rmul]
    simp only [mul_inv_cancel]
    exact OMA.rmul_one H _ x

theorem OMA.mu_apply {G : Type} [Group G] (H : Subgroup G) (n : Subgroup.normalizer (H : Set G))
    (g : G) : OMA.mu H n (g : G ⧸ H) = ((g * (n : G)⁻¹ : G) : G ⧸ H) := rfl

def OMA.phi {G : Type} [Group G] (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) →* autG G H where
  toFun n := ⟨OMA.mu H n, fun k x => OMA.rmul_smul H _ ((Subgroup.normalizer (H : Set G)).inv_mem n.2) k x⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | H g => simp [OMA.mu_apply]
  map_mul' n m := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      change OMA.mu H (n * m) (g : G ⧸ H) = OMA.mu H n (OMA.mu H m (g : G ⧸ H))
      rw [OMA.mu_apply, OMA.mu_apply, OMA.mu_apply]
      simp [mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_267277.main := by
  intro G _ H N
  have hker : (OMA.phi H).ker = H.subgroupOf N := by
    ext n
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      have h1 := congrArg (fun μ : autG G H => (μ : Equiv.Perm (G ⧸ H)) ((1 : G) : G ⧸ H)) h
      change OMA.mu H n ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) at h1
      rw [OMA.mu_apply, QuotientGroup.eq] at h1
      simpa using h1
    · intro hn
      apply Subtype.ext
      apply Equiv.ext
      intro x
      induction x using QuotientGroup.induction_on with
      | H g =>
        change OMA.mu H n (g : G ⧸ H) = (g : G ⧸ H)
        rw [OMA.mu_apply, QuotientGroup.eq]
        simpa [mul_assoc] using hn
  have hsurj : Function.Surjective (OMA.phi H) := by
    rintro ⟨μ, hμ⟩
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (μ ((1 : G) : G ⧸ H))
    have key : ∀ g : G, μ (g : G ⧸ H) = ((g * a : G) : G ⧸ H) := by
      intro g
      have := hμ g ((1 : G) : G ⧸ H)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
      rw [this, ← ha, MulAction.Quotient.smul_mk, smul_eq_mul]
    have hna : a⁻¹ ∈ N := by
      rw [Subgroup.mem_normalizer_iff]
      intro h
      simp only [inv_inv]
      constructor
      · intro hh
        have e1 : ((h : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
          rw [QuotientGroup.eq]; simpa using hh
        have := key h
        rw [e1, key 1, one_mul, QuotientGroup.eq] at this
        simpa [mul_assoc] using this
      · intro hh
        have e1 : ((a : G) : G ⧸ H) = ((h * a : G) : G ⧸ H) := by
          rw [QuotientGroup.eq]; simpa [mul_assoc] using hh
        have e2 : μ ((h : G) : G ⧸ H) = μ ((1 : G) : G ⧸ H) := by
          rw [key, key, one_mul]; exact e1.symm
        have e3 := μ.injective e2
        rw [QuotientGroup.eq] at e3
        simpa using e3
    refine ⟨⟨a⁻¹, hna⟩, ?_⟩
    apply Subtype.ext
    apply Equiv.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      change OMA.mu H ⟨a⁻¹, hna⟩ (g : G ⧸ H) = μ (g : G ⧸ H)
      rw [OMA.mu_apply, key]
      simp
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (OMA.phi H) hsurj)⟩
