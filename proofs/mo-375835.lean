import OMAStatements.S_mo_375835

namespace OMA.P_mo_375835

open OMA.S_mo_375835
open scoped Matrix

/-! ### Part 1: Equivalence between `MulAut (V p)` and `GL₄(ZMod p)`, and the Sandwich Lemma -/

private abbrev Vec4 (p : ℕ) := Fin 4 → ZMod p
private abbrev Mat4 (p : ℕ) := Matrix (Fin 4) (Fin 4) (ZMod p)

private lemma zmod_addHom_smul {p : ℕ} [Fact p.Prime] {M N : Type*}
    [AddCommGroup M] [Module (ZMod p) M] [AddCommGroup N] [Module (ZMod p) N]
    (f : M →+ N) (c : ZMod p) (x : M) : f (c • x) = c • f x := by
  have hc : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
  rw [← hc]
  have h1 : ∀ n : ℕ, (n : ZMod p) • x = n • x := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, succ_nsmul, ih]
  have h2 : ∀ n : ℕ, (n : ZMod p) • f x = n • f x := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, succ_nsmul, ih]
  rw [h1, h2, map_nsmul]

private noncomputable def mulAutToMat {p : ℕ} [Fact p.Prime] (u : MulAut (V p)) : Mat4 p :=
  Matrix.of fun i j => (Multiplicative.toAdd (u (Multiplicative.ofAdd (Pi.single j (1 : ZMod p))))) i

private lemma mulAutToMat_mulVec {p : ℕ} [Fact p.Prime] (u : MulAut (V p)) (v : Vec4 p) :
    (mulAutToMat u) *ᵥ v = Multiplicative.toAdd (u (Multiplicative.ofAdd v)) := by
  let f : Vec4 p →+ Vec4 p :=
    { toFun := fun x => Multiplicative.toAdd (u (Multiplicative.ofAdd x))
      map_zero' := by simp
      map_add' := fun x y => by simp [ofAdd_add, map_mul] }
  have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : ZMod p) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  change (mulAutToMat u) *ᵥ v = f (∑ j : Fin 4, v j • Pi.single j (1 : ZMod p))
  rw [map_sum]
  ext i
  simp only [Matrix.mulVec, dotProduct, mulAutToMat, Matrix.of_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zmod_addHom_smul f (v j), Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

private lemma mulAutToMat_one {p : ℕ} [Fact p.Prime] : mulAutToMat (1 : MulAut (V p)) = 1 := by
  ext i j
  simp [mulAutToMat, Pi.single_apply, Matrix.one_apply]

private lemma mulAutToMat_mul {p : ℕ} [Fact p.Prime] (u w : MulAut (V p)) :
    mulAutToMat (u * w) = mulAutToMat u * mulAutToMat w := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, mulAutToMat_mulVec, mulAutToMat_mulVec, mulAutToMat_mulVec]
  rfl

private noncomputable def matUnitToMulAut {p : ℕ} [Fact p.Prime] (M : (Mat4 p)ˣ) : MulAut (V p) where
  toFun v := Multiplicative.ofAdd (M.1 *ᵥ Multiplicative.toAdd v)
  invFun v := Multiplicative.ofAdd (M⁻¹.1 *ᵥ Multiplicative.toAdd v)
  left_inv v := by simp [Matrix.mulVec_mulVec]
  right_inv v := by simp [Matrix.mulVec_mulVec]
  map_mul' x y := by simp [Matrix.mulVec_add, ofAdd_add]

private lemma mulAutToMat_matUnitToMulAut {p : ℕ} [Fact p.Prime] (M : (Mat4 p)ˣ) :
    mulAutToMat (matUnitToMulAut M) = M.1 := by
  ext i j
  simp [mulAutToMat, matUnitToMulAut, Matrix.mulVec_single]

private noncomputable def mulAutToGL {p : ℕ} [Fact p.Prime] : MulAut (V p) ≃* (Mat4 p)ˣ where
  toFun u :=
    ⟨mulAutToMat u, mulAutToMat u⁻¹,
      by rw [← mulAutToMat_mul, mul_inv_cancel, mulAutToMat_one],
      by rw [← mulAutToMat_mul, inv_mul_cancel, mulAutToMat_one]⟩
  invFun := matUnitToMulAut
  left_inv u := by
    apply MulEquiv.ext
    intro v
    change Multiplicative.ofAdd (mulAutToMat u *ᵥ Multiplicative.toAdd v) = u v
    rw [mulAutToMat_mulVec]
    simp
  right_inv M := by
    ext i j
    exact congrFun (congrFun (mulAutToMat_matUnitToMulAut M) i) j
  map_mul' u w := by
    ext i j
    exact congrFun (congrFun (mulAutToMat_mul u w) i) j

/-! ### Sandwich Lemma: `imageClass` refines `abstractClass` -/

private lemma imageClass_eq_imp_abstractClass_eq {p : ℕ} {f g : Action p}
    (h : imageClass p f = imageClass p g) : abstractClass p f = abstractClass p g := by
  have hg_mem : g ∈ imageClass p f := by
    rw [h]
    refine ⟨1, ?_⟩
    have h1 : (MulAut.conj (1 : MulAut (V p))).toMonoidHom = MonoidHom.id _ := by
      ext x; simp
    rw [h1, Subgroup.map_id]
  rcases hg_mem with ⟨u, hu⟩
  have hmem : ∀ x : H p, u * f.val x * u⁻¹ ∈ g.val.range := fun x => by
    have : (MulAut.conj u).toMonoidHom (f.val x) ∈ g.val.range := by
      rw [← hu]
      exact ⟨f.val x, ⟨x, rfl⟩, rfl⟩
    simpa [MulAut.conj_apply] using this
  have hsurj : ∀ y : H p, ∃ x : H p, u * f.val x * u⁻¹ = g.val y := fun y => by
    have hy : g.val y ∈ f.val.range.map (MulAut.conj u).toMonoidHom := hu ▸ ⟨y, rfl⟩
    rcases hy with ⟨_, ⟨x, rfl⟩, hx⟩
    exact ⟨x, by simpa [MulAut.conj_apply] using hx⟩
  choose α hα using fun x => hmem x
  have hα_hom : ∀ x y : H p, α (x * y) = α x * α y := fun x y => g.2 <| by
    rw [map_mul, hα (x * y), hα x, hα y, map_mul]
    group
  have hα_inj : Function.Injective α := fun x y hxy => f.2 <| by
    have h1 : u * f.val x * u⁻¹ = u * f.val y * u⁻¹ := by rw [← hα x, ← hα y, hxy]
    exact mul_left_cancel (mul_right_cancel h1)
  have hα_surj : Function.Surjective α := fun y => by
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, g.2 ((hα x).trans hx)⟩
  let eH : H p ≃* H p := MulEquiv.ofBijective
    ({ toFun := α
       map_one' := g.2 (by rw [hα 1, map_one, map_one]; group)
       map_mul' := hα_hom } : H p →* H p)
    ⟨hα_inj, hα_surj⟩
  let eG : (V p ⋊[f.val] H p) ≃* (V p ⋊[g.val] H p) :=
    { toFun := fun z => ⟨u z.left, eH z.right⟩
      invFun := fun z => ⟨u⁻¹ z.left, eH.symm z.right⟩
      left_inv := fun ⟨v, x⟩ => SemidirectProduct.ext (by simp) (by simp)
      right_inv := fun ⟨v, x⟩ => SemidirectProduct.ext (by simp) (by simp)
      map_mul' := fun ⟨v₁, x₁⟩ ⟨v₂, x₂⟩ => by
        apply SemidirectProduct.ext
        · simp only [SemidirectProduct.mul_left, map_mul]
          congr 1
          have h1 : g.val (eH x₁) (u v₂) = (u * f.val x₁ * u⁻¹) (u v₂) := by
            rw [show g.val (eH x₁) = u * f.val x₁ * u⁻¹ from hα x₁]
          rw [h1]
          simp [MulAut.mul_apply]
        · simp [SemidirectProduct.mul_right] }
  ext k
  constructor
  · rintro ⟨ek⟩; exact ⟨eG.symm.trans ek⟩
  · rintro ⟨ek⟩; exact ⟨eG.trans ek⟩

private lemma card_abstractClass_le_imageClass {p : ℕ} [Fact p.Prime] :
    Nat.card (Set.range (abstractClass p)) ≤ Nat.card (Set.range (imageClass p)) := by
  have hfin1 : Finite (MulAut (V p)) := Finite.of_equiv (Mat4 p)ˣ mulAutToGL.symm.toEquiv
  have hfin2 : Finite (H p →* MulAut (V p)) :=
    @Finite.of_injective _ _ (@Pi.finite _ _ _ (fun _ => hfin1)) DFunLike.coe DFunLike.coe_injective
  have hfin3 : Finite (S_mo_375835.Action p) := by
    unfold S_mo_375835.Action
    exact @Subtype.finite _ hfin2 _
  have hfin : Finite (Set.range (imageClass p)) := (@Set.finite_range _ _ _ hfin3).to_subtype
  let φ : Set.range (imageClass p) → Set.range (abstractClass p) := fun s =>
    ⟨abstractClass p (Classical.choose s.2), ⟨Classical.choose s.2, rfl⟩⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨t, ⟨f, rfl⟩⟩
    refine ⟨⟨imageClass p f, ⟨f, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    exact imageClass_eq_imp_abstractClass_eq
      (Classical.choose_spec (⟨f, rfl⟩ : imageClass p f ∈ Set.range (imageClass p)))
  exact @Nat.card_le_card_of_surjective _ _ hfin φ hsurj

/-! ### Part 2: Abstract Group Invariants Preserved by `MulEquiv` -/

private def commStep {G : Type*} [Group G] (K : Subgroup G) : Subgroup G :=
  Subgroup.closure { x : G | ∃ a ∈ K, ∃ b : G, x = a * b * a⁻¹ * b⁻¹ }

private lemma commStep_map {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (K : Subgroup G) :
    (commStep K).map e.toMonoidHom = commStep (K.map e.toMonoidHom) := by
  simp only [commStep, MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨a, ha, b, rfl⟩, rfl⟩
    refine ⟨e a, ⟨a, ha, rfl⟩, e b, ?_⟩
    simp
  · rintro ⟨a', ⟨a, ha, rfl⟩, b', rfl⟩
    refine ⟨a * e.symm b' * a⁻¹ * (e.symm b')⁻¹, ⟨a, ha, e.symm b', rfl⟩, ?_⟩
    simp

private lemma card_center_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Nat.card (Subgroup.center G) = Nat.card (Subgroup.center G') := by
  have hmap : (Subgroup.center G).map e.toMonoidHom = Subgroup.center G' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change x ∈ Subgroup.center G at hx
      rw [Subgroup.mem_center_iff] at hx ⊢
      intro g'
      have := congrArg e (hx (e.symm g'))
      simpa using this
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change e.symm y ∈ Subgroup.center G
      rw [Subgroup.mem_center_iff] at hy ⊢
      intro g
      have := congrArg e.symm (hy (e g))
      simpa using this
  rw [← hmap]
  exact Nat.card_congr (e.subgroupMap (Subgroup.center G)).toEquiv

private lemma card_comm1_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Nat.card (commStep (⊤ : Subgroup G)) = Nat.card (commStep (⊤ : Subgroup G')) := by
  have htop : (⊤ : Subgroup G).map e.toMonoidHom = ⊤ := by
    ext y; exact ⟨fun _ => trivial, fun _ => ⟨e.symm y, trivial, e.apply_symm_apply y⟩⟩
  have hmap : (commStep (⊤ : Subgroup G)).map e.toMonoidHom = commStep (⊤ : Subgroup G') := by
    rw [commStep_map, htop]
  rw [← hmap]
  exact Nat.card_congr (e.subgroupMap _).toEquiv

private lemma card_comm2_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Nat.card (commStep (commStep (⊤ : Subgroup G))) =
      Nat.card (commStep (commStep (⊤ : Subgroup G'))) := by
  have htop : (⊤ : Subgroup G).map e.toMonoidHom = ⊤ := by
    ext y; exact ⟨fun _ => trivial, fun _ => ⟨e.symm y, trivial, e.apply_symm_apply y⟩⟩
  have hmap : (commStep (commStep (⊤ : Subgroup G))).map e.toMonoidHom =
      commStep (commStep (⊤ : Subgroup G')) := by
    rw [commStep_map, commStep_map, htop]
  rw [← hmap]
  exact Nat.card_congr (e.subgroupMap _).toEquiv

private lemma card_comm3_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Nat.card (commStep (commStep (commStep (⊤ : Subgroup G)))) =
      Nat.card (commStep (commStep (commStep (⊤ : Subgroup G')))) := by
  have htop : (⊤ : Subgroup G).map e.toMonoidHom = ⊤ := by
    ext y; exact ⟨fun _ => trivial, fun _ => ⟨e.symm y, trivial, e.apply_symm_apply y⟩⟩
  have hmap : (commStep (commStep (commStep (⊤ : Subgroup G)))).map e.toMonoidHom =
      commStep (commStep (commStep (⊤ : Subgroup G'))) := by
    rw [commStep_map, commStep_map, commStep_map, htop]
  rw [← hmap]
  exact Nat.card_congr (e.subgroupMap _).toEquiv

private lemma card_largeCent_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (m : ℕ) :
    Nat.card { g : G // m ≤ Nat.card { x : G // g * x = x * g } } =
      Nat.card { g : G' // m ≤ Nat.card { x : G' // g * x = x * g } } := by
  have hcent : ∀ g : G,
      Nat.card { x : G // g * x = x * g } = Nat.card { x : G' // e g * x = x * e g } := fun g => by
    refine Nat.card_congr
      { toFun := fun x => ⟨e x.1, by rw [← map_mul, ← map_mul, x.2]⟩
        invFun := fun y => ⟨e.symm y.1, e.injective (by simp [y.2])⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  refine Nat.card_congr
    { toFun := fun g => ⟨e g.1, (hcent g.1) ▸ g.2⟩
      invFun := fun g => ⟨e.symm g.1, by
        have h1 := hcent (e.symm g.1)
        rw [e.apply_symm_apply] at h1
        exact h1.symm ▸ g.2⟩
      left_inv := fun g => Subtype.ext (e.symm_apply_apply g.1)
      right_inv := fun g => Subtype.ext (e.apply_symm_apply g.1) }

private lemma card_ad2_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Nat.card { g : G // ∀ x : G, g * (g * x * g⁻¹ * x⁻¹) = (g * x * g⁻¹ * x⁻¹) * g } =
      Nat.card { g : G' // ∀ x : G', g * (g * x * g⁻¹ * x⁻¹) = (g * x * g⁻¹ * x⁻¹) * g } := by
  refine Nat.card_congr
    { toFun := fun g => ⟨e g.1, fun x' => by
        have := congrArg e (g.2 (e.symm x'))
        simpa using this⟩
      invFun := fun g' => ⟨e.symm g'.1, fun x => by
        have := congrArg e.symm (g'.2 (e x))
        simpa using this⟩
      left_inv := fun g => Subtype.ext (e.symm_apply_apply g.1)
      right_inv := fun g' => Subtype.ext (e.apply_symm_apply g'.1) }

/-! ### Part 3: Building Actions from Commuting Nilpotent Matrix Pairs & Computing Invariants -/

private lemma natCast_mat_eq_zero_of_dvd {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : p ∣ k) :
    (k : Mat4 p) = 0 := by
  have hz : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hk
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.natCast_apply, hz]
  · simp [Matrix.natCast_apply, hij]

private lemma one_add_pow_p {p : ℕ} [Fact p.Prime] (M : Mat4 p) :
    (1 + M) ^ p = 1 + M ^ p := by
  have hcomm : Commute (1 : Mat4 p) M := Commute.one_left M
  rw [hcomm.add_pow]
  have hsplit : ∑ k ∈ Finset.range (p + 1), (1 : Mat4 p) ^ k * M ^ (p - k) * (p.choose k : Mat4 p) =
      (1 : Mat4 p) ^ 0 * M ^ (p - 0) * (p.choose 0 : Mat4 p) +
      (1 : Mat4 p) ^ p * M ^ (p - p) * (p.choose p : Mat4 p) := by
    have h0mem : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos p)
    have hpmem : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_self p)
    have hp0 : (0 : ℕ) ≠ p := (Fact.out : p.Prime).ne_zero.symm
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp0.symm, hpmem⟩)]
    have hrest : ∑ k ∈ (Finset.range (p + 1)).erase 0 |>.erase p,
        (1 : Mat4 p) ^ k * M ^ (p - k) * (p.choose k : Mat4 p) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkp : k ≠ p := (Finset.mem_erase.mp hk).1
      have hk' := Finset.mem_erase.mp (Finset.mem_erase.mp hk).2
      have hk0 : k ≠ 0 := hk'.1
      have hklt : k < p := by
        have := Finset.mem_range.mp hk'.2
        omega
      have hdvd : p ∣ p.choose k := (Fact.out : p.Prime).dvd_choose_self hk0 hklt
      rw [natCast_mat_eq_zero_of_dvd hdvd, mul_zero]
    rw [hrest, add_zero, add_comm]
  rw [hsplit]
  simp [add_comm]

private lemma one_add_pow_p_eq_one {p : ℕ} [Fact p.Prime] {M : Mat4 p} (hM : M ^ p = 0) :
    (1 + M) ^ p = 1 := by
  rw [one_add_pow_p, hM, add_zero]

private noncomputable def unitOfNilp {p : ℕ} [Fact p.Prime] (M : Mat4 p) (hM : M ^ p = 0) :
    (Mat4 p)ˣ :=
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  ⟨1 + M, (1 + M) ^ (p - 1),
    by rw [← pow_succ', Nat.sub_add_cancel hp1, one_add_pow_p_eq_one hM],
    by rw [← pow_succ, Nat.sub_add_cancel hp1, one_add_pow_p_eq_one hM]⟩

private noncomputable def actionOfUnits {p : ℕ} [Fact p.Prime]
    (g₁ g₂ : (Mat4 p)ˣ) (hcomm : g₁ * g₂ = g₂ * g₁)
    (hg₁ : g₁ ^ p = 1) (hg₂ : g₂ ^ p = 1)
    (hinj : ∀ a b : ZMod p, g₁ ^ a.val * g₂ ^ b.val = 1 → a = 0 ∧ b = 0) : Action p := by
  have hpow : ∀ (g : (Mat4 p)ˣ), g ^ p = 1 → ∀ a b : ZMod p, g ^ (a + b).val = g ^ a.val * g ^ b.val := by
    intro g hg a b
    have hmod : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
    have hdiv := Nat.div_add_mod (a.val + b.val) p
    rw [← pow_add]
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hg, one_pow, one_mul, ← hmod]
  let φ : H p →* (Mat4 p)ˣ :=
    { toFun := fun h => g₁ ^ (Multiplicative.toAdd h 0).val * g₂ ^ (Multiplicative.toAdd h 1).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Pi.add_apply, hpow g₁ hg₁, hpow g₂ hg₂]
        have hc : Commute (g₁ ^ (Multiplicative.toAdd y 0).val) (g₂ ^ (Multiplicative.toAdd x 1).val) :=
          (Commute.pow_right (Commute.pow_left hcomm _) _)
        calc g₁ ^ (Multiplicative.toAdd x 0).val * g₁ ^ (Multiplicative.toAdd y 0).val *
              (g₂ ^ (Multiplicative.toAdd x 1).val * g₂ ^ (Multiplicative.toAdd y 1).val)
            = g₁ ^ (Multiplicative.toAdd x 0).val *
              (g₁ ^ (Multiplicative.toAdd y 0).val * g₂ ^ (Multiplicative.toAdd x 1).val) *
              g₂ ^ (Multiplicative.toAdd y 1).val := by group
          _ = g₁ ^ (Multiplicative.toAdd x 0).val *
              (g₂ ^ (Multiplicative.toAdd x 1).val * g₁ ^ (Multiplicative.toAdd y 0).val) *
              g₂ ^ (Multiplicative.toAdd y 1).val := by rw [hc.eq]
          _ = g₁ ^ (Multiplicative.toAdd x 0).val * g₂ ^ (Multiplicative.toAdd x 1).val *
              (g₁ ^ (Multiplicative.toAdd y 0).val * g₂ ^ (Multiplicative.toAdd y 1).val) := by group }
  refine ⟨mulAutToGL.symm.toMonoidHom.comp φ, ?_⟩
  intro x y hxy
  have h1 : φ x = φ y := mulAutToGL.symm.injective hxy
  have h2 : φ (x * y⁻¹) = 1 := by rw [map_mul, map_inv, h1, mul_inv_cancel]
  have h3 := hinj (Multiplicative.toAdd (x * y⁻¹) 0) (Multiplicative.toAdd (x * y⁻¹) 1) h2
  have hxy0 : Multiplicative.toAdd (x * y⁻¹) = 0 := by
    ext i; fin_cases i
    · exact h3.1
    · exact h3.2
  have hxy1 : x * y⁻¹ = 1 := by
    simpa using congrArg Multiplicative.ofAdd hxy0
  exact eq_of_mul_inv_eq_one hxy1

/-! ### Semidirect Product Invariant Formulas -/

private lemma semidirect_comm_eq {p : ℕ} [Fact p.Prime] (f : Action p)
    (v w : Vec4 p) (x y : H p) :
    let g₁ : V p ⋊[f.val] H p := ⟨Multiplicative.ofAdd v, x⟩
    let g₂ : V p ⋊[f.val] H p := ⟨Multiplicative.ofAdd w, y⟩
    g₁ * g₂ * g₁⁻¹ * g₂⁻¹ =
      ⟨Multiplicative.ofAdd ((mulAutToMat (f.val x) - 1) *ᵥ w - (mulAutToMat (f.val y) - 1) *ᵥ v), 1⟩ := by
  intro g₁ g₂
  have hact : ∀ (u : MulAut (V p)) (z : Vec4 p), u (Multiplicative.ofAdd z) =
      Multiplicative.ofAdd (mulAutToMat u *ᵥ z) := fun u z => by
    rw [mulAutToMat_mulVec]; simp
  have h1 : g₁ * g₂ = ⟨Multiplicative.ofAdd (v + mulAutToMat (f.val x) *ᵥ w), x * y⟩ := by
    apply SemidirectProduct.ext
    · simp only [g₁, g₂, SemidirectProduct.mul_left, hact, ← ofAdd_add]
    · rfl
  have h2 : g₂ * g₁ = ⟨Multiplicative.ofAdd (w + mulAutToMat (f.val y) *ᵥ v), y * x⟩ := by
    apply SemidirectProduct.ext
    · simp only [g₁, g₂, SemidirectProduct.mul_left, hact, ← ofAdd_add]
    · rfl
  have hxy : x * y = y * x := mul_comm x y
  apply mul_right_cancel (b := g₂ * g₁)
  have hlhs : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ * (g₂ * g₁) = g₁ * g₂ := by group
  rw [hlhs, h1, h2]
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply, ← ofAdd_add]
    congr 1
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  · simp only [SemidirectProduct.mul_right, one_mul, hxy]

private lemma semidirect_commute_iff {p : ℕ} [Fact p.Prime] (f : Action p)
    (v w : Vec4 p) (x y : H p) :
    (⟨Multiplicative.ofAdd v, x⟩ : V p ⋊[f.val] H p) * ⟨Multiplicative.ofAdd w, y⟩ =
      ⟨Multiplicative.ofAdd w, y⟩ * ⟨Multiplicative.ofAdd v, x⟩ ↔
    (mulAutToMat (f.val x) - 1) *ᵥ w = (mulAutToMat (f.val y) - 1) *ᵥ v := by
  constructor
  · intro h
    have hc : (⟨Multiplicative.ofAdd v, x⟩ : V p ⋊[f.val] H p) * ⟨Multiplicative.ofAdd w, y⟩ *
        (⟨Multiplicative.ofAdd v, x⟩)⁻¹ * (⟨Multiplicative.ofAdd w, y⟩)⁻¹ = 1 := by
      rw [h]; group
    rw [semidirect_comm_eq] at hc
    have hleft := congrArg (fun z : V p ⋊[f.val] H p => Multiplicative.toAdd z.left) hc
    simp only [SemidirectProduct.one_left, toAdd_one, toAdd_ofAdd] at hleft
    exact sub_eq_zero.mp hleft
  · intro h
    have hc := semidirect_comm_eq f v w x y
    rw [h, sub_self, ofAdd_zero] at hc
    have h1 : (⟨Multiplicative.ofAdd v, x⟩ : V p ⋊[f.val] H p) * ⟨Multiplicative.ofAdd w, y⟩ *
        (⟨Multiplicative.ofAdd v, x⟩)⁻¹ * (⟨Multiplicative.ofAdd w, y⟩)⁻¹ = 1 := hc
    calc (⟨Multiplicative.ofAdd v, x⟩ : V p ⋊[f.val] H p) * ⟨Multiplicative.ofAdd w, y⟩
        = (⟨Multiplicative.ofAdd v, x⟩ * ⟨Multiplicative.ofAdd w, y⟩ *
            (⟨Multiplicative.ofAdd v, x⟩)⁻¹ * (⟨Multiplicative.ofAdd w, y⟩)⁻¹) *
            (⟨Multiplicative.ofAdd w, y⟩ * ⟨Multiplicative.ofAdd v, x⟩) := by group
      _ = ⟨Multiplicative.ofAdd w, y⟩ * ⟨Multiplicative.ofAdd v, x⟩ := by rw [h1, one_mul]

private lemma semidirect_center_card {p : ℕ} [Fact p.Prime] (f : Action p)
    (A B : Mat4 p)
    (hA : mulAutToMat (f.val (Multiplicative.ofAdd ![1, 0])) = 1 + A)
    (hB : mulAutToMat (f.val (Multiplicative.ofAdd ![0, 1])) = 1 + B) :
    Nat.card (Subgroup.center (V p ⋊[f.val] H p)) =
      Nat.card { v : Vec4 p // A *ᵥ v = 0 ∧ B *ᵥ v = 0 } := by
  let e1 : H p := Multiplicative.ofAdd ![1, 0]
  let e2 : H p := Multiplicative.ofAdd ![0, 1]
  have hgen : ∀ x : H p, x = e1 ^ (Multiplicative.toAdd x 0).val * e2 ^ (Multiplicative.toAdd x 1).val := by
    intro x
    apply Multiplicative.toAdd.injective
    ext i
    simp only [e1, e2, toAdd_mul, toAdd_pow, toAdd_ofAdd, Pi.add_apply, Pi.smul_apply]
    fin_cases i
    · simp
    · simp
  have hmem : ∀ z : V p ⋊[f.val] H p, z ∈ Subgroup.center (V p ⋊[f.val] H p) ↔
      z.right = 1 ∧ A *ᵥ Multiplicative.toAdd z.left = 0 ∧ B *ᵥ Multiplicative.toAdd z.left = 0 := by
    rintro ⟨v, x⟩
    rw [Subgroup.mem_center_iff]
    constructor
    · intro hz
      have h1 : ∀ w : Vec4 p, (mulAutToMat (f.val x) - 1) *ᵥ w = 0 := fun w => by
        have hc := (semidirect_commute_iff f (Multiplicative.toAdd v) w x 1).mp (hz ⟨Multiplicative.ofAdd w, 1⟩).symm
        simpa [mulAutToMat_one] using hc
      have hMx : mulAutToMat (f.val x) = 1 := by
        apply Matrix.ext_of_mulVec_single
        intro j
        have h1j := h1 (Pi.single j 1)
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1j
        rw [Matrix.one_mulVec]
        exact h1j
      have hx1 : x = 1 := f.2 <| mulAutToGL.injective <| Units.ext <| by
        rw [map_one, map_one]
        change mulAutToMat (f.val x) = 1
        exact hMx
      have hAv : A *ᵥ Multiplicative.toAdd v = 0 := by
        have hc := (semidirect_commute_iff f (Multiplicative.toAdd v) 0 x e1).mp (hz ⟨1, e1⟩).symm
        rw [hx1, map_one, mulAutToMat_one, sub_self, Matrix.zero_mulVec, hA, add_sub_cancel_left] at hc
        exact hc.symm
      have hBv : B *ᵥ Multiplicative.toAdd v = 0 := by
        have hc := (semidirect_commute_iff f (Multiplicative.toAdd v) 0 x e2).mp (hz ⟨1, e2⟩).symm
        rw [hx1, map_one, mulAutToMat_one, sub_self, Matrix.zero_mulVec, hB, add_sub_cancel_left] at hc
        exact hc.symm
      exact ⟨hx1, hAv, hBv⟩
    · rintro ⟨hx1, hAv, hBv⟩ ⟨w, y⟩
      subst hx1
      have hfix : ∀ (M : Mat4 p) (k : ℕ), M *ᵥ Multiplicative.toAdd v = Multiplicative.toAdd v →
          M ^ k *ᵥ Multiplicative.toAdd v = Multiplicative.toAdd v := fun M k hM => by
        induction k with
        | zero => simp
        | succ r ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hM]
      have hM1 : mulAutToMat (f.val e1) *ᵥ Multiplicative.toAdd v = Multiplicative.toAdd v := by
        rw [hA, Matrix.add_mulVec, Matrix.one_mulVec, hAv, add_zero]
      have hM2 : mulAutToMat (f.val e2) *ᵥ Multiplicative.toAdd v = Multiplicative.toAdd v := by
        rw [hB, Matrix.add_mulVec, Matrix.one_mulVec, hBv, add_zero]
      have hMy : mulAutToMat (f.val y) *ᵥ Multiplicative.toAdd v = Multiplicative.toAdd v := by
        rw [hgen y, map_mul, map_pow, map_pow, mulAutToMat_mul]
        have hpow_mat : ∀ (u : MulAut (V p)) (k : ℕ), mulAutToMat (u ^ k) = (mulAutToMat u) ^ k := fun u k => by
          induction k with
          | zero => exact mulAutToMat_one
          | succ r ih => rw [pow_succ, pow_succ, mulAutToMat_mul, ih]
        rw [hpow_mat, hpow_mat, ← Matrix.mulVec_mulVec, hfix _ _ hM2, hfix _ _ hM1]
      exact ((semidirect_commute_iff f (Multiplicative.toAdd w) (Multiplicative.toAdd v) y 1).mpr (by
        rw [map_one, mulAutToMat_one, sub_self, Matrix.zero_mulVec, Matrix.sub_mulVec,
          Matrix.one_mulVec, hMy, sub_self]))
  refine Nat.card_congr
    { toFun := fun z => ⟨Multiplicative.toAdd z.1.left, ((hmem z.1).mp z.2).2⟩
      invFun := fun v => ⟨⟨Multiplicative.ofAdd v.1, 1⟩, (hmem _).mpr ⟨rfl, v.2⟩⟩
      left_inv := fun z => by
        apply Subtype.ext
        apply SemidirectProduct.ext
        · simp
        · exact ((hmem z.1).mp z.2).1.symm
      right_inv := fun v => by apply Subtype.ext; simp }

private def subOfSubmodule {p : ℕ} (f : Action p) (S : Submodule (ZMod p) (Vec4 p)) :
    Subgroup (V p ⋊[f.val] H p) where
  carrier := { z | z.right = 1 ∧ Multiplicative.toAdd z.left ∈ S }
  mul_mem' {x y} hx hy := by
    refine ⟨by simp [SemidirectProduct.mul_right, hx.1, hy.1], ?_⟩
    simp only [SemidirectProduct.mul_left, hx.1, map_one, MulAut.one_apply, toAdd_mul]
    exact S.add_mem hx.2 hy.2
  one_mem' := ⟨rfl, S.zero_mem⟩
  inv_mem' {x} hx := by
    refine ⟨by simp [SemidirectProduct.inv_right, hx.1], ?_⟩
    simp only [SemidirectProduct.inv_left, hx.1, inv_one, map_one, MulAut.one_apply, toAdd_inv]
    exact S.neg_mem hx.2

private lemma semidirect_commStep_submodule {p : ℕ} [Fact p.Prime] (f : Action p)
    (A B : Mat4 p)
    (hA : mulAutToMat (f.val (Multiplicative.ofAdd ![1, 0])) = 1 + A)
    (hB : mulAutToMat (f.val (Multiplicative.ofAdd ![0, 1])) = 1 + B)
    (S : Submodule (ZMod p) (Vec4 p))
    (hSA : ∀ v ∈ S, A *ᵥ v ∈ S) (hSB : ∀ v ∈ S, B *ᵥ v ∈ S) :
    let S' : Submodule (ZMod p) (Vec4 p) := S.map A.mulVecLin ⊔ S.map B.mulVecLin
    commStep (subOfSubmodule f S) = subOfSubmodule f S' := by
  intro S'
  let e1 : H p := Multiplicative.ofAdd ![1, 0]
  let e2 : H p := Multiplicative.ofAdd ![0, 1]
  have hgen : ∀ x : H p, x = e1 ^ (Multiplicative.toAdd x 0).val * e2 ^ (Multiplicative.toAdd x 1).val := by
    intro x
    apply Multiplicative.toAdd.injective
    ext i
    simp only [e1, e2, toAdd_mul, toAdd_pow, toAdd_ofAdd, Pi.add_apply, Pi.smul_apply]
    fin_cases i
    · simp
    · simp
  have hpow_mat : ∀ (u : MulAut (V p)) (k : ℕ), mulAutToMat (u ^ k) = (mulAutToMat u) ^ k := fun u k => by
    induction k with
    | zero => exact mulAutToMat_one
    | succ r ih => rw [pow_succ, pow_succ, mulAutToMat_mul, ih]
  have hact_diff : ∀ (y : H p) (v : Vec4 p), v ∈ S → (mulAutToMat (f.val y) - 1) *ᵥ v ∈ S' := by
    intro y v hv
    have hpow_step : ∀ (M : Mat4 p) (hMS : ∀ w ∈ S, M *ᵥ w ∈ S) (hMS' : ∀ w ∈ S, M *ᵥ w ∈ S')
        (k : ℕ) (w : Vec4 p), w ∈ S → ((1 + M) ^ k - 1) *ᵥ w ∈ S' ∧ (1 + M) ^ k *ᵥ w ∈ S := by
      intro M hMS hMS' k
      induction k with
      | zero => intro w hw; simp [S'.zero_mem, hw]
      | succ r ih =>
        intro w hw
        obtain ⟨h1, h2⟩ := ih w hw
        have hstep : ((1 + M) ^ (r + 1) - 1) *ᵥ w = ((1 + M) ^ r - 1) *ᵥ w + M *ᵥ ((1 + M) ^ r *ᵥ w) := by
          rw [pow_succ', Matrix.add_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.sub_mulVec,
            Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
          abel
        refine ⟨hstep ▸ S'.add_mem h1 (hMS' _ h2), ?_⟩
        rw [pow_succ', Matrix.add_mul, Matrix.one_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
        exact S.add_mem h2 (hMS _ h2)
    have hA' : ∀ w ∈ S, A *ᵥ w ∈ S' := fun w hw => Submodule.mem_sup_left ⟨w, hw, rfl⟩
    have hB' : ∀ w ∈ S, B *ᵥ w ∈ S' := fun w hw => Submodule.mem_sup_right ⟨w, hw, rfl⟩
    rw [hgen y, map_mul, map_pow, map_pow, mulAutToMat_mul, hpow_mat, hpow_mat, hA, hB]
    obtain ⟨hB1, hB2⟩ := hpow_step B hSB hB' (Multiplicative.toAdd y 1).val v hv
    obtain ⟨hA1, _⟩ := hpow_step A hSA hA' (Multiplicative.toAdd y 0).val ((1 + B) ^ (Multiplicative.toAdd y 1).val *ᵥ v) hB2
    have hEq : ((1 + A) ^ (Multiplicative.toAdd y 0).val * (1 + B) ^ (Multiplicative.toAdd y 1).val - 1) *ᵥ v =
        ((1 + A) ^ (Multiplicative.toAdd y 0).val - 1) *ᵥ ((1 + B) ^ (Multiplicative.toAdd y 1).val *ᵥ v) +
        ((1 + B) ^ (Multiplicative.toAdd y 1).val - 1) *ᵥ v := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      abel
    rw [hEq]
    exact S'.add_mem hA1 hB1
  apply le_antisymm
  · rw [commStep, Subgroup.closure_le]
    rintro _ ⟨a, ha, b, rfl⟩
    have ha1 : a.right = 1 := ha.1
    have haS : Multiplicative.toAdd a.left ∈ S := ha.2
    have hcomm := semidirect_comm_eq f (Multiplicative.toAdd a.left) (Multiplicative.toAdd b.left) a.right b.right
    have ha_eq : a = ⟨Multiplicative.ofAdd (Multiplicative.toAdd a.left), a.right⟩ :=
      SemidirectProduct.ext (by simp) rfl
    have hb_eq : b = ⟨Multiplicative.ofAdd (Multiplicative.toAdd b.left), b.right⟩ :=
      SemidirectProduct.ext (by simp) rfl
    rw [ha_eq, hb_eq, hcomm]
    refine ⟨rfl, ?_⟩
    rw [ha1, map_one, mulAutToMat_one, sub_self, Matrix.zero_mulVec, zero_sub]
    exact S'.neg_mem (hact_diff b.right _ haS)
  · rintro ⟨v, x⟩ ⟨hx1, hvS'⟩
    subst hx1
    have hAv : ∀ w ∈ S, (⟨Multiplicative.ofAdd (A *ᵥ w), 1⟩ : V p ⋊[f.val] H p) ∈ commStep (subOfSubmodule f S) := by
      intro w hw
      have hc := semidirect_comm_eq f (-w) 0 1 e1
      rw [map_one, mulAutToMat_one, sub_self, Matrix.zero_mulVec, zero_sub, hA, add_sub_cancel_left,
        Matrix.mulVec_neg, neg_neg] at hc
      rw [← hc]
      exact Subgroup.subset_closure ⟨⟨Multiplicative.ofAdd (-w), 1⟩, ⟨rfl, S.neg_mem hw⟩, ⟨1, e1⟩, rfl⟩
    have hBv : ∀ w ∈ S, (⟨Multiplicative.ofAdd (B *ᵥ w), 1⟩ : V p ⋊[f.val] H p) ∈ commStep (subOfSubmodule f S) := by
      intro w hw
      have hc := semidirect_comm_eq f (-w) 0 1 e2
      rw [map_one, mulAutToMat_one, sub_self, Matrix.zero_mulVec, zero_sub, hB, add_sub_cancel_left,
        Matrix.mulVec_neg, neg_neg] at hc
      rw [← hc]
      exact Subgroup.subset_closure ⟨⟨Multiplicative.ofAdd (-w), 1⟩, ⟨rfl, S.neg_mem hw⟩, ⟨1, e2⟩, rfl⟩
    rcases Submodule.mem_sup.mp hvS' with ⟨u₁, hu₁, u₂, hu₂, huv⟩
    rcases hu₁ with ⟨w₁, hw₁, rfl⟩
    rcases hu₂ with ⟨w₂, hw₂, rfl⟩
    have hv_eq : (⟨v, 1⟩ : V p ⋊[f.val] H p) =
        ⟨Multiplicative.ofAdd (A *ᵥ w₁), 1⟩ * ⟨Multiplicative.ofAdd (B *ᵥ w₂), 1⟩ := by
      apply SemidirectProduct.ext
      · simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply, ← ofAdd_add]
        have h1 : A *ᵥ w₁ + B *ᵥ w₂ = Multiplicative.toAdd v := huv
        rw [h1, ofAdd_toAdd]
      · simp
    rw [hv_eq]
    exact (commStep (subOfSubmodule f S)).mul_mem (hAv w₁ hw₁) (hBv w₂ hw₂)

private lemma semidirect_comm1_eq {p : ℕ} [Fact p.Prime] (f : Action p)
    (A B : Mat4 p)
    (hA : mulAutToMat (f.val (Multiplicative.ofAdd ![1, 0])) = 1 + A)
    (hB : mulAutToMat (f.val (Multiplicative.ofAdd ![0, 1])) = 1 + B) :
    let S₁ : Submodule (ZMod p) (Vec4 p) :=
      (⊤ : Submodule (ZMod p) (Vec4 p)).map A.mulVecLin ⊔
      (⊤ : Submodule (ZMod p) (Vec4 p)).map B.mulVecLin
    commStep (⊤ : Subgroup (V p ⋊[f.val] H p)) = subOfSubmodule f S₁ := by
  intro S₁
  have hstep := semidirect_commStep_submodule f A B hA hB ⊤ (fun _ _ => trivial) (fun _ _ => trivial)
  apply le_antisymm
  · rw [commStep, Subgroup.closure_le]
    rintro _ ⟨a, _, b, rfl⟩
    have ha_eq : a = ⟨Multiplicative.ofAdd (Multiplicative.toAdd a.left), a.right⟩ :=
      SemidirectProduct.ext (by simp) rfl
    have hb_eq : b = ⟨Multiplicative.ofAdd (Multiplicative.toAdd b.left), b.right⟩ :=
      SemidirectProduct.ext (by simp) rfl
    rw [ha_eq, hb_eq, semidirect_comm_eq]
    have hact : ∀ (y : H p) (w : Vec4 p), (mulAutToMat (f.val y) - 1) *ᵥ w ∈ S₁ := by
      intro y w
      have hc := semidirect_comm_eq f (-w) 0 1 y
      rw [map_one, mulAutToMat_one, sub_self, Matrix.zero_mulVec, zero_sub,
        Matrix.mulVec_neg, neg_neg, ofAdd_zero] at hc
      have hmem : (⟨Multiplicative.ofAdd (-w), 1⟩ : V p ⋊[f.val] H p) * ⟨1, y⟩ *
          (⟨Multiplicative.ofAdd (-w), 1⟩)⁻¹ * (⟨1, y⟩)⁻¹ ∈
          commStep (subOfSubmodule f ⊤) :=
        Subgroup.subset_closure ⟨⟨Multiplicative.ofAdd (-w), 1⟩, ⟨rfl, trivial⟩, ⟨1, y⟩, rfl⟩
      rw [hstep, hc] at hmem
      exact hmem.2
    exact ⟨rfl, S₁.sub_mem (hact a.right _) (hact b.right _)⟩
  · rw [← hstep, commStep, Subgroup.closure_le]
    rintro _ ⟨a, _, b, rfl⟩
    exact Subgroup.subset_closure ⟨a, trivial, b, rfl⟩

private lemma card_subOfSubmodule {p : ℕ} (f : Action p) (S : Submodule (ZMod p) (Vec4 p)) :
    Nat.card (subOfSubmodule f S) = Nat.card S :=
  Nat.card_congr
    { toFun := fun z => ⟨Multiplicative.toAdd z.1.left, z.2.2⟩
      invFun := fun v => ⟨⟨Multiplicative.ofAdd v.1, 1⟩, ⟨rfl, v.2⟩⟩
      left_inv := fun z => Subtype.ext (SemidirectProduct.ext (by simp) z.2.1.symm)
      right_inv := fun v => Subtype.ext (by simp) }

/-! ### Part 4: Lower Bound via Explicit Canonical Representatives and 6 Invariants -/

private lemma nonSquare_exists {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ η : ZMod p, ¬ IsSquare η ∧ η ≠ 0 ∧ (IsSquare (-1 : ZMod p) ↔ ¬ IsSquare (-η)) := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  have h2dvd : 2 ∣ p - 1 := by
    have hodd : Odd p := hp_prime.odd_of_ne_two hp2
    rcases hodd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hsq_iff : ∀ k : ℤ, IsSquare ((g ^ k : (ZMod p)ˣ) : ZMod p) ↔ Even k := by
    intro k
    constructor
    · rintro ⟨x, hx⟩
      have hx0 : x ≠ 0 := by
        intro h0
        subst h0
        rw [mul_zero] at hx
        exact Units.ne_zero (g ^ k) hx
      let ux : (ZMod p)ˣ := Units.mk0 x hx0
      obtain ⟨m, hm⟩ := hg ux
      dsimp only at hm
      have heq : g ^ k = g ^ (m + m) := by
        apply Units.ext
        rw [zpow_add, Units.val_mul, hm]
        exact hx
      have h1 : g ^ (k - (m + m)) = 1 := by
        rw [zpow_sub, heq, mul_inv_cancel]
      have hdvd : (orderOf g : ℤ) ∣ (k - (m + m)) := orderOf_dvd_iff_zpow_eq_one.mpr h1
      rw [hord] at hdvd
      have h2dvdZ : (2 : ℤ) ∣ (p - 1 : ℕ) := by exact_mod_cast h2dvd
      have h2k : (2 : ℤ) ∣ (k - (m + m)) := dvd_trans h2dvdZ hdvd
      rcases h2k with ⟨t, ht⟩
      exact ⟨t + m, by omega⟩
    · rintro ⟨m, rfl⟩
      refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
      rw [← Units.val_mul, ← zpow_add]
  refine ⟨(g : ZMod p), ?_, Units.ne_zero g, ?_⟩
  · have h1 := hsq_iff 1
    rw [zpow_one] at h1
    rw [h1]
    intro ⟨m, hm⟩
    omega
  · obtain ⟨k, hk⟩ := hg (-1 : (ZMod p)ˣ)
    dsimp only at hk
    have hneg1 : (-1 : ZMod p) = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by
      rw [hk]; simp
    have hnegg : (-(g : ZMod p)) = ((g ^ (k + 1) : (ZMod p)ˣ) : ZMod p) := by
      rw [zpow_add_one, hk, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul]
    rw [hneg1, hnegg, hsq_iff k, hsq_iff (k + 1), Int.even_add_one]
    tauto

private def matE {p : ℕ} (i j : Fin 4) : Mat4 p :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

private lemma matE_apply {p : ℕ} (i j r c : Fin 4) :
    (matE (p := p) i j) r c = if r = i ∧ c = j then 1 else 0 := rfl

private lemma matE_mulVec {p : ℕ} (i j : Fin 4) (v : Vec4 p) (r : Fin 4) :
    (matE i j *ᵥ v) r = if r = i then v j else 0 := by
  by_cases hr : r = i
  · subst hr
    simp [matE, Matrix.mulVec, dotProduct]
  · simp [matE, Matrix.mulVec, dotProduct, hr]

private lemma matE_mul_matE {p : ℕ} (i j k l : Fin 4) :
    (matE (p := p) i j) * (matE k l) = if j = k then matE i l else 0 := by
  ext r c
  by_cases hjk : j = k
  · subst hjk
    by_cases hr : r = i <;> by_cases hc : c = l <;>
      simp [matE, Matrix.mul_apply, hr, hc]
  · by_cases hr : r = i <;> by_cases hc : c = l <;>
      simp [matE, Matrix.mul_apply, hjk, Ne.symm hjk, hr, hc]

private lemma one_add_pow_of_sq_zero {p : ℕ} {M : Mat4 p} (hM : M ^ 2 = 0) (k : ℕ) :
    (1 + M) ^ k = 1 + (k : ZMod p) • M := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, Matrix.smul_mul, ← sq, hM, smul_zero,
      add_zero, Nat.cast_succ, add_smul, one_smul, add_assoc]

private lemma one_add_pow_of_cube_zero {p : ℕ} {M : Mat4 p} (hM : M ^ 3 = 0) (k : ℕ) :
    (1 + M) ^ k = 1 + (k : ZMod p) • M + ((k.choose 2 : ℕ) : ZMod p) • M ^ 2 := by
  induction k with
  | zero => simp
  | succ r ih =>
    have hM3 : M ^ 2 * M = 0 := by simpa [pow_succ] using hM
    rw [pow_succ, ih, mul_add, mul_one, add_mul, add_mul, one_mul, Matrix.smul_mul,
      Matrix.smul_mul, hM3, smul_zero, add_zero, ← sq]
    rw [Nat.cast_succ, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_smul,
      add_smul, one_smul]
    abel

private lemma one_add_pow_of_pow4_zero {p : ℕ} {M : Mat4 p} (hM : M ^ 4 = 0) (k : ℕ) :
    (1 + M) ^ k = 1 + (k : ZMod p) • M + ((k.choose 2 : ℕ) : ZMod p) • M ^ 2 +
      ((k.choose 3 : ℕ) : ZMod p) • M ^ 3 := by
  induction k with
  | zero => simp
  | succ r ih =>
    have hM4 : M ^ 3 * M = 0 := by simpa [pow_succ] using hM
    rw [pow_succ, ih, mul_add, mul_one, add_mul, add_mul, add_mul, one_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul, hM4, smul_zero, add_zero, ← sq, show M ^ 2 * M = M ^ 3 by rfl]
    rw [Nat.cast_succ, Nat.choose_succ_succ r 1, Nat.choose_one_right,
      Nat.choose_succ_succ r 2, Nat.cast_add, Nat.cast_add, add_smul, add_smul, add_smul, one_smul]
    abel

private lemma pow_eq_zero_of_le {p : ℕ} {M : Mat4 p} {k : ℕ} (hM : M ^ k = 0) (hk : k ≤ p) :
    M ^ p = 0 := by
  calc M ^ p = M ^ (k + (p - k)) := congrArg (M ^ ·) (Nat.add_sub_of_le hk).symm
    _ = M ^ k * M ^ (p - k) := pow_add M k (p - k)
    _ = 0 := by rw [hM, zero_mul]

private noncomputable def actionOfNilp {p : ℕ} [Fact p.Prime] (A B : Mat4 p)
    (hcomm : A * B = B * A) (hAp : A ^ p = 0) (hBp : B ^ p = 0)
    (hinj : ∀ a b : ZMod p, (1 + A) ^ a.val * (1 + B) ^ b.val = 1 → a = 0 ∧ b = 0) :
    Action p :=
  actionOfUnits (unitOfNilp A hAp) (unitOfNilp B hBp)
    (Units.ext (by
      change (1 + A) * (1 + B) = (1 + B) * (1 + A)
      simp only [mul_add, add_mul, mul_one, one_mul, hcomm]
      abel))
    (Units.ext (by change (1 + A) ^ p = 1; exact one_add_pow_p_eq_one hAp))
    (Units.ext (by change (1 + B) ^ p = 1; exact one_add_pow_p_eq_one hBp))
    (fun a b h => hinj a b (by
      have := congrArg Units.val h
      simpa [unitOfNilp] using this))

private lemma mulAutToMat_actionOfNilp_apply {p : ℕ} [Fact p.Prime] (A B : Mat4 p)
    (hcomm : A * B = B * A) (hAp : A ^ p = 0) (hBp : B ^ p = 0)
    (hinj : ∀ a b : ZMod p, (1 + A) ^ a.val * (1 + B) ^ b.val = 1 → a = 0 ∧ b = 0)
    (a b : ZMod p) :
    mulAutToMat ((actionOfNilp A B hcomm hAp hBp hinj).val (Multiplicative.ofAdd ![a, b])) =
      (1 + A) ^ a.val * (1 + B) ^ b.val := by
  change mulAutToMat (mulAutToGL.symm ((unitOfNilp A hAp) ^ a.val * (unitOfNilp B hBp) ^ b.val)) = _
  have h1 : (mulAutToGL (mulAutToGL.symm ((unitOfNilp A hAp) ^ a.val * (unitOfNilp B hBp) ^ b.val))).1 =
      ((unitOfNilp A hAp) ^ a.val * (unitOfNilp B hBp) ^ b.val).1 := by
    rw [mulAutToGL.apply_symm_apply]
  simpa [mulAutToGL, unitOfNilp] using h1

private lemma mulAutToMat_actionOfNilp_e1 {p : ℕ} [Fact p.Prime] (A B : Mat4 p)
    (hcomm : A * B = B * A) (hAp : A ^ p = 0) (hBp : B ^ p = 0)
    (hinj : ∀ a b : ZMod p, (1 + A) ^ a.val * (1 + B) ^ b.val = 1 → a = 0 ∧ b = 0) :
    mulAutToMat ((actionOfNilp A B hcomm hAp hBp hinj).val (Multiplicative.ofAdd ![1, 0])) = 1 + A := by
  rw [mulAutToMat_actionOfNilp_apply]
  have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  have h0 : (0 : ZMod p).val = 0 := ZMod.val_zero
  rw [h1, h0, pow_one, pow_zero, mul_one]

private lemma mulAutToMat_actionOfNilp_e2 {p : ℕ} [Fact p.Prime] (A B : Mat4 p)
    (hcomm : A * B = B * A) (hAp : A ^ p = 0) (hBp : B ^ p = 0)
    (hinj : ∀ a b : ZMod p, (1 + A) ^ a.val * (1 + B) ^ b.val = 1 → a = 0 ∧ b = 0) :
    mulAutToMat ((actionOfNilp A B hcomm hAp hBp hinj).val (Multiplicative.ofAdd ![0, 1])) = 1 + B := by
  rw [mulAutToMat_actionOfNilp_apply]
  have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  have h0 : (0 : ZMod p).val = 0 := ZMod.val_zero
  rw [h1, h0, pow_one, pow_zero, one_mul]

private noncomputable def actionOfSqZero {p : ℕ} [Fact p.Prime] (A B : Mat4 p)
    (hA2 : A ^ 2 = 0) (hB2 : B ^ 2 = 0) (hAB : A * B = 0) (hBA : B * A = 0)
    (hlindep : ∀ a b : ZMod p, a • A + b • B = 0 → a = 0 ∧ b = 0) : Action p :=
  actionOfNilp A B (by rw [hAB, hBA])
    (pow_eq_zero_of_le hA2 (Fact.out : p.Prime).two_le)
    (pow_eq_zero_of_le hB2 (Fact.out : p.Prime).two_le)
    (fun a b h => by
      rw [one_add_pow_of_sq_zero hA2, one_add_pow_of_sq_zero hB2, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val] at h
      have hmul : (1 + a • A) * (1 + b • B) = 1 + (a • A + b • B) := by
        rw [mul_add, mul_one, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, hAB,
          smul_zero, smul_zero, add_zero, add_assoc]
      rw [hmul, add_eq_left] at h
      exact hlindep a b h)

private lemma mulAutToMat_actionOfSqZero_e1 {p : ℕ} [Fact p.Prime] (A B : Mat4 p)
    (hA2 : A ^ 2 = 0) (hB2 : B ^ 2 = 0) (hAB : A * B = 0) (hBA : B * A = 0)
    (hlindep : ∀ a b : ZMod p, a • A + b • B = 0 → a = 0 ∧ b = 0) :
    mulAutToMat ((actionOfSqZero A B hA2 hB2 hAB hBA hlindep).val (Multiplicative.ofAdd ![1, 0])) =
      1 + A :=
  mulAutToMat_actionOfNilp_e1 A B _ _ _ _

private lemma mulAutToMat_actionOfSqZero_e2 {p : ℕ} [Fact p.Prime] (A B : Mat4 p)
    (hA2 : A ^ 2 = 0) (hB2 : B ^ 2 = 0) (hAB : A * B = 0) (hBA : B * A = 0)
    (hlindep : ∀ a b : ZMod p, a • A + b • B = 0 → a = 0 ∧ b = 0) :
    mulAutToMat ((actionOfSqZero A B hA2 hB2 hAB hBA hlindep).val (Multiplicative.ofAdd ![0, 1])) =
      1 + B :=
  mulAutToMat_actionOfNilp_e2 A B _ _ _ _

private lemma mulAutToMat_actionOfSqZero_apply {p : ℕ} [Fact p.Prime] (A B : Mat4 p)
    (hA2 : A ^ 2 = 0) (hB2 : B ^ 2 = 0) (hAB : A * B = 0) (hBA : B * A = 0)
    (hlindep : ∀ a b : ZMod p, a • A + b • B = 0 → a = 0 ∧ b = 0) (a b : ZMod p) :
    mulAutToMat ((actionOfSqZero A B hA2 hB2 hAB hBA hlindep).val (Multiplicative.ofAdd ![a, b])) - 1 =
      a • A + b • B := by
  unfold actionOfSqZero
  rw [mulAutToMat_actionOfNilp_apply, one_add_pow_of_sq_zero hA2, one_add_pow_of_sq_zero hB2,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [mul_add, mul_one, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, hAB,
    smul_zero, smul_zero, add_zero, add_assoc, add_sub_cancel_left]

/-! ### Invariant Definitions and Helpers -/

private noncomputable def invZ {p : ℕ} (f : Action p) : ℕ :=
  Nat.card (Subgroup.center (V p ⋊[f.val] H p))

private noncomputable def invD1 {p : ℕ} (f : Action p) : ℕ :=
  Nat.card (commStep (⊤ : Subgroup (V p ⋊[f.val] H p)))

private noncomputable def invD2 {p : ℕ} (f : Action p) : ℕ :=
  Nat.card (commStep (commStep (⊤ : Subgroup (V p ⋊[f.val] H p))))

private noncomputable def invD3 {p : ℕ} (f : Action p) : ℕ :=
  Nat.card (commStep (commStep (commStep (⊤ : Subgroup (V p ⋊[f.val] H p)))))

private noncomputable def invC5 {p : ℕ} (f : Action p) : ℕ :=
  Nat.card { g : V p ⋊[f.val] H p // p ^ 5 ≤ Nat.card { x : V p ⋊[f.val] H p // g * x = x * g } }

private noncomputable def invAd2 {p : ℕ} (f : Action p) : ℕ :=
  Nat.card { g : V p ⋊[f.val] H p //
    ∀ x : V p ⋊[f.val] H p, g * (g * x * g⁻¹ * x⁻¹) = (g * x * g⁻¹ * x⁻¹) * g }

private lemma abstractClass_ne_of_invZ {p : ℕ} {f g : Action p} (h : invZ f ≠ invZ g) :
    abstractClass p f ≠ abstractClass p g := by
  intro heq
  rcases (by rw [heq]; exact ⟨MulEquiv.refl _⟩ : g ∈ abstractClass p f) with ⟨e⟩
  exact h (card_center_eq e)

private lemma abstractClass_ne_of_invD1 {p : ℕ} {f g : Action p} (h : invD1 f ≠ invD1 g) :
    abstractClass p f ≠ abstractClass p g := by
  intro heq
  rcases (by rw [heq]; exact ⟨MulEquiv.refl _⟩ : g ∈ abstractClass p f) with ⟨e⟩
  exact h (card_comm1_eq e)

private lemma abstractClass_ne_of_invD2 {p : ℕ} {f g : Action p} (h : invD2 f ≠ invD2 g) :
    abstractClass p f ≠ abstractClass p g := by
  intro heq
  rcases (by rw [heq]; exact ⟨MulEquiv.refl _⟩ : g ∈ abstractClass p f) with ⟨e⟩
  exact h (card_comm2_eq e)

private lemma abstractClass_ne_of_invD3 {p : ℕ} {f g : Action p} (h : invD3 f ≠ invD3 g) :
    abstractClass p f ≠ abstractClass p g := by
  intro heq
  rcases (by rw [heq]; exact ⟨MulEquiv.refl _⟩ : g ∈ abstractClass p f) with ⟨e⟩
  exact h (card_comm3_eq e)

private lemma abstractClass_ne_of_invC5 {p : ℕ} {f g : Action p} (h : invC5 f ≠ invC5 g) :
    abstractClass p f ≠ abstractClass p g := by
  intro heq
  rcases (by rw [heq]; exact ⟨MulEquiv.refl _⟩ : g ∈ abstractClass p f) with ⟨e⟩
  exact h (card_largeCent_eq e (p ^ 5))

private lemma abstractClass_ne_of_invAd2 {p : ℕ} {f g : Action p} (h : invAd2 f ≠ invAd2 g) :
    abstractClass p f ≠ abstractClass p g := by
  intro heq
  rcases (by rw [heq]; exact ⟨MulEquiv.refl _⟩ : g ∈ abstractClass p f) with ⟨e⟩
  exact h (card_ad2_eq e)

private lemma card_fin_zmod {p : ℕ} [Fact p.Prime] (k : ℕ) :
    Nat.card (Fin k → ZMod p) = p ^ k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma card_subtype_eq_pow {p : ℕ} [Fact p.Prime] {α : Type*} {P : α → Prop} {k : ℕ}
    (e : { x : α // P x } ≃ (Fin k → ZMod p)) :
    Nat.card { x : α // P x } = p ^ k := by
  rw [Nat.card_congr e, card_fin_zmod]

private lemma card_coordSub_0 {p : ℕ} [Fact p.Prime] :
    Nat.card (⊥ : Submodule (ZMod p) (Vec4 p)) = 1 := by
  have e : (⊥ : Submodule (ZMod p) (Vec4 p)) ≃ (Fin 0 → ZMod p) :=
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => 0
      left_inv := fun ⟨v, hv⟩ => Subtype.ext ((Submodule.mem_bot (ZMod p)).mp hv).symm
      right_inv := fun f => funext fun i => Fin.elim0 i }
  exact card_subtype_eq_pow e |>.trans (pow_zero p)

private lemma card_option_fin_zmod {p : ℕ} [Fact p.Prime] (k : ℕ) :
    Nat.card (Option (Fin k → ZMod p)) = p ^ k + 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma card_ge_pow_of_inj {p : ℕ} [Fact p.Prime] {α : Type*} [Finite α] (k : ℕ)
    (f : (Fin k → ZMod p) → α) (hf : Function.Injective f) :
    p ^ k ≤ Nat.card α := by
  rw [← card_fin_zmod (p := p) k]
  exact Nat.card_le_card_of_injective f hf

private lemma card_le_pow_of_inj {p : ℕ} [Fact p.Prime] {α : Type*} (k : ℕ)
    (f : α → (Fin k → ZMod p)) (hf : Function.Injective f) :
    Nat.card α ≤ p ^ k := by
  rw [← card_fin_zmod (p := p) k]
  exact Nat.card_le_card_of_injective f hf

private lemma card_gt_pow_of_option_inj {p : ℕ} [Fact p.Prime] {α : Type*} [Finite α] (k : ℕ)
    (f : Option (Fin k → ZMod p) → α) (hf : Function.Injective f) :
    p ^ k < Nat.card α := by
  have h := Nat.card_le_card_of_injective f hf
  rw [card_option_fin_zmod] at h
  omega

private lemma commStep_bot {p : ℕ} [Fact p.Prime] (f : Action p) (A B : Mat4 p)
    (hA : mulAutToMat (f.val (Multiplicative.ofAdd ![1, 0])) = 1 + A)
    (hB : mulAutToMat (f.val (Multiplicative.ofAdd ![0, 1])) = 1 + B) :
    commStep (subOfSubmodule f ⊥) = subOfSubmodule f ⊥ := by
  have hstep := semidirect_commStep_submodule f A B hA hB ⊥
    (fun w hw => by rw [(Submodule.mem_bot (ZMod p)).mp hw, Matrix.mulVec_zero]; exact Submodule.zero_mem _)
    (fun w hw => by rw [(Submodule.mem_bot (ZMod p)).mp hw, Matrix.mulVec_zero]; exact Submodule.zero_mem _)
  simpa using hstep

private def coordSub {p : ℕ} (P : Fin 4 → Prop) [DecidablePred P] : Submodule (ZMod p) (Vec4 p) where
  carrier := { v | ∀ i, P i → v i = 0 }
  add_mem' {u v} hu hv i hi := by simp [hu i hi, hv i hi]
  zero_mem' i _ := rfl
  smul_mem' c {v} hv i hi := by simp [hv i hi]

private lemma card_coordSub_eq {p : ℕ} [Fact p.Prime] (P : Fin 4 → Prop) [DecidablePred P]
    {k : ℕ} (e : { v : Vec4 p // ∀ i, P i → v i = 0 } ≃ (Fin k → ZMod p)) :
    Nat.card (coordSub (p := p) P) = p ^ k :=
  card_subtype_eq_pow e

private def semidirect_equiv_vec_ab {p : ℕ} (f : Action p) :
    (V p ⋊[f.val] H p) ≃ Vec4 p × (ZMod p × ZMod p) where
  toFun z := (Multiplicative.toAdd z.left, (Multiplicative.toAdd z.right 0, Multiplicative.toAdd z.right 1))
  invFun x := ⟨Multiplicative.ofAdd x.1, Multiplicative.ofAdd ![x.2.1, x.2.2]⟩
  left_inv z := by
    apply SemidirectProduct.ext
    · simp
    · apply Multiplicative.toAdd.injective
      ext i; fin_cases i <;> simp
  right_inv x := by
    rcases x with ⟨v, a, b⟩
    simp

private lemma card_cent_eq_ab {p : ℕ} [Fact p.Prime] (f : Action p) (v : Vec4 p) (a b : ZMod p) :
    Nat.card { x : V p ⋊[f.val] H p //
      (⟨Multiplicative.ofAdd v, Multiplicative.ofAdd ![a, b]⟩ : V p ⋊[f.val] H p) * x =
        x * ⟨Multiplicative.ofAdd v, Multiplicative.ofAdd ![a, b]⟩ } =
    Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
      (mulAutToMat (f.val (Multiplicative.ofAdd ![a, b])) - 1) *ᵥ x.1 =
        (mulAutToMat (f.val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ v } := by
  let e := semidirect_equiv_vec_ab f
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ => ⟨e x, by
        have hx' : x = ⟨Multiplicative.ofAdd (e x).1, Multiplicative.ofAdd ![(e x).2.1, (e x).2.2]⟩ :=
          (e.left_inv x).symm
        rw [hx'] at hx
        exact (semidirect_commute_iff f v (e x).1 (Multiplicative.ofAdd ![a, b])
          (Multiplicative.ofAdd ![(e x).2.1, (e x).2.2])).mp hx⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, (semidirect_commute_iff f v y.1
        (Multiplicative.ofAdd ![a, b]) (Multiplicative.ofAdd ![y.2.1, y.2.2])).mpr hy⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (e.left_inv x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (e.right_inv y) }

private lemma invC5_eq_ab {p : ℕ} [Fact p.Prime] (f : Action p) :
    invC5 f = Nat.card { y : Vec4 p × (ZMod p × ZMod p) //
      p ^ 5 ≤ Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
        (mulAutToMat (f.val (Multiplicative.ofAdd ![y.2.1, y.2.2])) - 1) *ᵥ x.1 =
          (mulAutToMat (f.val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ y.1 } } := by
  let e := semidirect_equiv_vec_ab f
  unfold invC5
  refine Nat.card_congr
    { toFun := fun ⟨g, hg⟩ => ⟨e g, by
        have hg' : g = ⟨Multiplicative.ofAdd (e g).1, Multiplicative.ofAdd ![(e g).2.1, (e g).2.2]⟩ :=
          (e.left_inv g).symm
        rw [hg', card_cent_eq_ab] at hg
        exact hg⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by
        change p ^ 5 ≤ Nat.card { x //
          (⟨Multiplicative.ofAdd y.1, Multiplicative.ofAdd ![y.2.1, y.2.2]⟩ : V p ⋊[f.val] H p) * x =
            x * ⟨Multiplicative.ofAdd y.1, Multiplicative.ofAdd ![y.2.1, y.2.2]⟩ }
        rw [card_cent_eq_ab]
        exact hy⟩
      left_inv := fun ⟨g, _⟩ => Subtype.ext (e.left_inv g)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (e.right_inv y) }

/-! ### Explicit Representatives 1–5 (All Primes `p`) -/

private noncomputable def rep1 (p : ℕ) [Fact p.Prime] : Action p :=
  actionOfSqZero (matE 0 3) (matE 1 3)
    (by rw [sq, matE_mul_matE]; simp)
    (by rw [sq, matE_mul_matE]; simp)
    (by rw [matE_mul_matE]; simp)
    (by rw [matE_mul_matE]; simp)
    (fun a b h => ⟨by simpa [matE] using congrFun (congrFun h 0) 3,
      by simpa [matE] using congrFun (congrFun h 1) 3⟩)

private lemma rep1_inv {p : ℕ} [Fact p.Prime] :
    invZ (rep1 p) = p ^ 3 ∧ invD1 (rep1 p) = p ^ 2 ∧ invD2 (rep1 p) = 1 ∧ invD3 (rep1 p) = 1 := by
  have hA : mulAutToMat ((rep1 p).val (Multiplicative.ofAdd ![1, 0])) = 1 + matE 0 3 :=
    mulAutToMat_actionOfSqZero_e1 _ _ _ _ _ _ _
  have hB : mulAutToMat ((rep1 p).val (Multiplicative.ofAdd ![0, 1])) = 1 + matE 1 3 :=
    mulAutToMat_actionOfSqZero_e2 _ _ _ _ _ _ _
  have hZ : invZ (rep1 p) = p ^ 3 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 0, v.1 1, v.1 2]
        invFun := fun u => ⟨![u 0, u 1, u 2, 0], by
          constructor <;> (ext i; fin_cases i <;> simp [matE_mulVec])⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          have hv3 : v 3 = 0 := by simpa [matE_mulVec] using congrFun hv.1 0
          ext i; fin_cases i <;> simp [hv3])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₁ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i = 2 ∨ i = 3)
  have hS1_eq : (⊤ : Submodule (ZMod p) (Vec4 p)).map (matE (p := p) 0 3).mulVecLin ⊔
      (⊤ : Submodule (ZMod p) (Vec4 p)).map (matE (p := p) 1 3).mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; rcases hi with rfl | rfl <;> simp [matE_mulVec]
    · intro hv
      have h2 : v 2 = 0 := hv 2 (Or.inl rfl)
      have h3 : v 3 = 0 := hv 3 (Or.inr rfl)
      rw [Submodule.mem_sup]
      refine ⟨matE 0 3 *ᵥ ![0, 0, 0, v 0], ⟨![0, 0, 0, v 0], trivial, rfl⟩,
        matE 1 3 *ᵥ ![0, 0, 0, v 1], ⟨![0, 0, 0, v 1], trivial, rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp [matE_mulVec, h2, h3]
  have hc1 : commStep (⊤ : Subgroup (V p ⋊[(rep1 p).val] H p)) = subOfSubmodule (rep1 p) S₁ := by
    rw [semidirect_comm1_eq (rep1 p) _ _ hA hB, hS1_eq]
  have hD1 : invD1 (rep1 p) = p ^ 2 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 0, v.1 1]
        invFun := fun u => ⟨![u 0, u 1, 0, 0], fun i hi => by rcases hi with rfl | rfl <;> rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 2 (Or.inl rfl), hv 3 (Or.inr rfl)])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  have hS2_eq : S₁.map (matE (p := p) 0 3).mulVecLin ⊔ S₁.map (matE (p := p) 1 3).mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    rw [Submodule.mem_bot (ZMod p)]
    ext i; fin_cases i <;> simp [matE_mulVec, hw₁ 3 (Or.inr rfl), hw₂ 3 (Or.inr rfl)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V p ⋊[(rep1 p).val] H p))) =
      subOfSubmodule (rep1 p) ⊥ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule (rep1 p) _ _ hA hB S₁
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [matE_mulVec])
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [matE_mulVec])
    rw [hstep, hS2_eq]
  have hD2 : invD2 (rep1 p) = 1 := by
    rw [invD2, hc2, card_subOfSubmodule, card_coordSub_0]
  have hD3 : invD3 (rep1 p) = 1 := by
    rw [invD3, hc2, commStep_bot _ _ _ hA hB, card_subOfSubmodule, card_coordSub_0]
  exact ⟨hZ, hD1, hD2, hD3⟩

private noncomputable def rep2 (p : ℕ) [Fact p.Prime] : Action p :=
  actionOfSqZero (matE 0 2) (matE 0 3)
    (by rw [sq, matE_mul_matE]; simp)
    (by rw [sq, matE_mul_matE]; simp)
    (by rw [matE_mul_matE]; simp)
    (by rw [matE_mul_matE]; simp)
    (fun a b h => ⟨by simpa [matE] using congrFun (congrFun h 0) 2,
      by simpa [matE] using congrFun (congrFun h 0) 3⟩)

private lemma rep2_inv {p : ℕ} [Fact p.Prime] :
    invZ (rep2 p) = p ^ 2 ∧ invD1 (rep2 p) = p ^ 1 ∧ invD2 (rep2 p) = 1 ∧ invD3 (rep2 p) = 1 := by
  have hA : mulAutToMat ((rep2 p).val (Multiplicative.ofAdd ![1, 0])) = 1 + matE 0 2 :=
    mulAutToMat_actionOfSqZero_e1 _ _ _ _ _ _ _
  have hB : mulAutToMat ((rep2 p).val (Multiplicative.ofAdd ![0, 1])) = 1 + matE 0 3 :=
    mulAutToMat_actionOfSqZero_e2 _ _ _ _ _ _ _
  have hZ : invZ (rep2 p) = p ^ 2 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 0, v.1 1]
        invFun := fun u => ⟨![u 0, u 1, 0, 0], by
          constructor <;> (ext i; fin_cases i <;> simp [matE_mulVec])⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          have hv2 : v 2 = 0 := by simpa [matE_mulVec] using congrFun hv.1 0
          have hv3 : v 3 = 0 := by simpa [matE_mulVec] using congrFun hv.2 0
          ext i; fin_cases i <;> simp [hv2, hv3])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₁ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i ≠ 0)
  have hS1_eq : (⊤ : Submodule (ZMod p) (Vec4 p)).map (matE (p := p) 0 2).mulVecLin ⊔
      (⊤ : Submodule (ZMod p) (Vec4 p)).map (matE (p := p) 0 3).mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; simp [matE_mulVec, hi]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨matE 0 2 *ᵥ ![0, 0, v 0, 0], ⟨![0, 0, v 0, 0], trivial, rfl⟩,
        matE 0 3 *ᵥ 0, ⟨0, trivial, rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp [matE_mulVec, hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)]
  have hc1 : commStep (⊤ : Subgroup (V p ⋊[(rep2 p).val] H p)) = subOfSubmodule (rep2 p) S₁ := by
    rw [semidirect_comm1_eq (rep2 p) _ _ hA hB, hS1_eq]
  have hD1 : invD1 (rep2 p) = p ^ 1 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 0]
        invFun := fun u => ⟨![u 0, 0, 0, 0], fun i hi => by fin_cases i <;> simp_all⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  have hS2_eq : S₁.map (matE (p := p) 0 2).mulVecLin ⊔ S₁.map (matE (p := p) 0 3).mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    rw [Submodule.mem_bot (ZMod p)]
    ext i; fin_cases i <;> simp [matE_mulVec, hw₁ 2 (by decide), hw₂ 3 (by decide)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V p ⋊[(rep2 p).val] H p))) =
      subOfSubmodule (rep2 p) ⊥ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule (rep2 p) _ _ hA hB S₁
      (fun w _ i hi => by simp [matE_mulVec, hi])
      (fun w _ i hi => by simp [matE_mulVec, hi])
    rw [hstep, hS2_eq]
  have hD2 : invD2 (rep2 p) = 1 := by
    rw [invD2, hc2, card_subOfSubmodule, card_coordSub_0]
  have hD3 : invD3 (rep2 p) = 1 := by
    rw [invD3, hc2, commStep_bot _ _ _ hA hB, card_subOfSubmodule, card_coordSub_0]
  exact ⟨hZ, hD1, hD2, hD3⟩

private noncomputable def rep3 (p : ℕ) [Fact p.Prime] : Action p :=
  actionOfSqZero (matE 0 2) (matE 1 3)
    (by rw [sq, matE_mul_matE]; simp)
    (by rw [sq, matE_mul_matE]; simp)
    (by rw [matE_mul_matE]; simp)
    (by rw [matE_mul_matE]; simp)
    (fun a b h => ⟨by simpa [matE] using congrFun (congrFun h 0) 2,
      by simpa [matE] using congrFun (congrFun h 1) 3⟩)

private lemma rep3_inv {p : ℕ} [Fact p.Prime] :
    invZ (rep3 p) = p ^ 2 ∧ invD1 (rep3 p) = p ^ 2 ∧ invD2 (rep3 p) = 1 ∧
      invD3 (rep3 p) = 1 ∧ p ^ 4 < invC5 (rep3 p) := by
  have hA : mulAutToMat ((rep3 p).val (Multiplicative.ofAdd ![1, 0])) = 1 + matE 0 2 :=
    mulAutToMat_actionOfSqZero_e1 _ _ _ _ _ _ _
  have hB : mulAutToMat ((rep3 p).val (Multiplicative.ofAdd ![0, 1])) = 1 + matE 1 3 :=
    mulAutToMat_actionOfSqZero_e2 _ _ _ _ _ _ _
  have hZ : invZ (rep3 p) = p ^ 2 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 0, v.1 1]
        invFun := fun u => ⟨![u 0, u 1, 0, 0], by
          constructor <;> (ext i; fin_cases i <;> simp [matE_mulVec])⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          have hv2 : v 2 = 0 := by simpa [matE_mulVec] using congrFun hv.1 0
          have hv3 : v 3 = 0 := by simpa [matE_mulVec] using congrFun hv.2 1
          ext i; fin_cases i <;> simp [hv2, hv3])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₁ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i = 2 ∨ i = 3)
  have hS1_eq : (⊤ : Submodule (ZMod p) (Vec4 p)).map (matE (p := p) 0 2).mulVecLin ⊔
      (⊤ : Submodule (ZMod p) (Vec4 p)).map (matE (p := p) 1 3).mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; rcases hi with rfl | rfl <;> simp [matE_mulVec]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨matE 0 2 *ᵥ ![0, 0, v 0, 0], ⟨![0, 0, v 0, 0], trivial, rfl⟩,
        matE 1 3 *ᵥ ![0, 0, 0, v 1], ⟨![0, 0, 0, v 1], trivial, rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp [matE_mulVec, hv 2 (Or.inl rfl), hv 3 (Or.inr rfl)]
  have hc1 : commStep (⊤ : Subgroup (V p ⋊[(rep3 p).val] H p)) = subOfSubmodule (rep3 p) S₁ := by
    rw [semidirect_comm1_eq (rep3 p) _ _ hA hB, hS1_eq]
  have hD1 : invD1 (rep3 p) = p ^ 2 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 0, v.1 1]
        invFun := fun u => ⟨![u 0, u 1, 0, 0], fun i hi => by rcases hi with rfl | rfl <;> rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 2 (Or.inl rfl), hv 3 (Or.inr rfl)])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  have hS2_eq : S₁.map (matE (p := p) 0 2).mulVecLin ⊔ S₁.map (matE (p := p) 1 3).mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    rw [Submodule.mem_bot (ZMod p)]
    ext i; fin_cases i <;> simp [matE_mulVec, hw₁ 2 (Or.inl rfl), hw₂ 3 (Or.inr rfl)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V p ⋊[(rep3 p).val] H p))) =
      subOfSubmodule (rep3 p) ⊥ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule (rep3 p) _ _ hA hB S₁
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [matE_mulVec])
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [matE_mulVec])
    rw [hstep, hS2_eq]
  have hD2 : invD2 (rep3 p) = 1 := by
    rw [invD2, hc2, card_subOfSubmodule, card_coordSub_0]
  have hD3 : invD3 (rep3 p) = 1 := by
    rw [invD3, hc2, commStep_bot _ _ _ hA hB, card_subOfSubmodule, card_coordSub_0]
  have hC5 : p ^ 4 < invC5 (rep3 p) := by
    rw [invC5_eq_ab]
    have hsub : ∀ (a b : ZMod p),
        mulAutToMat ((rep3 p).val (Multiplicative.ofAdd ![a, b])) - 1 =
          a • matE 0 2 + b • matE 1 3 :=
      mulAutToMat_actionOfSqZero_apply _ _ _ _ _ _ _
    have hmem_some : ∀ u : Fin 4 → ZMod p,
        p ^ 5 ≤ Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
          (mulAutToMat ((rep3 p).val (Multiplicative.ofAdd ![0, u 3])) - 1) *ᵥ x.1 =
            (mulAutToMat ((rep3 p).val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ ![u 0, u 1, 0, u 2] } := by
      intro u
      by_cases hb : u 3 = 0
      · by_cases hv3 : u 2 = 0
        · refine card_ge_pow_of_inj 5
            (fun t => ⟨(![t 0, t 1, t 2, t 3], (t 4, 0)), by
              rw [hsub, hsub]; ext i; fin_cases i <;>
                simp [Matrix.smul_mulVec, matE_mulVec, hb, hv3]⟩)
            (fun t₁ t₂ h => by
              have h' := congrArg Subtype.val h
              ext i; fin_cases i
              · exact congrFun (congrArg Prod.fst h') 0
              · exact congrFun (congrArg Prod.fst h') 1
              · exact congrFun (congrArg Prod.fst h') 2
              · exact congrFun (congrArg Prod.fst h') 3
              · exact congrArg (fun z => z.2.1) h')
        · refine card_ge_pow_of_inj 5
            (fun t => ⟨(![t 0, t 1, t 2, t 3], (t 4, 0)), by
              rw [hsub, hsub]; ext i; fin_cases i <;>
                simp [Matrix.smul_mulVec, matE_mulVec, hb]⟩)
            (fun t₁ t₂ h => by
              have h' := congrArg Subtype.val h
              ext i; fin_cases i
              · exact congrFun (congrArg Prod.fst h') 0
              · exact congrFun (congrArg Prod.fst h') 1
              · exact congrFun (congrArg Prod.fst h') 2
              · exact congrFun (congrArg Prod.fst h') 3
              · exact congrArg (fun z => z.2.1) h')
      · refine card_ge_pow_of_inj 5
          (fun t => ⟨(![t 0, t 1, t 2, (u 3)⁻¹ * (t 4 * u 2)], (t 3, t 4)), by
            rw [hsub, hsub]; ext i; fin_cases i <;>
              simp [Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec, hb]⟩)
          (fun t₁ t₂ h => by
            have h' := congrArg Subtype.val h
            ext i; fin_cases i
            · exact congrFun (congrArg Prod.fst h') 0
            · exact congrFun (congrArg Prod.fst h') 1
            · exact congrFun (congrArg Prod.fst h') 2
            · exact congrArg (fun z => z.2.1) h'
            · exact congrArg (fun z => z.2.2) h')
    have hmem_none :
        p ^ 5 ≤ Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
          (mulAutToMat ((rep3 p).val (Multiplicative.ofAdd ![1, 0])) - 1) *ᵥ x.1 =
            (mulAutToMat ((rep3 p).val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ 0 } := by
      refine card_ge_pow_of_inj 5
        (fun t => ⟨(![t 0, t 1, 0, t 2], (t 3, t 4)), by
          rw [hsub, hsub]; ext i; fin_cases i <;>
            simp [matE_mulVec]⟩)
        (fun t₁ t₂ h => by
          have h' := congrArg Subtype.val h
          ext i; fin_cases i
          · exact congrFun (congrArg Prod.fst h') 0
          · exact congrFun (congrArg Prod.fst h') 1
          · exact congrFun (congrArg Prod.fst h') 3
          · exact congrArg (fun z => z.2.1) h'
          · exact congrArg (fun z => z.2.2) h')
    refine card_gt_pow_of_option_inj 4
      (fun o => match o with
        | some u => ⟨(![u 0, u 1, 0, u 2], (0, u 3)), hmem_some u⟩
        | none => ⟨(0, (1, 0)), hmem_none⟩)
      (fun o₁ o₂ h => by
        have h' := congrArg Subtype.val h
        cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some u =>
            have h10 : (1 : ZMod p) = 0 := congrArg (fun z => z.2.1) h'
            exact absurd h10 one_ne_zero
        | some u₁ =>
          cases o₂ with
          | none =>
            have h01 : (0 : ZMod p) = 1 := congrArg (fun z => z.2.1) h'
            exact absurd h01.symm one_ne_zero
          | some u₂ =>
            congr 1; ext i; fin_cases i
            · exact congrFun (congrArg Prod.fst h') 0
            · exact congrFun (congrArg Prod.fst h') 1
            · exact congrFun (congrArg Prod.fst h') 3
            · exact congrArg (fun z => z.2.2) h')
  exact ⟨hZ, hD1, hD2, hD3, hC5⟩

private noncomputable def rep4 (p : ℕ) [Fact p.Prime] : Action p :=
  actionOfSqZero (matE 0 2 + matE 1 3) (matE 0 3)
    (by rw [sq, add_mul, mul_add, mul_add]; simp [matE_mul_matE])
    (by rw [sq, matE_mul_matE]; simp)
    (by rw [add_mul]; simp [matE_mul_matE])
    (by rw [mul_add]; simp [matE_mul_matE])
    (fun a b h => ⟨by simpa [matE] using congrFun (congrFun h 0) 2,
      by simpa [matE] using congrFun (congrFun h 0) 3⟩)

private lemma rep4_inv {p : ℕ} [Fact p.Prime] :
    invZ (rep4 p) = p ^ 2 ∧ invD1 (rep4 p) = p ^ 2 ∧ invD2 (rep4 p) = 1 ∧
      invD3 (rep4 p) = 1 ∧ invC5 (rep4 p) = p ^ 4 := by
  let A : Mat4 p := matE 0 2 + matE 1 3
  let B : Mat4 p := matE 0 3
  have hA : mulAutToMat ((rep4 p).val (Multiplicative.ofAdd ![1, 0])) = 1 + A :=
    mulAutToMat_actionOfSqZero_e1 _ _ _ _ _ _ _
  have hB : mulAutToMat ((rep4 p).val (Multiplicative.ofAdd ![0, 1])) = 1 + B :=
    mulAutToMat_actionOfSqZero_e2 _ _ _ _ _ _ _
  have hZ : invZ (rep4 p) = p ^ 2 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 0, v.1 1]
        invFun := fun u => ⟨![u 0, u 1, 0, 0], by
          constructor <;> (ext i; fin_cases i <;> simp [A, B, Matrix.add_mulVec, matE_mulVec])⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          have hv2 : v 2 = 0 := by simpa [A, Matrix.add_mulVec, matE_mulVec] using congrFun hv.1 0
          have hv3 : v 3 = 0 := by simpa [B, matE_mulVec] using congrFun hv.2 0
          ext i; fin_cases i <;> simp [hv2, hv3])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₁ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i = 2 ∨ i = 3)
  have hS1_eq : (⊤ : Submodule (ZMod p) (Vec4 p)).map A.mulVecLin ⊔
      (⊤ : Submodule (ZMod p) (Vec4 p)).map B.mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; rcases hi with rfl | rfl <;> simp [A, B, matE_mulVec]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![0, 0, v 0, v 1], ⟨![0, 0, v 0, v 1], trivial, rfl⟩,
        B *ᵥ 0, ⟨0, trivial, rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp [A, B, Matrix.add_mulVec, matE_mulVec, hv 2 (Or.inl rfl), hv 3 (Or.inr rfl)]
  have hc1 : commStep (⊤ : Subgroup (V p ⋊[(rep4 p).val] H p)) = subOfSubmodule (rep4 p) S₁ := by
    rw [semidirect_comm1_eq (rep4 p) _ _ hA hB, hS1_eq]
  have hD1 : invD1 (rep4 p) = p ^ 2 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 0, v.1 1]
        invFun := fun u => ⟨![u 0, u 1, 0, 0], fun i hi => by rcases hi with rfl | rfl <;> rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 2 (Or.inl rfl), hv 3 (Or.inr rfl)])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  have hS2_eq : S₁.map A.mulVecLin ⊔ S₁.map B.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    rw [Submodule.mem_bot (ZMod p)]
    ext i; fin_cases i <;>
      simp [A, B, matE_mulVec, hw₁ 2 (Or.inl rfl), hw₁ 3 (Or.inr rfl), hw₂ 3 (Or.inr rfl)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V p ⋊[(rep4 p).val] H p))) =
      subOfSubmodule (rep4 p) ⊥ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule (rep4 p) _ _ hA hB S₁
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [A, Matrix.add_mulVec, matE_mulVec])
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [B, matE_mulVec])
    rw [hstep, hS2_eq]
  have hD2 : invD2 (rep4 p) = 1 := by
    rw [invD2, hc2, card_subOfSubmodule, card_coordSub_0]
  have hD3 : invD3 (rep4 p) = 1 := by
    rw [invD3, hc2, commStep_bot _ _ _ hA hB, card_subOfSubmodule, card_coordSub_0]
  have hC5 : invC5 (rep4 p) = p ^ 4 := by
    rw [invC5_eq_ab]
    have hsub : ∀ (a b : ZMod p),
        mulAutToMat ((rep4 p).val (Multiplicative.ofAdd ![a, b])) - 1 = a • A + b • B :=
      mulAutToMat_actionOfSqZero_apply _ _ _ _ _ _ _
    have hiff : ∀ y : Vec4 p × (ZMod p × ZMod p),
        (p ^ 5 ≤ Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
          (mulAutToMat ((rep4 p).val (Multiplicative.ofAdd ![y.2.1, y.2.2])) - 1) *ᵥ x.1 =
            (mulAutToMat ((rep4 p).val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ y.1 }) ↔
        y.2.1 = 0 ∧ y.1 3 = 0 := by
      rintro ⟨v, a, b⟩
      dsimp only
      constructor
      · intro hge
        have hp_lt : p ^ 4 < p ^ 5 := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
        by_contra hne
        push Not at hne
        have hle : Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
            (mulAutToMat ((rep4 p).val (Multiplicative.ofAdd ![a, b])) - 1) *ᵥ x.1 =
              (mulAutToMat ((rep4 p).val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ v } ≤ p ^ 4 := by
          by_cases ha : a = 0
          · have hv3 : v 3 ≠ 0 := hne ha
            refine card_le_pow_of_inj 4 (fun x => ![x.1.1 0, x.1.1 1, x.1.1 2, x.1.1 3]) ?_
            rintro ⟨⟨w₁, c₁, d₁⟩, heq1⟩ ⟨⟨w₂, c₂, d₂⟩, heq2⟩ h
            dsimp only at h heq1 heq2
            have hw : w₁ = w₂ := by
              ext i; fin_cases i
              · exact congrFun h 0
              · exact congrFun h 1
              · exact congrFun h 2
              · exact congrFun h 3
            rw [hsub, hsub] at heq1 heq2
            have hcx1 : c₁ = 0 := by
              have := congrFun heq1 1
              simp [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec, ha] at this
              exact this.resolve_right hv3
            have hcx2 : c₂ = 0 := by
              have := congrFun heq2 1
              simp [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec, ha] at this
              exact this.resolve_right hv3
            have hd1 : b * w₁ 3 = d₁ * v 3 := by
              have := congrFun heq1 0
              simp [A, B, Matrix.smul_mulVec, matE_mulVec, ha, hcx1] at this
              exact this
            have hd2 : b * w₂ 3 = d₂ * v 3 := by
              have := congrFun heq2 0
              simp [A, B, Matrix.smul_mulVec, matE_mulVec, ha, hcx2] at this
              exact this
            have hdx : d₁ = d₂ := mul_right_cancel₀ hv3 (by
              have hw3 : w₁ 3 = w₂ 3 := congrFun hw 3
              rw [← hd1, ← hd2, hw3])
            apply Subtype.ext
            exact Prod.ext hw (Prod.ext (hcx1.trans hcx2.symm) hdx)
          · refine card_le_pow_of_inj 4 (fun x => ![x.1.1 0, x.1.1 1, x.1.2.1, x.1.2.2]) ?_
            rintro ⟨⟨w₁, c₁, d₁⟩, heq1⟩ ⟨⟨w₂, c₂, d₂⟩, heq2⟩ h
            dsimp only at h heq1 heq2
            have h0 : w₁ 0 = w₂ 0 := congrFun h 0
            have h1 : w₁ 1 = w₂ 1 := congrFun h 1
            have hc : c₁ = c₂ := congrFun h 2
            have hd : d₁ = d₂ := congrFun h 3
            rw [hsub, hsub] at heq1 heq2
            have h3_1 : a * w₁ 3 = c₁ * v 3 := by
              simpa [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec] using congrFun heq1 1
            have h3_2 : a * w₂ 3 = c₂ * v 3 := by
              simpa [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec] using congrFun heq2 1
            have h3 : w₁ 3 = w₂ 3 := mul_left_cancel₀ ha (by rw [h3_1, h3_2, hc])
            have h2_1 : a * w₁ 2 + b * w₁ 3 = c₁ * v 2 + d₁ * v 3 := by
              simpa [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec] using congrFun heq1 0
            have h2_2 : a * w₂ 2 + b * w₂ 3 = c₂ * v 2 + d₂ * v 3 := by
              simpa [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec] using congrFun heq2 0
            have h2 : w₁ 2 = w₂ 2 := mul_left_cancel₀ ha (by
              have : a * w₁ 2 + b * w₁ 3 = a * w₂ 2 + b * w₁ 3 := by
                rw [h2_1, hc, hd, ← h2_2, h3]
              exact add_right_cancel this)
            apply Subtype.ext
            refine Prod.ext ?_ (Prod.ext hc hd)
            ext i; fin_cases i <;> assumption
        omega
      · rintro ⟨ha, hv3⟩
        by_cases hb : b = 0
        · refine card_ge_pow_of_inj 5
            (fun t => ⟨(![t 0, t 1, t 2, t 3], (0, t 4)), by
              rw [hsub, hsub]; ext i; fin_cases i <;>
                simp [A, B, Matrix.smul_mulVec, matE_mulVec, ha, hb, hv3]⟩)
            (fun t₁ t₂ h => by
              have h' := congrArg Subtype.val h
              ext i; fin_cases i
              · exact congrFun (congrArg Prod.fst h') 0
              · exact congrFun (congrArg Prod.fst h') 1
              · exact congrFun (congrArg Prod.fst h') 2
              · exact congrFun (congrArg Prod.fst h') 3
              · exact congrArg (fun z => z.2.2) h')
        · refine card_ge_pow_of_inj 5
            (fun t => ⟨(![t 0, t 1, t 2, b⁻¹ * (t 3 * v 2)], (t 3, t 4)), by
              rw [hsub, hsub]; ext i; fin_cases i <;>
                simp [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec, ha, hv3, hb]⟩)
            (fun t₁ t₂ h => by
              have h' := congrArg Subtype.val h
              ext i; fin_cases i
              · exact congrFun (congrArg Prod.fst h') 0
              · exact congrFun (congrArg Prod.fst h') 1
              · exact congrFun (congrArg Prod.fst h') 2
              · exact congrArg (fun z => z.2.1) h'
              · exact congrArg (fun z => z.2.2) h')
    refine card_subtype_eq_pow
      { toFun := fun y => ![y.1.1 0, y.1.1 1, y.1.1 2, y.1.2.2]
        invFun := fun u => ⟨(![u 0, u 1, u 2, 0], (0, u 3)), (hiff _).mpr ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨⟨v, a, b⟩, hy⟩ => Subtype.ext (by
          obtain ⟨ha, hv3⟩ := (hiff _).mp hy
          dsimp only at ha hv3
          refine Prod.ext ?_ (Prod.ext ha.symm rfl)
          ext i; fin_cases i <;> simp [hv3])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  exact ⟨hZ, hD1, hD2, hD3, hC5⟩

private noncomputable def rep5_p2 : Action 2 :=
  actionOfSqZero (p := 2) (matE 0 2 + matE 1 3) (matE 0 3 + matE 1 2 + matE 1 3)
    (by rw [sq, add_mul, mul_add, mul_add]; simp [matE_mul_matE])
    (by rw [sq]; simp only [add_mul, mul_add, matE_mul_matE]; simp)
    (by simp only [add_mul, mul_add, matE_mul_matE]; simp)
    (by simp only [add_mul, mul_add, matE_mul_matE]; simp)
    (fun a b h => ⟨by simpa [matE] using congrFun (congrFun h 0) 2,
      by simpa [matE] using congrFun (congrFun h 0) 3⟩)

private lemma rep5_p2_inv :
    invZ rep5_p2 = 2 ^ 2 ∧ invD1 rep5_p2 = 2 ^ 2 ∧ invD2 rep5_p2 = 1 ∧
      invD3 rep5_p2 = 1 ∧ invC5 rep5_p2 = 2 ^ 2 := by
  let A : Mat4 2 := matE 0 2 + matE 1 3
  let B : Mat4 2 := matE 0 3 + matE 1 2 + matE 1 3
  have hA : mulAutToMat (rep5_p2.val (Multiplicative.ofAdd ![1, 0])) = 1 + A :=
    mulAutToMat_actionOfSqZero_e1 _ _ _ _ _ _ _
  have hB : mulAutToMat (rep5_p2.val (Multiplicative.ofAdd ![0, 1])) = 1 + B :=
    mulAutToMat_actionOfSqZero_e2 _ _ _ _ _ _ _
  have hZ : invZ rep5_p2 = 2 ^ 2 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 0, v.1 1]
        invFun := fun u => ⟨![u 0, u 1, 0, 0], by
          constructor <;> (ext i; fin_cases i <;> simp [A, B, Matrix.add_mulVec, matE_mulVec])⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          have hv2 : v 2 = 0 := by simpa [A, Matrix.add_mulVec, matE_mulVec] using congrFun hv.1 0
          have hv3 : v 3 = 0 := by simpa [A, Matrix.add_mulVec, matE_mulVec] using congrFun hv.1 1
          ext i; fin_cases i <;> simp [hv2, hv3])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₁ : Submodule (ZMod 2) (Vec4 2) := coordSub (fun i => i = 2 ∨ i = 3)
  have hS1_eq : (⊤ : Submodule (ZMod 2) (Vec4 2)).map A.mulVecLin ⊔
      (⊤ : Submodule (ZMod 2) (Vec4 2)).map B.mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; rcases hi with rfl | rfl <;> simp [A, B, matE_mulVec]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![0, 0, v 0, v 1], ⟨![0, 0, v 0, v 1], trivial, rfl⟩,
        B *ᵥ 0, ⟨0, trivial, rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp [A, B, Matrix.add_mulVec, matE_mulVec, hv 2 (Or.inl rfl), hv 3 (Or.inr rfl)]
  have hc1 : commStep (⊤ : Subgroup (V 2 ⋊[rep5_p2.val] H 2)) = subOfSubmodule rep5_p2 S₁ := by
    rw [semidirect_comm1_eq rep5_p2 _ _ hA hB, hS1_eq]
  have hD1 : invD1 rep5_p2 = 2 ^ 2 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 0, v.1 1]
        invFun := fun u => ⟨![u 0, u 1, 0, 0], fun i hi => by rcases hi with rfl | rfl <;> rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 2 (Or.inl rfl), hv 3 (Or.inr rfl)])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  have hS2_eq : S₁.map A.mulVecLin ⊔ S₁.map B.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    rw [Submodule.mem_bot (ZMod 2)]
    ext i; fin_cases i <;>
      simp [A, B, matE_mulVec, hw₁ 2 (Or.inl rfl), hw₁ 3 (Or.inr rfl),
        hw₂ 2 (Or.inl rfl), hw₂ 3 (Or.inr rfl)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V 2 ⋊[rep5_p2.val] H 2))) =
      subOfSubmodule rep5_p2 ⊥ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule rep5_p2 _ _ hA hB S₁
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [A, Matrix.add_mulVec, matE_mulVec])
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [B, Matrix.add_mulVec, matE_mulVec])
    rw [hstep, hS2_eq]
  have hD2 : invD2 rep5_p2 = 1 := by
    rw [invD2, hc2, card_subOfSubmodule, card_coordSub_0]
  have hD3 : invD3 rep5_p2 = 1 := by
    rw [invD3, hc2, commStep_bot _ _ _ hA hB, card_subOfSubmodule, card_coordSub_0]
  have hC5 : invC5 rep5_p2 = 2 ^ 2 := by
    rw [invC5_eq_ab]
    have hsub : ∀ (a b : ZMod 2),
        mulAutToMat (rep5_p2.val (Multiplicative.ofAdd ![a, b])) - 1 = a • A + b • B :=
      mulAutToMat_actionOfSqZero_apply _ _ _ _ _ _ _
    have hlin2 : ∀ a b x₁ x₂ y₁ y₂ : ZMod 2, (a ≠ 0 ∨ b ≠ 0) →
        a * x₁ + b * x₂ = a * y₁ + b * y₂ →
        b * x₁ + (a + b) * x₂ = b * y₁ + (a + b) * y₂ → x₁ = y₁ ∧ x₂ = y₂ := by
      decide
    have hiff : ∀ y : Vec4 2 × (ZMod 2 × ZMod 2),
        (2 ^ 5 ≤ Nat.card { x : Vec4 2 × (ZMod 2 × ZMod 2) //
          (mulAutToMat (rep5_p2.val (Multiplicative.ofAdd ![y.2.1, y.2.2])) - 1) *ᵥ x.1 =
            (mulAutToMat (rep5_p2.val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ y.1 }) ↔
        y.2.1 = 0 ∧ y.2.2 = 0 ∧ y.1 2 = 0 ∧ y.1 3 = 0 := by
      rintro ⟨v, a, b⟩
      dsimp only
      constructor
      · intro hge
        by_contra hne
        have hle : Nat.card { x : Vec4 2 × (ZMod 2 × ZMod 2) //
            (mulAutToMat (rep5_p2.val (Multiplicative.ofAdd ![a, b])) - 1) *ᵥ x.1 =
              (mulAutToMat (rep5_p2.val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ v } ≤ 2 ^ 4 := by
          by_cases hab : a ≠ 0 ∨ b ≠ 0
          · refine card_le_pow_of_inj 4 (fun x => ![x.1.1 0, x.1.1 1, x.1.2.1, x.1.2.2]) ?_
            rintro ⟨⟨w₁, c₁, d₁⟩, heq1⟩ ⟨⟨w₂, c₂, d₂⟩, heq2⟩ h
            dsimp only at h heq1 heq2
            have h0 : w₁ 0 = w₂ 0 := congrFun h 0
            have h1 : w₁ 1 = w₂ 1 := congrFun h 1
            have hc : c₁ = c₂ := congrFun h 2
            have hd : d₁ = d₂ := congrFun h 3
            rw [hsub, hsub] at heq1 heq2
            have e0 : a * w₁ 2 + b * w₁ 3 = a * w₂ 2 + b * w₂ 3 := by
              have h01 := congrFun heq1 0; have h02 := congrFun heq2 0
              simp only [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, matE_mulVec, ↓reduceIte, Fin.isValue, Fin.reduceEq, add_zero] at h01 h02
              rw [h01, hc, hd, ← h02]
            have e1 : b * w₁ 2 + (a + b) * w₁ 3 = b * w₂ 2 + (a + b) * w₂ 3 := by
              have h11 := congrFun heq1 1; have h12 := congrFun heq2 1
              simp only [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, matE_mulVec, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_add] at h11 h12
              rw [hc, hd] at h11
              linear_combination h11 - h12
            obtain ⟨h2, h3⟩ := hlin2 a b _ _ _ _ hab e0 e1
            apply Subtype.ext
            refine Prod.ext ?_ (Prod.ext hc hd)
            ext i; fin_cases i <;> assumption
          · have hv23 : v 2 ≠ 0 ∨ v 3 ≠ 0 := by tauto
            refine card_le_pow_of_inj 4 (fun x => ![x.1.1 0, x.1.1 1, x.1.1 2, x.1.1 3]) ?_
            rintro ⟨⟨w₁, c₁, d₁⟩, heq1⟩ ⟨⟨w₂, c₂, d₂⟩, heq2⟩ h
            dsimp only at h heq1 heq2
            have hw : w₁ = w₂ := by
              ext i; fin_cases i
              · exact congrFun h 0
              · exact congrFun h 1
              · exact congrFun h 2
              · exact congrFun h 3
            rw [hsub, hsub] at heq1 heq2
            have e0 : v 2 * c₁ + v 3 * d₁ = v 2 * c₂ + v 3 * d₂ := by
              have h01 := congrFun heq1 0; have h02 := congrFun heq2 0
              simp only [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, matE_mulVec, ↓reduceIte, Fin.isValue, Fin.reduceEq, add_zero] at h01 h02
              rw [hw] at h01
              linear_combination h02 - h01
            have e1 : v 3 * c₁ + (v 2 + v 3) * d₁ = v 3 * c₂ + (v 2 + v 3) * d₂ := by
              have h11 := congrFun heq1 1; have h12 := congrFun heq2 1
              simp only [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, matE_mulVec, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_add] at h11 h12
              rw [hw] at h11
              linear_combination h12 - h11
            obtain ⟨hc, hd⟩ := hlin2 (v 2) (v 3) _ _ _ _ hv23 e0 e1
            apply Subtype.ext
            exact Prod.ext hw (Prod.ext hc hd)
        omega
      · rintro ⟨ha, hb, hv2, hv3⟩
        refine card_ge_pow_of_inj 5
          (fun t => ⟨(![t 0, t 1, t 2, t 3], (t 4, 0)), by
            rw [hsub, hsub]; ext i; fin_cases i <;>
              simp [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec, ha, hb, hv2, hv3]⟩)
          (fun t₁ t₂ h => by
            have h' := congrArg Subtype.val h
            ext i; fin_cases i
            · exact congrFun (congrArg Prod.fst h') 0
            · exact congrFun (congrArg Prod.fst h') 1
            · exact congrFun (congrArg Prod.fst h') 2
            · exact congrFun (congrArg Prod.fst h') 3
            · exact congrArg (fun z => z.2.1) h')
    refine card_subtype_eq_pow
      { toFun := fun y => ![y.1.1 0, y.1.1 1]
        invFun := fun u => ⟨(![u 0, u 1, 0, 0], (0, 0)), (hiff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨⟨v, a, b⟩, hy⟩ => Subtype.ext (by
          obtain ⟨ha, hb, hv2, hv3⟩ := (hiff _).mp hy
          dsimp only at ha hb hv2 hv3
          refine Prod.ext ?_ (Prod.ext ha.symm hb.symm)
          ext i; fin_cases i <;> simp [hv2, hv3])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  exact ⟨hZ, hD1, hD2, hD3, hC5⟩

private noncomputable def rep5_odd {p : ℕ} [Fact p.Prime] (η : ZMod p) : Action p :=
  actionOfSqZero (matE 0 2 + matE 1 3) (η • matE 0 3 + matE 1 2)
    (by rw [sq, add_mul, mul_add, mul_add]; simp [matE_mul_matE])
    (by rw [sq]; simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, matE_mul_matE]; simp)
    (by simp only [add_mul, mul_add, Matrix.mul_smul, matE_mul_matE]; simp)
    (by simp only [add_mul, mul_add, Matrix.smul_mul, matE_mul_matE]; simp)
    (fun a b h => ⟨by simpa [matE] using congrFun (congrFun h 0) 2,
      by simpa [matE] using congrFun (congrFun h 1) 2⟩)

private lemma rep5_odd_inv {p : ℕ} [Fact p.Prime] (η : ZMod p) (hη : ¬ IsSquare η) :
    invZ (rep5_odd η) = p ^ 2 ∧ invD1 (rep5_odd η) = p ^ 2 ∧ invD2 (rep5_odd η) = 1 ∧
      invD3 (rep5_odd η) = 1 ∧ invC5 (rep5_odd η) = p ^ 2 := by
  let A : Mat4 p := matE 0 2 + matE 1 3
  let B : Mat4 p := η • matE 0 3 + matE 1 2
  have hA : mulAutToMat ((rep5_odd η).val (Multiplicative.ofAdd ![1, 0])) = 1 + A :=
    mulAutToMat_actionOfSqZero_e1 _ _ _ _ _ _ _
  have hB : mulAutToMat ((rep5_odd η).val (Multiplicative.ofAdd ![0, 1])) = 1 + B :=
    mulAutToMat_actionOfSqZero_e2 _ _ _ _ _ _ _
  have hZ : invZ (rep5_odd η) = p ^ 2 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 0, v.1 1]
        invFun := fun u => ⟨![u 0, u 1, 0, 0], by
          constructor <;> (ext i; fin_cases i <;>
            simp [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec])⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          have hv2 : v 2 = 0 := by simpa [A, Matrix.add_mulVec, matE_mulVec] using congrFun hv.1 0
          have hv3 : v 3 = 0 := by simpa [A, Matrix.add_mulVec, matE_mulVec] using congrFun hv.1 1
          ext i; fin_cases i <;> simp [hv2, hv3])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₁ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i = 2 ∨ i = 3)
  have hS1_eq : (⊤ : Submodule (ZMod p) (Vec4 p)).map A.mulVecLin ⊔
      (⊤ : Submodule (ZMod p) (Vec4 p)).map B.mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; rcases hi with rfl | rfl <;>
        simp [A, B, matE_mulVec]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![0, 0, v 0, v 1], ⟨![0, 0, v 0, v 1], trivial, rfl⟩,
        B *ᵥ 0, ⟨0, trivial, rfl⟩, ?_⟩
      ext i; fin_cases i <;>
        simp [A, B, Matrix.add_mulVec, matE_mulVec, hv 2 (Or.inl rfl), hv 3 (Or.inr rfl)]
  have hc1 : commStep (⊤ : Subgroup (V p ⋊[(rep5_odd η).val] H p)) = subOfSubmodule (rep5_odd η) S₁ := by
    rw [semidirect_comm1_eq (rep5_odd η) _ _ hA hB, hS1_eq]
  have hD1 : invD1 (rep5_odd η) = p ^ 2 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 0, v.1 1]
        invFun := fun u => ⟨![u 0, u 1, 0, 0], fun i hi => by rcases hi with rfl | rfl <;> rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 2 (Or.inl rfl), hv 3 (Or.inr rfl)])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  have hS2_eq : S₁.map A.mulVecLin ⊔ S₁.map B.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    rw [Submodule.mem_bot (ZMod p)]
    ext i; fin_cases i <;>
      simp [A, B, matE_mulVec, hw₁ 2 (Or.inl rfl),
        hw₁ 3 (Or.inr rfl), hw₂ 2 (Or.inl rfl), hw₂ 3 (Or.inr rfl)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V p ⋊[(rep5_odd η).val] H p))) =
      subOfSubmodule (rep5_odd η) ⊥ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule (rep5_odd η) _ _ hA hB S₁
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [A, Matrix.add_mulVec, matE_mulVec])
      (fun w _ i hi => by rcases hi with rfl | rfl <;>
        simp [B, Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec])
    rw [hstep, hS2_eq]
  have hD2 : invD2 (rep5_odd η) = 1 := by
    rw [invD2, hc2, card_subOfSubmodule, card_coordSub_0]
  have hD3 : invD3 (rep5_odd η) = 1 := by
    rw [invD3, hc2, commStep_bot _ _ _ hA hB, card_subOfSubmodule, card_coordSub_0]
  have hC5 : invC5 (rep5_odd η) = p ^ 2 := by
    rw [invC5_eq_ab]
    have hsub : ∀ (a b : ZMod p),
        mulAutToMat ((rep5_odd η).val (Multiplicative.ofAdd ![a, b])) - 1 = a • A + b • B :=
      mulAutToMat_actionOfSqZero_apply _ _ _ _ _ _ _
    have hdet : ∀ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) → a * a - η * (b * b) ≠ 0 := by
      intro a b hab h0
      by_cases hb : b = 0
      · subst hb
        have ha : a ≠ 0 := hab.resolve_right (by simp)
        simp [ha] at h0
      · apply hη
        refine ⟨a * b⁻¹, ?_⟩
        have h1 : a * a = η * (b * b) := sub_eq_zero.mp h0
        field_simp [hb]
        linear_combination -h1
    have hlin : ∀ a b x₁ x₂ y₁ y₂ : ZMod p, (a ≠ 0 ∨ b ≠ 0) →
        a * x₁ + b * η * x₂ = a * y₁ + b * η * y₂ →
        b * x₁ + a * x₂ = b * y₁ + a * y₂ → x₁ = y₁ ∧ x₂ = y₂ := by
      intro a b x₁ x₂ y₁ y₂ hab e0 e1
      have hd := hdet a b hab
      have h1 : (a * a - η * (b * b)) * (x₁ - y₁) = 0 := by
        linear_combination a * e0 - b * η * e1
      have h2 : (a * a - η * (b * b)) * (x₂ - y₂) = 0 := by
        linear_combination a * e1 - b * e0
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hd),
        sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hd)⟩
    have hiff : ∀ y : Vec4 p × (ZMod p × ZMod p),
        (p ^ 5 ≤ Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
          (mulAutToMat ((rep5_odd η).val (Multiplicative.ofAdd ![y.2.1, y.2.2])) - 1) *ᵥ x.1 =
            (mulAutToMat ((rep5_odd η).val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ y.1 }) ↔
        y.2.1 = 0 ∧ y.2.2 = 0 ∧ y.1 2 = 0 ∧ y.1 3 = 0 := by
      rintro ⟨v, a, b⟩
      dsimp only
      constructor
      · intro hge
        have hp_lt : p ^ 4 < p ^ 5 := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
        by_contra hne
        have hle : Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
            (mulAutToMat ((rep5_odd η).val (Multiplicative.ofAdd ![a, b])) - 1) *ᵥ x.1 =
              (mulAutToMat ((rep5_odd η).val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ v } ≤ p ^ 4 := by
          by_cases hab : a ≠ 0 ∨ b ≠ 0
          · refine card_le_pow_of_inj 4 (fun x => ![x.1.1 0, x.1.1 1, x.1.2.1, x.1.2.2]) ?_
            rintro ⟨⟨w₁, c₁, d₁⟩, heq1⟩ ⟨⟨w₂, c₂, d₂⟩, heq2⟩ h
            dsimp only at h heq1 heq2
            have h0 : w₁ 0 = w₂ 0 := congrFun h 0
            have h1 : w₁ 1 = w₂ 1 := congrFun h 1
            have hc : c₁ = c₂ := congrFun h 2
            have hd : d₁ = d₂ := congrFun h 3
            rw [hsub, hsub] at heq1 heq2
            have e0 : a * w₁ 2 + b * η * w₁ 3 = a * w₂ 2 + b * η * w₂ 3 := by
              have h01 := congrFun heq1 0; have h02 := congrFun heq2 0
              simp only [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, matE_mulVec, ↓reduceIte, Fin.isValue, Fin.reduceEq, add_zero] at h01 h02
              rw [hc, hd] at h01
              linear_combination h01 - h02
            have e1 : b * w₁ 2 + a * w₁ 3 = b * w₂ 2 + a * w₂ 3 := by
              have h11 := congrFun heq1 1; have h12 := congrFun heq2 1
              simp only [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, matE_mulVec, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_add] at h11 h12
              rw [hc, hd] at h11
              linear_combination h11 - h12
            obtain ⟨h2, h3⟩ := hlin a b _ _ _ _ hab e0 e1
            apply Subtype.ext
            refine Prod.ext ?_ (Prod.ext hc hd)
            ext i; fin_cases i <;> assumption
          · have hv23 : v 2 ≠ 0 ∨ v 3 ≠ 0 := by tauto
            refine card_le_pow_of_inj 4 (fun x => ![x.1.1 0, x.1.1 1, x.1.1 2, x.1.1 3]) ?_
            rintro ⟨⟨w₁, c₁, d₁⟩, heq1⟩ ⟨⟨w₂, c₂, d₂⟩, heq2⟩ h
            dsimp only at h heq1 heq2
            have hw : w₁ = w₂ := by
              ext i; fin_cases i
              · exact congrFun h 0
              · exact congrFun h 1
              · exact congrFun h 2
              · exact congrFun h 3
            rw [hsub, hsub] at heq1 heq2
            have e0 : v 2 * c₁ + v 3 * η * d₁ = v 2 * c₂ + v 3 * η * d₂ := by
              have h01 := congrFun heq1 0; have h02 := congrFun heq2 0
              simp only [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, matE_mulVec, ↓reduceIte, Fin.isValue, Fin.reduceEq, add_zero] at h01 h02
              rw [hw] at h01
              linear_combination h02 - h01
            have e1 : v 3 * c₁ + v 2 * d₁ = v 3 * c₂ + v 2 * d₂ := by
              have h11 := congrFun heq1 1; have h12 := congrFun heq2 1
              simp only [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, matE_mulVec, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_add] at h11 h12
              rw [hw] at h11
              linear_combination h12 - h11
            obtain ⟨hc, hd⟩ := hlin (v 2) (v 3) _ _ _ _ hv23 e0 e1
            apply Subtype.ext
            exact Prod.ext hw (Prod.ext hc hd)
        omega
      · rintro ⟨ha, hb, hv2, hv3⟩
        refine card_ge_pow_of_inj 5
          (fun t => ⟨(![t 0, t 1, t 2, t 3], (t 4, 0)), by
            rw [hsub, hsub]; ext i; fin_cases i <;>
              simp [A, B, Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec, ha, hb, hv2, hv3]⟩)
          (fun t₁ t₂ h => by
            have h' := congrArg Subtype.val h
            ext i; fin_cases i
            · exact congrFun (congrArg Prod.fst h') 0
            · exact congrFun (congrArg Prod.fst h') 1
            · exact congrFun (congrArg Prod.fst h') 2
            · exact congrFun (congrArg Prod.fst h') 3
            · exact congrArg (fun z => z.2.1) h')
    refine card_subtype_eq_pow
      { toFun := fun y => ![y.1.1 0, y.1.1 1]
        invFun := fun u => ⟨(![u 0, u 1, 0, 0], (0, 0)), (hiff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨⟨v, a, b⟩, hy⟩ => Subtype.ext (by
          obtain ⟨ha, hb, hv2, hv3⟩ := (hiff _).mp hy
          dsimp only at ha hb hv2 hv3
          refine Prod.ext ?_ (Prod.ext ha.symm hb.symm)
          ext i; fin_cases i <;> simp [hv2, hv3])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  exact ⟨hZ, hD1, hD2, hD3, hC5⟩

/-! ### Representative 6 for `p = 2` -/

private noncomputable def rep6_p2 : Action 2 :=
  actionOfNilp (p := 2) (matE 1 0 + matE 3 2) (matE 2 0 + matE 3 1)
    (by simp only [add_mul, mul_add, matE_mul_matE]; simp)
    (by rw [sq]; simp only [add_mul, mul_add, matE_mul_matE]; simp)
    (by rw [sq]; simp only [add_mul, mul_add, matE_mul_matE]; simp)
    (fun a b h => by
      have hA2 : (matE (p := 2) 1 0 + matE 3 2) ^ 2 = 0 := by
        rw [sq]; simp only [add_mul, mul_add, matE_mul_matE]; simp
      have hB2 : (matE (p := 2) 2 0 + matE 3 1) ^ 2 = 0 := by
        rw [sq]; simp only [add_mul, mul_add, matE_mul_matE]; simp
      rw [one_add_pow_of_sq_zero hA2, one_add_pow_of_sq_zero hB2, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val] at h
      have hAB : (matE (p := 2) 1 0 + matE 3 2) * (matE 2 0 + matE 3 1) = matE 3 0 := by
        simp only [add_mul, mul_add, matE_mul_matE]; simp
      have hmul : (1 + a • (matE (p := 2) 1 0 + matE 3 2)) * (1 + b • (matE 2 0 + matE 3 1)) =
          1 + (a • (matE 1 0 + matE 3 2) + b • (matE 2 0 + matE 3 1) + (a * b) • matE 3 0) := by
        rw [mul_add, mul_one, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, hAB, smul_smul]
        abel
      rw [hmul, add_eq_left] at h
      exact ⟨by simpa [matE] using congrFun (congrFun h 1) 0,
        by simpa [matE] using congrFun (congrFun h 2) 0⟩)

private lemma rep6_p2_inv :
    invZ rep6_p2 = 2 ^ 1 ∧ invD1 rep6_p2 = 2 ^ 3 ∧ invD2 rep6_p2 = 2 ^ 1 ∧ invD3 rep6_p2 = 1 := by
  let A : Mat4 2 := matE 1 0 + matE 3 2
  let B : Mat4 2 := matE 2 0 + matE 3 1
  have hA : mulAutToMat (rep6_p2.val (Multiplicative.ofAdd ![1, 0])) = 1 + A :=
    mulAutToMat_actionOfNilp_e1 _ _ _ _ _ _
  have hB : mulAutToMat (rep6_p2.val (Multiplicative.ofAdd ![0, 1])) = 1 + B :=
    mulAutToMat_actionOfNilp_e2 _ _ _ _ _ _
  have hAv : ∀ v : Vec4 2, A *ᵥ v = ![0, v 0, 0, v 2] := fun v => by
    ext i; fin_cases i <;> simp [A, Matrix.add_mulVec, matE_mulVec]
  have hBv : ∀ v : Vec4 2, B *ᵥ v = ![0, 0, v 0, v 1] := fun v => by
    ext i; fin_cases i <;> simp [B, Matrix.add_mulVec, matE_mulVec]
  have hZ : invZ rep6_p2 = 2 ^ 1 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 3]
        invFun := fun u => ⟨![0, 0, 0, u 0], by rw [hAv, hBv]; constructor <;> (ext i; fin_cases i <;> rfl)⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          rw [hAv] at hv; rw [hBv] at hv
          have h0 : v 0 = 0 := congrFun hv.1 1
          have h2 : v 2 = 0 := congrFun hv.1 3
          have h1 : v 1 = 0 := congrFun hv.2 3
          ext i; fin_cases i <;> simp [h0, h1, h2])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  let S₁ : Submodule (ZMod 2) (Vec4 2) := coordSub (fun i => i = 0)
  have hS1_eq : (⊤ : Submodule (ZMod 2) (Vec4 2)).map A.mulVecLin ⊔
      (⊤ : Submodule (ZMod 2) (Vec4 2)).map B.mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; subst hi; simp [hAv, hBv]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![v 1, 0, v 3, 0], ⟨![v 1, 0, v 3, 0], trivial, rfl⟩,
        B *ᵥ ![v 2, 0, 0, 0], ⟨![v 2, 0, 0, 0], trivial, rfl⟩, ?_⟩
      rw [hAv, hBv]; ext i; fin_cases i <;> simp [hv 0 rfl]
  have hc1 : commStep (⊤ : Subgroup (V 2 ⋊[rep6_p2.val] H 2)) = subOfSubmodule rep6_p2 S₁ := by
    rw [semidirect_comm1_eq rep6_p2 _ _ hA hB, hS1_eq]
  have hD1 : invD1 rep6_p2 = 2 ^ 3 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 1, v.1 2, v.1 3]
        invFun := fun u => ⟨![0, u 0, u 1, u 2], fun i hi => by subst hi; rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by ext i; fin_cases i <;> simp [hv 0 rfl])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₂ : Submodule (ZMod 2) (Vec4 2) := coordSub (fun i => i ≠ 3)
  have hS2_eq : S₁.map A.mulVecLin ⊔ S₁.map B.mulVecLin = S₂ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
      intro i hi; fin_cases i <;> simp_all [hw₁ 0 rfl, hw₂ 0 rfl]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![0, 0, v 3, 0], ⟨![0, 0, v 3, 0], fun i hi => by subst hi; rfl, rfl⟩,
        B *ᵥ 0, ⟨0, S₁.zero_mem, rfl⟩, ?_⟩
      rw [hAv, hBv]; ext i; fin_cases i <;>
        simp [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V 2 ⋊[rep6_p2.val] H 2))) =
      subOfSubmodule rep6_p2 S₂ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule rep6_p2 _ _ hA hB S₁
      (fun w _ i hi => by subst hi; simp [hAv])
      (fun w _ i hi => by subst hi; simp [hBv])
    rw [hstep, hS2_eq]
  have hD2 : invD2 rep6_p2 = 2 ^ 1 := by
    rw [invD2, hc2, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 3]
        invFun := fun u => ⟨![0, 0, 0, u 0], fun i hi => by fin_cases i <;> simp_all⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide)])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  have hS3_eq : S₂.map A.mulVecLin ⊔ S₂.map B.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    rw [Submodule.mem_bot (ZMod 2)]
    simp only [Matrix.mulVecLin_apply, hAv, hBv]
    ext i; fin_cases i <;>
      simp [hw₁ 0 (by decide), hw₁ 2 (by decide), hw₂ 0 (by decide), hw₂ 1 (by decide)]
  have hc3 : commStep (commStep (commStep (⊤ : Subgroup (V 2 ⋊[rep6_p2.val] H 2)))) =
      subOfSubmodule rep6_p2 ⊥ := by
    rw [hc2]
    have hstep := semidirect_commStep_submodule rep6_p2 _ _ hA hB S₂
      (fun w hw i hi => by fin_cases i <;> simp_all [hw 0 (by decide)])
      (fun w hw i hi => by fin_cases i <;> simp_all [hw 0 (by decide)])
    rw [hstep, hS3_eq]
  have hD3 : invD3 rep6_p2 = 1 := by
    rw [invD3, hc3, card_subOfSubmodule, card_coordSub_0]
  exact ⟨hZ, hD1, hD2, hD3⟩

/-! ### Representatives 6–10 for Odd Primes `p ≥ 3` -/

private noncomputable def actionOfCubeZero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (A B : Mat4 p)
    (hA3 : A ^ 3 = 0) (hB3 : B ^ 3 = 0) (hAB : A * B = 0) (hBA : B * A = 0)
    (hinj : ∀ a b : ZMod p,
      a • A + ((a.val.choose 2 : ℕ) : ZMod p) • A ^ 2 +
        b • B + ((b.val.choose 2 : ℕ) : ZMod p) • B ^ 2 = 0 → a = 0 ∧ b = 0) : Action p :=
  actionOfNilp A B (by rw [hAB, hBA])
    (pow_eq_zero_of_le hA3 hp3) (pow_eq_zero_of_le hB3 hp3)
    (fun a b h => by
      rw [one_add_pow_of_cube_zero hA3, one_add_pow_of_cube_zero hB3, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val] at h
      have hA2B : A ^ 2 * B = 0 := by rw [sq, mul_assoc, hAB, mul_zero]
      have hAB2 : A * B ^ 2 = 0 := by rw [sq, ← mul_assoc, hAB, zero_mul]
      have hA2B2 : A ^ 2 * B ^ 2 = 0 := by
        calc A ^ 2 * B ^ 2 = (A ^ 2 * B) * B := by rw [sq B, mul_assoc]
          _ = 0 := by rw [hA2B, zero_mul]
      have hmul : (1 + a • A + ((a.val.choose 2 : ℕ) : ZMod p) • A ^ 2) *
            (1 + b • B + ((b.val.choose 2 : ℕ) : ZMod p) • B ^ 2) =
          1 + (a • A + ((a.val.choose 2 : ℕ) : ZMod p) • A ^ 2 +
            b • B + ((b.val.choose 2 : ℕ) : ZMod p) • B ^ 2) := by
        simp only [mul_add, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
          hAB, hA2B, hAB2, hA2B2, smul_zero, add_zero]
        abel
      rw [hmul, add_eq_left] at h
      exact hinj a b h)

private lemma mulAutToMat_actionOfCubeZero_apply {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (A B : Mat4 p)
    (hA3 : A ^ 3 = 0) (hB3 : B ^ 3 = 0) (hAB : A * B = 0) (hBA : B * A = 0)
    (hinj : ∀ a b : ZMod p,
      a • A + ((a.val.choose 2 : ℕ) : ZMod p) • A ^ 2 +
        b • B + ((b.val.choose 2 : ℕ) : ZMod p) • B ^ 2 = 0 → a = 0 ∧ b = 0)
    (a b : ZMod p) :
    mulAutToMat ((actionOfCubeZero hp3 A B hA3 hB3 hAB hBA hinj).val (Multiplicative.ofAdd ![a, b])) - 1 =
      a • A + ((a.val.choose 2 : ℕ) : ZMod p) • A ^ 2 +
        b • B + ((b.val.choose 2 : ℕ) : ZMod p) • B ^ 2 := by
  unfold actionOfCubeZero
  rw [mulAutToMat_actionOfNilp_apply, one_add_pow_of_cube_zero hA3, one_add_pow_of_cube_zero hB3,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hA2B : A ^ 2 * B = 0 := by rw [sq, mul_assoc, hAB, mul_zero]
  have hAB2 : A * B ^ 2 = 0 := by rw [sq, ← mul_assoc, hAB, zero_mul]
  have hA2B2 : A ^ 2 * B ^ 2 = 0 := by
    calc A ^ 2 * B ^ 2 = (A ^ 2 * B) * B := by rw [sq B, mul_assoc]
      _ = 0 := by rw [hA2B, zero_mul]
  have hmul : (1 + a • A + ((a.val.choose 2 : ℕ) : ZMod p) • A ^ 2) *
        (1 + b • B + ((b.val.choose 2 : ℕ) : ZMod p) • B ^ 2) =
      1 + (a • A + ((a.val.choose 2 : ℕ) : ZMod p) • A ^ 2 +
        b • B + ((b.val.choose 2 : ℕ) : ZMod p) • B ^ 2) := by
    simp only [mul_add, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
      hAB, hA2B, hAB2, hA2B2, smul_zero, add_zero]
    abel
  rw [hmul, add_sub_cancel_left]

private lemma mulAutToMat_actionOfCubeZero_e1 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (A B : Mat4 p)
    (hA3 : A ^ 3 = 0) (hB3 : B ^ 3 = 0) (hAB : A * B = 0) (hBA : B * A = 0)
    (hinj : ∀ a b : ZMod p,
      a • A + ((a.val.choose 2 : ℕ) : ZMod p) • A ^ 2 +
        b • B + ((b.val.choose 2 : ℕ) : ZMod p) • B ^ 2 = 0 → a = 0 ∧ b = 0) :
    mulAutToMat ((actionOfCubeZero hp3 A B hA3 hB3 hAB hBA hinj).val (Multiplicative.ofAdd ![1, 0])) =
      1 + A :=
  mulAutToMat_actionOfNilp_e1 A B _ _ _ _

private lemma mulAutToMat_actionOfCubeZero_e2 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (A B : Mat4 p)
    (hA3 : A ^ 3 = 0) (hB3 : B ^ 3 = 0) (hAB : A * B = 0) (hBA : B * A = 0)
    (hinj : ∀ a b : ZMod p,
      a • A + ((a.val.choose 2 : ℕ) : ZMod p) • A ^ 2 +
        b • B + ((b.val.choose 2 : ℕ) : ZMod p) • B ^ 2 = 0 → a = 0 ∧ b = 0) :
    mulAutToMat ((actionOfCubeZero hp3 A B hA3 hB3 hAB hBA hinj).val (Multiplicative.ofAdd ![0, 1])) =
      1 + B :=
  mulAutToMat_actionOfNilp_e2 A B _ _ _ _

private def matX31 {p : ℕ} : Mat4 p := matE 1 0 + matE 2 1

private lemma matX31_sq {p : ℕ} : (matX31 (p := p)) ^ 2 = matE 2 0 := by
  rw [matX31, sq]; simp only [add_mul, mul_add, matE_mul_matE]; simp

private lemma matX31_cube {p : ℕ} : (matX31 (p := p)) ^ 3 = 0 := by
  rw [pow_succ, matX31_sq, matX31]; simp only [mul_add, matE_mul_matE]; simp

private lemma matX31_mulVec {p : ℕ} (v : Vec4 p) : matX31 *ᵥ v = ![0, v 0, v 1, 0] := by
  ext i; fin_cases i <;> simp [matX31, Matrix.add_mulVec, matE_mulVec]

private noncomputable def rep6 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) : Action p :=
  actionOfCubeZero hp3 matX31 (matE 2 0) matX31_cube
    (by rw [pow_succ, sq, matE_mul_matE]; simp)
    (by simp only [matX31, add_mul, matE_mul_matE]; simp)
    (by simp only [matX31, mul_add, matE_mul_matE]; simp)
    (fun a b h => by
      have hB2 : (matE (p := p) 2 0) ^ 2 = 0 := by rw [sq, matE_mul_matE]; simp
      rw [matX31_sq, hB2, smul_zero, add_zero] at h
      have ha : a = 0 := by simpa [matX31, matE] using congrFun (congrFun h 1) 0
      subst ha
      have hb : b = 0 := by simpa [matX31, matE] using congrFun (congrFun h 2) 0
      exact ⟨rfl, hb⟩)

private lemma rep6_inv {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    invZ (rep6 hp3) = p ^ 2 ∧ invD1 (rep6 hp3) = p ^ 2 ∧ invD2 (rep6 hp3) = p ^ 1 ∧ invD3 (rep6 hp3) = 1 := by
  let A : Mat4 p := matX31
  let B : Mat4 p := matE 2 0
  have hA : mulAutToMat ((rep6 hp3).val (Multiplicative.ofAdd ![1, 0])) = 1 + A :=
    mulAutToMat_actionOfCubeZero_e1 _ _ _ _ _ _ _ _
  have hB : mulAutToMat ((rep6 hp3).val (Multiplicative.ofAdd ![0, 1])) = 1 + B :=
    mulAutToMat_actionOfCubeZero_e2 _ _ _ _ _ _ _ _
  have hBv : ∀ v : Vec4 p, B *ᵥ v = ![0, 0, v 0, 0] := fun v => by
    ext i; fin_cases i <;> simp [B, matE_mulVec]
  have hZ : invZ (rep6 hp3) = p ^ 2 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 2, v.1 3]
        invFun := fun u => ⟨![0, 0, u 0, u 1], by
          rw [matX31_mulVec, hBv]; constructor <;> (ext i; fin_cases i <;> rfl)⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          rw [matX31_mulVec] at hv
          have h0 : v 0 = 0 := congrFun hv.1 1
          have h1 : v 1 = 0 := congrFun hv.1 2
          ext i; fin_cases i <;> simp [h0, h1])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₁ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i = 0 ∨ i = 3)
  have hS1_eq : (⊤ : Submodule (ZMod p) (Vec4 p)).map A.mulVecLin ⊔
      (⊤ : Submodule (ZMod p) (Vec4 p)).map B.mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; rcases hi with rfl | rfl <;> simp [A, matX31_mulVec, hBv]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![v 1, v 2, 0, 0], ⟨![v 1, v 2, 0, 0], trivial, rfl⟩,
        B *ᵥ 0, ⟨0, trivial, rfl⟩, ?_⟩
      simp only [A, matX31_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 (Or.inl rfl), hv 3 (Or.inr rfl)]
  have hc1 : commStep (⊤ : Subgroup (V p ⋊[(rep6 hp3).val] H p)) = subOfSubmodule (rep6 hp3) S₁ := by
    rw [semidirect_comm1_eq (rep6 hp3) _ _ hA hB, hS1_eq]
  have hD1 : invD1 (rep6 hp3) = p ^ 2 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 1, v.1 2]
        invFun := fun u => ⟨![0, u 0, u 1, 0], fun i hi => by rcases hi with rfl | rfl <;> rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 0 (Or.inl rfl), hv 3 (Or.inr rfl)])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₂ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i ≠ 2)
  have hS2_eq : S₁.map A.mulVecLin ⊔ S₁.map B.mulVecLin = S₂ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
      intro i hi; fin_cases i <;> simp_all [A, matX31_mulVec, hw₁ 0 (Or.inl rfl), hw₂ 0 (Or.inl rfl)]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![0, v 2, 0, 0], ⟨![0, v 2, 0, 0], fun i hi => by rcases hi with rfl | rfl <;> rfl, rfl⟩,
        B *ᵥ 0, ⟨0, S₁.zero_mem, rfl⟩, ?_⟩
      simp only [A, matX31_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 3 (by decide)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V p ⋊[(rep6 hp3).val] H p))) =
      subOfSubmodule (rep6 hp3) S₂ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule (rep6 hp3) _ _ hA hB S₁
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [A, matX31_mulVec])
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [hBv])
    rw [hstep, hS2_eq]
  have hD2 : invD2 (rep6 hp3) = p ^ 1 := by
    rw [invD2, hc2, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 2]
        invFun := fun u => ⟨![0, 0, u 0, 0], fun i hi => by fin_cases i <;> simp_all⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 3 (by decide)])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  have hS3_eq : S₂.map A.mulVecLin ⊔ S₂.map B.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    rw [Submodule.mem_bot (ZMod p)]
    simp only [Matrix.mulVecLin_apply, A, matX31_mulVec, hBv]
    ext i; fin_cases i <;> simp [hw₁ 0 (by decide), hw₁ 1 (by decide), hw₂ 0 (by decide)]
  have hc3 : commStep (commStep (commStep (⊤ : Subgroup (V p ⋊[(rep6 hp3).val] H p)))) =
      subOfSubmodule (rep6 hp3) ⊥ := by
    rw [hc2]
    have hstep := semidirect_commStep_submodule (rep6 hp3) _ _ hA hB S₂
      (fun w hw i hi => by fin_cases i <;> simp_all [A, matX31_mulVec, hw 0 (by decide)])
      (fun w hw i hi => by fin_cases i <;> simp_all)
    rw [hstep, hS3_eq]
  have hD3 : invD3 (rep6 hp3) = 1 := by
    rw [invD3, hc3, card_subOfSubmodule, card_coordSub_0]
  exact ⟨hZ, hD1, hD2, hD3⟩

private noncomputable def rep7 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) : Action p :=
  actionOfCubeZero hp3 matX31 (matE 2 3) matX31_cube
    (by rw [pow_succ, sq, matE_mul_matE]; simp)
    (by simp only [matX31, add_mul, matE_mul_matE]; simp)
    (by simp only [matX31, mul_add, matE_mul_matE]; simp)
    (fun a b h => by
      have hB2 : (matE (p := p) 2 3) ^ 2 = 0 := by rw [sq, matE_mul_matE]; simp
      rw [matX31_sq, hB2, smul_zero, add_zero] at h
      exact ⟨by simpa [matX31, matE] using congrFun (congrFun h 1) 0,
        by simpa [matX31, matE] using congrFun (congrFun h 2) 3⟩)

private lemma rep7_inv {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    invZ (rep7 hp3) = p ^ 1 ∧ invD1 (rep7 hp3) = p ^ 2 ∧ invD2 (rep7 hp3) = p ^ 1 ∧ invD3 (rep7 hp3) = 1 := by
  let A : Mat4 p := matX31
  let B : Mat4 p := matE 2 3
  have hA : mulAutToMat ((rep7 hp3).val (Multiplicative.ofAdd ![1, 0])) = 1 + A :=
    mulAutToMat_actionOfCubeZero_e1 _ _ _ _ _ _ _ _
  have hB : mulAutToMat ((rep7 hp3).val (Multiplicative.ofAdd ![0, 1])) = 1 + B :=
    mulAutToMat_actionOfCubeZero_e2 _ _ _ _ _ _ _ _
  have hBv : ∀ v : Vec4 p, B *ᵥ v = ![0, 0, v 3, 0] := fun v => by
    ext i; fin_cases i <;> simp [B, matE_mulVec]
  have hZ : invZ (rep7 hp3) = p ^ 1 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 2]
        invFun := fun u => ⟨![0, 0, u 0, 0], by
          rw [matX31_mulVec, hBv]; constructor <;> (ext i; fin_cases i <;> rfl)⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          rw [matX31_mulVec, hBv] at hv
          have h0 : v 0 = 0 := congrFun hv.1 1
          have h1 : v 1 = 0 := congrFun hv.1 2
          have h3 : v 3 = 0 := congrFun hv.2 2
          ext i; fin_cases i <;> simp [h0, h1, h3])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  let S₁ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i = 0 ∨ i = 3)
  have hS1_eq : (⊤ : Submodule (ZMod p) (Vec4 p)).map A.mulVecLin ⊔
      (⊤ : Submodule (ZMod p) (Vec4 p)).map B.mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; rcases hi with rfl | rfl <;> simp [A, matX31_mulVec, hBv]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![v 1, v 2, 0, 0], ⟨![v 1, v 2, 0, 0], trivial, rfl⟩,
        B *ᵥ 0, ⟨0, trivial, rfl⟩, ?_⟩
      simp only [A, matX31_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 (Or.inl rfl), hv 3 (Or.inr rfl)]
  have hc1 : commStep (⊤ : Subgroup (V p ⋊[(rep7 hp3).val] H p)) = subOfSubmodule (rep7 hp3) S₁ := by
    rw [semidirect_comm1_eq (rep7 hp3) _ _ hA hB, hS1_eq]
  have hD1 : invD1 (rep7 hp3) = p ^ 2 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 1, v.1 2]
        invFun := fun u => ⟨![0, u 0, u 1, 0], fun i hi => by rcases hi with rfl | rfl <;> rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 0 (Or.inl rfl), hv 3 (Or.inr rfl)])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₂ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i ≠ 2)
  have hS2_eq : S₁.map A.mulVecLin ⊔ S₁.map B.mulVecLin = S₂ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
      intro i hi; fin_cases i <;> simp_all [A, matX31_mulVec, hw₁ 0 (Or.inl rfl), hw₂ 3 (Or.inr rfl)]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![0, v 2, 0, 0], ⟨![0, v 2, 0, 0], fun i hi => by rcases hi with rfl | rfl <;> rfl, rfl⟩,
        B *ᵥ 0, ⟨0, S₁.zero_mem, rfl⟩, ?_⟩
      simp only [A, matX31_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 3 (by decide)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V p ⋊[(rep7 hp3).val] H p))) =
      subOfSubmodule (rep7 hp3) S₂ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule (rep7 hp3) _ _ hA hB S₁
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [A, matX31_mulVec])
      (fun w _ i hi => by rcases hi with rfl | rfl <;> simp [hBv])
    rw [hstep, hS2_eq]
  have hD2 : invD2 (rep7 hp3) = p ^ 1 := by
    rw [invD2, hc2, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 2]
        invFun := fun u => ⟨![0, 0, u 0, 0], fun i hi => by fin_cases i <;> simp_all⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 3 (by decide)])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  have hS3_eq : S₂.map A.mulVecLin ⊔ S₂.map B.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    rw [Submodule.mem_bot (ZMod p)]
    simp only [Matrix.mulVecLin_apply, A, matX31_mulVec, hBv]
    ext i; fin_cases i <;> simp [hw₁ 0 (by decide), hw₁ 1 (by decide), hw₂ 3 (by decide)]
  have hc3 : commStep (commStep (commStep (⊤ : Subgroup (V p ⋊[(rep7 hp3).val] H p)))) =
      subOfSubmodule (rep7 hp3) ⊥ := by
    rw [hc2]
    have hstep := semidirect_commStep_submodule (rep7 hp3) _ _ hA hB S₂
      (fun w hw i hi => by fin_cases i <;> simp_all [A, matX31_mulVec, hw 0 (by decide)])
      (fun w hw i hi => by fin_cases i <;> simp_all)
    rw [hstep, hS3_eq]
  have hD3 : invD3 (rep7 hp3) = 1 := by
    rw [invD3, hc3, card_subOfSubmodule, card_coordSub_0]
  exact ⟨hZ, hD1, hD2, hD3⟩

private noncomputable def rep8 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) : Action p :=
  actionOfCubeZero hp3 matX31 (matE 3 0) matX31_cube
    (by rw [pow_succ, sq, matE_mul_matE]; simp)
    (by simp only [matX31, add_mul, matE_mul_matE]; simp)
    (by simp only [matX31, mul_add, matE_mul_matE]; simp)
    (fun a b h => by
      have hB2 : (matE (p := p) 3 0) ^ 2 = 0 := by rw [sq, matE_mul_matE]; simp
      rw [matX31_sq, hB2, smul_zero, add_zero] at h
      exact ⟨by simpa [matX31, matE] using congrFun (congrFun h 1) 0,
        by simpa [matX31, matE] using congrFun (congrFun h 3) 0⟩)

private lemma rep8_inv {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    invZ (rep8 hp3) = p ^ 2 ∧ invD1 (rep8 hp3) = p ^ 3 ∧ invD2 (rep8 hp3) = p ^ 1 ∧ invD3 (rep8 hp3) = 1 := by
  let A : Mat4 p := matX31
  let B : Mat4 p := matE 3 0
  have hA : mulAutToMat ((rep8 hp3).val (Multiplicative.ofAdd ![1, 0])) = 1 + A :=
    mulAutToMat_actionOfCubeZero_e1 _ _ _ _ _ _ _ _
  have hB : mulAutToMat ((rep8 hp3).val (Multiplicative.ofAdd ![0, 1])) = 1 + B :=
    mulAutToMat_actionOfCubeZero_e2 _ _ _ _ _ _ _ _
  have hBv : ∀ v : Vec4 p, B *ᵥ v = ![0, 0, 0, v 0] := fun v => by
    ext i; fin_cases i <;> simp [B, matE_mulVec]
  have hZ : invZ (rep8 hp3) = p ^ 2 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 2, v.1 3]
        invFun := fun u => ⟨![0, 0, u 0, u 1], by
          rw [matX31_mulVec, hBv]; constructor <;> (ext i; fin_cases i <;> rfl)⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          rw [matX31_mulVec] at hv
          have h0 : v 0 = 0 := congrFun hv.1 1
          have h1 : v 1 = 0 := congrFun hv.1 2
          ext i; fin_cases i <;> simp [h0, h1])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₁ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i = 0)
  have hS1_eq : (⊤ : Submodule (ZMod p) (Vec4 p)).map A.mulVecLin ⊔
      (⊤ : Submodule (ZMod p) (Vec4 p)).map B.mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; subst hi; simp [A, matX31_mulVec, hBv]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![v 1, v 2, 0, 0], ⟨![v 1, v 2, 0, 0], trivial, rfl⟩,
        B *ᵥ ![v 3, 0, 0, 0], ⟨![v 3, 0, 0, 0], trivial, rfl⟩, ?_⟩
      simp only [A, matX31_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 rfl]
  have hc1 : commStep (⊤ : Subgroup (V p ⋊[(rep8 hp3).val] H p)) = subOfSubmodule (rep8 hp3) S₁ := by
    rw [semidirect_comm1_eq (rep8 hp3) _ _ hA hB, hS1_eq]
  have hD1 : invD1 (rep8 hp3) = p ^ 3 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 1, v.1 2, v.1 3]
        invFun := fun u => ⟨![0, u 0, u 1, u 2], fun i hi => by subst hi; rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by ext i; fin_cases i <;> simp [hv 0 rfl])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₂ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i ≠ 2)
  have hS2_eq : S₁.map A.mulVecLin ⊔ S₁.map B.mulVecLin = S₂ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
      intro i hi; fin_cases i <;> simp_all [A, matX31_mulVec, hw₁ 0 rfl, hw₂ 0 rfl]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![0, v 2, 0, 0], ⟨![0, v 2, 0, 0], fun i hi => by subst hi; rfl, rfl⟩,
        B *ᵥ 0, ⟨0, S₁.zero_mem, rfl⟩, ?_⟩
      simp only [A, matX31_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 3 (by decide)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V p ⋊[(rep8 hp3).val] H p))) =
      subOfSubmodule (rep8 hp3) S₂ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule (rep8 hp3) _ _ hA hB S₁
      (fun w _ i hi => by subst hi; simp [A, matX31_mulVec])
      (fun w _ i hi => by subst hi; simp [hBv])
    rw [hstep, hS2_eq]
  have hD2 : invD2 (rep8 hp3) = p ^ 1 := by
    rw [invD2, hc2, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 2]
        invFun := fun u => ⟨![0, 0, u 0, 0], fun i hi => by fin_cases i <;> simp_all⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 3 (by decide)])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  have hS3_eq : S₂.map A.mulVecLin ⊔ S₂.map B.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    rw [Submodule.mem_bot (ZMod p)]
    simp only [Matrix.mulVecLin_apply, A, matX31_mulVec, hBv]
    ext i; fin_cases i <;> simp [hw₁ 0 (by decide), hw₁ 1 (by decide), hw₂ 0 (by decide)]
  have hc3 : commStep (commStep (commStep (⊤ : Subgroup (V p ⋊[(rep8 hp3).val] H p)))) =
      subOfSubmodule (rep8 hp3) ⊥ := by
    rw [hc2]
    have hstep := semidirect_commStep_submodule (rep8 hp3) _ _ hA hB S₂
      (fun w hw i hi => by fin_cases i <;> simp_all [A, matX31_mulVec, hw 0 (by decide)])
      (fun w hw i hi => by fin_cases i <;> simp_all [hw 0 (by decide)])
    rw [hstep, hS3_eq]
  have hD3 : invD3 (rep8 hp3) = 1 := by
    rw [invD3, hc3, card_subOfSubmodule, card_coordSub_0]
  exact ⟨hZ, hD1, hD2, hD3⟩

private noncomputable def rep910 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (c : ZMod p) : Action p :=
  actionOfCubeZero hp3 matX31 (c • matE 2 3 + matE 3 0) matX31_cube
    (by
      have hsq : (c • matE (p := p) 2 3 + matE 3 0) ^ 2 = c • matE 2 0 := by
        rw [sq]; simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, matE_mul_matE]; simp
      rw [pow_succ, hsq]; simp only [mul_add, Matrix.smul_mul, Matrix.mul_smul, matE_mul_matE]; simp)
    (by simp only [matX31, add_mul, mul_add, Matrix.mul_smul, matE_mul_matE]; simp)
    (by simp only [matX31, add_mul, mul_add, Matrix.smul_mul, matE_mul_matE]; simp)
    (fun a b h => by
      have hB2 : (c • matE (p := p) 2 3 + matE 3 0) ^ 2 = c • matE 2 0 := by
        rw [sq]; simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, matE_mul_matE]; simp
      rw [matX31_sq, hB2] at h
      exact ⟨by simpa [matX31, matE] using congrFun (congrFun h 1) 0,
        by simpa [matX31, matE] using congrFun (congrFun h 3) 0⟩)

private lemma rep910_inv {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {c : ZMod p} (hc0 : c ≠ 0) :
    invZ (rep910 hp3 c) = p ^ 1 ∧ invD1 (rep910 hp3 c) = p ^ 3 ∧
      invD2 (rep910 hp3 c) = p ^ 1 ∧ invD3 (rep910 hp3 c) = 1 ∧
      (¬ IsSquare (-c) → invAd2 (rep910 hp3 c) = p ^ 4) ∧
      (IsSquare (-c) → p ^ 4 < invAd2 (rep910 hp3 c)) := by
  let A : Mat4 p := matX31
  let B : Mat4 p := c • matE 2 3 + matE 3 0
  have hA : mulAutToMat ((rep910 hp3 c).val (Multiplicative.ofAdd ![1, 0])) = 1 + A :=
    mulAutToMat_actionOfCubeZero_e1 _ _ _ _ _ _ _ _
  have hB : mulAutToMat ((rep910 hp3 c).val (Multiplicative.ofAdd ![0, 1])) = 1 + B :=
    mulAutToMat_actionOfCubeZero_e2 _ _ _ _ _ _ _ _
  have hBv : ∀ v : Vec4 p, B *ᵥ v = ![0, 0, c * v 3, v 0] := fun v => by
    ext i; fin_cases i <;> simp [B, Matrix.add_mulVec, Matrix.smul_mulVec, matE_mulVec]
  have hZ : invZ (rep910 hp3 c) = p ^ 1 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 2]
        invFun := fun u => ⟨![0, 0, u 0, 0], by
          rw [matX31_mulVec, hBv]; constructor <;> (ext i; fin_cases i <;> simp)⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          rw [matX31_mulVec, hBv] at hv
          have h0 : v 0 = 0 := congrFun hv.1 1
          have h1 : v 1 = 0 := congrFun hv.1 2
          have h3 : v 3 = 0 := (mul_eq_zero.mp (congrFun hv.2 2)).resolve_left hc0
          ext i; fin_cases i <;> simp [h0, h1, h3])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  let S₁ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i = 0)
  have hS1_eq : (⊤ : Submodule (ZMod p) (Vec4 p)).map A.mulVecLin ⊔
      (⊤ : Submodule (ZMod p) (Vec4 p)).map B.mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; subst hi; simp [A, matX31_mulVec, hBv]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![v 1, v 2, 0, 0], ⟨![v 1, v 2, 0, 0], trivial, rfl⟩,
        B *ᵥ ![v 3, 0, 0, 0], ⟨![v 3, 0, 0, 0], trivial, rfl⟩, ?_⟩
      simp only [A, matX31_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 rfl]
  have hc1 : commStep (⊤ : Subgroup (V p ⋊[(rep910 hp3 c).val] H p)) = subOfSubmodule (rep910 hp3 c) S₁ := by
    rw [semidirect_comm1_eq (rep910 hp3 c) _ _ hA hB, hS1_eq]
  have hD1 : invD1 (rep910 hp3 c) = p ^ 3 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 1, v.1 2, v.1 3]
        invFun := fun u => ⟨![0, u 0, u 1, u 2], fun i hi => by subst hi; rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by ext i; fin_cases i <;> simp [hv 0 rfl])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₂ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i ≠ 2)
  have hS2_eq : S₁.map A.mulVecLin ⊔ S₁.map B.mulVecLin = S₂ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
      intro i hi; fin_cases i <;> simp_all [A, matX31_mulVec, hw₁ 0 rfl, hw₂ 0 rfl]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![0, v 2, 0, 0], ⟨![0, v 2, 0, 0], fun i hi => by subst hi; rfl, rfl⟩,
        B *ᵥ 0, ⟨0, S₁.zero_mem, rfl⟩, ?_⟩
      simp only [A, matX31_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 3 (by decide)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V p ⋊[(rep910 hp3 c).val] H p))) =
      subOfSubmodule (rep910 hp3 c) S₂ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule (rep910 hp3 c) _ _ hA hB S₁
      (fun w _ i hi => by subst hi; simp [A, matX31_mulVec])
      (fun w _ i hi => by subst hi; simp [hBv])
    rw [hstep, hS2_eq]
  have hD2 : invD2 (rep910 hp3 c) = p ^ 1 := by
    rw [invD2, hc2, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 2]
        invFun := fun u => ⟨![0, 0, u 0, 0], fun i hi => by fin_cases i <;> simp_all⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 3 (by decide)])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  have hS3_eq : S₂.map A.mulVecLin ⊔ S₂.map B.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    rw [Submodule.mem_bot (ZMod p)]
    simp only [Matrix.mulVecLin_apply, A, matX31_mulVec, hBv]
    ext i; fin_cases i <;> simp [hw₁ 0 (by decide), hw₁ 1 (by decide), hw₂ 0 (by decide), hw₂ 3 (by decide)]
  have hc3 : commStep (commStep (commStep (⊤ : Subgroup (V p ⋊[(rep910 hp3 c).val] H p)))) =
      subOfSubmodule (rep910 hp3 c) ⊥ := by
    rw [hc2]
    have hstep := semidirect_commStep_submodule (rep910 hp3 c) _ _ hA hB S₂
      (fun w hw i hi => by fin_cases i <;> simp_all [A, matX31_mulVec, hw 0 (by decide)])
      (fun w hw i hi => by fin_cases i <;> simp_all [hw 0 (by decide)])
    rw [hstep, hS3_eq]
  have hD3 : invD3 (rep910 hp3 c) = 1 := by
    rw [invD3, hc3, card_subOfSubmodule, card_coordSub_0]
  have hsub : ∀ (a b : ZMod p),
      mulAutToMat ((rep910 hp3 c).val (Multiplicative.ofAdd ![a, b])) - 1 =
        a • A + ((a.val.choose 2 : ℕ) : ZMod p) • matE 2 0 +
          b • B + ((b.val.choose 2 : ℕ) : ZMod p) • (c • matE 2 0) := fun a b => by
    have hB2 : B ^ 2 = c • matE 2 0 := by
      rw [sq]; simp only [B, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, matE_mul_matE]; simp
    unfold rep910
    rw [mulAutToMat_actionOfCubeZero_apply, matX31_sq]
    change _ = a • matX31 + ((a.val.choose 2 : ℕ) : ZMod p) • matE 2 0 +
      b • B + ((b.val.choose 2 : ℕ) : ZMod p) • (c • matE 2 0)
    rw [← hB2]
  have hsub_sq : ∀ (a b : ZMod p),
      (mulAutToMat ((rep910 hp3 c).val (Multiplicative.ofAdd ![a, b])) - 1) *
        (mulAutToMat ((rep910 hp3 c).val (Multiplicative.ofAdd ![a, b])) - 1) =
        (a * a + c * (b * b)) • matE 2 0 := fun a b => by
    rw [hsub]
    simp only [A, B, matX31, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, matE_mul_matE]
    ext i j
    match i, j with
    | 2, 0 => simp [matE]; ring
    | 0, _ | 1, _ | 3, _ | 2, 1 | 2, 2 | 2, 3 => simp [matE]
  have had2_iff : ∀ (v : Vec4 p) (a b : ZMod p),
      (∀ x : V p ⋊[(rep910 hp3 c).val] H p,
        (⟨Multiplicative.ofAdd v, Multiplicative.ofAdd ![a, b]⟩ : V p ⋊[(rep910 hp3 c).val] H p) *
          (⟨Multiplicative.ofAdd v, Multiplicative.ofAdd ![a, b]⟩ * x *
            (⟨Multiplicative.ofAdd v, Multiplicative.ofAdd ![a, b]⟩)⁻¹ * x⁻¹) =
          (⟨Multiplicative.ofAdd v, Multiplicative.ofAdd ![a, b]⟩ * x *
            (⟨Multiplicative.ofAdd v, Multiplicative.ofAdd ![a, b]⟩)⁻¹ * x⁻¹) *
            ⟨Multiplicative.ofAdd v, Multiplicative.ofAdd ![a, b]⟩) ↔
      ∀ (w : Vec4 p) (y : H p),
        (mulAutToMat ((rep910 hp3 c).val (Multiplicative.ofAdd ![a, b])) - 1) *ᵥ
          ((mulAutToMat ((rep910 hp3 c).val (Multiplicative.ofAdd ![a, b])) - 1) *ᵥ w -
            (mulAutToMat ((rep910 hp3 c).val y) - 1) *ᵥ v) = 0 := by
    intro v a b
    constructor
    · intro h w y
      have hx := h ⟨Multiplicative.ofAdd w, y⟩
      rw [semidirect_comm_eq] at hx
      have hc := (semidirect_commute_iff _ _ _ _ _).mp hx
      simpa [mulAutToMat_one] using hc
    · intro h ⟨w, y⟩
      have hw : (⟨w, y⟩ : V p ⋊[(rep910 hp3 c).val] H p) =
          ⟨Multiplicative.ofAdd (Multiplicative.toAdd w), y⟩ := SemidirectProduct.ext (by simp) rfl
      rw [hw, semidirect_comm_eq]
      exact (semidirect_commute_iff _ _ _ _ _).mpr (by simpa [mulAutToMat_one] using h (Multiplicative.toAdd w) y)
  have hAd2_nsq : ¬ IsSquare (-c) → invAd2 (rep910 hp3 c) = p ^ 4 := by
    intro hnsq
    unfold invAd2
    refine card_subtype_eq_pow
      { toFun := fun g => Multiplicative.toAdd g.1.left
        invFun := fun v => ⟨⟨Multiplicative.ofAdd v, 1⟩, by
          have h1 : (1 : H p) = Multiplicative.ofAdd ![0, 0] := by
            apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp
          rw [h1, had2_iff]
          intro w y
          rw [← h1, map_one, mulAutToMat_one, sub_self, Matrix.zero_mulVec]⟩
        left_inv := fun ⟨⟨v, y⟩, hg⟩ => Subtype.ext (by
          let a := Multiplicative.toAdd y 0
          let b := Multiplicative.toAdd y 1
          have hy_eq : y = Multiplicative.ofAdd ![a, b] := by
            apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
          have hv_eq : (⟨v, y⟩ : V p ⋊[(rep910 hp3 c).val] H p) =
              ⟨Multiplicative.ofAdd (Multiplicative.toAdd v), Multiplicative.ofAdd ![a, b]⟩ :=
            SemidirectProduct.ext (by simp) hy_eq
          rw [hv_eq] at hg
          have hcond := (had2_iff (Multiplicative.toAdd v) a b).mp hg ![1, 0, 0, 0] 1
          rw [map_one, mulAutToMat_one, sub_self, Matrix.zero_mulVec, sub_zero, Matrix.mulVec_mulVec,
            hsub_sq] at hcond
          have hq : a * a + c * (b * b) = 0 := by
            simpa [Matrix.smul_mulVec, matE_mulVec] using congrFun hcond 2
          have hb0 : b = 0 := by
            by_contra hb
            apply hnsq
            refine ⟨a * b⁻¹, ?_⟩
            field_simp [hb]
            linear_combination -hq
          have ha0 : a = 0 := by
            rw [hb0] at hq; simp at hq; exact hq
          apply SemidirectProduct.ext
          · simp
          · show (1 : H p) = y
            rw [hy_eq, ha0, hb0]; apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp)
        right_inv := fun v => by simp }
  have hAd2_sq : IsSquare (-c) → p ^ 4 < invAd2 (rep910 hp3 c) := by
    rintro ⟨t, ht⟩
    unfold invAd2
    have hnone_mem : ∀ x : V p ⋊[(rep910 hp3 c).val] H p,
        (⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd ![t, 1]⟩ : V p ⋊[(rep910 hp3 c).val] H p) *
          (⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd ![t, 1]⟩ * x *
            (⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd ![t, 1]⟩)⁻¹ * x⁻¹) =
          (⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd ![t, 1]⟩ * x *
            (⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd ![t, 1]⟩)⁻¹ * x⁻¹) *
            ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd ![t, 1]⟩ := by
      rw [had2_iff]
      intro w y
      rw [Matrix.mulVec_zero, sub_zero, Matrix.mulVec_mulVec, hsub_sq]
      have h0 : t * t + c * (1 * 1) = 0 := by linear_combination -ht
      rw [h0, zero_smul, Matrix.zero_mulVec]
    have hsome_mem : ∀ (u : Vec4 p) (x : V p ⋊[(rep910 hp3 c).val] H p),
        (⟨Multiplicative.ofAdd u, 1⟩ : V p ⋊[(rep910 hp3 c).val] H p) *
          (⟨Multiplicative.ofAdd u, 1⟩ * x * (⟨Multiplicative.ofAdd u, 1⟩)⁻¹ * x⁻¹) =
          (⟨Multiplicative.ofAdd u, 1⟩ * x * (⟨Multiplicative.ofAdd u, 1⟩)⁻¹ * x⁻¹) *
            ⟨Multiplicative.ofAdd u, 1⟩ := by
      intro u
      have h1 : (1 : H p) = Multiplicative.ofAdd ![0, 0] := by
        apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp
      rw [h1, had2_iff]
      intro w y
      rw [← h1, map_one, mulAutToMat_one, sub_self, Matrix.zero_mulVec]
    have hfin_G : Finite (V p ⋊[(rep910 hp3 c).val] H p) :=
      Finite.of_equiv _ (semidirect_equiv_vec_ab (rep910 hp3 c)).symm
    have hfin_ad2 : Finite { g : V p ⋊[(rep910 hp3 c).val] H p //
        ∀ x : V p ⋊[(rep910 hp3 c).val] H p, g * (g * x * g⁻¹ * x⁻¹) = (g * x * g⁻¹ * x⁻¹) * g } :=
      @Subtype.finite _ hfin_G _
    refine @card_gt_pow_of_option_inj p _ _ hfin_ad2 4
      (fun o => match o with
        | some u => ⟨⟨Multiplicative.ofAdd u, 1⟩, hsome_mem u⟩
        | none => ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd ![t, 1]⟩, hnone_mem⟩)
      (fun o₁ o₂ h => by
        have h' := congrArg Subtype.val h
        cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some u =>
            have hr := congrArg (fun z : V p ⋊[(rep910 hp3 c).val] H p => Multiplicative.toAdd z.right 1) h'
            simp at hr
        | some u₁ =>
          cases o₂ with
          | none =>
            have hr := congrArg (fun z : V p ⋊[(rep910 hp3 c).val] H p => Multiplicative.toAdd z.right 1) h'
            simp at hr
          | some u₂ =>
            congr 1
            have hl := congrArg (fun z : V p ⋊[(rep910 hp3 c).val] H p => Multiplicative.toAdd z.left) h'
            simpa using hl)
  exact ⟨hZ, hD1, hD2, hD3, hAd2_nsq, hAd2_sq⟩

/-! ### Representatives 11–12 for Primes `p ≥ 5` -/

private def matJ4 {p : ℕ} : Mat4 p := matE 1 0 + matE 2 1 + matE 3 2

private lemma matJ4_sq {p : ℕ} : (matJ4 (p := p)) ^ 2 = matE 2 0 + matE 3 1 := by
  rw [matJ4, sq]; simp only [add_mul, mul_add, matE_mul_matE]; simp

private lemma matJ4_cube {p : ℕ} : (matJ4 (p := p)) ^ 3 = matE 3 0 := by
  rw [pow_succ, matJ4_sq, matJ4]; simp only [add_mul, mul_add, matE_mul_matE]; simp

private lemma matJ4_pow4 {p : ℕ} : (matJ4 (p := p)) ^ 4 = 0 := by
  rw [pow_succ, matJ4_cube, matJ4]; simp only [mul_add, matE_mul_matE]; simp

private lemma matJ4_mulVec {p : ℕ} (v : Vec4 p) : matJ4 *ᵥ v = ![0, v 0, v 1, v 2] := by
  ext i; fin_cases i <;> simp [matJ4, Matrix.add_mulVec, matE_mulVec]

private noncomputable def rep11 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : Action p :=
  actionOfNilp matJ4 (matJ4 ^ 2)
    (by rw [← pow_succ, ← pow_succ'])
    (pow_eq_zero_of_le matJ4_pow4 (by omega))
    (pow_eq_zero_of_le (by rw [← pow_mul]; exact matJ4_pow4) (Fact.out : p.Prime).two_le)
    (fun a b h => by
      have hB2 : ((matJ4 (p := p)) ^ 2) ^ 2 = 0 := by rw [← pow_mul]; exact matJ4_pow4
      rw [one_add_pow_of_pow4_zero matJ4_pow4, one_add_pow_of_sq_zero hB2, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val] at h
      have hJ4_12 : (matJ4 (p := p)) * matJ4 ^ 2 = matJ4 ^ 3 := by rw [← pow_succ']
      have hJ4_22 : (matJ4 (p := p)) ^ 2 * matJ4 ^ 2 = 0 := by rw [← sq]; exact hB2
      have hJ4_32 : (matJ4 (p := p)) ^ 3 * matJ4 ^ 2 = 0 := by
        rw [← pow_add, show 3 + 2 = 4 + 1 by rfl, pow_succ, matJ4_pow4, zero_mul]
      have hmul : (1 + a • matJ4 (p := p) + ((a.val.choose 2 : ℕ) : ZMod p) • matJ4 ^ 2 +
            ((a.val.choose 3 : ℕ) : ZMod p) • matJ4 ^ 3) * (1 + b • matJ4 ^ 2) =
          1 + (a • matJ4 + (((a.val.choose 2 : ℕ) : ZMod p) + b) • matJ4 ^ 2 +
            (((a.val.choose 3 : ℕ) : ZMod p) + a * b) • matJ4 ^ 3) := by
        simp only [mul_add, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
          hJ4_12, hJ4_22, hJ4_32, smul_zero, add_zero, smul_smul, add_smul]
        rw [mul_comm b a]
        abel
      rw [hmul, add_eq_left, matJ4_sq, matJ4_cube] at h
      have ha : a = 0 := by
        simpa [matJ4, matE] using congrFun (congrFun h 1) 0
      subst ha
      have hb : b = 0 := by
        simpa [matJ4, matE] using congrFun (congrFun h 2) 0
      exact ⟨rfl, hb⟩)

private lemma rep11_inv {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    invZ (rep11 hp5) = p ^ 1 ∧ invD1 (rep11 hp5) = p ^ 3 ∧
      invD2 (rep11 hp5) = p ^ 2 ∧ invD3 (rep11 hp5) = p ^ 1 ∧
      invC5 (rep11 hp5) = p ^ 2 := by
  let A : Mat4 p := matJ4
  let B : Mat4 p := matJ4 ^ 2
  have hA : mulAutToMat ((rep11 hp5).val (Multiplicative.ofAdd ![1, 0])) = 1 + A :=
    mulAutToMat_actionOfNilp_e1 _ _ _ _ _ _
  have hB : mulAutToMat ((rep11 hp5).val (Multiplicative.ofAdd ![0, 1])) = 1 + B :=
    mulAutToMat_actionOfNilp_e2 _ _ _ _ _ _
  have hBv : ∀ v : Vec4 p, B *ᵥ v = ![0, 0, v 0, v 1] := fun v => by
    ext i; fin_cases i <;> simp [B, matJ4_sq, Matrix.add_mulVec, matE_mulVec]
  have hZ : invZ (rep11 hp5) = p ^ 1 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 3]
        invFun := fun u => ⟨![0, 0, 0, u 0], by
          rw [matJ4_mulVec, hBv]; constructor <;> (ext i; fin_cases i <;> rfl)⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          rw [matJ4_mulVec] at hv
          have h0 : v 0 = 0 := congrFun hv.1 1
          have h1 : v 1 = 0 := congrFun hv.1 2
          have h2 : v 2 = 0 := congrFun hv.1 3
          ext i; fin_cases i <;> simp [h0, h1, h2])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  let S₁ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i = 0)
  have hS1_eq : (⊤ : Submodule (ZMod p) (Vec4 p)).map A.mulVecLin ⊔
      (⊤ : Submodule (ZMod p) (Vec4 p)).map B.mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; subst hi; simp [A, matJ4_mulVec, hBv]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![v 1, v 2, v 3, 0], ⟨![v 1, v 2, v 3, 0], trivial, rfl⟩,
        B *ᵥ 0, ⟨0, trivial, rfl⟩, ?_⟩
      simp only [A, matJ4_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 rfl]
  have hc1 : commStep (⊤ : Subgroup (V p ⋊[(rep11 hp5).val] H p)) = subOfSubmodule (rep11 hp5) S₁ := by
    rw [semidirect_comm1_eq (rep11 hp5) _ _ hA hB, hS1_eq]
  have hD1 : invD1 (rep11 hp5) = p ^ 3 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 1, v.1 2, v.1 3]
        invFun := fun u => ⟨![0, u 0, u 1, u 2], fun i hi => by subst hi; rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by ext i; fin_cases i <;> simp [hv 0 rfl])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₂ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i = 0 ∨ i = 1)
  have hS2_eq : S₁.map A.mulVecLin ⊔ S₁.map B.mulVecLin = S₂ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
      intro i hi; rcases hi with rfl | rfl <;> simp [A, matJ4_mulVec, hBv, hw₁ 0 rfl, hw₂ 0 rfl]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![0, v 2, v 3, 0], ⟨![0, v 2, v 3, 0], fun i hi => by subst hi; rfl, rfl⟩,
        B *ᵥ 0, ⟨0, S₁.zero_mem, rfl⟩, ?_⟩
      simp only [A, matJ4_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 (Or.inl rfl), hv 1 (Or.inr rfl)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V p ⋊[(rep11 hp5).val] H p))) =
      subOfSubmodule (rep11 hp5) S₂ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule (rep11 hp5) _ _ hA hB S₁
      (fun w _ i hi => by subst hi; simp [A, matJ4_mulVec])
      (fun w _ i hi => by subst hi; simp [hBv])
    rw [hstep, hS2_eq]
  have hD2 : invD2 (rep11 hp5) = p ^ 2 := by
    rw [invD2, hc2, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 2, v.1 3]
        invFun := fun u => ⟨![0, 0, u 0, u 1], fun i hi => by rcases hi with rfl | rfl <;> rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 0 (Or.inl rfl), hv 1 (Or.inr rfl)])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₃ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i ≠ 3)
  have hS3_eq : S₂.map A.mulVecLin ⊔ S₂.map B.mulVecLin = S₃ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
      intro i hi; fin_cases i <;>
        simp_all [A, matJ4_mulVec, hw₁ 0 (Or.inl rfl), hw₁ 1 (Or.inr rfl), hw₂ 0 (Or.inl rfl)]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![0, 0, v 3, 0], ⟨![0, 0, v 3, 0], fun i hi => by rcases hi with rfl | rfl <;> rfl, rfl⟩,
        B *ᵥ 0, ⟨0, S₂.zero_mem, rfl⟩, ?_⟩
      simp only [A, matJ4_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide)]
  have hc3 : commStep (commStep (commStep (⊤ : Subgroup (V p ⋊[(rep11 hp5).val] H p)))) =
      subOfSubmodule (rep11 hp5) S₃ := by
    rw [hc2]
    have hstep := semidirect_commStep_submodule (rep11 hp5) _ _ hA hB S₂
      (fun w hw i hi => by rcases hi with rfl | rfl <;> simp [A, matJ4_mulVec, hw 0 (Or.inl rfl)])
      (fun w hw i hi => by rcases hi with rfl | rfl <;> simp [hBv])
    rw [hstep, hS3_eq]
  have hD3 : invD3 (rep11 hp5) = p ^ 1 := by
    rw [invD3, hc3, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 3]
        invFun := fun u => ⟨![0, 0, 0, u 0], fun i hi => by fin_cases i <;> simp_all⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide)])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  have hC5 : invC5 (rep11 hp5) = p ^ 2 := by
    rw [invC5_eq_ab]
    have hsub_mv : ∀ (a b : ZMod p) (w : Vec4 p),
        (mulAutToMat ((rep11 hp5).val (Multiplicative.ofAdd ![a, b])) - 1) *ᵥ w =
          ![0, a * w 0, a * w 1 + (((a.val.choose 2 : ℕ) : ZMod p) + b) * w 0,
            a * w 2 + (((a.val.choose 2 : ℕ) : ZMod p) + b) * w 1 +
              (((a.val.choose 3 : ℕ) : ZMod p) + a * b) * w 0] := by
      intro a b w
      have hB2 : ((matJ4 (p := p)) ^ 2) ^ 2 = 0 := by rw [← pow_mul]; exact matJ4_pow4
      have hJ4_12 : (matJ4 (p := p)) * matJ4 ^ 2 = matJ4 ^ 3 := by rw [← pow_succ']
      have hJ4_22 : (matJ4 (p := p)) ^ 2 * matJ4 ^ 2 = 0 := by rw [← sq]; exact hB2
      have hJ4_32 : (matJ4 (p := p)) ^ 3 * matJ4 ^ 2 = 0 := by
        rw [← pow_add, show 3 + 2 = 4 + 1 by rfl, pow_succ, matJ4_pow4, zero_mul]
      have hM : mulAutToMat ((rep11 hp5).val (Multiplicative.ofAdd ![a, b])) - 1 =
          a • matJ4 + (((a.val.choose 2 : ℕ) : ZMod p) + b) • matJ4 ^ 2 +
            (((a.val.choose 3 : ℕ) : ZMod p) + a * b) • matJ4 ^ 3 := by
        unfold rep11
        rw [mulAutToMat_actionOfNilp_apply, one_add_pow_of_pow4_zero matJ4_pow4,
          one_add_pow_of_sq_zero hB2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        have hmul : (1 + a • matJ4 (p := p) + ((a.val.choose 2 : ℕ) : ZMod p) • matJ4 ^ 2 +
              ((a.val.choose 3 : ℕ) : ZMod p) • matJ4 ^ 3) * (1 + b • matJ4 ^ 2) =
            1 + (a • matJ4 + (((a.val.choose 2 : ℕ) : ZMod p) + b) • matJ4 ^ 2 +
              (((a.val.choose 3 : ℕ) : ZMod p) + a * b) • matJ4 ^ 3) := by
          simp only [mul_add, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
            hJ4_12, hJ4_22, hJ4_32, smul_zero, add_zero, smul_smul, add_smul]
          rw [mul_comm b a]
          abel
        rw [hmul, add_sub_cancel_left]
      have hJ2v : (matJ4 (p := p) ^ 2) *ᵥ w = ![0, 0, w 0, w 1] := by
        rw [matJ4_sq]; ext i; fin_cases i <;> simp [Matrix.add_mulVec, matE_mulVec]
      have hJ3v : (matJ4 (p := p) ^ 3) *ᵥ w = ![0, 0, 0, w 0] := by
        rw [matJ4_cube]; ext i; fin_cases i <;> simp [matE_mulVec]
      rw [hM, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, matJ4_mulVec, hJ2v, hJ3v]
      ext i
      match i with
      | 0 => simp [Pi.add_apply, smul_eq_mul]
      | 1 => simp [Pi.add_apply, smul_eq_mul]
      | 2 => simp [Pi.add_apply, smul_eq_mul]
      | 3 => simp [Pi.add_apply, smul_eq_mul]
    have hiff : ∀ y : Vec4 p × (ZMod p × ZMod p),
        (p ^ 5 ≤ Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
          (mulAutToMat ((rep11 hp5).val (Multiplicative.ofAdd ![y.2.1, y.2.2])) - 1) *ᵥ x.1 =
            (mulAutToMat ((rep11 hp5).val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ y.1 }) ↔
        y.2.1 = 0 ∧ y.2.2 = 0 ∧ y.1 0 = 0 ∧ y.1 1 = 0 := by
      rintro ⟨v, a, b⟩
      dsimp only
      constructor
      · intro hge
        have hp_lt4 : p ^ 4 < p ^ 5 := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
        have hp_lt3 : p ^ 3 < p ^ 5 := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
        by_contra hne
        by_cases ha : a ≠ 0
        · have hle : Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
              (mulAutToMat ((rep11 hp5).val (Multiplicative.ofAdd ![a, b])) - 1) *ᵥ x.1 =
                (mulAutToMat ((rep11 hp5).val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ v } ≤ p ^ 3 := by
            refine card_le_pow_of_inj 3 (fun x => ![x.1.1 3, x.1.2.1, x.1.2.2]) ?_
            rintro ⟨⟨w₁, r₁, s₁⟩, heq1⟩ ⟨⟨w₂, r₂, s₂⟩, heq2⟩ h
            dsimp only at h heq1 heq2
            have h3 : w₁ 3 = w₂ 3 := congrFun h 0
            have hr : r₁ = r₂ := congrFun h 1
            have hs : s₁ = s₂ := congrFun h 2
            rw [hsub_mv, hsub_mv] at heq1 heq2
            rw [hr, hs] at heq1
            have heq : (![0, a * w₁ 0, a * w₁ 1 + (((a.val.choose 2 : ℕ) : ZMod p) + b) * w₁ 0,
                  a * w₁ 2 + (((a.val.choose 2 : ℕ) : ZMod p) + b) * w₁ 1 +
                    (((a.val.choose 3 : ℕ) : ZMod p) + a * b) * w₁ 0] : Vec4 p) =
                ![0, a * w₂ 0, a * w₂ 1 + (((a.val.choose 2 : ℕ) : ZMod p) + b) * w₂ 0,
                  a * w₂ 2 + (((a.val.choose 2 : ℕ) : ZMod p) + b) * w₂ 1 +
                    (((a.val.choose 3 : ℕ) : ZMod p) + a * b) * w₂ 0] := heq1.trans heq2.symm
            have h0 : w₁ 0 = w₂ 0 := mul_left_cancel₀ ha (congrFun heq 1)
            have h1 : w₁ 1 = w₂ 1 := mul_left_cancel₀ ha (by
              have := congrFun heq 2; dsimp at this; rw [h0] at this; exact add_right_cancel this)
            have h2 : w₁ 2 = w₂ 2 := mul_left_cancel₀ ha (by
              have := congrFun heq 3; dsimp at this; rw [h0, h1] at this
              exact add_right_cancel (add_right_cancel this))
            apply Subtype.ext
            refine Prod.ext ?_ (Prod.ext hr hs)
            ext i; fin_cases i <;> assumption
          omega
        · push Not at ha
          have hle : Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
              (mulAutToMat ((rep11 hp5).val (Multiplicative.ofAdd ![a, b])) - 1) *ᵥ x.1 =
                (mulAutToMat ((rep11 hp5).val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ v } ≤ p ^ 4 := by
            by_cases hb : b ≠ 0
            · refine card_le_pow_of_inj 4 (fun x => ![x.1.1 2, x.1.1 3, x.1.2.1, x.1.2.2]) ?_
              rintro ⟨⟨w₁, r₁, s₁⟩, heq1⟩ ⟨⟨w₂, r₂, s₂⟩, heq2⟩ h
              dsimp only at h heq1 heq2
              have h2 : w₁ 2 = w₂ 2 := congrFun h 0
              have h3 : w₁ 3 = w₂ 3 := congrFun h 1
              have hr : r₁ = r₂ := congrFun h 2
              have hs : s₁ = s₂ := congrFun h 3
              rw [hsub_mv, hsub_mv] at heq1 heq2
              rw [hr, hs] at heq1
              have heq := heq1.trans heq2.symm
              have h0 : w₁ 0 = w₂ 0 := mul_left_cancel₀ hb (by
                have := congrFun heq 2; simpa [ha] using this)
              have h1 : w₁ 1 = w₂ 1 := mul_left_cancel₀ hb (by
                have := congrFun heq 3; simpa [ha] using this)
              apply Subtype.ext
              refine Prod.ext ?_ (Prod.ext hr hs)
              ext i; fin_cases i <;> assumption
            · push Not at hb
              have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by tauto
              refine card_le_pow_of_inj 4 (fun x => ![x.1.1 0, x.1.1 1, x.1.1 2, x.1.1 3]) ?_
              rintro ⟨⟨w₁, r₁, s₁⟩, heq1⟩ ⟨⟨w₂, r₂, s₂⟩, heq2⟩ h
              dsimp only at h heq1 heq2
              have hw : w₁ = w₂ := by
                ext i; fin_cases i
                · exact congrFun h 0
                · exact congrFun h 1
                · exact congrFun h 2
                · exact congrFun h 3
              rw [hsub_mv, hsub_mv] at heq1 heq2
              have hrs : ∀ (r s : ZMod p),
                  (![0, 0, 0, 0] : Vec4 p) =
                    ![0, r * v 0, r * v 1 + (((r.val.choose 2 : ℕ) : ZMod p) + s) * v 0,
                      r * v 2 + (((r.val.choose 2 : ℕ) : ZMod p) + s) * v 1 +
                        (((r.val.choose 3 : ℕ) : ZMod p) + r * s) * v 0] →
                  r = 0 ∧ s = 0 := by
                intro r s heq
                rcases hv01 with hv0 | hv1
                · have hr0 : r = 0 := (mul_eq_zero.mp (congrFun heq 1).symm).resolve_right hv0
                  subst hr0
                  have hs0 : s = 0 := by
                    have h2 := (congrFun heq 2).symm; simp at h2
                    exact h2.resolve_right hv0
                  exact ⟨rfl, hs0⟩
                · by_cases hv0 : v 0 = 0
                  · have hr0 : r = 0 := by
                      have h2 := (congrFun heq 2).symm; simp [hv0] at h2
                      exact h2.resolve_right hv1
                    subst hr0
                    have hs0 : s = 0 := by
                      have h3 := (congrFun heq 3).symm; simp [hv0] at h3
                      exact h3.resolve_right hv1
                    exact ⟨rfl, hs0⟩
                  · have hr0 : r = 0 := (mul_eq_zero.mp (congrFun heq 1).symm).resolve_right hv0
                    subst hr0
                    have hs0 : s = 0 := by
                      have h2 := (congrFun heq 2).symm; simp at h2
                      exact h2.resolve_right hv0
                    exact ⟨rfl, hs0⟩
              have h1 := hrs r₁ s₁ (by simpa [ha, hb] using heq1)
              have h2 := hrs r₂ s₂ (by simpa [ha, hb] using heq2)
              apply Subtype.ext
              exact Prod.ext hw (Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm))
          omega
      · rintro ⟨ha, hb, hv0, hv1⟩
        refine card_ge_pow_of_inj 5
          (fun t => ⟨(![t 0, t 1, t 2, t 3], (0, t 4)), by
            rw [hsub_mv, hsub_mv]; ext i; fin_cases i <;> simp [ha, hb, hv0, hv1]⟩)
          (fun t₁ t₂ h => by
            have h' := congrArg Subtype.val h
            ext i; fin_cases i
            · exact congrFun (congrArg Prod.fst h') 0
            · exact congrFun (congrArg Prod.fst h') 1
            · exact congrFun (congrArg Prod.fst h') 2
            · exact congrFun (congrArg Prod.fst h') 3
            · exact congrArg (fun z => z.2.2) h')
    refine card_subtype_eq_pow
      { toFun := fun y => ![y.1.1 2, y.1.1 3]
        invFun := fun u => ⟨(![0, 0, u 0, u 1], (0, 0)), (hiff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨⟨v, a, b⟩, hy⟩ => Subtype.ext (by
          obtain ⟨ha, hb, hv0, hv1⟩ := (hiff _).mp hy
          dsimp only at ha hb hv0 hv1
          refine Prod.ext ?_ (Prod.ext ha.symm hb.symm)
          ext i; fin_cases i <;> simp [hv0, hv1])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  exact ⟨hZ, hD1, hD2, hD3, hC5⟩

private noncomputable def rep12 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : Action p :=
  actionOfNilp matJ4 (matJ4 ^ 3)
    (by rw [← pow_succ, ← pow_succ'])
    (pow_eq_zero_of_le matJ4_pow4 (by omega))
    (pow_eq_zero_of_le (by rw [← pow_mul, show 3 * 2 = 4 + 2 by rfl, pow_add, matJ4_pow4, zero_mul])
      (Fact.out : p.Prime).two_le)
    (fun a b h => by
      have hB2 : ((matJ4 (p := p)) ^ 3) ^ 2 = 0 := by
        rw [← pow_mul, show 3 * 2 = 4 + 2 by rfl, pow_add, matJ4_pow4, zero_mul]
      rw [one_add_pow_of_pow4_zero matJ4_pow4, one_add_pow_of_sq_zero hB2, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val] at h
      have hJ4_13 : (matJ4 (p := p)) * matJ4 ^ 3 = 0 := by rw [← pow_succ']; exact matJ4_pow4
      have hJ4_23 : (matJ4 (p := p)) ^ 2 * matJ4 ^ 3 = 0 := by
        rw [← pow_add, show 2 + 3 = 4 + 1 by rfl, pow_succ, matJ4_pow4, zero_mul]
      have hJ4_33 : (matJ4 (p := p)) ^ 3 * matJ4 ^ 3 = 0 := by rw [← sq]; exact hB2
      have hmul : (1 + a • matJ4 (p := p) + ((a.val.choose 2 : ℕ) : ZMod p) • matJ4 ^ 2 +
            ((a.val.choose 3 : ℕ) : ZMod p) • matJ4 ^ 3) * (1 + b • matJ4 ^ 3) =
          1 + (a • matJ4 + ((a.val.choose 2 : ℕ) : ZMod p) • matJ4 ^ 2 +
            (((a.val.choose 3 : ℕ) : ZMod p) + b) • matJ4 ^ 3) := by
        simp only [mul_add, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
          hJ4_13, hJ4_23, hJ4_33, smul_zero, add_zero, add_smul]
        abel
      rw [hmul, add_eq_left, matJ4_sq, matJ4_cube] at h
      have ha : a = 0 := by
        simpa [matJ4, matE] using congrFun (congrFun h 1) 0
      subst ha
      have hb : b = 0 := by
        simpa [matJ4, matE] using congrFun (congrFun h 3) 0
      exact ⟨rfl, hb⟩)

private lemma rep12_inv {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    invZ (rep12 hp5) = p ^ 1 ∧ invD1 (rep12 hp5) = p ^ 3 ∧
      invD2 (rep12 hp5) = p ^ 2 ∧ invD3 (rep12 hp5) = p ^ 1 ∧
      p ^ 2 < invC5 (rep12 hp5) := by
  let A : Mat4 p := matJ4
  let B : Mat4 p := matJ4 ^ 3
  have hA : mulAutToMat ((rep12 hp5).val (Multiplicative.ofAdd ![1, 0])) = 1 + A :=
    mulAutToMat_actionOfNilp_e1 _ _ _ _ _ _
  have hB : mulAutToMat ((rep12 hp5).val (Multiplicative.ofAdd ![0, 1])) = 1 + B :=
    mulAutToMat_actionOfNilp_e2 _ _ _ _ _ _
  have hBv : ∀ v : Vec4 p, B *ᵥ v = ![0, 0, 0, v 0] := fun v => by
    ext i; fin_cases i <;> simp [B, matJ4_cube, matE_mulVec]
  have hZ : invZ (rep12 hp5) = p ^ 1 := by
    rw [invZ, semidirect_center_card _ _ _ hA hB]
    refine card_subtype_eq_pow
      { toFun := fun v => ![v.1 3]
        invFun := fun u => ⟨![0, 0, 0, u 0], by
          rw [matJ4_mulVec, hBv]; constructor <;> (ext i; fin_cases i <;> rfl)⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          rw [matJ4_mulVec] at hv
          have h0 : v 0 = 0 := congrFun hv.1 1
          have h1 : v 1 = 0 := congrFun hv.1 2
          have h2 : v 2 = 0 := congrFun hv.1 3
          ext i; fin_cases i <;> simp [h0, h1, h2])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  let S₁ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i = 0)
  have hS1_eq : (⊤ : Submodule (ZMod p) (Vec4 p)).map A.mulVecLin ⊔
      (⊤ : Submodule (ZMod p) (Vec4 p)).map B.mulVecLin = S₁ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, _, rfl⟩, _, ⟨w₂, _, rfl⟩, rfl⟩
      intro i hi; subst hi; simp [A, matJ4_mulVec, hBv]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![v 1, v 2, v 3, 0], ⟨![v 1, v 2, v 3, 0], trivial, rfl⟩,
        B *ᵥ 0, ⟨0, trivial, rfl⟩, ?_⟩
      simp only [A, matJ4_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 rfl]
  have hc1 : commStep (⊤ : Subgroup (V p ⋊[(rep12 hp5).val] H p)) = subOfSubmodule (rep12 hp5) S₁ := by
    rw [semidirect_comm1_eq (rep12 hp5) _ _ hA hB, hS1_eq]
  have hD1 : invD1 (rep12 hp5) = p ^ 3 := by
    rw [invD1, hc1, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 1, v.1 2, v.1 3]
        invFun := fun u => ⟨![0, u 0, u 1, u 2], fun i hi => by subst hi; rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by ext i; fin_cases i <;> simp [hv 0 rfl])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₂ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i = 0 ∨ i = 1)
  have hS2_eq : S₁.map A.mulVecLin ⊔ S₁.map B.mulVecLin = S₂ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
      intro i hi; rcases hi with rfl | rfl <;> simp [A, matJ4_mulVec, hBv, hw₁ 0 rfl]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![0, v 2, v 3, 0], ⟨![0, v 2, v 3, 0], fun i hi => by subst hi; rfl, rfl⟩,
        B *ᵥ 0, ⟨0, S₁.zero_mem, rfl⟩, ?_⟩
      simp only [A, matJ4_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 (Or.inl rfl), hv 1 (Or.inr rfl)]
  have hc2 : commStep (commStep (⊤ : Subgroup (V p ⋊[(rep12 hp5).val] H p))) =
      subOfSubmodule (rep12 hp5) S₂ := by
    rw [hc1]
    have hstep := semidirect_commStep_submodule (rep12 hp5) _ _ hA hB S₁
      (fun w _ i hi => by subst hi; simp [A, matJ4_mulVec])
      (fun w _ i hi => by subst hi; simp [hBv])
    rw [hstep, hS2_eq]
  have hD2 : invD2 (rep12 hp5) = p ^ 2 := by
    rw [invD2, hc2, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 2, v.1 3]
        invFun := fun u => ⟨![0, 0, u 0, u 1], fun i hi => by rcases hi with rfl | rfl <;> rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 0 (Or.inl rfl), hv 1 (Or.inr rfl)])
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
  let S₃ : Submodule (ZMod p) (Vec4 p) := coordSub (fun i => i ≠ 3)
  have hS3_eq : S₂.map A.mulVecLin ⊔ S₂.map B.mulVecLin = S₃ := by
    ext v; constructor
    · intro hv
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
      intro i hi; fin_cases i <;>
        simp_all [A, matJ4_mulVec, hw₁ 0 (Or.inl rfl), hw₁ 1 (Or.inr rfl)]
    · intro hv
      rw [Submodule.mem_sup]
      refine ⟨A *ᵥ ![0, 0, v 3, 0], ⟨![0, 0, v 3, 0], fun i hi => by rcases hi with rfl | rfl <;> rfl, rfl⟩,
        B *ᵥ 0, ⟨0, S₂.zero_mem, rfl⟩, ?_⟩
      simp only [A, matJ4_mulVec, hBv]
      ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide)]
  have hc3 : commStep (commStep (commStep (⊤ : Subgroup (V p ⋊[(rep12 hp5).val] H p)))) =
      subOfSubmodule (rep12 hp5) S₃ := by
    rw [hc2]
    have hstep := semidirect_commStep_submodule (rep12 hp5) _ _ hA hB S₂
      (fun w hw i hi => by rcases hi with rfl | rfl <;> simp [A, matJ4_mulVec, hw 0 (Or.inl rfl)])
      (fun w hw i hi => by rcases hi with rfl | rfl <;> simp [hBv])
    rw [hstep, hS3_eq]
  have hD3 : invD3 (rep12 hp5) = p ^ 1 := by
    rw [invD3, hc3, card_subOfSubmodule]
    refine card_coordSub_eq _
      { toFun := fun v => ![v.1 3]
        invFun := fun u => ⟨![0, 0, 0, u 0], fun i hi => by fin_cases i <;> simp_all⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext i; fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide)])
        right_inv := fun u => by ext i; fin_cases i; rfl }
  have hC5 : p ^ 2 < invC5 (rep12 hp5) := by
    rw [invC5_eq_ab]
    have hsub_0 : ∀ (b : ZMod p) (w : Vec4 p),
        (mulAutToMat ((rep12 hp5).val (Multiplicative.ofAdd ![0, b])) - 1) *ᵥ w =
          ![0, 0, 0, b * w 0] := by
      intro b w
      have hB2 : ((matJ4 (p := p)) ^ 3) ^ 2 = 0 := by
        rw [← pow_mul, show 3 * 2 = 4 + 2 by rfl, pow_add, matJ4_pow4, zero_mul]
      have hM : mulAutToMat ((rep12 hp5).val (Multiplicative.ofAdd ![0, b])) - 1 = b • matJ4 ^ 3 := by
        unfold rep12
        rw [mulAutToMat_actionOfNilp_apply, ZMod.val_zero, pow_zero, one_mul,
          one_add_pow_of_sq_zero hB2, ZMod.natCast_zmod_val, add_sub_cancel_left]
      rw [hM]; ext i; fin_cases i <;> simp [Matrix.smul_mulVec, matJ4_cube, matE_mulVec]
    have hmem_some : ∀ u : Fin 2 → ZMod p,
        p ^ 5 ≤ Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
          (mulAutToMat ((rep12 hp5).val (Multiplicative.ofAdd ![0, 0])) - 1) *ᵥ x.1 =
            (mulAutToMat ((rep12 hp5).val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ
              ![0, 0, u 0, u 1] } := fun u =>
      card_ge_pow_of_inj 5
        (fun t => ⟨(![t 0, t 1, t 2, t 3], (0, t 4)), by
          rw [hsub_0, hsub_0]; ext i; fin_cases i <;> simp⟩)
        (fun t₁ t₂ h => by
          have h' := congrArg Subtype.val h
          ext i; fin_cases i
          · exact congrFun (congrArg Prod.fst h') 0
          · exact congrFun (congrArg Prod.fst h') 1
          · exact congrFun (congrArg Prod.fst h') 2
          · exact congrFun (congrArg Prod.fst h') 3
          · exact congrArg (fun z => z.2.2) h')
    have hmem_none :
        p ^ 5 ≤ Nat.card { x : Vec4 p × (ZMod p × ZMod p) //
          (mulAutToMat ((rep12 hp5).val (Multiplicative.ofAdd ![0, 1])) - 1) *ᵥ x.1 =
            (mulAutToMat ((rep12 hp5).val (Multiplicative.ofAdd ![x.2.1, x.2.2])) - 1) *ᵥ 0 } :=
      card_ge_pow_of_inj 5
        (fun t => ⟨(![0, t 0, t 1, t 2], (t 3, t 4)), by
          rw [hsub_0, Matrix.mulVec_zero]; ext i; fin_cases i <;> simp⟩)
        (fun t₁ t₂ h => by
          have h' := congrArg Subtype.val h
          ext i; fin_cases i
          · exact congrFun (congrArg Prod.fst h') 1
          · exact congrFun (congrArg Prod.fst h') 2
          · exact congrFun (congrArg Prod.fst h') 3
          · exact congrArg (fun z => z.2.1) h'
          · exact congrArg (fun z => z.2.2) h')
    refine card_gt_pow_of_option_inj 2
      (fun o => match o with
        | some u => ⟨(![0, 0, u 0, u 1], (0, 0)), hmem_some u⟩
        | none => ⟨(0, (0, 1)), hmem_none⟩)
      (fun o₁ o₂ h => by
        have h' := congrArg Subtype.val h
        cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some u =>
            have h10 : (1 : ZMod p) = 0 := congrArg (fun z => z.2.2) h'
            exact absurd h10 one_ne_zero
        | some u₁ =>
          cases o₂ with
          | none =>
            have h01 : (0 : ZMod p) = 1 := congrArg (fun z => z.2.2) h'
            exact absurd h01.symm one_ne_zero
          | some u₂ =>
            congr 1; ext i; fin_cases i
            · exact congrFun (congrArg Prod.fst h') 2
            · exact congrFun (congrArg Prod.fst h') 3)
  exact ⟨hZ, hD1, hD2, hD3, hC5⟩

/-! ### Assembling the Lower Bound `count ≤ #abstractClass` -/

private lemma pow_ne_pow_of_ne {p : ℕ} [Fact p.Prime] {a b : ℕ} (h : a ≠ b) : p ^ a ≠ p ^ b :=
  fun heq => h (Nat.pow_right_injective (Fact.out : p.Prime).one_lt heq)

private noncomputable def rep2Fn : Fin 6 → Action 2
  | ⟨0, _⟩ => rep1 2
  | ⟨1, _⟩ => rep2 2
  | ⟨2, _⟩ => rep3 2
  | ⟨3, _⟩ => rep4 2
  | ⟨4, _⟩ => rep5_p2
  | ⟨_, _⟩ => rep6_p2

private noncomputable def repOddFn {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (η : ZMod p) : Fin 10 → Action p
  | ⟨0, _⟩ => rep1 p
  | ⟨1, _⟩ => rep2 p
  | ⟨2, _⟩ => rep3 p
  | ⟨3, _⟩ => rep4 p
  | ⟨4, _⟩ => rep5_odd η
  | ⟨5, _⟩ => rep6 hp3
  | ⟨6, _⟩ => rep7 hp3
  | ⟨7, _⟩ => rep8 hp3
  | ⟨8, _⟩ => rep910 hp3 1
  | ⟨_, _⟩ => rep910 hp3 η

private lemma card_abstractClass_ge {p : ℕ} [Fact p.Prime] :
    (if p = 2 then 6 else if p = 3 then 10 else 12) ≤
      Nat.card (Set.range (abstractClass p)) := by
  have hp_prime : p.Prime := Fact.out
  have hfin1 : Finite (MulAut (V p)) := Finite.of_equiv (Mat4 p)ˣ mulAutToGL.symm.toEquiv
  have hfin2 : Finite (H p →* MulAut (V p)) :=
    @Finite.of_injective _ _ (@Pi.finite _ _ _ (fun _ => hfin1)) DFunLike.coe DFunLike.coe_injective
  have hfin3 : Finite (S_mo_375835.Action p) := by
    unfold S_mo_375835.Action
    exact @Subtype.finite _ hfin2 _
  have hfin_range : Finite (Set.range (abstractClass p)) := (@Set.finite_range _ _ _ hfin3).to_subtype
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte]
    have hinj : Function.Injective (fun i : Fin 6 =>
        (⟨abstractClass 2 (rep2Fn i), ⟨rep2Fn i, rfl⟩⟩ : Set.range (abstractClass 2))) := by
      have h1 := rep1_inv (p := 2)
      have h2 := rep2_inv (p := 2)
      have h3 := rep3_inv (p := 2)
      have h4 := rep4_inv (p := 2)
      have h5 := rep5_p2_inv
      have h6 := rep6_p2_inv
      intro i j hij
      have hcls : abstractClass 2 (rep2Fn i) = abstractClass 2 (rep2Fn j) := congrArg Subtype.val hij
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      interval_cases i <;> interval_cases j <;> first | rfl | (exfalso; simp only [rep2Fn] at hcls)
      · exact abstractClass_ne_of_invZ (by rw [h1.1, h2.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h1.1, h3.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h1.1, h4.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h1.1, h5.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h1.1, h6.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h2.1, h1.1]; decide) hcls
      · exact abstractClass_ne_of_invD1 (by rw [h2.2.1, h3.2.1]; decide) hcls
      · exact abstractClass_ne_of_invD1 (by rw [h2.2.1, h4.2.1]; decide) hcls
      · exact abstractClass_ne_of_invD1 (by rw [h2.2.1, h5.2.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h2.1, h6.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h3.1, h1.1]; decide) hcls
      · exact abstractClass_ne_of_invD1 (by rw [h3.2.1, h2.2.1]; decide) hcls
      · exact abstractClass_ne_of_invC5 (by rw [h4.2.2.2.2]; exact ne_of_gt h3.2.2.2.2) hcls
      · exact abstractClass_ne_of_invC5 (by rw [h5.2.2.2.2]; exact ne_of_gt (lt_trans (by decide) h3.2.2.2.2)) hcls
      · exact abstractClass_ne_of_invZ (by rw [h3.1, h6.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h4.1, h1.1]; decide) hcls
      · exact abstractClass_ne_of_invD1 (by rw [h4.2.1, h2.2.1]; decide) hcls
      · exact abstractClass_ne_of_invC5 (by rw [h4.2.2.2.2]; exact ne_of_lt h3.2.2.2.2) hcls
      · exact abstractClass_ne_of_invC5 (by rw [h4.2.2.2.2, h5.2.2.2.2]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h4.1, h6.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h5.1, h1.1]; decide) hcls
      · exact abstractClass_ne_of_invD1 (by rw [h5.2.1, h2.2.1]; decide) hcls
      · exact abstractClass_ne_of_invC5 (by rw [h5.2.2.2.2]; exact ne_of_lt (lt_trans (by decide) h3.2.2.2.2)) hcls
      · exact abstractClass_ne_of_invC5 (by rw [h5.2.2.2.2, h4.2.2.2.2]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h5.1, h6.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h6.1, h1.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h6.1, h2.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h6.1, h3.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h6.1, h4.1]; decide) hcls
      · exact abstractClass_ne_of_invZ (by rw [h6.1, h5.1]; decide) hcls
    have hle := @Nat.card_le_card_of_injective (Fin 6) (Set.range (abstractClass 2)) hfin_range _ hinj
    simpa [Nat.card_eq_fintype_card] using hle
  · have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    obtain ⟨η, hη_nsq, hη0, hη_neg⟩ := nonSquare_exists (p := p) hp2
    have h1 := rep1_inv (p := p)
    have h2 := rep2_inv (p := p)
    have h3 := rep3_inv (p := p)
    have h4 := rep4_inv (p := p)
    have h5 := rep5_odd_inv η hη_nsq
    have h6 := rep6_inv hp3
    have h7 := rep7_inv hp3
    have h8 := rep8_inv hp3
    have h9 := rep910_inv hp3 (one_ne_zero (α := ZMod p))
    have h10 := rep910_inv hp3 hη0
    have h10_ne : ∀ (a b : Fin 10), a ≠ b →
        abstractClass p (repOddFn hp3 η a) ≠ abstractClass p (repOddFn hp3 η b) := by
      have hp_lt24 : p ^ 2 < p ^ 4 := Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
      have h910_ad2 : invAd2 (rep910 hp3 1) ≠ invAd2 (rep910 hp3 η) := by
        by_cases hsq : IsSquare (-1 : ZMod p)
        · have hnsq : ¬ IsSquare (-η) := hη_neg.mp hsq
          have h9gt := h9.2.2.2.2.2 hsq
          have h10eq := h10.2.2.2.2.1 hnsq
          rw [h10eq]; exact ne_of_gt h9gt
        · have hsq' : IsSquare (-η) := not_not.mp (mt hη_neg.mpr hsq)
          have h9eq := h9.2.2.2.2.1 hsq
          have h10gt := h10.2.2.2.2.2 hsq'
          rw [h9eq]; exact ne_of_lt h10gt
      have hne_pair : ∀ (i j : Fin 10), i < j →
          abstractClass p (repOddFn hp3 η i) ≠ abstractClass p (repOddFn hp3 η j) := by
        rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
        have hij' : i < j := hij
        interval_cases i <;> interval_cases j <;> try omega
        all_goals simp only [repOddFn]
        · exact abstractClass_ne_of_invZ (by rw [h1.1, h2.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h1.1, h3.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h1.1, h4.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h1.1, h5.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h1.1, h6.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h1.1, h7.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h1.1, h8.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h1.1, h9.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h1.1, h10.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invD1 (by rw [h2.2.1, h3.2.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invD1 (by rw [h2.2.1, h4.2.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invD1 (by rw [h2.2.1, h5.2.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invD1 (by rw [h2.2.1, h6.2.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h2.1, h7.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invD1 (by rw [h2.2.1, h8.2.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h2.1, h9.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h2.1, h10.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invC5 (by rw [h4.2.2.2.2]; exact ne_of_gt h3.2.2.2.2)
        · exact abstractClass_ne_of_invC5 (by rw [h5.2.2.2.2]; exact ne_of_gt (lt_trans hp_lt24 h3.2.2.2.2))
        · exact abstractClass_ne_of_invD2 (by rw [h3.2.2.1, h6.2.2.1]; exact pow_ne_pow_of_ne (a := 0) (b := 1) (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h3.1, h7.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invD1 (by rw [h3.2.1, h8.2.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h3.1, h9.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h3.1, h10.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invC5 (by rw [h4.2.2.2.2, h5.2.2.2.2]; exact ne_of_gt hp_lt24)
        · exact abstractClass_ne_of_invD2 (by rw [h4.2.2.1, h6.2.2.1]; exact pow_ne_pow_of_ne (a := 0) (b := 1) (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h4.1, h7.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invD1 (by rw [h4.2.1, h8.2.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h4.1, h9.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h4.1, h10.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invD2 (by rw [h5.2.2.1, h6.2.2.1]; exact pow_ne_pow_of_ne (a := 0) (b := 1) (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h5.1, h7.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invD1 (by rw [h5.2.1, h8.2.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h5.1, h9.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h5.1, h10.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h6.1, h7.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invD1 (by rw [h6.2.1, h8.2.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h6.1, h9.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h6.1, h10.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h7.1, h8.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invD1 (by rw [h7.2.1, h9.2.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invD1 (by rw [h7.2.1, h10.2.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h8.1, h9.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invZ (by rw [h8.1, h10.1]; exact pow_ne_pow_of_ne (by omega))
        · exact abstractClass_ne_of_invAd2 h910_ad2
      intro a b hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hne_pair a b hlt
      · exact (hne_pair b a hgt).symm
    by_cases hp3eq : p = 3
    · simp only [hp3eq, ↓reduceIte]
      have hinj : Function.Injective (fun i : Fin 10 =>
          (⟨abstractClass p (repOddFn hp3 η i), ⟨repOddFn hp3 η i, rfl⟩⟩ : Set.range (abstractClass p))) := by
        intro a b hab
        by_contra hne
        exact h10_ne a b hne (congrArg Subtype.val hab)
      have hle := @Nat.card_le_card_of_injective (Fin 10) (Set.range (abstractClass p)) hfin_range _ hinj
      simpa [Nat.card_eq_fintype_card] using hle
    · simp only [hp2, hp3eq, ↓reduceIte]
      have hp5 : 5 ≤ p := by
        have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp_prime (by decide)
        omega
      have h11 := rep11_inv hp5
      have h12 := rep12_inv hp5
      let reps12 : Fin 12 → Action p := fun i =>
        if h : i.1 < 10 then repOddFn hp3 η ⟨i.1, h⟩
        else if i.1 = 10 then rep11 hp5
        else rep12 hp5
      have hD3_10 : ∀ i : Fin 10, invD3 (repOddFn hp3 η i) = 1 := by
        rintro ⟨i, hi⟩; interval_cases i <;> simp only [repOddFn]
        · exact h1.2.2.2
        · exact h2.2.2.2
        · exact h3.2.2.2.1
        · exact h4.2.2.2.1
        · exact h5.2.2.2.1
        · exact h6.2.2.2
        · exact h7.2.2.2
        · exact h8.2.2.2
        · exact h9.2.2.2.1
        · exact h10.2.2.2.1
      have hinj : Function.Injective (fun i : Fin 12 =>
          (⟨abstractClass p (reps12 i), ⟨reps12 i, rfl⟩⟩ : Set.range (abstractClass p))) := by
        intro a b hab
        have hcls : abstractClass p (reps12 a) = abstractClass p (reps12 b) := congrArg Subtype.val hab
        by_contra hne
        by_cases ha10 : a.1 < 10
        · by_cases hb10 : b.1 < 10
          · simp only [reps12, ha10, hb10, ↓reduceDIte] at hcls
            exact h10_ne ⟨a.1, ha10⟩ ⟨b.1, hb10⟩ (fun h => hne (Fin.ext (congrArg (Fin.val (n := 10)) h))) hcls
          · simp only [reps12, ha10, hb10, ↓reduceDIte] at hcls
            have hd3a : invD3 (repOddFn hp3 η ⟨a.1, ha10⟩) = 1 := hD3_10 ⟨a.1, ha10⟩
            have hd3b : invD3 (if b.1 = 10 then rep11 hp5 else rep12 hp5) = p ^ 1 := by
              split_ifs
              · exact h11.2.2.2.1
              · exact h12.2.2.2.1
            exact abstractClass_ne_of_invD3 (by
              rw [hd3a, hd3b]; exact pow_ne_pow_of_ne (a := 0) (b := 1) (by omega)) hcls
        · by_cases hb10 : b.1 < 10
          · simp only [reps12, ha10, hb10, ↓reduceDIte] at hcls
            have hd3b : invD3 (repOddFn hp3 η ⟨b.1, hb10⟩) = 1 := hD3_10 ⟨b.1, hb10⟩
            have hd3a : invD3 (if a.1 = 10 then rep11 hp5 else rep12 hp5) = p ^ 1 := by
              split_ifs
              · exact h11.2.2.2.1
              · exact h12.2.2.2.1
            exact abstractClass_ne_of_invD3 (by
              rw [hd3a, hd3b]; exact pow_ne_pow_of_ne (a := 1) (b := 0) (by omega)) hcls
          · simp only [reps12, ha10, hb10, ↓reduceDIte] at hcls
            have ha10' : a.1 = 10 ∨ a.1 = 11 := by omega
            have hb10' : b.1 = 10 ∨ b.1 = 11 := by omega
            rcases ha10' with hae | hae <;> rcases hb10' with hbe | hbe
            · exact hne (Fin.ext (hae.trans hbe.symm))
            · simp only [hae, hbe, ↓reduceIte, show (11 : ℕ) ≠ 10 by omega] at hcls
              exact abstractClass_ne_of_invC5 (by rw [h11.2.2.2.2]; exact ne_of_lt h12.2.2.2.2) hcls
            · simp only [hae, hbe, ↓reduceIte, show (11 : ℕ) ≠ 10 by omega] at hcls
              exact abstractClass_ne_of_invC5 (by rw [h11.2.2.2.2]; exact ne_of_gt h12.2.2.2.2) hcls
            · exact hne (Fin.ext (hae.trans hbe.symm))
      have hle := @Nat.card_le_card_of_injective (Fin 12) (Set.range (abstractClass p)) hfin_range _ hinj
      simpa [Nat.card_eq_fintype_card] using hle

/-! ### Part 5: Upper Bound `#imageClass ≤ count` -/

private lemma imageClass_eq_of_mem {p : ℕ} {f g : Action p} (h : g ∈ imageClass p f) :
    imageClass p f = imageClass p g := by
  rcases h with ⟨u, hu⟩
  ext k
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w * u⁻¹, ?_⟩
    have hconj : (MulAut.conj (w * u⁻¹)).toMonoidHom =
        (MulAut.conj w).toMonoidHom.comp (MulAut.conj u⁻¹).toMonoidHom := by
      ext x; simp [MulAut.conj_apply, mul_assoc]
    have hu' : g.val.range.map (MulAut.conj u⁻¹).toMonoidHom = f.val.range := by
      rw [← hu, Subgroup.map_map]
      have h1 : (MulAut.conj u⁻¹).toMonoidHom.comp (MulAut.conj u).toMonoidHom = MonoidHom.id _ := by
        ext x; simp [MulAut.conj_apply]
      rw [h1, Subgroup.map_id]
    rw [hconj, ← Subgroup.map_map, hu', hw]
  · rintro ⟨w, hw⟩
    refine ⟨w * u, ?_⟩
    have hconj : (MulAut.conj (w * u)).toMonoidHom =
        (MulAut.conj w).toMonoidHom.comp (MulAut.conj u).toMonoidHom := by
      ext x; simp [MulAut.conj_apply, mul_assoc]
    rw [hconj, ← Subgroup.map_map, hu, hw]

private lemma card_action_range_gl {p : ℕ} [Fact p.Prime] (f : Action p) :
    Nat.card (f.val.range.map mulAutToGL.toMonoidHom) = p ^ 2 := by
  have he1 : f.val.range.map mulAutToGL.toMonoidHom ≃ H p :=
    ((mulAutToGL.subgroupMap f.val.range).symm.toEquiv).trans
      (Equiv.ofBijective (fun x : H p => (⟨f.val x, ⟨x, rfl⟩⟩ : f.val.range))
        ⟨fun x y h => f.2 (congrArg Subtype.val h), fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩⟩).symm
  rw [Nat.card_congr he1, Nat.card_eq_fintype_card]
  change Fintype.card (Multiplicative (Fin 2 → ZMod p)) = p ^ 2
  rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma action_range_gl_pow_p {p : ℕ} [Fact p.Prime] (f : Action p)
    {M : (Mat4 p)ˣ} (hM : M ∈ f.val.range.map mulAutToGL.toMonoidHom) : M ^ p = 1 := by
  rcases hM with ⟨_, ⟨x, rfl⟩, rfl⟩
  have hxp : x ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    ext i
    simp [toAdd_pow]
  rw [← map_pow, ← map_pow, hxp, map_one, map_one]

private lemma imageClass_eq_of_conj_le {p : ℕ} [Fact p.Prime] {f g : Action p}
    (P : (Mat4 p)ˣ)
    (hle : ∀ M ∈ f.val.range.map mulAutToGL.toMonoidHom,
      P⁻¹ * M * P ∈ g.val.range.map mulAutToGL.toMonoidHom) :
    imageClass p f = imageClass p g := by
  let Gf := f.val.range.map mulAutToGL.toMonoidHom
  let Gg := g.val.range.map mulAutToGL.toMonoidHom
  let u : MulAut (V p) := mulAutToGL.symm P⁻¹
  have hsub : f.val.range.map (MulAut.conj u).toMonoidHom ≤ g.val.range := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    have hmem := hle (mulAutToGL (f.val x)) ⟨f.val x, ⟨x, rfl⟩, rfl⟩
    rcases hmem with ⟨y, hy, hyEq⟩
    have h1 : mulAutToGL ((MulAut.conj u).toMonoidHom (f.val x)) = mulAutToGL y := by
      change mulAutToGL ((MulAut.conj u).toMonoidHom (f.val x)) = mulAutToGL.toMonoidHom y
      rw [hyEq]
      simp [u]
    exact (mulAutToGL.injective h1) ▸ hy
  have hcard : Nat.card (f.val.range.map (MulAut.conj u).toMonoidHom) = Nat.card g.val.range := by
    have h1 : Nat.card (f.val.range.map (MulAut.conj u).toMonoidHom) = Nat.card f.val.range :=
      Nat.card_congr ((MulAut.conj u).subgroupMap f.val.range).symm.toEquiv
    have hf : Nat.card f.val.range = p ^ 2 := by
      rw [← card_action_range_gl f]
      exact Nat.card_congr (mulAutToGL.subgroupMap f.val.range).toEquiv
    have hg : Nat.card g.val.range = p ^ 2 := by
      rw [← card_action_range_gl g]
      exact Nat.card_congr (mulAutToGL.subgroupMap g.val.range).toEquiv
    rw [h1, hf, hg]
  have hfin_g : Finite g.val.range :=
    Finite.of_equiv Gg (mulAutToGL.subgroupMap g.val.range).symm.toEquiv
  have heq : f.val.range.map (MulAut.conj u).toMonoidHom = g.val.range := by
    have hset : (f.val.range.map (MulAut.conj u).toMonoidHom : Set (MulAut (V p))) =
        (g.val.range : Set (MulAut (V p))) := by
      refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
      simp only [← Nat.card_coe_set_eq]
      exact le_of_eq hcard.symm
    exact SetLike.coe_injective hset
  exact imageClass_eq_of_mem ⟨u, heq⟩

private lemma imageClass_eq_of_gen_conj {p : ℕ} [Fact p.Prime] {f g : Action p}
    (M₁ M₂ : (Mat4 p)ˣ)
    (hM₁ : M₁ ∈ f.val.range.map mulAutToGL.toMonoidHom)
    (hM₂ : M₂ ∈ f.val.range.map mulAutToGL.toMonoidHom)
    (h1 : M₁ ≠ 1) (h2 : ∀ k : ℕ, M₂ ≠ M₁ ^ k)
    (P : (Mat4 p)ˣ)
    (hP₁ : P⁻¹ * M₁ * P ∈ g.val.range.map mulAutToGL.toMonoidHom)
    (hP₂ : P⁻¹ * M₂ * P ∈ g.val.range.map mulAutToGL.toMonoidHom) :
    imageClass p f = imageClass p g := by
  let Gf := f.val.range.map mulAutToGL.toMonoidHom
  let Gg := g.val.range.map mulAutToGL.toMonoidHom
  let K := Subgroup.closure ({M₁, M₂} : Set (Mat4 p)ˣ)
  have hK_le : K ≤ Gf := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl) <;> assumption
  have hM₁_pow : M₁ ^ p = 1 := action_range_gl_pow_p f hM₁
  have hord : orderOf M₁ = p :=
    ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hM₁_pow)).resolve_left
      (by intro ho; exact h1 (orderOf_eq_one_iff.mp ho))
  have hz_le : Subgroup.zpowers M₁ ≤ K := by
    rw [Subgroup.zpowers_le]
    exact Subgroup.subset_closure (by simp)
  have hM₂_not : M₂ ∉ Subgroup.zpowers M₁ := by
    rintro ⟨k, rfl⟩
    have hmod : M₁ ^ k = M₁ ^ (k.emod (p : ℤ)).toNat := by
      have hpos : 0 ≤ k.emod (p : ℤ) := Int.emod_nonneg k (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      have hdiv := Int.mul_ediv_add_emod k (p : ℤ)
      conv_lhs => rw [← hdiv]
      rw [zpow_add, zpow_mul, zpow_natCast, hM₁_pow, one_zpow, one_mul,
        ← zpow_natCast, Int.toNat_of_nonneg hpos]
      rfl
    exact h2 (k.emod (p : ℤ)).toNat hmod
  have hz_lt : Subgroup.zpowers M₁ < K := lt_of_le_of_ne hz_le fun heq =>
    hM₂_not (heq ▸ Subgroup.subset_closure (by simp))
  have hcard_z : Nat.card (Subgroup.zpowers M₁) = p := by
    rw [Nat.card_zpowers, hord]
  have hcard_K_gt : p < Nat.card K := by
    have hlt_set : (Subgroup.zpowers M₁ : Set (Mat4 p)ˣ) ⊂ (K : Set (Mat4 p)ˣ) := hz_lt
    have hlt := Set.ncard_lt_ncard hlt_set (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hlt
    calc p = Nat.card (Subgroup.zpowers M₁) := hcard_z.symm
      _ < Nat.card K := hlt
  have hdvd : Nat.card K ∣ p ^ 2 := by
    rw [← card_action_range_gl f]
    exact Subgroup.card_dvd_of_le hK_le
  have hcard_K_eq : Nat.card K = p ^ 2 := by
    rw [Nat.dvd_prime_pow (Fact.out : p.Prime)] at hdvd
    rcases hdvd with ⟨k, hk2, hcard_k⟩
    have : k = 2 := by
      interval_cases k
      · rw [pow_zero] at hcard_k; have := (Fact.out : p.Prime).one_lt; omega
      · rw [pow_one] at hcard_k; exact absurd hcard_k (ne_of_gt hcard_K_gt)
      · rfl
    subst this; exact hcard_k
  have hK_eq : K = Gf := by
    have hset : (K : Set (Mat4 p)ˣ) = (Gf : Set (Mat4 p)ˣ) := by
      refine Set.eq_of_subset_of_ncard_le hK_le ?_ (Set.toFinite _)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      change Nat.card Gf ≤ Nat.card K
      rw [hcard_K_eq, card_action_range_gl]
    exact SetLike.coe_injective hset
  refine imageClass_eq_of_conj_le P ?_
  intro M hM
  change M ∈ Gf at hM
  rw [← hK_eq] at hM
  refine Subgroup.closure_induction (p := fun x _ => P⁻¹ * x * P ∈ Gg)
    (fun x hx => by rcases hx with rfl | rfl <;> assumption)
    (by simp [Gg.one_mem])
    (fun x y _ _ hx hy => by
      have : P⁻¹ * (x * y) * P = (P⁻¹ * x * P) * (P⁻¹ * y * P) := by group
      rw [this]; exact Gg.mul_mem hx hy)
    (fun x _ hx => by
      have : P⁻¹ * x⁻¹ * P = (P⁻¹ * x * P)⁻¹ := by group
      rw [this]; exact Gg.inv_mem hx)
    hM

private noncomputable def unitOfBasisVecs {p : ℕ} [Fact p.Prime] (v : Fin 4 → Vec4 p)
    (hv : LinearIndependent (ZMod p) v) : (Mat4 p)ˣ := by
  let P_mat : Mat4 p := Matrix.of fun i j => v j i
  have hinj : Function.Injective P_mat.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    have hsum : ∑ j : Fin 4, c j • v j = 0 := by
      ext i
      simpa [P_mat, Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i
    exact funext (Fintype.linearIndependent_iff.mp hv c hsum)
  have hsurj : Function.Surjective P_mat.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : Vec4 p ≃ₗ[ZMod p] Vec4 p := LinearEquiv.ofBijective P_mat.mulVecLin ⟨hinj, hsurj⟩
  let Q_mat : Mat4 p := Matrix.of fun i j => e.symm (Pi.single j 1) i
  have hQ_single : ∀ j : Fin 4, Q_mat *ᵥ Pi.single j 1 = e.symm (Pi.single j 1) := fun j => by
    ext i; simp [Q_mat, Matrix.mulVec_single]
  have hQ_mul : ∀ x : Vec4 p, Q_mat *ᵥ x = e.symm x := fun x => by
    have hx : x = ∑ k : Fin 4, x k • Pi.single k 1 := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [Matrix.mulVec_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mulVec_smul, map_smul, hQ_single]
  refine ⟨P_mat, Q_mat, ?_, ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, hQ_single]
    exact e.apply_symm_apply (Pi.single j 1)
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, hQ_mul]
    exact e.symm_apply_apply (Pi.single j 1)

private lemma unitOfBasisVecs_mulVec_single {p : ℕ} [Fact p.Prime] (v : Fin 4 → Vec4 p)
    (hv : LinearIndependent (ZMod p) v) (j : Fin 4) :
    (unitOfBasisVecs v hv).1 *ᵥ Pi.single j 1 = v j := by
  ext i
  simp [unitOfBasisVecs, Matrix.mulVec_single]

private lemma conj_eq_of_mulVec_basis {p : ℕ} [Fact p.Prime] (v : Fin 4 → Vec4 p)
    (hv : LinearIndependent (ZMod p) v) (M C : Mat4 p)
    (h : ∀ j : Fin 4, M *ᵥ v j = ∑ i : Fin 4, C i j • v i) :
    (unitOfBasisVecs v hv)⁻¹.1 * M * (unitOfBasisVecs v hv).1 = C := by
  let P := unitOfBasisVecs v hv
  have hMP : M * P.1 = P.1 * C := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitOfBasisVecs_mulVec_single, h j]
    have hCj : C *ᵥ Pi.single j 1 = ∑ i : Fin 4, C i j • Pi.single i 1 := by
      ext k; simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
    rw [hCj, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, unitOfBasisVecs_mulVec_single]
  calc P⁻¹.1 * M * P.1 = P⁻¹.1 * (M * P.1) := by rw [Matrix.mul_assoc]
    _ = P⁻¹.1 * (P.1 * C) := by rw [hMP]
    _ = (P⁻¹.1 * P.1) * C := by rw [← Matrix.mul_assoc]
    _ = C := by rw [show P⁻¹.1 * P.1 = 1 from congrArg Units.val (inv_mul_cancel P), Matrix.one_mul]

private lemma conj_one_add_of_mulVec_basis {p : ℕ} [Fact p.Prime] (v : Fin 4 → Vec4 p)
    (hv : LinearIndependent (ZMod p) v) (N D : Mat4 p)
    (h : ∀ j : Fin 4, N *ᵥ v j = ∑ i : Fin 4, D i j • v i) :
    (unitOfBasisVecs v hv)⁻¹.1 * (1 + N) * (unitOfBasisVecs v hv).1 = 1 + D := by
  let P := unitOfBasisVecs v hv
  have h1 : P⁻¹.1 * (1 + N) * P.1 = P⁻¹.1 * P.1 + P⁻¹.1 * N * P.1 := by
    rw [mul_add, mul_one, add_mul]
  rw [h1, show P⁻¹.1 * P.1 = 1 from congrArg Units.val (inv_mul_cancel P),
    conj_eq_of_mulVec_basis v hv N D h]

/-! ### Section 5B: Nilpotent `4×4` Matrix Lemmas -/

private lemma nilp_pow4_eq_zero {p : ℕ} [Fact p.Prime] {M : Mat4 p} {k : ℕ} (hM : M ^ k = 0) :
    M ^ 4 = 0 := by
  let R : ℕ → Submodule (ZMod p) (Vec4 p) := fun r => LinearMap.range (M ^ r).mulVecLin
  have hanti : ∀ r : ℕ, R (r + 1) ≤ R r := by
    rintro r _ ⟨v, rfl⟩
    refine ⟨M *ᵥ v, ?_⟩
    simp only [Matrix.mulVecLin_apply, pow_succ, Matrix.mulVec_mulVec]
  have hstab : ∀ r : ℕ, R (r + 1) = R r → R r = ⊥ := by
    intro r hr
    have hall : ∀ m : ℕ, R (r + m) = R r := by
      intro m; induction m with
      | zero => rfl
      | succ t ih =>
        ext v; constructor
        · intro hv; exact ih ▸ hanti (r + t) hv
        · intro hv
          have hv' : v ∈ R (r + t) := ih.symm ▸ hv
          rcases hv' with ⟨w, rfl⟩
          have hw : (M ^ r).mulVecLin w ∈ R (r + 1) := hr.symm ▸ ⟨w, rfl⟩
          rcases hw with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          simp only [Matrix.mulVecLin_apply] at hu ⊢
          calc M ^ (r + (t + 1)) *ᵥ u = M ^ t *ᵥ (M ^ (r + 1) *ᵥ u) := by
                rw [Matrix.mulVec_mulVec, ← pow_add, show t + (r + 1) = r + (t + 1) by omega]
            _ = M ^ t *ᵥ (M ^ r *ᵥ w) := by rw [hu]
            _ = M ^ (r + t) *ᵥ w := by
                rw [Matrix.mulVec_mulVec, ← pow_add, add_comm]
    have hk : R (r + k) = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_bot (ZMod p)]
      simp only [Matrix.mulVecLin_apply, pow_add, hM, mul_zero, Matrix.zero_mulVec]
    rw [← hall k, hk]
  by_contra h4
  have hR4 : R 4 ≠ ⊥ := by
    intro hbot
    apply h4
    apply Matrix.ext_of_mulVec_single
    intro j
    have hmem : M ^ 4 *ᵥ Pi.single j 1 ∈ R 4 := ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot (ZMod p)] at hmem
    rw [Matrix.zero_mulVec]
    exact hmem
  have hlt : ∀ r ≤ 3, R (r + 1) < R r := by
    intro r hr
    refine lt_of_le_of_ne (hanti r) fun heq => ?_
    have hRr : R r = ⊥ := hstab r heq
    have hle4 : R 4 ≤ R r := by
      have : ∀ d : ℕ, R (r + d) ≤ R r := fun d => by
        induction d with
        | zero => exact le_rfl
        | succ t ih => exact le_trans (hanti (r + t)) ih
      simpa [Nat.add_sub_of_le (show r ≤ 4 by omega)] using this (4 - r)
    exact hR4 (eq_bot_iff.mpr (hRr ▸ hle4))
  have hf4 : 0 < Module.finrank (ZMod p) (R 4) := by
    by_contra h0
    have h0' : Module.finrank (ZMod p) (R 4) = 0 := by omega
    exact hR4 (Submodule.finrank_eq_zero.mp h0')
  have hf3 : Module.finrank (ZMod p) (R 4) < Module.finrank (ZMod p) (R 3) :=
    Submodule.finrank_lt_finrank_of_lt (hlt 3 (by omega))
  have hf2 : Module.finrank (ZMod p) (R 3) < Module.finrank (ZMod p) (R 2) :=
    Submodule.finrank_lt_finrank_of_lt (hlt 2 (by omega))
  have hf1 : Module.finrank (ZMod p) (R 2) < Module.finrank (ZMod p) (R 1) :=
    Submodule.finrank_lt_finrank_of_lt (hlt 1 (by omega))
  have hf0 : Module.finrank (ZMod p) (R 1) < Module.finrank (ZMod p) (R 0) :=
    Submodule.finrank_lt_finrank_of_lt (hlt 0 (by omega))
  have hR0_le : Module.finrank (ZMod p) (R 0) ≤ 4 := by
    have := Submodule.finrank_le (R 0)
    simpa [Vec4] using this
  omega

private lemma comm_nilp_sq_mul_eq_zero {p : ℕ} [Fact p.Prime] {X Y : Mat4 p}
    (hcomm : X * Y = Y * X) (hX3 : X ^ 3 = 0) (hY4 : Y ^ 4 = 0) :
    X ^ 2 * Y = 0 ∧ Y * X ^ 2 = 0 := by
  have hcomm2 : X ^ 2 * Y = Y * X ^ 2 := by
    rw [sq, mul_assoc, hcomm, ← mul_assoc, hcomm, mul_assoc]
  suffices h : Y * X ^ 2 = 0 from ⟨hcomm2.trans h, h⟩
  by_cases hX2 : X ^ 2 = 0
  · rw [hX2, mul_zero]
  · let R1 := LinearMap.range X.mulVecLin
    let R2 := LinearMap.range (X ^ 2).mulVecLin
    let K1 := LinearMap.ker X.mulVecLin
    have hR2_ne : R2 ≠ ⊥ := by
      intro hbot; apply hX2; apply Matrix.ext_of_mulVec_single; intro j
      have hmem : X ^ 2 *ᵥ Pi.single j 1 ∈ R2 := ⟨Pi.single j 1, rfl⟩
      rw [hbot, Submodule.mem_bot (ZMod p)] at hmem
      rw [Matrix.zero_mulVec]
      exact hmem
    have hR2_le_R1 : R2 ≤ R1 := by
      rintro _ ⟨v, rfl⟩; refine ⟨X *ᵥ v, ?_⟩; simp [sq, Matrix.mulVec_mulVec]
    have hR2_le_K1 : R2 ≤ K1 := by
      rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, ← pow_succ', hX3, Matrix.zero_mulVec]
    have hR2_lt_R1 : R2 < R1 := by
      refine lt_of_le_of_ne hR2_le_R1 fun heq => hR2_ne ?_
      rw [eq_bot_iff]; rintro v hv
      rcases hv with ⟨u, rfl⟩
      have hu : X.mulVecLin u ∈ R2 := heq.symm ▸ ⟨u, rfl⟩
      have huK : X.mulVecLin u ∈ K1 := hR2_le_K1 hu
      rw [Submodule.mem_bot (ZMod p)]
      rw [LinearMap.mem_ker] at huK
      simpa [Matrix.mulVecLin_apply, sq, Matrix.mulVec_mulVec] using huK
    have hrn : Module.finrank (ZMod p) R1 + Module.finrank (ZMod p) K1 = 4 := by
      have := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
      simpa [Vec4] using this
    have hfr2_pos : 0 < Module.finrank (ZMod p) R2 := by
      by_contra h0; exact hR2_ne (Submodule.finrank_eq_zero.mp (by omega))
    have hfr2_lt : Module.finrank (ZMod p) R2 < Module.finrank (ZMod p) R1 :=
      Submodule.finrank_lt_finrank_of_lt hR2_lt_R1
    have hfr2_le_K : Module.finrank (ZMod p) R2 ≤ Module.finrank (ZMod p) K1 :=
      Submodule.finrank_mono hR2_le_K1
    have hfr2_eq : Module.finrank (ZMod p) R2 = 1 := by omega
    obtain ⟨w, hw_mem, hw0⟩ : ∃ w ∈ R2, w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hR2_ne (eq_bot_iff.mpr fun w hw => (Submodule.mem_bot (ZMod p)).mpr (hall w hw))
    have hspan : Submodule.span (ZMod p) {w} = R2 := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)) ?_
      rw [finrank_span_singleton hw0, hfr2_eq]
    have hYw_mem : Y *ᵥ w ∈ R2 := by
      rcases hw_mem with ⟨u, rfl⟩
      refine ⟨Y *ᵥ u, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hcomm2]
    rw [← hspan, Submodule.mem_span_singleton] at hYw_mem
    rcases hYw_mem with ⟨c, hc⟩
    have hc' : Y *ᵥ w = c • w := hc.symm
    have hc4 : c ^ 4 • w = 0 := by
      have hpow : ∀ m : ℕ, Y ^ m *ᵥ w = c ^ m • w := fun m => by
        induction m with
        | zero => simp
        | succ r ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hc', smul_smul,
            mul_comm, ← pow_succ']
      have h4 := hpow 4
      rw [hY4, Matrix.zero_mulVec] at h4
      exact h4.symm
    have hc0 : c = 0 := by
      have := (smul_eq_zero.mp hc4).resolve_right hw0
      exact eq_zero_of_pow_eq_zero this
    rw [hc0, zero_smul] at hc'
    apply Matrix.ext_of_mulVec_single
    intro j
    have hv : X ^ 2 *ᵥ Pi.single j 1 ∈ R2 := ⟨Pi.single j 1, rfl⟩
    rw [← hspan, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨a, ha⟩
    rw [← Matrix.mulVec_mulVec, ← ha, Matrix.mulVec_smul, hc', smul_zero, Matrix.zero_mulVec]

private lemma comm_nilp_poly_of_cube_ne_zero {p : ℕ} [Fact p.Prime] {X Y : Mat4 p}
    (hcomm : X * Y = Y * X) (hX4 : X ^ 4 = 0) (hY4 : Y ^ 4 = 0) (hX3 : X ^ 3 ≠ 0) :
    ∃ c₁ c₂ c₃ : ZMod p, Y = c₁ • X + c₂ • X ^ 2 + c₃ • X ^ 3 := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Vec4 p, X ^ 3 *ᵥ v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hX3; apply Matrix.ext_of_mulVec_single; intro j
    rw [Matrix.zero_mulVec]; exact hall (Pi.single j 1)
  have hX_ge4 : ∀ k ≥ 4, X ^ k = 0 := fun k hk => by
    rw [← Nat.add_sub_of_le hk, pow_add, hX4, zero_mul]
  let v : Fin 4 → Vec4 p := fun i => X ^ i.1 *ᵥ v₀
  have hv_li : LinearIndependent (ZMod p) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul_sum : ∀ m : ℕ, X ^ m *ᵥ (∑ i : Fin 4, c i • v i) =
        ∑ i : Fin 4, c i • (X ^ (m + i.1) *ᵥ v₀) := fun m => by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, pow_add]
    have h0 : c 0 = 0 := by
      have h := congrArg (fun u => X ^ 3 *ᵥ u) hc
      rw [hmul_sum 3, Matrix.mulVec_zero, Fin.sum_univ_four] at h
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
        add_zero, hX_ge4 4 (by omega), hX_ge4 5 (by omega), hX_ge4 6 (by omega),
        Matrix.zero_mulVec, smul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hv₀
    have h1 : c 1 = 0 := by
      have h := congrArg (fun u => X ^ 2 *ᵥ u) hc
      rw [hmul_sum 2, Matrix.mulVec_zero, Fin.sum_univ_four] at h
      simp only [h0, zero_smul, zero_add, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
        hX_ge4 4 (by omega), hX_ge4 5 (by omega), Matrix.zero_mulVec, smul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hv₀
    have h2 : c 2 = 0 := by
      have h := congrArg (fun u => X ^ 1 *ᵥ u) hc
      rw [hmul_sum 1, Matrix.mulVec_zero, Fin.sum_univ_four] at h
      simp only [h0, h1, zero_smul, zero_add, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
        hX_ge4 4 (by omega), Matrix.zero_mulVec, smul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hv₀
    have h3 : c 3 = 0 := by
      rw [Fin.sum_univ_four] at hc
      simp only [h0, h1, h2, zero_smul, zero_add, v] at hc
      exact (smul_eq_zero.mp hc).resolve_right hv₀
    intro i; fin_cases i <;> assumption
  have hv_span : Submodule.span (ZMod p) (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hv_li, Fintype.card_fin]; simp [Vec4])
  have hYv₀ : Y *ᵥ v₀ ∈ Submodule.span (ZMod p) (Set.range v) := hv_span.symm ▸ trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hYv₀
  rcases hYv₀ with ⟨c, hc⟩
  let Q : Mat4 p := ∑ i : Fin 4, c i • X ^ i.1
  have hYQ : Y = Q := by
    have hpow_comm : ∀ m : ℕ, Y * X ^ m = X ^ m * Y := fun m => by
      induction m with
      | zero => simp
      | succ r ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← hcomm, ← mul_assoc]
    have hQ_mul : ∀ m : ℕ, Q *ᵥ (X ^ m *ᵥ v₀) = X ^ m *ᵥ (Q *ᵥ v₀) := fun m => by
      simp only [Q, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add, ← pow_add, add_comm]
    have hQv₀ : Q *ᵥ v₀ = Y *ᵥ v₀ := by
      simp only [Q, Matrix.sum_mulVec, Matrix.smul_mulVec]
      exact hc
    have hagree : ∀ j : Fin 4, Y *ᵥ v j = Q *ᵥ v j := fun j => by
      show Y *ᵥ (X ^ j.1 *ᵥ v₀) = Q *ᵥ (X ^ j.1 *ᵥ v₀)
      rw [hQ_mul, hQv₀, Matrix.mulVec_mulVec, hpow_comm, ← Matrix.mulVec_mulVec]
    apply Matrix.ext_of_mulVec_single
    intro j
    have hmem : Pi.single j (1 : ZMod p) ∈ Submodule.span (ZMod p) (Set.range v) := hv_span.symm ▸ trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨d, hd⟩
    rw [← hd, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hagree i]
  have hc0 : c 0 = 0 := by
    have hY_v3 : Y *ᵥ (X ^ 3 *ᵥ v₀) = c 0 • (X ^ 3 *ᵥ v₀) := by
      rw [hYQ]
      change (∑ i : Fin 4, c i • X ^ i.1) *ᵥ (X ^ 3 *ᵥ v₀) = c 0 • (X ^ 3 *ᵥ v₀)
      rw [Matrix.sum_mulVec, Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
        pow_zero, pow_one, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.one_mul,
        show X * X ^ 3 = 0 from by rw [← pow_succ']; exact hX4,
        show X ^ 2 * X ^ 3 = 0 from by rw [← pow_add]; exact hX_ge4 5 (by omega),
        show X ^ 3 * X ^ 3 = 0 from by rw [← pow_add]; exact hX_ge4 6 (by omega),
        Matrix.zero_mulVec, smul_zero, add_zero]
    have hpow : ∀ m : ℕ, Y ^ m *ᵥ (X ^ 3 *ᵥ v₀) = c 0 ^ m • (X ^ 3 *ᵥ v₀) := fun m => by
      induction m with
      | zero => simp
      | succ r ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hY_v3,
          smul_smul, mul_comm, ← pow_succ']
    have h4 := hpow 4
    rw [hY4, Matrix.zero_mulVec] at h4
    exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h4.symm).resolve_right hv₀)
  refine ⟨c 1, c 2, c 3, ?_⟩
  rw [hYQ]
  simp only [Q, Fin.sum_univ_four, hc0, zero_smul, zero_add, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 by rfl, pow_one]

private lemma comm_nilp_deg4_zero {p : ℕ} [Fact p.Prime] {X Y : Mat4 p}
    (hcomm : X * Y = Y * X) (hX4 : X ^ 4 = 0) (hY4 : Y ^ 4 = 0) :
    X ^ 3 * Y = 0 ∧ X ^ 2 * Y ^ 2 = 0 ∧ X * Y ^ 3 = 0 := by
  have hX_ge4 : ∀ k ≥ 4, X ^ k = 0 := fun k hk => by
    rw [← Nat.add_sub_of_le hk, pow_add, hX4, zero_mul]
  have hY_ge4 : ∀ k ≥ 4, Y ^ k = 0 := fun k hk => by
    rw [← Nat.add_sub_of_le hk, pow_add, hY4, zero_mul]
  have hpoly_deg4 : ∀ (M : Mat4 p) (c₁ c₂ c₃ : ZMod p), M ^ 4 = 0 →
      M ^ 3 * (c₁ • M + c₂ • M ^ 2 + c₃ • M ^ 3) = 0 ∧
      M ^ 2 * (c₁ • M + c₂ • M ^ 2 + c₃ • M ^ 3) ^ 2 = 0 ∧
      M * (c₁ • M + c₂ • M ^ 2 + c₃ • M ^ 3) ^ 3 = 0 := by
    intro M c₁ c₂ c₃ hM4
    have hM5 : M ^ 5 = 0 := by rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, hM4, zero_mul]
    have hM6 : M ^ 6 = 0 := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hM4, zero_mul]
    have h13 : M * M ^ 3 = 0 := by rw [← pow_succ']; exact hM4
    have h31 : M ^ 3 * M = 0 := by rw [← pow_succ]; exact hM4
    have h22 : M ^ 2 * M ^ 2 = 0 := by rw [← pow_add]; exact hM4
    have h23 : M ^ 2 * M ^ 3 = 0 := by rw [← pow_add]; exact hM5
    have h32 : M ^ 3 * M ^ 2 = 0 := by rw [← pow_add]; exact hM5
    have h33 : M ^ 3 * M ^ 3 = 0 := by rw [← pow_add]; exact hM6
    have h12 : M * M ^ 2 = M ^ 3 := by rw [← pow_succ']
    have h21 : M ^ 2 * M = M ^ 3 := by rw [← pow_succ]
    have h11 : M * M = M ^ 2 := (sq M).symm
    let P := c₁ • M + c₂ • M ^ 2 + c₃ • M ^ 3
    have hP2 : P ^ 2 = (c₁ * c₁) • M ^ 2 + (c₁ * c₂ + c₂ * c₁) • M ^ 3 := by
      rw [sq]
      simp only [P, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        h11, h12, h21, h13, h31, h22, h23, h32, h33, smul_zero, add_zero, add_smul]
      abel
    have hP3 : P ^ 3 = (c₁ * c₁ * c₁) • M ^ 3 := by
      rw [pow_succ, hP2]
      simp only [P, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        h21, h22, h23, h31, h32, h33, smul_zero, add_zero]
      rw [mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · simp only [mul_add, Matrix.mul_smul, h31, h32, h33, smul_zero, add_zero]
    · change M ^ 2 * P ^ 2 = 0
      rw [hP2]; simp only [mul_add, Matrix.mul_smul, h22, h23, smul_zero, add_zero]
    · change M * P ^ 3 = 0
      rw [hP3]; simp only [Matrix.mul_smul, h13, smul_zero]
  by_cases hX3 : X ^ 3 = 0
  · by_cases hY3 : Y ^ 3 = 0
    · obtain ⟨h1, _⟩ := comm_nilp_sq_mul_eq_zero hcomm hX3 hY4
      refine ⟨by rw [hX3, zero_mul], ?_, by rw [hY3, mul_zero]⟩
      calc X ^ 2 * Y ^ 2 = (X ^ 2 * Y) * Y := by rw [sq Y, mul_assoc]
        _ = 0 := by rw [h1, zero_mul]
    · obtain ⟨c₁, c₂, c₃, hX_eq⟩ := comm_nilp_poly_of_cube_ne_zero hcomm.symm hY4 hX4 hY3
      obtain ⟨h31, h22, h13⟩ := hpoly_deg4 Y c₁ c₂ c₃ hY4
      have hcomm22 : X ^ 2 * Y ^ 2 = Y ^ 2 * X ^ 2 := (Commute.pow_right (Commute.pow_left hcomm 2) 2).eq
      have hcomm13 : X * Y ^ 3 = Y ^ 3 * X := (Commute.pow_right hcomm 3).eq
      refine ⟨by rw [hX3, zero_mul], ?_, ?_⟩
      · rw [hcomm22, hX_eq]; exact h22
      · rw [hcomm13, hX_eq]; exact h31
  · obtain ⟨c₁, c₂, c₃, hY_eq⟩ := comm_nilp_poly_of_cube_ne_zero hcomm hX4 hY4 hX3
    obtain ⟨h31, h22, h13⟩ := hpoly_deg4 X c₁ c₂ c₃ hX4
    rw [hY_eq]; exact ⟨h31, h22, h13⟩

private lemma nonSquare_div_isSquare {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {η Δ : ZMod p} (hη : ¬ IsSquare η) (hΔ : ¬ IsSquare Δ) (hΔ0 : Δ ≠ 0) :
    ∃ c : ZMod p, c ≠ 0 ∧ c * c * η = Δ := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  have h2dvd : 2 ∣ p - 1 := by
    rcases hp_prime.odd_of_ne_two hp2 with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hη0 : η ≠ 0 := fun h => hη ⟨0, by simp [h]⟩
  obtain ⟨a, ha⟩ := hg (Units.mk0 η hη0); dsimp only at ha
  obtain ⟨b, hb⟩ := hg (Units.mk0 Δ hΔ0); dsimp only at hb
  have hodd_a : ¬ Even a := by
    rintro ⟨m, rfl⟩
    apply hη; refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
    rw [← Units.val_mul, ← zpow_add, ha]; rfl
  have hodd_b : ¬ Even b := by
    rintro ⟨m, rfl⟩
    apply hΔ; refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
    rw [← Units.val_mul, ← zpow_add, hb]; rfl
  have heven : Even (b - a) := by
    rw [Int.even_iff] at hodd_a hodd_b ⊢; omega
  rcases heven with ⟨m, hm⟩
  refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), Units.ne_zero _, ?_⟩
  have hmul : (g ^ m : (ZMod p)ˣ) * (g ^ m) * Units.mk0 η hη0 = Units.mk0 Δ hΔ0 := by
    rw [← ha, ← hb, ← zpow_add, ← zpow_add, ← hm, sub_add_cancel]
  exact congrArg Units.val hmul

/-! ### Section 5C: Universal `L * L = 0` Classification (`rep1..rep5`) -/

private lemma imageClass_eq_of_conj_pair {p : ℕ} [Fact p.Prime] {f g : Action p}
    (M₁ M₂ : (Mat4 p)ˣ)
    (hM₁ : M₁ ∈ f.val.range.map mulAutToGL.toMonoidHom)
    (hM₂ : M₂ ∈ f.val.range.map mulAutToGL.toMonoidHom)
    (h1 : M₁ ≠ 1) (h2 : ∀ k : ℕ, M₂ ≠ M₁ ^ k)
    (v : Fin 4 → Vec4 p) (hv : LinearIndependent (ZMod p) v)
    (A₁ B₁ : Mat4 p)
    (hA₁ : mulAutToMat (g.val (Multiplicative.ofAdd ![1, 0])) = 1 + A₁)
    (hB₁ : mulAutToMat (g.val (Multiplicative.ofAdd ![0, 1])) = 1 + B₁)
    (hconj₁ : ∀ j : Fin 4, (M₁.1 - 1) *ᵥ v j = ∑ i : Fin 4, A₁ i j • v i)
    (hconj₂ : ∀ j : Fin 4, (M₂.1 - 1) *ᵥ v j = ∑ i : Fin 4, B₁ i j • v i) :
    imageClass p f = imageClass p g := by
  let P := unitOfBasisVecs v hv
  refine imageClass_eq_of_gen_conj M₁ M₂ hM₁ hM₂ h1 h2 P ?_ ?_
  · have hEq : P⁻¹ * M₁ * P = mulAutToGL (g.val (Multiplicative.ofAdd ![1, 0])) := by
      apply Units.ext
      change P⁻¹.1 * M₁.1 * P.1 = mulAutToMat (g.val (Multiplicative.ofAdd ![1, 0]))
      rw [hA₁, show M₁.1 = 1 + (M₁.1 - 1) by abel]
      exact conj_one_add_of_mulVec_basis v hv (M₁.1 - 1) A₁ hconj₁
    rw [hEq]
    exact ⟨g.val (Multiplicative.ofAdd ![1, 0]), ⟨Multiplicative.ofAdd ![1, 0], rfl⟩, rfl⟩
  · have hEq : P⁻¹ * M₂ * P = mulAutToGL (g.val (Multiplicative.ofAdd ![0, 1])) := by
      apply Units.ext
      change P⁻¹.1 * M₂.1 * P.1 = mulAutToMat (g.val (Multiplicative.ofAdd ![0, 1]))
      rw [hB₁, show M₂.1 = 1 + (M₂.1 - 1) by abel]
      exact conj_one_add_of_mulVec_basis v hv (M₂.1 - 1) B₁ hconj₂
    rw [hEq]
    exact ⟨g.val (Multiplicative.ofAdd ![0, 1]), ⟨Multiplicative.ofAdd ![0, 1], rfl⟩, rfl⟩

private lemma li4_of_chain {p : ℕ} [Fact p.Prime] (v₀ v₁ v₂ v₃ : Vec4 p)
    (h0 : v₀ ≠ 0)
    (h1 : v₁ ∉ Submodule.span (ZMod p) ({v₀} : Set (Vec4 p)))
    (h2 : v₂ ∉ Submodule.span (ZMod p) ({v₀, v₁} : Set (Vec4 p)))
    (h3 : v₃ ∉ Submodule.span (ZMod p) ({v₀, v₁, v₂} : Set (Vec4 p))) :
    LinearIndependent (ZMod p) ![v₀, v₁, v₂, v₃] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_four] at hc
  change c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • v₃ = 0 at hc
  have hc3 : c 3 = 0 := by
    by_contra hne
    apply h3
    have hv3 : v₃ = (-((c 3)⁻¹ * c 0)) • v₀ + (-((c 3)⁻¹ * c 1)) • v₁ + (-((c 3)⁻¹ * c 2)) • v₂ := by
      have hscaled := congrArg ((c 3)⁻¹ • ·) hc
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hscaled
      calc v₃ = (((c 3)⁻¹ * c 0) • v₀ + ((c 3)⁻¹ * c 1) • v₁ + ((c 3)⁻¹ * c 2) • v₂ + v₃) -
            (((c 3)⁻¹ * c 0) • v₀ + ((c 3)⁻¹ * c 1) • v₁ + ((c 3)⁻¹ * c 2) • v₂) := by abel
        _ = 0 - (((c 3)⁻¹ * c 0) • v₀ + ((c 3)⁻¹ * c 1) • v₁ + ((c 3)⁻¹ * c 2) • v₂) := by rw [hscaled]
        _ = _ := by simp only [neg_smul]; abel
    rw [hv3]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rw [hc3, zero_smul, add_zero] at hc
  have hc2 : c 2 = 0 := by
    by_contra hne
    apply h2
    have hv2 : v₂ = (-((c 2)⁻¹ * c 0)) • v₀ + (-((c 2)⁻¹ * c 1)) • v₁ := by
      have hscaled := congrArg ((c 2)⁻¹ • ·) hc
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hscaled
      calc v₂ = (((c 2)⁻¹ * c 0) • v₀ + ((c 2)⁻¹ * c 1) • v₁ + v₂) -
            (((c 2)⁻¹ * c 0) • v₀ + ((c 2)⁻¹ * c 1) • v₁) := by abel
        _ = 0 - (((c 2)⁻¹ * c 0) • v₀ + ((c 2)⁻¹ * c 1) • v₁) := by rw [hscaled]
        _ = _ := by simp only [neg_smul]; abel
    rw [hv2]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rw [hc2, zero_smul, add_zero] at hc
  have hc1 : c 1 = 0 := by
    by_contra hne
    apply h1
    have hv1 : v₁ = (-((c 1)⁻¹ * c 0)) • v₀ := by
      have hscaled := congrArg ((c 1)⁻¹ • ·) hc
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hscaled
      calc v₁ = (((c 1)⁻¹ * c 0) • v₀ + v₁) - ((c 1)⁻¹ * c 0) • v₀ := by abel
        _ = 0 - ((c 1)⁻¹ * c 0) • v₀ := by rw [hscaled]
        _ = _ := by simp only [neg_smul]; abel
    rw [hv1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  rw [hc1, zero_smul, add_zero] at hc
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right h0
  intro i; fin_cases i <;> assumption

private lemma exists_not_mem_of_finrank_lt {p : ℕ} [Fact p.Prime]
    {S T : Submodule (ZMod p) (Vec4 p)} (h : Module.finrank (ZMod p) S < Module.finrank (ZMod p) T) :
    ∃ v ∈ T, v ∉ S := by
  by_contra hall
  push Not at hall
  have hle : T ≤ S := fun v hv => hall v hv
  exact absurd (Submodule.finrank_mono hle) (by omega)

private lemma exists_det_ne_zero_of_dim2 {p : ℕ} [Fact p.Prime]
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hM₁ : M₁ ≠ 0)
    (hdet : ∀ a b : ZMod p, (a • M₁ + b • M₂).det = 0) :
    (∃ u : Fin 2 → ZMod p, u ≠ 0 ∧ M₁ *ᵥ u = 0 ∧ M₂ *ᵥ u = 0) ∨
    (∃ w : Fin 2 → ZMod p, w ≠ 0 ∧ ∀ v : Fin 2 → ZMod p,
      (∃ c : ZMod p, M₁ *ᵥ v = c • w) ∧ (∃ d : ZMod p, M₂ *ᵥ v = d • w)) := by
  have hdet1 : M₁.det = 0 := by simpa using hdet 1 0
  have hdet2 : M₂.det = 0 := by simpa using hdet 0 1
  have hdet12 : (M₁ + M₂).det = 0 := by simpa using hdet 1 1
  have hker1 : ∃ u₀ : Fin 2 → ZMod p, u₀ ≠ 0 ∧ M₁ *ᵥ u₀ = 0 := by
    by_cases h00 : M₁ 0 0 ≠ 0 ∨ M₁ 0 1 ≠ 0
    · refine ⟨![M₁ 0 1, -M₁ 0 0], ?_, ?_⟩
      · intro h0
        rcases h00 with h | h
        · exact h (neg_eq_zero.mp (congrFun h0 1))
        · exact h (congrFun h0 0)
      · ext i
        match i with
        | 0 =>
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply]; ring
        | 1 =>
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply]
          rw [Matrix.det_fin_two] at hdet1; linear_combination -hdet1
    · push Not at h00
      have h10 : M₁ 1 0 ≠ 0 ∨ M₁ 1 1 ≠ 0 := by
        by_contra h1; push Not at h1; apply hM₁; ext i j
        match i, j with
        | 0, 0 => exact h00.1
        | 0, 1 => exact h00.2
        | 1, 0 => exact h1.1
        | 1, 1 => exact h1.2
      refine ⟨![M₁ 1 1, -M₁ 1 0], ?_, ?_⟩
      · intro h0
        rcases h10 with h | h
        · exact h (neg_eq_zero.mp (congrFun h0 1))
        · exact h (congrFun h0 0)
      · ext i
        match i with
        | 0 =>
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply, h00.1, h00.2, zero_mul, add_zero]
        | 1 =>
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply]; ring
  rcases hker1 with ⟨u₀, hu₀, hM₁u₀⟩
  by_cases hM₂u₀ : M₂ *ᵥ u₀ = 0
  · exact Or.inl ⟨u₀, hu₀, hM₁u₀, hM₂u₀⟩
  · right
    obtain ⟨u₁, hu₁⟩ : ∃ u₁ : Fin 2 → ZMod p, M₁ *ᵥ u₁ ≠ 0 := by
      by_contra hall; push Not at hall; apply hM₁; apply Matrix.ext_of_mulVec_single
      intro j; rw [Matrix.zero_mulVec]; exact hall (Pi.single j 1)
    let w := M₁ *ᵥ u₁
    have hdet_u : u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0 ≠ 0 := by
      intro hd
      have hdep : ∃ c : ZMod p, u₁ = c • u₀ := by
        by_cases h0 : u₀ 0 ≠ 0
        · refine ⟨u₁ 0 * (u₀ 0)⁻¹, ?_⟩
          ext i
          match i with
          | 0 => simp [h0]
          | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linear_combination hd
        · push Not at h0
          have h1 : u₀ 1 ≠ 0 := by
            intro h1; apply hu₀; ext i; match i with | 0 => exact h0 | 1 => exact h1
          refine ⟨u₁ 1 * (u₀ 1)⁻¹, ?_⟩
          ext i
          match i with
          | 0 =>
            simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
            rw [h0, zero_mul, zero_sub, neg_eq_zero] at hd
            exact (mul_eq_zero.mp hd).resolve_left h1
          | 1 => simp [h1]
      rcases hdep with ⟨c, rfl⟩
      rw [Matrix.mulVec_smul, hM₁u₀, smul_zero] at hu₁
      exact hu₁ rfl
    have hcol : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
        (M *ᵥ u₀) 0 * (M *ᵥ u₁) 1 - (M *ᵥ u₀) 1 * (M *ᵥ u₁) 0 =
        M.det * (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0) := fun M => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring
    have hcross : (M₂ *ᵥ u₀) 0 * w 1 - (M₂ *ᵥ u₀) 1 * w 0 = 0 := by
      have h12 := hcol (M₁ + M₂)
      have h2 := hcol M₂
      rw [hdet12, zero_mul] at h12
      rw [hdet2, zero_mul] at h2
      simp only [Matrix.add_mulVec, hM₁u₀, Pi.add_apply, Pi.zero_apply, zero_add] at h12
      linear_combination h12 - h2
    have hcross2 : (M₂ *ᵥ u₀) 0 * (M₂ *ᵥ u₁) 1 - (M₂ *ᵥ u₀) 1 * (M₂ *ᵥ u₁) 0 = 0 := by
      rw [hcol M₂, hdet2, zero_mul]
    have hprop : ∀ x y : Fin 2 → ZMod p, x ≠ 0 → x 0 * y 1 - x 1 * y 0 = 0 →
        ∃ c : ZMod p, y = c • x := by
      intro x y hx hxy
      by_cases h0 : x 0 ≠ 0
      · refine ⟨y 0 * (x 0)⁻¹, ?_⟩; ext i
        match i with
        | 0 => simp [h0]
        | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linear_combination hxy
      · push Not at h0
        have h1 : x 1 ≠ 0 := by
          intro h1; apply hx; ext i; match i with | 0 => exact h0 | 1 => exact h1
        refine ⟨y 1 * (x 1)⁻¹, ?_⟩; ext i
        match i with
        | 0 =>
          simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
          rw [h0, zero_mul, zero_sub, neg_eq_zero] at hxy
          exact (mul_eq_zero.mp hxy).resolve_left h1
        | 1 => simp [h1]
    obtain ⟨r, hr⟩ := hprop w (M₂ *ᵥ u₀) hu₁ (by linear_combination -hcross)
    obtain ⟨s, hs⟩ := hprop (M₂ *ᵥ u₀) (M₂ *ᵥ u₁) hM₂u₀ hcross2
    refine ⟨w, hu₁, fun v => ?_⟩
    have hv : ∃ α β : ZMod p, v = α • u₀ + β • u₁ := by
      let Δ := u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0
      refine ⟨(v 0 * u₁ 1 - v 1 * u₁ 0) * Δ⁻¹, (u₀ 0 * v 1 - u₀ 1 * v 0) * Δ⁻¹, ?_⟩
      ext i
      match i with
      | 0 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [Δ, hdet_u]; ring
      | 1 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [Δ, hdet_u]; ring
    rcases hv with ⟨α, β, rfl⟩
    refine ⟨⟨β, by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hM₁u₀, smul_zero, zero_add]⟩,
      ⟨α * r + β * (s * r), ?_⟩⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hs, hr, smul_smul, smul_smul,
      smul_smul, mul_assoc β s r, add_smul]

private lemma classify_sq_zero_has_eig {p : ℕ} [Fact p.Prime] (f : Action p) (A B : Mat4 p)
    (hgen_pair : ∀ (a₁ b₁ a₂ b₂ : ZMod p), a₁ * b₂ - a₂ * b₁ ≠ 0 →
      ∃ M₁ M₂ : (Mat4 p)ˣ,
        M₁ ∈ f.val.range.map mulAutToGL.toMonoidHom ∧
        M₂ ∈ f.val.range.map mulAutToGL.toMonoidHom ∧
        M₁.1 = 1 + (a₁ • A + b₁ • B) ∧
        M₂.1 = 1 + (a₂ • A + b₂ • B) ∧
        M₁ ≠ 1 ∧ ∀ k : ℕ, M₂ ≠ M₁ ^ k)
    (e₂ e₃ : Vec4 p) (a₁ b₁ a₂ b₂ : ZMod p) (T : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hdet_ab : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hA₁_f0 : (a₁ • A + b₁ • B) *ᵥ ((a₁ • A + b₁ • B) *ᵥ e₂) = 0)
    (hA₁_f1 : (a₁ • A + b₁ • B) *ᵥ ((a₁ • A + b₁ • B) *ᵥ e₃) = 0)
    (hB₁_f0 : (a₂ • A + b₂ • B) *ᵥ ((a₁ • A + b₁ • B) *ᵥ e₂) = 0)
    (hB₁_f1 : (a₂ • A + b₂ • B) *ᵥ ((a₁ • A + b₁ • B) *ᵥ e₃) = 0)
    (hB₁_f : ∀ u : Fin 2 → ZMod p,
      (a₂ • A + b₂ • B) *ᵥ (u 0 • e₂ + u 1 • e₃) =
        (T *ᵥ u) 0 • ((a₁ • A + b₁ • B) *ᵥ e₂) + (T *ᵥ u) 1 • ((a₁ • A + b₁ • B) *ᵥ e₃))
    (hT_not_scalar : ∀ lam : ZMod p, T ≠ lam • 1)
    (hvec_li_of_2x2 : ∀ u₁ u₂ : Fin 2 → ZMod p, u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0 →
      LinearIndependent (ZMod p)
        ![u₁ 0 • ((a₁ • A + b₁ • B) *ᵥ e₂) + u₁ 1 • ((a₁ • A + b₁ • B) *ᵥ e₃),
          u₂ 0 • ((a₁ • A + b₁ • B) *ᵥ e₂) + u₂ 1 • ((a₁ • A + b₁ • B) *ᵥ e₃),
          u₁ 0 • e₂ + u₁ 1 • e₃, u₂ 0 • e₂ + u₂ 1 • e₃])
    (lam₁ : ZMod p) (hlam₁ : (T - lam₁ • 1).det = 0) :
    imageClass p f = imageClass p (rep3 p) ∨ imageClass p f = imageClass p (rep4 p) := by
  let A₁ := a₁ • A + b₁ • B
  let B₁ := a₂ • A + b₂ • B
  let f₀ := A₁ *ᵥ e₂
  let f₁ := A₁ *ᵥ e₃
  have hA₁_f0' : A₁ *ᵥ f₀ = 0 := hA₁_f0
  have hA₁_f1' : A₁ *ᵥ f₁ = 0 := hA₁_f1
  have hB₁_f0' : B₁ *ᵥ f₀ = 0 := hB₁_f0
  have hB₁_f1' : B₁ *ᵥ f₁ = 0 := hB₁_f1
  have hB₁_f' : ∀ u : Fin 2 → ZMod p,
      B₁ *ᵥ (u 0 • e₂ + u 1 • e₃) = (T *ᵥ u) 0 • f₀ + (T *ᵥ u) 1 • f₁ := hB₁_f
  let N := T - lam₁ • 1
  have hN_ne : N ≠ 0 := fun h => hT_not_scalar lam₁ (sub_eq_zero.mp h)
  have hN_det : N.det = 0 := hlam₁
  by_cases htr : N 0 0 + N 1 1 = 0
  · right
    have hN_sq : N * N = 0 := by
      rw [Matrix.det_fin_two] at hN_det
      ext i j
      match i, j with
      | 0, 0 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
        linear_combination N 0 0 * htr - hN_det
      | 0, 1 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
        linear_combination N 0 1 * htr
      | 1, 0 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
        linear_combination N 1 0 * htr
      | 1, 1 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
        linear_combination N 1 1 * htr - hN_det
    obtain ⟨w, hNw⟩ : ∃ w : Fin 2 → ZMod p, N *ᵥ w ≠ 0 := by
      by_contra hall; push Not at hall; apply hN_ne; apply Matrix.ext_of_mulVec_single
      intro j; rw [Matrix.zero_mulVec]; exact hall (Pi.single j 1)
    let u₁ := N *ᵥ w
    let u₂ := w
    have hNu₁ : N *ᵥ u₁ = 0 := by rw [Matrix.mulVec_mulVec, hN_sq, Matrix.zero_mulVec]
    have hdu : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0 := by
      intro hd
      by_cases h0 : u₁ 0 ≠ 0
      · have hu2 : u₂ = (u₂ 0 * (u₁ 0)⁻¹) • u₁ := by
          ext i
          match i with
          | 0 => simp [h0]
          | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linear_combination hd
        apply hNw; rw [show w = u₂ by rfl, hu2, Matrix.mulVec_smul, hNu₁, smul_zero]
      · push Not at h0
        have h1 : u₁ 1 ≠ 0 := by
          intro h1; apply hNw; ext i; match i with | 0 => exact h0 | 1 => exact h1
        have hu2 : u₂ = (u₂ 1 * (u₁ 1)⁻¹) • u₁ := by
          ext i
          match i with
          | 0 =>
            simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
            rw [h0, zero_mul, zero_sub, neg_eq_zero] at hd
            exact (mul_eq_zero.mp hd).resolve_left h1
          | 1 => simp [h1]
        apply hNw; rw [show w = u₂ by rfl, hu2, Matrix.mulVec_smul, hNu₁, smul_zero]
    let v := ![u₁ 0 • f₀ + u₁ 1 • f₁, u₂ 0 • f₀ + u₂ 1 • f₁,
               u₁ 0 • e₂ + u₁ 1 • e₃, u₂ 0 • e₂ + u₂ 1 • e₃]
    have hv : LinearIndependent (ZMod p) v := hvec_li_of_2x2 u₁ u₂ hdu
    obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, h1, h2⟩ :=
      hgen_pair a₁ b₁ (a₂ - lam₁ * a₁) (b₂ - lam₁ * b₁)
        (by rw [show a₁ * (b₂ - lam₁ * b₁) - (a₂ - lam₁ * a₁) * b₁ = a₁ * b₂ - a₂ * b₁ by ring]; exact hdet_ab)
    refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ h1 h2 v hv
      (matE 0 2 + matE 1 3) (matE 0 3) (mulAutToMat_actionOfSqZero_e1 _ _ _ _ _ _ _)
      (mulAutToMat_actionOfSqZero_e2 _ _ _ _ _ _ _) ?_ ?_
    · intro j; rw [hM₁_eq, add_sub_cancel_left]
      match j with
      | 0 => simp [v, matE, show a₁ • A + b₁ • B = A₁ by rfl,
          Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_f0', hA₁_f1']
      | 1 => simp [v, matE, show a₁ • A + b₁ • B = A₁ by rfl,
          Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_f0', hA₁_f1']
      | 2 => simp [v, matE, show a₁ • A + b₁ • B = A₁ by rfl,
          Matrix.mulVec_add, Matrix.mulVec_smul, f₀, f₁]
      | 3 => simp [v, matE, show a₁ • A + b₁ • B = A₁ by rfl,
          Matrix.mulVec_add, Matrix.mulVec_smul, f₀, f₁]
    · intro j; rw [hM₂_eq, add_sub_cancel_left]
      have hlin : (a₂ - lam₁ * a₁) • A + (b₂ - lam₁ * b₁) • B = B₁ - lam₁ • A₁ := by
        simp only [A₁, B₁, sub_smul, smul_add, smul_smul]; abel
      rw [hlin]
      have hBA_u : ∀ u : Fin 2 → ZMod p,
          (B₁ - lam₁ • A₁) *ᵥ (u 0 • e₂ + u 1 • e₃) = (N *ᵥ u) 0 • f₀ + (N *ᵥ u) 1 • f₁ := fun u => by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hB₁_f', Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul]
        simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, f₀, f₁, sub_smul, smul_add, smul_smul]
        abel
      match j with
      | 0 => simp [v, matE, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_f0', hA₁_f1', hB₁_f0', hB₁_f1']
      | 1 => simp [v, matE, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_f0', hA₁_f1', hB₁_f0', hB₁_f1']
      | 2 => simp [v, matE, hBA_u u₁, hNu₁]
      | 3 => simp [v, matE, hBA_u u₂, u₁, u₂]
  · left
    let lam₂ := lam₁ + (N 0 0 + N 1 1)
    have hlam_ne : lam₂ ≠ lam₁ := fun h => htr (by linear_combination h)
    have hlam₂ : (T - lam₂ • 1).det = 0 := by
      have hT2 : T - lam₂ • 1 = N - (N 0 0 + N 1 1) • 1 := by
        simp only [N, lam₂, add_smul]; abel
      rw [hT2, Matrix.det_fin_two]
      rw [Matrix.det_fin_two] at hN_det
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        Fin.isValue, Fin.reduceEq, smul_eq_mul, mul_one, mul_zero, sub_zero]
      linear_combination hN_det
    have hker_of_det0 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.det = 0 →
        ∃ u : Fin 2 → ZMod p, u ≠ 0 ∧ M *ᵥ u = 0 := by
      intro M hMd
      by_cases h00 : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
      · refine ⟨![M 0 1, -M 0 0], ?_, ?_⟩
        · intro h0; rcases h00 with h | h
          · exact h (neg_eq_zero.mp (congrFun h0 1))
          · exact h (congrFun h0 0)
        · ext i
          match i with
          | 0 =>
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Pi.zero_apply]; ring
          | 1 =>
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Pi.zero_apply]
            rw [Matrix.det_fin_two] at hMd; linear_combination -hMd
      · push Not at h00
        by_cases h10 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0
        · refine ⟨![M 1 1, -M 1 0], ?_, ?_⟩
          · intro h0; rcases h10 with h | h
            · exact h (neg_eq_zero.mp (congrFun h0 1))
            · exact h (congrFun h0 0)
          · ext i
            match i with
            | 0 =>
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
                Matrix.cons_val_one, Pi.zero_apply, h00.1, h00.2, zero_mul, add_zero]
            | 1 =>
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
                Matrix.cons_val_one, Pi.zero_apply]; ring
        · push Not at h10
          refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
          ext i
          match i with
          | 0 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00.1, h00.2]
          | 1 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10.1, h10.2]
    obtain ⟨u₁, hu₁_ne, hu₁_ker⟩ := hker_of_det0 (T - lam₁ • 1) hlam₁
    obtain ⟨u₂, hu₂_ne, hu₂_ker⟩ := hker_of_det0 (T - lam₂ • 1) hlam₂
    have hTu₁ : T *ᵥ u₁ = lam₁ • u₁ := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu₁_ker; exact hu₁_ker
    have hTu₂ : T *ᵥ u₂ = lam₂ • u₂ := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu₂_ker; exact hu₂_ker
    have hdu : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0 := by
      intro hd
      have hdep : ∃ c : ZMod p, u₂ = c • u₁ := by
        by_cases h0 : u₁ 0 ≠ 0
        · refine ⟨u₂ 0 * (u₁ 0)⁻¹, ?_⟩; ext i
          match i with
          | 0 => simp [h0]
          | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linear_combination hd
        · push Not at h0
          have h1 : u₁ 1 ≠ 0 := by
            intro h1; apply hu₁_ne; ext i; match i with | 0 => exact h0 | 1 => exact h1
          refine ⟨u₂ 1 * (u₁ 1)⁻¹, ?_⟩; ext i
          match i with
          | 0 =>
            simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
            rw [h0, zero_mul, zero_sub, neg_eq_zero] at hd
            exact (mul_eq_zero.mp hd).resolve_left h1
          | 1 => simp [h1]
      rcases hdep with ⟨c, hc⟩
      have heq : (lam₂ - lam₁) • u₂ = 0 := by
        rw [sub_smul, ← hTu₂, hc, Matrix.mulVec_smul, hTu₁, smul_smul, smul_smul, mul_comm, sub_self]
      exact hlam_ne (sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hu₂_ne))
    let v := ![u₁ 0 • f₀ + u₁ 1 • f₁, u₂ 0 • f₀ + u₂ 1 • f₁,
               u₁ 0 • e₂ + u₁ 1 • e₃, u₂ 0 • e₂ + u₂ 1 • e₃]
    have hv : LinearIndependent (ZMod p) v := hvec_li_of_2x2 u₁ u₂ hdu
    let d := (lam₁ - lam₂)⁻¹
    have hd0 : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
    let c₁a := d * (a₂ - lam₂ * a₁)
    let c₁b := d * (b₂ - lam₂ * b₁)
    let c₂a := a₁ - c₁a
    let c₂b := b₁ - c₁b
    have hdet_c : c₁a * c₂b - c₂a * c₁b ≠ 0 := by
      have h1 : c₁a * c₂b - c₂a * c₁b = -d * (a₁ * b₂ - a₂ * b₁) := by
        simp only [c₁a, c₁b, c₂a, c₂b]; ring
      rw [h1]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hd0)) hdet_ab
    obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, h1, h2⟩ := hgen_pair c₁a c₁b c₂a c₂b hdet_c
    have hC1 : c₁a • A + c₁b • B = d • (B₁ - lam₂ • A₁) := by
      simp only [c₁a, c₁b, A₁, B₁, mul_sub, sub_smul, smul_add, smul_sub, smul_smul]; abel
    have hC2 : c₂a • A + c₂b • B = A₁ - d • (B₁ - lam₂ • A₁) := by
      simp only [c₂a, c₂b, ← hC1, A₁, sub_smul]; abel
    have hv0 : v 0 = u₁ 0 • f₀ + u₁ 1 • f₁ := rfl
    have hv1 : v 1 = u₂ 0 • f₀ + u₂ 1 • f₁ := rfl
    have hv2 : v 2 = u₁ 0 • e₂ + u₁ 1 • e₃ := rfl
    have hv3 : v 3 = u₂ 0 • e₂ + u₂ 1 • e₃ := rfl
    refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ h1 h2 v hv
      (matE 0 2) (matE 1 3) (mulAutToMat_actionOfSqZero_e1 _ _ _ _ _ _ _)
      (mulAutToMat_actionOfSqZero_e2 _ _ _ _ _ _ _) ?_ ?_
    · intro j; rw [hM₁_eq, add_sub_cancel_left, hC1]
      match j with
      | 0 => simp [hv0, matE, Matrix.smul_mulVec, Matrix.sub_mulVec,
          Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_f0', hA₁_f1', hB₁_f0', hB₁_f1']
      | 1 => simp [hv1, matE, Matrix.smul_mulVec, Matrix.sub_mulVec,
          Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_f0', hA₁_f1', hB₁_f0', hB₁_f1']
      | 2 =>
        rw [hv2, Fin.sum_univ_four, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
          hB₁_f' u₁, hTu₁]
        simp only [hv0, matE, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
          false_and, and_self, one_smul, zero_smul, add_zero,
          Matrix.mulVec_add, Matrix.mulVec_smul, f₀, f₁, Pi.smul_apply, smul_eq_mul]
        rw [show (lam₁ * u₁ 0) • (A₁ *ᵥ e₂) + (lam₁ * u₁ 1) • (A₁ *ᵥ e₃) -
            lam₂ • (u₁ 0 • (A₁ *ᵥ e₂) + u₁ 1 • (A₁ *ᵥ e₃)) =
            (lam₁ - lam₂) • (u₁ 0 • (A₁ *ᵥ e₂) + u₁ 1 • (A₁ *ᵥ e₃)) by
          simp only [sub_smul, sub_mul, smul_add, smul_smul]; abel]
        rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
      | 3 =>
        rw [hv3, Fin.sum_univ_four, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
          hB₁_f' u₂, hTu₂]
        simp only [matE, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
          and_false, ↓reduceIte, zero_smul, add_zero,
          Matrix.mulVec_add, Matrix.mulVec_smul, f₀, f₁, Pi.smul_apply, smul_eq_mul]
        rw [show (lam₂ * u₂ 0) • (A₁ *ᵥ e₂) + (lam₂ * u₂ 1) • (A₁ *ᵥ e₃) -
            lam₂ • (u₂ 0 • (A₁ *ᵥ e₂) + u₂ 1 • (A₁ *ᵥ e₃)) = 0 by
          simp only [smul_add, smul_smul]; abel, smul_zero]
    · intro j; rw [hM₂_eq, add_sub_cancel_left, hC2]
      match j with
      | 0 => simp [hv0, matE, Matrix.smul_mulVec, Matrix.sub_mulVec,
          Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_f0', hA₁_f1', hB₁_f0', hB₁_f1']
      | 1 => simp [hv1, matE, Matrix.smul_mulVec, Matrix.sub_mulVec,
          Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_f0', hA₁_f1', hB₁_f0', hB₁_f1']
      | 2 =>
        rw [hv2, Fin.sum_univ_four, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
          Matrix.smul_mulVec, hB₁_f' u₁, hTu₁]
        simp only [matE, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
          and_false, ↓reduceIte, zero_smul, add_zero,
          Matrix.mulVec_add, Matrix.mulVec_smul, f₀, f₁, Pi.smul_apply, smul_eq_mul]
        rw [show (lam₁ * u₁ 0) • (A₁ *ᵥ e₂) + (lam₁ * u₁ 1) • (A₁ *ᵥ e₃) -
            lam₂ • (u₁ 0 • (A₁ *ᵥ e₂) + u₁ 1 • (A₁ *ᵥ e₃)) =
            (lam₁ - lam₂) • (u₁ 0 • (A₁ *ᵥ e₂) + u₁ 1 • (A₁ *ᵥ e₃)) by
          simp only [sub_smul, sub_mul, smul_add, smul_smul]; abel]
        rw [smul_smul, inv_mul_cancel₀ hd0, one_smul, sub_self]
      | 3 =>
        rw [hv3, Fin.sum_univ_four, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
          Matrix.smul_mulVec, hB₁_f' u₂, hTu₂]
        simp only [hv1, matE, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
          false_and, and_self, one_smul, zero_smul, add_zero, zero_add,
          Matrix.mulVec_add, Matrix.mulVec_smul, f₀, f₁, Pi.smul_apply, smul_eq_mul]
        rw [show (lam₂ * u₂ 0) • (A₁ *ᵥ e₂) + (lam₂ * u₂ 1) • (A₁ *ᵥ e₃) -
            lam₂ • (u₂ 0 • (A₁ *ᵥ e₂) + u₂ 1 • (A₁ *ᵥ e₃)) = 0 by
          simp only [smul_add, smul_smul]; abel, smul_zero, sub_zero]

private lemma classify_sq_zero_common {p : ℕ} [Fact p.Prime] (f : Action p) (A B : Mat4 p)
    (hA2 : A ^ 2 = 0) (hB2 : B ^ 2 = 0) (hAB : A * B = 0) (hBA : B * A = 0)
    (hlindep : ∀ a b : ZMod p, a • A + b • B = 0 → a = 0 ∧ b = 0)
    (hmem : ∀ a b : ZMod p, ∃ M ∈ f.val.range.map mulAutToGL.toMonoidHom, M.1 = 1 + (a • A + b • B)) :
    imageClass p f = imageClass p (rep1 p) ∨
    imageClass p f = imageClass p (rep2 p) ∨
    imageClass p f = imageClass p (rep3 p) ∨
    imageClass p f = imageClass p (rep4 p) ∨
    ∃ (v : Fin 4 → Vec4 p) (_ : LinearIndependent (ZMod p) v)
      (a₁ b₁ a₂ b₂ : ZMod p) (T : Matrix (Fin 2) (Fin 2) (ZMod p)),
      (a₁ * b₂ - a₂ * b₁ ≠ 0) ∧
      (∀ lam : ZMod p, (T - lam • 1).det ≠ 0) ∧
      ((a₁ • A + b₁ • B) *ᵥ v 0 = 0 ∧ (a₁ • A + b₁ • B) *ᵥ v 1 = 0 ∧
        (a₁ • A + b₁ • B) *ᵥ v 2 = v 0 ∧ (a₁ • A + b₁ • B) *ᵥ v 3 = v 1) ∧
      ((a₂ • A + b₂ • B) *ᵥ v 0 = 0 ∧ (a₂ • A + b₂ • B) *ᵥ v 1 = 0 ∧
        (a₂ • A + b₂ • B) *ᵥ v 2 = T 0 0 • v 0 + T 1 0 • v 1 ∧
        (a₂ • A + b₂ • B) *ᵥ v 3 = T 0 1 • v 0 + T 1 1 • v 1) := by
  have hgen_pair : ∀ (a₁ b₁ a₂ b₂ : ZMod p), a₁ * b₂ - a₂ * b₁ ≠ 0 →
      ∃ M₁ M₂ : (Mat4 p)ˣ,
        M₁ ∈ f.val.range.map mulAutToGL.toMonoidHom ∧
        M₂ ∈ f.val.range.map mulAutToGL.toMonoidHom ∧
        M₁.1 = 1 + (a₁ • A + b₁ • B) ∧
        M₂.1 = 1 + (a₂ • A + b₂ • B) ∧
        M₁ ≠ 1 ∧ ∀ k : ℕ, M₂ ≠ M₁ ^ k := by
    intro a₁ b₁ a₂ b₂ hdet
    obtain ⟨M₁, hM₁, hM₁_eq⟩ := hmem a₁ b₁
    obtain ⟨M₂, hM₂, hM₂_eq⟩ := hmem a₂ b₂
    have hN1_sq : (a₁ • A + b₁ • B) ^ 2 = 0 := by
      rw [sq, add_mul, mul_add, mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← sq A, ← sq B, hA2, hB2, hAB, hBA]
      simp
    have hM₁_ne : M₁ ≠ 1 := by
      intro h1
      have := congrArg Units.val h1
      rw [hM₁_eq, Units.val_one, add_eq_left] at this
      obtain ⟨ha1, hb1⟩ := hlindep a₁ b₁ this
      rw [ha1, hb1] at hdet; simp at hdet
    have hM₂_ne : ∀ k : ℕ, M₂ ≠ M₁ ^ k := by
      intro k hk
      have h1 := congrArg Units.val hk
      rw [Units.val_pow_eq_pow_val, hM₂_eq, hM₁_eq, one_add_pow_of_sq_zero hN1_sq] at h1
      have h2 : (a₂ - (k : ZMod p) * a₁) • A + (b₂ - (k : ZMod p) * b₁) • B = 0 := by
        have h3 : a₂ • A + b₂ • B = (k : ZMod p) • (a₁ • A + b₁ • B) := add_left_cancel h1
        rw [smul_add, smul_smul, smul_smul] at h3
        rw [sub_smul, sub_smul]
        calc a₂ • A - ((k : ZMod p) * a₁) • A + (b₂ • B - ((k : ZMod p) * b₁) • B)
            = (a₂ • A + b₂ • B) - (((k : ZMod p) * a₁) • A + ((k : ZMod p) * b₁) • B) := by abel
          _ = 0 := sub_eq_zero.mpr h3
      obtain ⟨ha, hb⟩ := hlindep _ _ h2
      have ha' : a₂ = (k : ZMod p) * a₁ := sub_eq_zero.mp ha
      have hb' : b₂ = (k : ZMod p) * b₁ := sub_eq_zero.mp hb
      apply hdet; rw [ha', hb']; ring
    exact ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, hM₁_ne, hM₂_ne⟩
  let I : Submodule (ZMod p) (Vec4 p) := LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin
  let K : Submodule (ZMod p) (Vec4 p) := LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin
  have hIK : I ≤ K := by
    intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨w₁, rfl⟩, _, ⟨w₂, rfl⟩, rfl⟩
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · change A *ᵥ (A *ᵥ w₁ + B *ᵥ w₂) = 0
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← sq, hA2, hAB, Matrix.zero_mulVec, add_zero]
    · change B *ᵥ (A *ᵥ w₁ + B *ᵥ w₂) = 0
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← sq, hB2, hBA, Matrix.zero_mulVec, add_zero]
  have hA_ne : A ≠ 0 := fun h => by
    have := (hlindep 1 0 (by simp [h])).1; exact one_ne_zero this
  have hI_pos : 1 ≤ Module.finrank (ZMod p) I := by
    by_contra h0
    have hbot : I = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply hA_ne; apply Matrix.ext_of_mulVec_single; intro j
    have hmemI : A *ᵥ Pi.single j 1 ∈ I := Submodule.mem_sup_left ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot (ZMod p)] at hmemI
    rw [Matrix.zero_mulVec]; exact hmemI
  have hK_le3 : Module.finrank (ZMod p) K ≤ 3 := by
    by_contra h4
    have hdim4 : Module.finrank (ZMod p) (Vec4 p) = 4 := by simp [Vec4]
    have hle4 : Module.finrank (ZMod p) K ≤ 4 := (Submodule.finrank_le K).trans_eq hdim4
    have htop : K = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hdim4]; omega)
    apply hA_ne; apply Matrix.ext_of_mulVec_single; intro j
    have hmemK : Pi.single j (1 : ZMod p) ∈ K := htop.symm ▸ trivial
    have hA0 : A *ᵥ Pi.single j 1 = 0 := hmemK.1
    rw [Matrix.zero_mulVec]; exact hA0
  have hIK_fr : Module.finrank (ZMod p) I ≤ Module.finrank (ZMod p) K := Submodule.finrank_mono hIK
  by_cases hI1 : Module.finrank (ZMod p) I = 1
  · right; left
    obtain ⟨e₀, he₀I, he₀_ne⟩ : ∃ e₀ ∈ I, e₀ ≠ 0 := by
      have hne : I ≠ ⊥ := fun h => by rw [h, finrank_bot] at hI1; omega
      by_contra hall; push Not at hall
      exact hne (eq_bot_iff.mpr fun v hv => (Submodule.mem_bot (ZMod p)).mpr (hall v hv))
    have hI_span : Submodule.span (ZMod p) {e₀} = I :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₀I))
        (by rw [finrank_span_singleton he₀_ne, hI1])
    have hA_sc : ∀ v : Vec4 p, ∃ c : ZMod p, A *ᵥ v = c • e₀ := fun v => by
      have : A *ᵥ v ∈ Submodule.span (ZMod p) {e₀} := hI_span.symm ▸ Submodule.mem_sup_left ⟨v, rfl⟩
      rcases Submodule.mem_span_singleton.mp this with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
    have hB_sc : ∀ v : Vec4 p, ∃ c : ZMod p, B *ᵥ v = c • e₀ := fun v => by
      have : B *ᵥ v ∈ Submodule.span (ZMod p) {e₀} := hI_span.symm ▸ Submodule.mem_sup_right ⟨v, rfl⟩
      rcases Submodule.mem_span_singleton.mp this with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
    choose α hα using hA_sc
    choose β hβ using hB_sc
    have hα_lin : ∀ u w : Vec4 p, α (u + w) = α u + α w := fun u w => by
      have h : (α (u + w) - (α u + α w)) • e₀ = 0 := by
        rw [sub_smul, add_smul, ← hα, ← hα, ← hα, Matrix.mulVec_add, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right he₀_ne)
    have hβ_lin : ∀ u w : Vec4 p, β (u + w) = β u + β w := fun u w => by
      have h : (β (u + w) - (β u + β w)) • e₀ = 0 := by
        rw [sub_smul, add_smul, ← hβ, ← hβ, ← hβ, Matrix.mulVec_add, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right he₀_ne)
    have hα_smul : ∀ (c : ZMod p) (u : Vec4 p), α (c • u) = c * α u := fun c u => by
      have h : (α (c • u) - c * α u) • e₀ = 0 := by
        rw [sub_smul, mul_smul, ← hα, ← hα, Matrix.mulVec_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right he₀_ne)
    have hβ_smul : ∀ (c : ZMod p) (u : Vec4 p), β (c • u) = c * β u := fun c u => by
      have h : (β (c • u) - c * β u) • e₀ = 0 := by
        rw [sub_smul, mul_smul, ← hβ, ← hβ, Matrix.mulVec_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right he₀_ne)
    have hdual : ∃ e₂ e₃ : Vec4 p, α e₂ = 1 ∧ β e₂ = 0 ∧ α e₃ = 0 ∧ β e₃ = 1 := by
      have hnot_dep : ¬ (∀ v, β v = 0 → α v = 0) := by
        intro hdep
        have hB_ne : B ≠ 0 := fun h => one_ne_zero (hlindep 0 1 (by simp [h])).2
        obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
          by_contra hall; push Not at hall; apply hB_ne; apply Matrix.ext_of_mulVec_single
          intro j; rw [hβ, hall, zero_smul, Matrix.zero_mulVec]
        let c := α u * (β u)⁻¹
        have hAB_dep : (1 : ZMod p) • A + (-c) • B = 0 := by
          apply Matrix.ext_of_mulVec_single; intro j
          let w := Pi.single j (1 : ZMod p) - (β (Pi.single j 1) * (β u)⁻¹) • u
          have hβw : β w = 0 := by
            rw [show w = Pi.single j 1 + (-(β (Pi.single j 1) * (β u)⁻¹)) • u by simp [w, sub_eq_add_neg]]
            rw [hβ_lin, hβ_smul]; field_simp [hu]; ring
          have hαw := hdep w hβw
          rw [show w = Pi.single j 1 + (-(β (Pi.single j 1) * (β u)⁻¹)) • u by simp [w, sub_eq_add_neg]] at hαw
          rw [hα_lin, hα_smul] at hαw
          have hαj : α (Pi.single j 1) = c * β (Pi.single j 1) := by
            simp only [c]; linear_combination hαw
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_smul, hα, hβ, hαj,
            Matrix.zero_mulVec, neg_smul, smul_smul]; abel
        exact one_ne_zero (hlindep 1 (-c) hAB_dep).1
      push Not at hnot_dep
      rcases hnot_dep with ⟨u₂, hβu₂, hαu₂⟩
      let e₂ := (α u₂)⁻¹ • u₂
      have he₂α : α e₂ = 1 := by rw [hα_smul, inv_mul_cancel₀ hαu₂]
      have he₂β : β e₂ = 0 := by rw [hβ_smul, hβu₂, mul_zero]
      have hB_ne : B ≠ 0 := fun h => one_ne_zero (hlindep 0 1 (by simp [h])).2
      obtain ⟨u₃, hβu₃⟩ : ∃ u₃, β u₃ ≠ 0 := by
        by_contra hall; push Not at hall; apply hB_ne; apply Matrix.ext_of_mulVec_single
        intro j; rw [hβ, hall, zero_smul, Matrix.zero_mulVec]
      let e₃ := (β u₃)⁻¹ • (u₃ + (-α u₃) • e₂)
      have he₃α : α e₃ = 0 := by rw [hα_smul, hα_lin, hα_smul, he₂α]; ring
      have he₃β : β e₃ = 1 := by rw [hβ_smul, hβ_lin, hβ_smul, he₂β, mul_zero, add_zero, inv_mul_cancel₀ hβu₃]
      exact ⟨e₂, e₃, he₂α, he₂β, he₃α, he₃β⟩
    rcases hdual with ⟨e₂, e₃, hα2, hβ2, hα3, hβ3⟩
    have hK_fr : 2 ≤ Module.finrank (ZMod p) K := by
      let φ : Vec4 p →ₗ[ZMod p] (ZMod p × ZMod p) :=
        { toFun := fun v => (α v, β v)
          map_add' := fun u w => Prod.ext (hα_lin u w) (hβ_lin u w)
          map_smul' := fun c u => Prod.ext (hα_smul c u) (hβ_smul c u) }
      have hker : LinearMap.ker φ = K := by
        ext v; simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
          K, Submodule.mem_inf, Matrix.mulVecLin_apply, hα, hβ, smul_eq_zero, he₀_ne, or_false]
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hrg : Module.finrank (ZMod p) (LinearMap.range φ) ≤ 2 := by
        have := Submodule.finrank_le (LinearMap.range φ)
        simpa [Module.finrank_prod] using this
      have hdim4 : Module.finrank (ZMod p) (Vec4 p) = 4 := by simp [Vec4]
      rw [hker, hdim4] at hrn
      omega
    obtain ⟨e₁, he₁K, he₁_not⟩ : ∃ e₁ ∈ K, e₁ ∉ Submodule.span (ZMod p) ({e₀} : Set (Vec4 p)) :=
      exists_not_mem_of_finrank_lt (by rw [finrank_span_singleton he₀_ne]; omega)
    have he₀K : e₀ ∈ K := hIK he₀I
    have hα0 : α e₀ = 0 := (smul_eq_zero.mp (hα e₀ ▸ he₀K.1)).resolve_right he₀_ne
    have hβ0 : β e₀ = 0 := (smul_eq_zero.mp (hβ e₀ ▸ he₀K.2)).resolve_right he₀_ne
    have hα1 : α e₁ = 0 := (smul_eq_zero.mp (hα e₁ ▸ he₁K.1)).resolve_right he₀_ne
    have hβ1 : β e₁ = 0 := (smul_eq_zero.mp (hβ e₁ ▸ he₁K.2)).resolve_right he₀_ne
    have hli : LinearIndependent (ZMod p) ![e₀, e₁, e₂, e₃] := by
      refine li4_of_chain e₀ e₁ e₂ e₃ he₀_ne he₁_not ?_ ?_
      · intro hmem2
        have hle : Submodule.span (ZMod p) ({e₀, e₁} : Set (Vec4 p)) ≤ K := by
          rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
        have h2K : e₂ ∈ K := hle hmem2
        have : α e₂ = 0 := (smul_eq_zero.mp (hα e₂ ▸ h2K.1)).resolve_right he₀_ne
        exact one_ne_zero (hα2.symm.trans this)
      · intro hmem3
        have hle : Submodule.span (ZMod p) ({e₀, e₁, e₂} : Set (Vec4 p)) ≤ LinearMap.ker B.mulVecLin := by
          rw [Submodule.span_le]; rintro x (rfl | rfl | rfl)
          · exact he₀K.2
          · exact he₁K.2
          · change B *ᵥ x = 0; rw [hβ, hβ2, zero_smul]
        have h3K : B *ᵥ e₃ = 0 := hle hmem3
        have : β e₃ = 0 := (smul_eq_zero.mp (hβ e₃ ▸ h3K)).resolve_right he₀_ne
        exact one_ne_zero (hβ3.symm.trans this)
    obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, h1, h2⟩ := hgen_pair 1 0 0 1 (by simp)
    refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ h1 h2 ![e₀, e₁, e₂, e₃] hli
      (matE 0 2) (matE 0 3) (mulAutToMat_actionOfSqZero_e1 _ _ _ _ _ _ _)
      (mulAutToMat_actionOfSqZero_e2 _ _ _ _ _ _ _) ?_ ?_
    · intro j; rw [hM₁_eq, add_sub_cancel_left]; simp only [one_smul, zero_smul, add_zero]
      fin_cases j <;> simp [matE, hα, hα0, hα1, hα2, hα3]
    · intro j; rw [hM₂_eq, add_sub_cancel_left]; simp only [one_smul, zero_smul, zero_add]
      fin_cases j <;> simp [matE, hβ, hβ0, hβ1, hβ2, hβ3]
  · by_cases hK3 : Module.finrank (ZMod p) K = 3
    · left
      obtain ⟨e₃, _, he₃_not⟩ : ∃ e₃ ∈ (⊤ : Submodule (ZMod p) (Vec4 p)), e₃ ∉ K :=
        exists_not_mem_of_finrank_lt (by simp [Vec4, hK3])
      have hK_top : K ⊔ Submodule.span (ZMod p) {e₃} = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        have hinf : K ⊓ Submodule.span (ZMod p) {e₃} = ⊥ := by
          rw [eq_bot_iff]; rintro v ⟨hvK, hv3⟩
          rcases Submodule.mem_span_singleton.mp hv3 with ⟨c, rfl⟩
          rw [Submodule.mem_bot (ZMod p)]
          by_cases hc : c = 0
          · simp [hc]
          · exfalso; apply he₃_not
            simpa [hc] using K.smul_mem c⁻¹ hvK
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span (ZMod p) {e₃})
        have he3_ne : e₃ ≠ 0 := fun h => he₃_not (h ▸ K.zero_mem)
        rw [hinf, finrank_bot, add_zero, hK3, finrank_span_singleton he3_ne] at hmod
        simpa [Vec4] using hmod
      let e₀ := A *ᵥ e₃
      let e₁ := B *ᵥ e₃
      have hAB_e3 : ∀ a b : ZMod p, a • e₀ + b • e₁ = 0 → a = 0 ∧ b = 0 := by
        intro a b hab
        apply hlindep a b
        apply Matrix.ext_of_mulVec_single; intro j
        have hmemj : Pi.single j (1 : ZMod p) ∈ K ⊔ Submodule.span (ZMod p) {e₃} := hK_top.symm ▸ trivial
        rcases Submodule.mem_sup.mp hmemj with ⟨u, huK, _, hw3, hsum⟩
        rcases Submodule.mem_span_singleton.mp hw3 with ⟨c, rfl⟩
        have huA : A *ᵥ u = 0 := huK.1
        have huB : B *ᵥ u = 0 := huK.2
        rw [← hsum, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.add_mulVec,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          huA, huB, smul_zero, smul_zero, add_zero, zero_add, Matrix.zero_mulVec]
        simpa [e₀, e₁, smul_add, smul_smul, mul_comm] using congrArg (c • ·) hab
      have he₀_ne : e₀ ≠ 0 := fun h => one_ne_zero (hAB_e3 1 0 (by simp [h])).1
      have he₁_not : e₁ ∉ Submodule.span (ZMod p) ({e₀} : Set (Vec4 p)) := by
        intro hmem1; rcases Submodule.mem_span_singleton.mp hmem1 with ⟨c, hc⟩
        exact one_ne_zero (hAB_e3 (-c) 1 (by rw [neg_smul, one_smul, hc]; abel)).2
      have he₀K : e₀ ∈ K := hIK (Submodule.mem_sup_left ⟨e₃, rfl⟩)
      have he₁K : e₁ ∈ K := hIK (Submodule.mem_sup_right ⟨e₃, rfl⟩)
      have hspan01_fr : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({e₀, e₁} : Set (Vec4 p))) = 2 := by
        have hli2 : LinearIndependent (ZMod p) ![e₀, e₁] := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          rw [Fin.sum_univ_two] at hc
          obtain ⟨h0, h1⟩ := hAB_e3 (c 0) (c 1) hc
          intro i; fin_cases i <;> assumption
        have hrg : Set.range (![e₀, e₁] : Fin 2 → Vec4 p) = {e₀, e₁} := by
          ext x; simp; tauto
        rw [← hrg, finrank_span_eq_card hli2, Fintype.card_fin]
      obtain ⟨e₂, he₂K, he₂_not⟩ : ∃ e₂ ∈ K, e₂ ∉ Submodule.span (ZMod p) ({e₀, e₁} : Set (Vec4 p)) :=
        exists_not_mem_of_finrank_lt (by rw [hspan01_fr, hK3]; omega)
      have hli : LinearIndependent (ZMod p) ![e₀, e₁, e₂, e₃] := by
        refine li4_of_chain e₀ e₁ e₂ e₃ he₀_ne he₁_not he₂_not ?_
        intro hmem3
        have hle : Submodule.span (ZMod p) ({e₀, e₁, e₂} : Set (Vec4 p)) ≤ K := by
          rw [Submodule.span_le]; rintro x (rfl | rfl | rfl) <;> assumption
        exact he₃_not (hle hmem3)
      obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, h1, h2⟩ := hgen_pair 1 0 0 1 (by simp)
      have he₀A : A *ᵥ e₀ = 0 := he₀K.1
      have he₁A : A *ᵥ e₁ = 0 := he₁K.1
      have he₂A : A *ᵥ e₂ = 0 := he₂K.1
      have he₀B : B *ᵥ e₀ = 0 := he₀K.2
      have he₁B : B *ᵥ e₁ = 0 := he₁K.2
      have he₂B : B *ᵥ e₂ = 0 := he₂K.2
      refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ h1 h2 ![e₀, e₁, e₂, e₃] hli
        (matE 0 3) (matE 1 3) (mulAutToMat_actionOfSqZero_e1 _ _ _ _ _ _ _)
        (mulAutToMat_actionOfSqZero_e2 _ _ _ _ _ _ _) ?_ ?_
      · intro j; rw [hM₁_eq, add_sub_cancel_left]; simp only [one_smul, zero_smul, add_zero]
        fin_cases j <;> simp [matE, he₀A, he₁A, he₂A, e₀]
      · intro j; rw [hM₂_eq, add_sub_cancel_left]; simp only [one_smul, zero_smul, zero_add]
        fin_cases j <;> simp [matE, he₀B, he₁B, he₂B, e₁]
    · have hI2 : Module.finrank (ZMod p) I = 2 := by omega
      have hK2 : Module.finrank (ZMod p) K = 2 := by omega
      have hI_eq_K : I = K := Submodule.eq_of_le_of_finrank_eq hIK (by omega)
      obtain ⟨e₀, he₀K, he₀_ne⟩ : ∃ e₀ ∈ K, e₀ ≠ 0 := by
        have hne : K ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK2; omega
        by_contra hall; push Not at hall
        exact hne (eq_bot_iff.mpr fun v hv => (Submodule.mem_bot (ZMod p)).mpr (hall v hv))
      obtain ⟨e₁, he₁K, he₁_not⟩ : ∃ e₁ ∈ K, e₁ ∉ Submodule.span (ZMod p) ({e₀} : Set (Vec4 p)) :=
        exists_not_mem_of_finrank_lt (by rw [finrank_span_singleton he₀_ne, hK2]; omega)
      have hK_span : Submodule.span (ZMod p) ({e₀, e₁} : Set (Vec4 p)) = K := by
        have hli2 : LinearIndependent (ZMod p) ![e₀, e₁] := by
          rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
          change c 0 • e₀ + c 1 • e₁ = 0 at hc
          have hc1 : c 1 = 0 := by
            by_contra h1; apply he₁_not
            have : e₁ = (-((c 1)⁻¹ * c 0)) • e₀ := by
              have hs := congrArg ((c 1)⁻¹ • ·) hc
              simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at hs
              calc e₁ = ((c 1)⁻¹ * c 0) • e₀ + e₁ - ((c 1)⁻¹ * c 0) • e₀ := by abel
                _ = 0 - ((c 1)⁻¹ * c 0) • e₀ := by rw [hs]
                _ = _ := by simp only [neg_smul]; abel
            rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          rw [hc1, zero_smul, add_zero] at hc
          have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right he₀_ne
          intro i; fin_cases i <;> assumption
        have hrg : Set.range (![e₀, e₁] : Fin 2 → Vec4 p) = {e₀, e₁} := by
          ext x; simp; tauto
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> assumption)) ?_
        rw [← hrg, finrank_span_eq_card hli2, Fintype.card_fin, hK2]
      obtain ⟨e₂, _, he₂_not⟩ : ∃ e₂ ∈ (⊤ : Submodule (ZMod p) (Vec4 p)),
          e₂ ∉ Submodule.span (ZMod p) ({e₀, e₁} : Set (Vec4 p)) :=
        exists_not_mem_of_finrank_lt (by rw [hK_span, hK2]; simp [Vec4])
      have hspan012_fr : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({e₀, e₁, e₂} : Set (Vec4 p))) ≤ 3 := by
        have h1 : Submodule.span (ZMod p) ({e₀, e₁, e₂} : Set (Vec4 p)) =
            K ⊔ Submodule.span (ZMod p) {e₂} := by
          rw [← hK_span, ← Submodule.span_union]; congr 1; ext x; simp; tauto
        rw [h1]
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span (ZMod p) {e₂})
        have hle1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {e₂}) ≤ 1 := by
          by_cases h0 : e₂ = 0
          · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
          · rw [finrank_span_singleton h0]
        omega
      obtain ⟨e₃, _, he₃_not⟩ : ∃ e₃ ∈ (⊤ : Submodule (ZMod p) (Vec4 p)),
          e₃ ∉ Submodule.span (ZMod p) ({e₀, e₁, e₂} : Set (Vec4 p)) :=
        exists_not_mem_of_finrank_lt (by
          have hdim4 : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Vec4 p)) = 4 := by simp [Vec4]
          omega)
      have hli0 : LinearIndependent (ZMod p) ![e₀, e₁, e₂, e₃] :=
        li4_of_chain e₀ e₁ e₂ e₃ he₀_ne he₁_not he₂_not he₃_not
      have hspan_top : Submodule.span (ZMod p) (Set.range (![e₀, e₁, e₂, e₃] : Fin 4 → Vec4 p)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli0, Fintype.card_fin]; simp [Vec4])
      have hcoords : ∀ v ∈ K, ∃ c₀ c₁ : ZMod p, v = c₀ • e₀ + c₁ • e₁ := fun v hv => by
        rw [← hK_span] at hv
        have hrg : Set.range (![e₀, e₁] : Fin 2 → Vec4 p) = {e₀, e₁} := by
          ext x; simp; tauto
        rw [← hrg, Submodule.mem_span_range_iff_exists_fun] at hv
        rcases hv with ⟨c, hc⟩; rw [Fin.sum_univ_two] at hc; exact ⟨c 0, c 1, hc.symm⟩
      have hA_in : ∀ w : Vec4 p, A *ᵥ w ∈ K := fun w => hI_eq_K ▸ Submodule.mem_sup_left ⟨w, rfl⟩
      have hB_in : ∀ w : Vec4 p, B *ᵥ w ∈ K := fun w => hI_eq_K ▸ Submodule.mem_sup_right ⟨w, rfl⟩
      obtain ⟨a00, a10, hAe2⟩ := hcoords (A *ᵥ e₂) (hA_in e₂)
      obtain ⟨a01, a11, hAe3⟩ := hcoords (A *ᵥ e₃) (hA_in e₃)
      obtain ⟨b00, b10, hBe2⟩ := hcoords (B *ᵥ e₂) (hB_in e₂)
      obtain ⟨b01, b11, hBe3⟩ := hcoords (B *ᵥ e₃) (hB_in e₃)
      let MA : Matrix (Fin 2) (Fin 2) (ZMod p) := !![a00, a01; a10, a11]
      let MB : Matrix (Fin 2) (Fin 2) (ZMod p) := !![b00, b01; b10, b11]
      have hMA_mul : ∀ u : Fin 2 → ZMod p,
          A *ᵥ (u 0 • e₂ + u 1 • e₃) = (MA *ᵥ u) 0 • e₀ + (MA *ᵥ u) 1 • e₁ := fun u => by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAe2, hAe3]
        simp only [MA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul, add_smul]
        rw [mul_comm (u 0) a00, mul_comm (u 0) a10, mul_comm (u 1) a01, mul_comm (u 1) a11]
        abel
      have hMB_mul : ∀ u : Fin 2 → ZMod p,
          B *ᵥ (u 0 • e₂ + u 1 • e₃) = (MB *ᵥ u) 0 • e₀ + (MB *ᵥ u) 1 • e₁ := fun u => by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hBe2, hBe3]
        simp only [MB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul, add_smul]
        rw [mul_comm (u 0) b00, mul_comm (u 0) b10, mul_comm (u 1) b01, mul_comm (u 1) b11]
        abel
      have he₀A : A *ᵥ e₀ = 0 := he₀K.1
      have he₁A : A *ᵥ e₁ = 0 := he₁K.1
      have he₀B : B *ᵥ e₀ = 0 := he₀K.2
      have he₁B : B *ᵥ e₁ = 0 := he₁K.2
      have hMA_ne : MA ≠ 0 := by
        intro h0
        apply hA_ne; apply Matrix.ext_of_mulVec_single; intro j
        have hm : Pi.single j (1 : ZMod p) ∈ Submodule.span (ZMod p) (Set.range (![e₀, e₁, e₂, e₃] : Fin 4 → Vec4 p)) :=
          hspan_top.symm ▸ trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hm
        rcases hm with ⟨c, hc⟩; rw [Fin.sum_univ_four] at hc
        change c 0 • e₀ + c 1 • e₁ + c 2 • e₂ + c 3 • e₃ = Pi.single j 1 at hc
        rw [← hc, Matrix.zero_mulVec]
        have h23 : A *ᵥ (c 2 • e₂ + c 3 • e₃) = 0 := by
          have := hMA_mul ![c 2, c 3]
          rw [h0, Matrix.zero_mulVec] at this
          simpa using this
        rw [show c 0 • e₀ + c 1 • e₁ + c 2 • e₂ + c 3 • e₃ = c 0 • e₀ + c 1 • e₁ + (c 2 • e₂ + c 3 • e₃) by abel,
          Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          he₀A, he₁A, smul_zero, smul_zero, add_zero, zero_add, h23]
      have hex_inv : ∃ a₁ b₁ : ZMod p, (a₁ • MA + b₁ • MB).det ≠ 0 := by
        by_contra hall; push Not at hall
        rcases exists_det_ne_zero_of_dim2 MA MB hMA_ne hall with ⟨u, hu, huA, huB⟩ | ⟨w, hw, hwim⟩
        · have hu_vec : u 0 • e₂ + u 1 • e₃ ∈ K := by
            refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
            · change A *ᵥ (u 0 • e₂ + u 1 • e₃) = 0; rw [hMA_mul, huA]; simp
            · change B *ᵥ (u 0 • e₂ + u 1 • e₃) = 0; rw [hMB_mul, huB]; simp
          rw [← hK_span] at hu_vec
          have hrg : Set.range (![e₀, e₁] : Fin 2 → Vec4 p) = {e₀, e₁} := by
            ext x; simp; tauto
          rw [← hrg, Submodule.mem_span_range_iff_exists_fun] at hu_vec
          rcases hu_vec with ⟨c, hc⟩; rw [Fin.sum_univ_two] at hc
          have hcomb : ∑ i : Fin 4, (![c 0, c 1, -u 0, -u 1] i) • (![e₀, e₁, e₂, e₃] i) = 0 := by
            rw [Fin.sum_univ_four]
            change c 0 • e₀ + c 1 • e₁ + (-u 0) • e₂ + (-u 1) • e₃ = 0
            simp only [neg_smul]
            calc c 0 • e₀ + c 1 • e₁ + -(u 0 • e₂) + -(u 1 • e₃)
                = (c 0 • e₀ + c 1 • e₁) - (u 0 • e₂ + u 1 • e₃) := by abel
              _ = 0 := sub_eq_zero.mpr hc
          have hall0 := Fintype.linearIndependent_iff.mp hli0 _ hcomb
          apply hu; ext i
          match i with
          | 0 => exact neg_eq_zero.mp (hall0 2)
          | 1 => exact neg_eq_zero.mp (hall0 3)
        · let wv := w 0 • e₀ + w 1 • e₁
          have hI_le : I ≤ Submodule.span (ZMod p) {wv} := by
            rintro _ hv
            rcases Submodule.mem_sup.mp hv with ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, rfl⟩
            have h1 : A *ᵥ x₁ ∈ Submodule.span (ZMod p) {wv} := by
              have hm : x₁ ∈ Submodule.span (ZMod p) (Set.range (![e₀, e₁, e₂, e₃] : Fin 4 → Vec4 p)) :=
                hspan_top.symm ▸ trivial
              rw [Submodule.mem_span_range_iff_exists_fun] at hm
              rcases hm with ⟨c, hc⟩; rw [Fin.sum_univ_four] at hc
              change c 0 • e₀ + c 1 • e₁ + c 2 • e₂ + c 3 • e₃ = x₁ at hc
              obtain ⟨d, hd⟩ := (hwim ![c 2, c 3]).1
              have hAx : A *ᵥ x₁ = d • wv := by
                rw [← hc, show c 0 • e₀ + c 1 • e₁ + c 2 • e₂ + c 3 • e₃ =
                    c 0 • e₀ + c 1 • e₁ + (c 2 • e₂ + c 3 • e₃) by abel,
                  Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                  he₀A, he₁A, smul_zero, smul_zero, add_zero, zero_add]
                have h23 := hMA_mul ![c 2, c 3]
                rw [hd] at h23
                simpa [wv, smul_add, smul_smul] using h23
              rw [hAx]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
            have h2 : B *ᵥ x₂ ∈ Submodule.span (ZMod p) {wv} := by
              have hm : x₂ ∈ Submodule.span (ZMod p) (Set.range (![e₀, e₁, e₂, e₃] : Fin 4 → Vec4 p)) :=
                hspan_top.symm ▸ trivial
              rw [Submodule.mem_span_range_iff_exists_fun] at hm
              rcases hm with ⟨c, hc⟩; rw [Fin.sum_univ_four] at hc
              change c 0 • e₀ + c 1 • e₁ + c 2 • e₂ + c 3 • e₃ = x₂ at hc
              obtain ⟨d, hd⟩ := (hwim ![c 2, c 3]).2
              have hBx : B *ᵥ x₂ = d • wv := by
                rw [← hc, show c 0 • e₀ + c 1 • e₁ + c 2 • e₂ + c 3 • e₃ =
                    c 0 • e₀ + c 1 • e₁ + (c 2 • e₂ + c 3 • e₃) by abel,
                  Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                  he₀B, he₁B, smul_zero, smul_zero, add_zero, zero_add]
                have h23 := hMB_mul ![c 2, c 3]
                rw [hd] at h23
                simpa [wv, smul_add, smul_smul] using h23
              rw [hBx]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
            exact Submodule.add_mem _ h1 h2
          have hfr := Submodule.finrank_mono hI_le
          have hle1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {wv}) ≤ 1 := by
            by_cases h0 : wv = 0
            · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
            · rw [finrank_span_singleton h0]
          omega
      rcases hex_inv with ⟨a₁, b₁, hdet1⟩
      have hab1 : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
        by_contra h0; push Not at h0; rw [h0.1, h0.2] at hdet1; simp at hdet1
      obtain ⟨a₂, b₂, hdet_ab⟩ : ∃ a₂ b₂ : ZMod p, a₁ * b₂ - a₂ * b₁ ≠ 0 := by
        rcases hab1 with ha1 | hb1
        · exact ⟨0, 1, by simpa using ha1⟩
        · exact ⟨1, 0, by simpa [neg_eq_zero] using hb1⟩
      let A₁ := a₁ • A + b₁ • B
      let B₁ := a₂ • A + b₂ • B
      let M₁_2 := a₁ • MA + b₁ • MB
      let M₂_2 := a₂ • MA + b₂ • MB
      let f₀ := A₁ *ᵥ e₂
      let f₁ := A₁ *ᵥ e₃
      have hA₁_mul : ∀ u : Fin 2 → ZMod p,
          A₁ *ᵥ (u 0 • e₂ + u 1 • e₃) = (M₁_2 *ᵥ u) 0 • e₀ + (M₁_2 *ᵥ u) 1 • e₁ := fun u => by
        simp only [A₁, M₁_2, Matrix.add_mulVec, Matrix.smul_mulVec, hMA_mul, hMB_mul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, add_smul]
        abel
      have hB₁_mul : ∀ u : Fin 2 → ZMod p,
          B₁ *ᵥ (u 0 • e₂ + u 1 • e₃) = (M₂_2 *ᵥ u) 0 • e₀ + (M₂_2 *ᵥ u) 1 • e₁ := fun u => by
        simp only [B₁, M₂_2, Matrix.add_mulVec, Matrix.smul_mulVec, hMA_mul, hMB_mul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, add_smul]
        abel
      have hM₁_unit : IsUnit M₁_2 := (Matrix.isUnit_iff_isUnit_det M₁_2).mpr (isUnit_iff_ne_zero.mpr hdet1)
      let T : Matrix (Fin 2) (Fin 2) (ZMod p) := M₁_2⁻¹ * M₂_2
      have hM₁_inv : M₁_2 * M₁_2⁻¹ = 1 := Matrix.mul_nonsing_inv M₁_2 (isUnit_iff_ne_zero.mpr hdet1)
      have hM₁_inv' : M₁_2⁻¹ * M₁_2 = 1 := Matrix.nonsing_inv_mul M₁_2 (isUnit_iff_ne_zero.mpr hdet1)
      have hM₁T : M₁_2 * T = M₂_2 := by rw [← Matrix.mul_assoc, hM₁_inv, Matrix.one_mul]
      have hf_eq : ∀ u : Fin 2 → ZMod p,
          u 0 • f₀ + u 1 • f₁ = (M₁_2 *ᵥ u) 0 • e₀ + (M₁_2 *ᵥ u) 1 • e₁ := fun u => by
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, hA₁_mul]
      have hf_li : LinearIndependent (ZMod p) ![f₀, f₁, e₂, e₃] := by
        rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_four] at hc
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hc
        have hc' : (M₁_2 *ᵥ ![c 0, c 1]) 0 • e₀ + (M₁_2 *ᵥ ![c 0, c 1]) 1 • e₁ + c 2 • e₂ + c 3 • e₃ = 0 := by
          rw [← hf_eq ![c 0, c 1]]; simpa using hc
        have hcomb : ∑ i : Fin 4,
            (![(M₁_2 *ᵥ ![c 0, c 1]) 0, (M₁_2 *ᵥ ![c 0, c 1]) 1, c 2, c 3] i) • (![e₀, e₁, e₂, e₃] i) = 0 := by
          rw [Fin.sum_univ_four]; exact hc'
        have hall0 := Fintype.linearIndependent_iff.mp hli0 _ hcomb
        have hM1c : M₁_2 *ᵥ ![c 0, c 1] = 0 := by ext i; fin_cases i; exact hall0 0; exact hall0 1
        have hc01 : ![c 0, c 1] = 0 := by
          calc ![c 0, c 1] = (M₁_2⁻¹ * M₁_2) *ᵥ ![c 0, c 1] := by rw [hM₁_inv', Matrix.one_mulVec]
            _ = M₁_2⁻¹ *ᵥ (M₁_2 *ᵥ ![c 0, c 1]) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hM1c, Matrix.mulVec_zero]
        intro i; fin_cases i
        · exact congrFun hc01 0
        · exact congrFun hc01 1
        · exact hall0 2
        · exact hall0 3
      have hB₁_f : ∀ u : Fin 2 → ZMod p,
          B₁ *ᵥ (u 0 • e₂ + u 1 • e₃) = (T *ᵥ u) 0 • f₀ + (T *ᵥ u) 1 • f₁ := fun u => by
        rw [hB₁_mul, hf_eq, Matrix.mulVec_mulVec, hM₁T]
      have hf0K : f₀ ∈ K := by
        rw [show f₀ = a₁ • (A *ᵥ e₂) + b₁ • (B *ᵥ e₂) by simp [f₀, A₁, Matrix.add_mulVec, Matrix.smul_mulVec]]
        exact hI_eq_K ▸ Submodule.add_mem I
          (Submodule.smul_mem I a₁ (Submodule.mem_sup_left ⟨e₂, rfl⟩))
          (Submodule.smul_mem I b₁ (Submodule.mem_sup_right ⟨e₂, rfl⟩))
      have hf1K : f₁ ∈ K := by
        rw [show f₁ = a₁ • (A *ᵥ e₃) + b₁ • (B *ᵥ e₃) by simp [f₁, A₁, Matrix.add_mulVec, Matrix.smul_mulVec]]
        exact hI_eq_K ▸ Submodule.add_mem I
          (Submodule.smul_mem I a₁ (Submodule.mem_sup_left ⟨e₃, rfl⟩))
          (Submodule.smul_mem I b₁ (Submodule.mem_sup_right ⟨e₃, rfl⟩))
      have hf0A : A *ᵥ f₀ = 0 := hf0K.1
      have hf0B : B *ᵥ f₀ = 0 := hf0K.2
      have hf1A : A *ᵥ f₁ = 0 := hf1K.1
      have hf1B : B *ᵥ f₁ = 0 := hf1K.2
      have hA₁_f0 : A₁ *ᵥ f₀ = 0 := by simp [A₁, Matrix.add_mulVec, Matrix.smul_mulVec, hf0A, hf0B]
      have hA₁_f1 : A₁ *ᵥ f₁ = 0 := by simp [A₁, Matrix.add_mulVec, Matrix.smul_mulVec, hf1A, hf1B]
      have hB₁_f0 : B₁ *ᵥ f₀ = 0 := by simp [B₁, Matrix.add_mulVec, Matrix.smul_mulVec, hf0A, hf0B]
      have hB₁_f1 : B₁ *ᵥ f₁ = 0 := by simp [B₁, Matrix.add_mulVec, Matrix.smul_mulVec, hf1A, hf1B]
      have hT_not_scalar : ∀ lam : ZMod p, T ≠ lam • 1 := by
        intro lam hT
        have hM2_eq : M₂_2 = lam • M₁_2 := by rw [← hM₁T, hT, Matrix.mul_smul, Matrix.mul_one]
        have hdep : (a₂ - lam * a₁) • A + (b₂ - lam * b₁) • B = 0 := by
          apply Matrix.ext_of_mulVec_single; intro j
          have hm : Pi.single j (1 : ZMod p) ∈ Submodule.span (ZMod p) (Set.range (![e₀, e₁, e₂, e₃] : Fin 4 → Vec4 p)) :=
            hspan_top.symm ▸ trivial
          rw [Submodule.mem_span_range_iff_exists_fun] at hm
          rcases hm with ⟨c, hc⟩; rw [Fin.sum_univ_four] at hc
          change c 0 • e₀ + c 1 • e₁ + c 2 • e₂ + c 3 • e₃ = Pi.single j 1 at hc
          rw [← hc, Matrix.zero_mulVec]
          have hlin : (a₂ - lam * a₁) • A + (b₂ - lam * b₁) • B = B₁ - lam • A₁ := by
            simp only [A₁, B₁, sub_smul, smul_add, smul_smul]; abel
          rw [hlin, show c 0 • e₀ + c 1 • e₁ + c 2 • e₂ + c 3 • e₃ =
              c 0 • e₀ + c 1 • e₁ + (c 2 • e₂ + c 3 • e₃) by abel,
            Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          have h0_zero : (B₁ - lam • A₁) *ᵥ e₀ = 0 := by
            simp [A₁, B₁, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, he₀A, he₀B]
          have h1_zero : (B₁ - lam • A₁) *ᵥ e₁ = 0 := by
            simp [A₁, B₁, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, he₁A, he₁B]
          have h23 : (B₁ - lam • A₁) *ᵥ (c 2 • e₂ + c 3 • e₃) = 0 := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec,
              show c 2 • e₂ + c 3 • e₃ = ![c 2, c 3] 0 • e₂ + ![c 2, c 3] 1 • e₃ by rfl,
              hB₁_mul, hA₁_mul, hM2_eq, Matrix.smul_mulVec]
            simp [smul_add, smul_smul]
          rw [h0_zero, h1_zero, h23, smul_zero, smul_zero, add_zero, zero_add]
        obtain ⟨ha, hb⟩ := hlindep _ _ hdep
        have ha' : a₂ = lam * a₁ := sub_eq_zero.mp ha
        have hb' : b₂ = lam * b₁ := sub_eq_zero.mp hb
        apply hdet_ab; rw [ha', hb']; ring
      have hvec_li_of_2x2 : ∀ u₁ u₂ : Fin 2 → ZMod p, u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0 →
          LinearIndependent (ZMod p)
            ![u₁ 0 • f₀ + u₁ 1 • f₁, u₂ 0 • f₀ + u₂ 1 • f₁,
              u₁ 0 • e₂ + u₁ 1 • e₃, u₂ 0 • e₂ + u₂ 1 • e₃] := by
        intro u₁ u₂ hdu
        rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_four] at hc
        change c 0 • (u₁ 0 • f₀ + u₁ 1 • f₁) + c 1 • (u₂ 0 • f₀ + u₂ 1 • f₁) +
          c 2 • (u₁ 0 • e₂ + u₁ 1 • e₃) + c 3 • (u₂ 0 • e₂ + u₂ 1 • e₃) = 0 at hc
        have hcomb : ∑ i : Fin 4,
            (![c 0 * u₁ 0 + c 1 * u₂ 0, c 0 * u₁ 1 + c 1 * u₂ 1,
               c 2 * u₁ 0 + c 3 * u₂ 0, c 2 * u₁ 1 + c 3 * u₂ 1] i) • (![f₀, f₁, e₂, e₃] i) = 0 := by
          rw [Fin.sum_univ_four]
          change (c 0 * u₁ 0 + c 1 * u₂ 0) • f₀ + (c 0 * u₁ 1 + c 1 * u₂ 1) • f₁ +
            (c 2 * u₁ 0 + c 3 * u₂ 0) • e₂ + (c 2 * u₁ 1 + c 3 * u₂ 1) • e₃ = 0
          rw [← hc]; simp only [smul_add, smul_smul, add_smul]; abel
        have hall0 := Fintype.linearIndependent_iff.mp hf_li _ hcomb
        have h01 : c 0 = 0 ∧ c 1 = 0 := by
          have e0 : c 0 * u₁ 0 + c 1 * u₂ 0 = 0 := hall0 0
          have e1 : c 0 * u₁ 1 + c 1 * u₂ 1 = 0 := hall0 1
          have h0 : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * c 0 = 0 := by linear_combination u₂ 1 * e0 - u₂ 0 * e1
          have h1 : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * c 1 = 0 := by linear_combination u₁ 0 * e1 - u₁ 1 * e0
          exact ⟨(mul_eq_zero.mp h0).resolve_left hdu, (mul_eq_zero.mp h1).resolve_left hdu⟩
        have h23 : c 2 = 0 ∧ c 3 = 0 := by
          have e0 : c 2 * u₁ 0 + c 3 * u₂ 0 = 0 := hall0 2
          have e1 : c 2 * u₁ 1 + c 3 * u₂ 1 = 0 := hall0 3
          have h2 : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * c 2 = 0 := by linear_combination u₂ 1 * e0 - u₂ 0 * e1
          have h3 : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * c 3 = 0 := by linear_combination u₁ 0 * e1 - u₁ 1 * e0
          exact ⟨(mul_eq_zero.mp h2).resolve_left hdu, (mul_eq_zero.mp h3).resolve_left hdu⟩
        intro i; fin_cases i; exact h01.1; exact h01.2; exact h23.1; exact h23.2
      by_cases hroot : ∃ lam : ZMod p, (T - lam • 1).det = 0
      · rcases hroot with ⟨lam₁, hlam₁⟩
        rcases classify_sq_zero_has_eig f A B hgen_pair e₂ e₃ a₁ b₁ a₂ b₂ T hdet_ab
            hA₁_f0 hA₁_f1 hB₁_f0 hB₁_f1 hB₁_f hT_not_scalar hvec_li_of_2x2 lam₁ hlam₁ with h3 | h4
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · push Not at hroot
        right; right; right; right
        refine ⟨![f₀, f₁, e₂, e₃], hf_li, a₁, b₁, a₂, b₂, T, hdet_ab, hroot,
          ⟨hA₁_f0, hA₁_f1, rfl, rfl⟩, ⟨hB₁_f0, hB₁_f1, ?_, ?_⟩⟩
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hB₁_f ![1, 0]
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hB₁_f ![0, 1]

/-! ### Section 5D: Upper Bound for `p = 2` (6 Classes) -/

private lemma classify_p2 (f : Action 2) :
    ∃ i : Fin 6, imageClass 2 f = imageClass 2 (rep2Fn i) := by
  let g₁ := mulAutToGL (f.val (Multiplicative.ofAdd ![1, 0]))
  let g₂ := mulAutToGL (f.val (Multiplicative.ofAdd ![0, 1]))
  have hg₁ : g₁ ∈ f.val.range.map mulAutToGL.toMonoidHom :=
    ⟨f.val (Multiplicative.ofAdd ![1, 0]), ⟨Multiplicative.ofAdd ![1, 0], rfl⟩, rfl⟩
  have hg₂ : g₂ ∈ f.val.range.map mulAutToGL.toMonoidHom :=
    ⟨f.val (Multiplicative.ofAdd ![0, 1]), ⟨Multiplicative.ofAdd ![0, 1], rfl⟩, rfl⟩
  let A : Mat4 2 := g₁.1 - 1
  let B : Mat4 2 := g₂.1 - 1
  have hg₁_sq : g₁ ^ 2 = 1 := action_range_gl_pow_p f hg₁
  have hg₂_sq : g₂ ^ 2 = 1 := action_range_gl_pow_p f hg₂
  have hA2 : A ^ 2 = 0 := by
    have h1 : (1 + A) ^ 2 = 1 := by
      rw [show 1 + A = g₁.1 by simp [A], ← Units.val_pow_eq_pow_val, hg₁_sq]; rfl
    rw [one_add_pow_p] at h1
    exact add_eq_left.mp h1
  have hB2 : B ^ 2 = 0 := by
    have h1 : (1 + B) ^ 2 = 1 := by
      rw [show 1 + B = g₂.1 by simp [B], ← Units.val_pow_eq_pow_val, hg₂_sq]; rfl
    rw [one_add_pow_p] at h1
    exact add_eq_left.mp h1
  have hcomm_g : g₁ * g₂ = g₂ * g₁ := by
    simp only [g₁, g₂, ← map_mul, mul_comm]
  have hAB_comm : A * B = B * A := by
    have h1 : (1 + A) * (1 + B) = (1 + B) * (1 + A) := by
      rw [show 1 + A = g₁.1 by simp [A], show 1 + B = g₂.1 by simp [B], ← Units.val_mul,
        ← Units.val_mul, hcomm_g]
    simp only [mul_add, add_mul, mul_one, one_mul] at h1
    calc A * B = (1 + A + (B + A * B)) - (1 + A + B) := by abel
      _ = (1 + B + (A + B * A)) - (1 + A + B) := by rw [h1]
      _ = B * A := by abel
  have hg₁_ne : g₁ ≠ 1 := fun h => by
    have h1 : (Multiplicative.ofAdd ![1, 0] : H 2) = 1 :=
      f.2 (mulAutToGL.injective (by simpa [g₁] using h))
    have := congrArg (fun x : H 2 => Multiplicative.toAdd x 0) h1; simp at this
  have hg₂_ne : ∀ k : ℕ, g₂ ≠ g₁ ^ k := fun k hk => by
    have hk' : g₂ = g₁ ^ (k % 2) := by
      rw [hk]; conv_lhs => rw [← Nat.div_add_mod k 2]
      rw [pow_add, pow_mul, hg₁_sq, one_pow, one_mul]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · rw [h0, pow_zero] at hk'
      have hx : (Multiplicative.ofAdd ![0, 1] : H 2) = 1 := f.2 (mulAutToGL.injective (by simpa [g₂] using hk'))
      have := congrArg (fun x : H 2 => Multiplicative.toAdd x 1) hx; simp at this
    · rw [h1, pow_one] at hk'
      have hx : (Multiplicative.ofAdd ![0, 1] : H 2) = Multiplicative.ofAdd ![1, 0] :=
        f.2 (mulAutToGL.injective hk')
      have := congrArg (fun x : H 2 => Multiplicative.toAdd x 0) hx; simp at this
  by_cases hAB0 : A * B = 0
  · have hBA0 : B * A = 0 := hAB_comm.symm.trans hAB0
    have hlindep : ∀ a b : ZMod 2, a • A + b • B = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have ha2 : a = 0 ∨ a = 1 := by fin_cases a; exact Or.inl rfl; exact Or.inr rfl
      have hb2 : b = 0 ∨ b = 1 := by fin_cases b; exact Or.inl rfl; exact Or.inr rfl
      rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exfalso; simp only [zero_smul, one_smul, zero_add] at hab
        have : g₂ = 1 := Units.ext (by rw [show g₂.1 = 1 + B by simp [B], hab, add_zero]; rfl)
        exact hg₂_ne 0 this
      · exfalso; simp only [zero_smul, one_smul, add_zero] at hab
        exact hg₁_ne (Units.ext (by rw [show g₁.1 = 1 + A by simp [A], hab, add_zero]; rfl))
      · exfalso; simp only [one_smul] at hab
        have hEq : A = B := by
          have : A + B + B = 0 + B := congrArg (· + B) hab
          rw [add_assoc, show B + B = (2 : ZMod 2) • B by simp [two_smul],
            show (2 : ZMod 2) = 0 by decide, zero_smul, add_zero, zero_add] at this
          exact this
        exact hg₂_ne 1 (Units.ext (by simp [show g₁.1 = 1 + A by simp [A], show g₂.1 = 1 + B by simp [B], hEq]))
    have hmem : ∀ a b : ZMod 2, ∃ M ∈ f.val.range.map mulAutToGL.toMonoidHom, M.1 = 1 + (a • A + b • B) := by
      intro a b
      refine ⟨g₁ ^ a.val * g₂ ^ b.val, Subgroup.mul_mem _ (Subgroup.pow_mem _ hg₁ _) (Subgroup.pow_mem _ hg₂ _), ?_⟩
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        show g₁.1 = 1 + A by simp [A], show g₂.1 = 1 + B by simp [B],
        one_add_pow_of_sq_zero hA2, one_add_pow_of_sq_zero hB2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [mul_add, mul_one, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, hAB0,
        smul_zero, smul_zero, add_zero, add_assoc]
    rcases classify_sq_zero_common f A B hA2 hB2 hAB0 hBA0 hlindep hmem with
      h1 | h2 | h3 | h4 | ⟨v, hv, a₁, b₁, a₂, b₂, T, hdet_ab, hno_root, hA₁_v, hB₁_v⟩
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩
    · exact ⟨2, h3⟩
    · exact ⟨3, h4⟩
    · refine ⟨4, ?_⟩
      have hT_sq : T * T = T + 1 := by
        have h0 := hno_root 0
        have h1 := hno_root 1
        simp only [zero_smul, sub_zero, one_smul, Matrix.det_fin_two, Matrix.sub_apply,
          Matrix.one_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, sub_zero] at h0 h1
        have hdetT : T 0 0 * T 1 1 - T 0 1 * T 1 0 = 1 := by
          have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
          exact this _ h0
        have htrT : T 0 0 + T 1 1 = 1 := by
          have h1' : (T 0 0 - 1) * (T 1 1 - 1) - T 0 1 * T 1 0 = 1 := by
            have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
            exact this _ h1
          linear_combination hdetT - h1'
        have h2_0 : (2 : ZMod 2) = 0 := by decide
        ext i j
        match i, j with
        | 0, 0 =>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply, ↓reduceIte]
          linear_combination T 0 0 * htrT - hdetT - h2_0
        | 0, 1 =>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
            Fin.reduceEq, ↓reduceIte, add_zero]
          linear_combination T 0 1 * htrT
        | 1, 0 =>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
            Fin.reduceEq, ↓reduceIte, add_zero]
          linear_combination T 1 0 * htrT
        | 1, 1 =>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply, ↓reduceIte]
          linear_combination T 1 1 * htrT - hdetT - h2_0
      let u₁ : Fin 2 → ZMod 2 := ![1, 0]
      let u₂ : Fin 2 → ZMod 2 := T *ᵥ u₁
      have hTu₂ : T *ᵥ u₂ = u₁ + u₂ := by
        rw [Matrix.mulVec_mulVec, hT_sq, Matrix.add_mulVec, Matrix.one_mulVec, add_comm]
      have hdu : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0 := by
        simp only [u₁, u₂, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, sub_zero,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_one, mul_zero, add_zero]
        intro hT10
        have h0 := hno_root (T 0 0)
        rw [Matrix.det_fin_two] at h0
        simp [hT10] at h0
      let w : Fin 4 → Vec4 2 := fun
        | 0 => u₁ 0 • v 0 + u₁ 1 • v 1
        | 1 => u₂ 0 • v 0 + u₂ 1 • v 1
        | 2 => u₁ 0 • v 2 + u₁ 1 • v 3
        | 3 => u₂ 0 • v 2 + u₂ 1 • v 3
      have hw : LinearIndependent (ZMod 2) w := by
        rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_four] at hc
        change c 0 • (u₁ 0 • v 0 + u₁ 1 • v 1) + c 1 • (u₂ 0 • v 0 + u₂ 1 • v 1) +
          c 2 • (u₁ 0 • v 2 + u₁ 1 • v 3) + c 3 • (u₂ 0 • v 2 + u₂ 1 • v 3) = 0 at hc
        have hcomb : ∑ i : Fin 4,
            (![c 0 * u₁ 0 + c 1 * u₂ 0, c 0 * u₁ 1 + c 1 * u₂ 1,
               c 2 * u₁ 0 + c 3 * u₂ 0, c 2 * u₁ 1 + c 3 * u₂ 1] i) • v i = 0 := by
          rw [Fin.sum_univ_four]
          change (c 0 * u₁ 0 + c 1 * u₂ 0) • v 0 + (c 0 * u₁ 1 + c 1 * u₂ 1) • v 1 +
            (c 2 * u₁ 0 + c 3 * u₂ 0) • v 2 + (c 2 * u₁ 1 + c 3 * u₂ 1) • v 3 = 0
          rw [← hc]; simp only [smul_add, smul_smul, add_smul]; abel
        have hall0 := Fintype.linearIndependent_iff.mp hv _ hcomb
        have h01 : c 0 = 0 ∧ c 1 = 0 := by
          have e0 : c 0 * u₁ 0 + c 1 * u₂ 0 = 0 := hall0 0
          have e1 : c 0 * u₁ 1 + c 1 * u₂ 1 = 0 := hall0 1
          exact ⟨(mul_eq_zero.mp (by linear_combination u₂ 1 * e0 - u₂ 0 * e1)).resolve_left hdu,
            (mul_eq_zero.mp (by linear_combination u₁ 0 * e1 - u₁ 1 * e0)).resolve_left hdu⟩
        have h23 : c 2 = 0 ∧ c 3 = 0 := by
          have e0 : c 2 * u₁ 0 + c 3 * u₂ 0 = 0 := hall0 2
          have e1 : c 2 * u₁ 1 + c 3 * u₂ 1 = 0 := hall0 3
          exact ⟨(mul_eq_zero.mp (by linear_combination u₂ 1 * e0 - u₂ 0 * e1)).resolve_left hdu,
            (mul_eq_zero.mp (by linear_combination u₁ 0 * e1 - u₁ 1 * e0)).resolve_left hdu⟩
        intro i; fin_cases i; exact h01.1; exact h01.2; exact h23.1; exact h23.2
      obtain ⟨M₁, hM₁, hM₁_eq⟩ := hmem a₁ b₁
      obtain ⟨M₂, hM₂, hM₂_eq⟩ := hmem a₂ b₂
      have hN1_sq : (a₁ • A + b₁ • B) ^ 2 = 0 := by
        rw [sq, add_mul, mul_add, mul_add]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [← sq A, ← sq B, hA2, hB2, hAB0, hBA0]
        simp
      have hM₁_ne : M₁ ≠ 1 := fun h1 => by
        have := congrArg Units.val h1; rw [hM₁_eq, Units.val_one, add_eq_left] at this
        obtain ⟨ha1, hb1⟩ := hlindep a₁ b₁ this; rw [ha1, hb1] at hdet_ab; simp at hdet_ab
      have hM₂_ne : ∀ k : ℕ, M₂ ≠ M₁ ^ k := fun k hk => by
        have h1 := congrArg Units.val hk
        rw [Units.val_pow_eq_pow_val, hM₂_eq, hM₁_eq, one_add_pow_of_sq_zero hN1_sq] at h1
        have h2 : (a₂ - (k : ZMod 2) * a₁) • A + (b₂ - (k : ZMod 2) * b₁) • B = 0 := by
          have h3 : a₂ • A + b₂ • B = (k : ZMod 2) • (a₁ • A + b₁ • B) := add_left_cancel h1
          rw [smul_add, smul_smul, smul_smul] at h3; rw [sub_smul, sub_smul]
          calc a₂ • A - ((k : ZMod 2) * a₁) • A + (b₂ • B - ((k : ZMod 2) * b₁) • B)
              = (a₂ • A + b₂ • B) - (((k : ZMod 2) * a₁) • A + ((k : ZMod 2) * b₁) • B) := by abel
            _ = 0 := sub_eq_zero.mpr h3
        obtain ⟨ha, hb⟩ := hlindep _ _ h2
        apply hdet_ab; rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb]; ring
      have hB₁_u : ∀ u : Fin 2 → ZMod 2,
          (a₂ • A + b₂ • B) *ᵥ (u 0 • v 2 + u 1 • v 3) =
            (T *ᵥ u) 0 • v 0 + (T *ᵥ u) 1 • v 1 := fun u => by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hB₁_v.2.2.1, hB₁_v.2.2.2]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_add, smul_smul, add_smul]
        rw [mul_comm (u 0) (T 0 0), mul_comm (u 0) (T 1 0), mul_comm (u 1) (T 0 1), mul_comm (u 1) (T 1 1)]
        abel
      simp only [rep2Fn, rep5_p2]
      refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ hM₁_ne hM₂_ne w hw
        (matE 0 2 + matE 1 3) (matE 0 3 + matE 1 2 + matE 1 3)
        (mulAutToMat_actionOfSqZero_e1 _ _ _ _ _ _ _)
        (mulAutToMat_actionOfSqZero_e2 _ _ _ _ _ _ _) ?_ ?_
      · intro j; rw [hM₁_eq, add_sub_cancel_left]
        match j with
        | 0 => simp [w, matE, Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_v.1, hA₁_v.2.1]
        | 1 => simp [w, matE, Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_v.1, hA₁_v.2.1]
        | 2 => simp [w, matE, Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_v.2.2.1, hA₁_v.2.2.2]
        | 3 => simp [w, matE, Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_v.2.2.1, hA₁_v.2.2.2]
      · intro j; rw [hM₂_eq, add_sub_cancel_left]
        match j with
        | 0 => simp [w, matE, Matrix.mulVec_add, Matrix.mulVec_smul, hB₁_v.1, hB₁_v.2.1]
        | 1 => simp [w, matE, Matrix.mulVec_add, Matrix.mulVec_smul, hB₁_v.1, hB₁_v.2.1]
        | 2 =>
          simp only [w, Fin.sum_univ_four, matE, Matrix.add_apply, Matrix.of_apply, Fin.isValue,
            Fin.reduceEq, and_false, false_and, and_self, ↓reduceIte, zero_add, add_zero,
            one_smul, zero_smul, hB₁_u u₁, u₂]
        | 3 =>
          simp only [w, Fin.sum_univ_four, matE, Matrix.add_apply, Matrix.of_apply, Fin.isValue,
            Fin.reduceEq, and_false, false_and, and_self, ↓reduceIte, zero_add, add_zero,
            one_smul, zero_smul, hB₁_u u₂, hTu₂, Pi.add_apply, add_smul]
          abel
  · refine ⟨5, ?_⟩
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Vec4 2, (A * B) *ᵥ v₀ ≠ 0 := by
      by_contra hall; push Not at hall; apply hAB0; apply Matrix.ext_of_mulVec_single
      intro j; rw [Matrix.zero_mulVec]; exact hall (Pi.single j 1)
    let v : Fin 4 → Vec4 2 := ![v₀, A *ᵥ v₀, B *ᵥ v₀, (A * B) *ᵥ v₀]
    have hv : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_four] at hc
      have hv0 : v 0 = v₀ := rfl
      have hv1 : v 1 = A *ᵥ v₀ := rfl
      have hv2 : v 2 = B *ᵥ v₀ := rfl
      have hv3 : v 3 = (A * B) *ᵥ v₀ := rfl
      rw [hv0, hv1, hv2, hv3] at hc
      have hA2_0 : A * A = 0 := by simpa [sq] using hA2
      have hB2_0 : B * B = 0 := by simpa [sq] using hB2
      have hc0 : c 0 = 0 := by
        have h := congrArg (fun u => (A * B) *ᵥ u) hc
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h
        have h1 : A * B * A = 0 := by rw [hAB_comm, mul_assoc, hA2_0, mul_zero]
        have h2 : A * B * B = 0 := by rw [mul_assoc, hB2_0, mul_zero]
        have h3 : A * B * (A * B) = 0 := by rw [← mul_assoc, h1, zero_mul]
        rw [h1, h2, h3] at h
        simp only [Matrix.zero_mulVec, smul_zero, add_zero] at h
        exact (smul_eq_zero.mp h).resolve_right hv₀
      have hc1 : c 1 = 0 := by
        have h := congrArg (fun u => B *ᵥ u) hc
        rw [hc0, zero_smul, zero_add] at h
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h
        have h1 : B * (A * B) = 0 := by rw [← mul_assoc, ← hAB_comm, mul_assoc, hB2_0, mul_zero]
        rw [← hAB_comm, hB2_0, h1] at h
        simp only [Matrix.zero_mulVec, smul_zero, add_zero] at h
        exact (smul_eq_zero.mp h).resolve_right hv₀
      have hc2 : c 2 = 0 := by
        have h := congrArg (fun u => A *ᵥ u) hc
        rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at h
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h
        have h1 : A * (A * B) = 0 := by rw [← mul_assoc, hA2_0, zero_mul]
        rw [h1] at h
        simp only [Matrix.zero_mulVec, smul_zero, add_zero] at h
        exact (smul_eq_zero.mp h).resolve_right hv₀
      have hc3 : c 3 = 0 := by
        rw [hc0, hc1, hc2, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add] at hc
        exact (smul_eq_zero.mp hc).resolve_right hv₀
      intro i; fin_cases i <;> assumption
    have hA2_0 : A * A = 0 := by simpa [sq] using hA2
    have hB2_0 : B * B = 0 := by simpa [sq] using hB2
    have hv0' : v 0 = v₀ := rfl
    have hv1' : v 1 = A *ᵥ v₀ := rfl
    have hv2' : v 2 = B *ᵥ v₀ := rfl
    have hv3' : v 3 = (A * B) *ᵥ v₀ := rfl
    simp only [rep2Fn, rep6_p2]
    refine imageClass_eq_of_conj_pair g₁ g₂ hg₁ hg₂ hg₁_ne hg₂_ne v hv
      (matE 1 0 + matE 3 2) (matE 2 0 + matE 3 1)
      (mulAutToMat_actionOfNilp_e1 _ _ _ _ _ _)
      (mulAutToMat_actionOfNilp_e2 _ _ _ _ _ _) ?_ ?_
    · intro j
      match j with
      | 0 => simp [hv0', hv1', A, matE]
      | 1 =>
        rw [Fin.sum_univ_four]
        simp only [hv1', matE, Matrix.add_apply, Matrix.of_apply, Fin.isValue,
          Fin.reduceEq, and_false, ↓reduceIte, add_zero, zero_smul]
        change A *ᵥ (A *ᵥ v₀) = 0
        rw [Matrix.mulVec_mulVec, hA2_0, Matrix.zero_mulVec]
      | 2 =>
        rw [Fin.sum_univ_four]
        simp only [hv2', hv3', matE, Matrix.add_apply, Matrix.of_apply, Fin.isValue,
          Fin.reduceEq, and_false, false_and, and_self, ↓reduceIte, zero_add, add_zero,
          one_smul, zero_smul]
        change A *ᵥ (B *ᵥ v₀) = (A * B) *ᵥ v₀
        rw [Matrix.mulVec_mulVec]
      | 3 =>
        rw [Fin.sum_univ_four]
        simp only [hv3', matE, Matrix.add_apply, Matrix.of_apply, Fin.isValue,
          Fin.reduceEq, and_false, ↓reduceIte, add_zero, zero_smul]
        change A *ᵥ ((A * B) *ᵥ v₀) = 0
        rw [Matrix.mulVec_mulVec, ← mul_assoc, hA2_0, zero_mul, Matrix.zero_mulVec]
    · intro j
      match j with
      | 0 => simp [hv0', hv2', B, matE]
      | 1 =>
        rw [Fin.sum_univ_four]
        simp only [hv1', hv3', matE, Matrix.add_apply, Matrix.of_apply, Fin.isValue,
          Fin.reduceEq, and_false, false_and, and_self, ↓reduceIte, zero_add, add_zero,
          one_smul, zero_smul]
        change B *ᵥ (A *ᵥ v₀) = (A * B) *ᵥ v₀
        rw [Matrix.mulVec_mulVec, ← hAB_comm]
      | 2 =>
        rw [Fin.sum_univ_four]
        simp only [hv2', matE, Matrix.add_apply, Matrix.of_apply, Fin.isValue,
          Fin.reduceEq, and_false, ↓reduceIte, add_zero, zero_smul]
        change B *ᵥ (B *ᵥ v₀) = 0
        rw [Matrix.mulVec_mulVec, hB2_0, Matrix.zero_mulVec]
      | 3 =>
        rw [Fin.sum_univ_four]
        simp only [hv3', matE, Matrix.add_apply, Matrix.of_apply, Fin.isValue,
          Fin.reduceEq, and_false, ↓reduceIte, add_zero, zero_smul]
        change B *ᵥ ((A * B) *ᵥ v₀) = 0
        rw [Matrix.mulVec_mulVec, ← mul_assoc, ← hAB_comm, mul_assoc, hB2_0, mul_zero, Matrix.zero_mulVec]

/-! ### Section 5E: `exp`/`log` and Upper Bound for Odd Primes `p ≥ 3` -/

private noncomputable def expM {p : ℕ} (X : Mat4 p) : Mat4 p :=
  1 + X + (2 : ZMod p)⁻¹ • X ^ 2 + (6 : ZMod p)⁻¹ • X ^ 3

private noncomputable def logM {p : ℕ} (N : Mat4 p) : Mat4 p :=
  N - (2 : ZMod p)⁻¹ • N ^ 2 + (3 : ZMod p)⁻¹ • N ^ 3

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma zmod_three_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma zmod_six_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (6 : ZMod p) ≠ 0 := by
  have h2 := zmod_two_ne_zero (p := p) (by omega)
  have h3 := zmod_three_ne_zero (p := p) hp5
  have h6 : (6 : ZMod p) = 2 * 3 := by norm_num
  rw [h6]
  exact mul_ne_zero h2 h3

private lemma expM_zero {p : ℕ} : expM (0 : Mat4 p) = 1 := by
  simp [expM]

private lemma expM_logM {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {N : Mat4 p}
    (hN4 : N ^ 4 = 0) (hN3 : p = 3 → N ^ 3 = 0) :
    expM (logM N) = 1 + N := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  have hN_ge4 : ∀ k ≥ 4, N ^ k = 0 := fun k hk => by
    rw [← Nat.add_sub_of_le hk, pow_add, hN4, zero_mul]
  have h11 : N * N = N ^ 2 := (sq N).symm
  have h12 : N * N ^ 2 = N ^ 3 := (pow_succ' N 2).symm
  have h21 : N ^ 2 * N = N ^ 3 := (pow_succ N 2).symm
  have h13 : N * N ^ 3 = 0 := by rw [← pow_succ']; exact hN4
  have h31 : N ^ 3 * N = 0 := by rw [← pow_succ]; exact hN4
  have h22 : N ^ 2 * N ^ 2 = 0 := by rw [← pow_add]; exact hN4
  have h23 : N ^ 2 * N ^ 3 = 0 := by rw [← pow_add]; exact hN_ge4 5 (by omega)
  have h32 : N ^ 3 * N ^ 2 = 0 := by rw [← pow_add]; exact hN_ge4 5 (by omega)
  have h33 : N ^ 3 * N ^ 3 = 0 := by rw [← pow_add]; exact hN_ge4 6 (by omega)
  by_cases hp3eq : p = 3
  · have h3 := hN3 hp3eq
    have hlog : logM N = N - (2 : ZMod p)⁻¹ • N ^ 2 := by simp [logM, h3]
    have hlog2 : (logM N) ^ 2 = N ^ 2 := by
      rw [hlog, sq]
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, h11, h12, h21, h22,
        h3, smul_zero, sub_zero]
    have hlog3 : (logM N) ^ 3 = 0 := by
      rw [pow_succ, hlog2, hlog]
      simp only [mul_sub, Matrix.mul_smul, h21, h22, h3, smul_zero, sub_zero]
    rw [expM, hlog2, hlog3, hlog]
    simp only [smul_zero, add_zero]
    abel
  · have hp5 : 5 ≤ p := by
      have hp_prime : p.Prime := Fact.out
      have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp_prime (by decide)
      omega
    have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero hp5
    have hlog2 : (logM N) ^ 2 = N ^ 2 - N ^ 3 := by
      rw [logM, sq]
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        h11, h12, h21, h13, h31, h22, h23, h32, h33, smul_zero, add_zero, sub_zero]
      have h2inv : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := by field_simp [h2]; ring
      calc N ^ 2 - (2 : ZMod p)⁻¹ • N ^ 3 - (2 : ZMod p)⁻¹ • N ^ 3
          = N ^ 2 - ((2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹) • N ^ 3 := by rw [add_smul]; abel
        _ = N ^ 2 - N ^ 3 := by rw [h2inv, one_smul]
    have hlog3 : (logM N) ^ 3 = N ^ 3 := by
      rw [pow_succ, hlog2, logM]
      simp only [mul_add, sub_mul, mul_sub, Matrix.mul_smul,
        h21, h22, h23, h31, h32, h33, smul_zero, add_zero, sub_zero]
    rw [expM, hlog2, hlog3, logM, smul_sub]
    have hc : (3 : ZMod p)⁻¹ - (2 : ZMod p)⁻¹ + (6 : ZMod p)⁻¹ = 0 := by
      have h6_eq : (6 : ZMod p) = 2 * 3 := by norm_num
      rw [h6_eq]; field_simp [h2, h3]; ring
    calc 1 + (N - (2 : ZMod p)⁻¹ • N ^ 2 + (3 : ZMod p)⁻¹ • N ^ 3) +
          ((2 : ZMod p)⁻¹ • N ^ 2 - (2 : ZMod p)⁻¹ • N ^ 3) + (6 : ZMod p)⁻¹ • N ^ 3
        = 1 + N + ((3 : ZMod p)⁻¹ - (2 : ZMod p)⁻¹ + (6 : ZMod p)⁻¹) • N ^ 3 := by
          simp only [add_smul, sub_smul]; abel
      _ = 1 + N := by rw [hc, zero_smul, add_zero]

private lemma expM_add {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {X Y : Mat4 p}
    (hcomm : X * Y = Y * X) (hX4 : X ^ 4 = 0) (hY4 : Y ^ 4 = 0)
    (hp3_h : p = 3 → X ^ 3 = 0 ∧ Y ^ 3 = 0) :
    expM (X + Y) = expM X * expM Y := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  have hcomm_sq : (X + Y) ^ 2 = X ^ 2 + (2 : ZMod p) • (X * Y) + Y ^ 2 := by
    rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq, ← hcomm, two_smul]; abel
  by_cases hp3eq : p = 3
  · obtain ⟨hX3, hY3⟩ := hp3_h hp3eq
    obtain ⟨hX2Y, hYX2⟩ := comm_nilp_sq_mul_eq_zero hcomm hX3 hY4
    obtain ⟨hY2X, hXY2⟩ := comm_nilp_sq_mul_eq_zero hcomm.symm hY3 hX4
    have hX2Y2 : X ^ 2 * Y ^ 2 = 0 := by rw [sq Y, ← mul_assoc, hX2Y, zero_mul]
    have hXY3 : (X + Y) ^ 3 = 0 := by
      rw [pow_succ, hcomm_sq]
      simp only [add_mul, mul_add, Matrix.smul_mul, ← pow_succ, hX3, hY3, hX2Y, hXY2, hY2X,
        show X * Y * X = X ^ 2 * Y by rw [mul_assoc, ← hcomm, ← mul_assoc, ← sq],
        show X * Y * Y = X * Y ^ 2 by rw [mul_assoc, ← sq], smul_zero, add_zero]
    simp only [expM, hX3, hY3, hXY3, smul_zero, add_zero, hcomm_sq]
    simp only [mul_add, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
      hX2Y, hXY2, hX2Y2, smul_zero, add_zero, smul_add, smul_smul,
      inv_mul_cancel₀ h2, one_smul]
    abel
  · have hp5 : 5 ≤ p := by
      have hp_prime : p.Prime := Fact.out
      have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp_prime (by decide)
      omega
    have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero hp5
    obtain ⟨hX3Y, hX2Y2, hXY3⟩ := comm_nilp_deg4_zero hcomm hX4 hY4
    have hX2Y3 : X ^ 2 * Y ^ 3 = 0 := by rw [pow_succ Y 2, ← mul_assoc, hX2Y2, zero_mul]
    have hX3Y2 : X ^ 3 * Y ^ 2 = 0 := by rw [sq Y, ← mul_assoc, hX3Y, zero_mul]
    have hX3Y3 : X ^ 3 * Y ^ 3 = 0 := by rw [pow_succ Y 2, ← mul_assoc, hX3Y2, zero_mul]
    have hXYX : X * Y * X = X ^ 2 * Y := by rw [mul_assoc, ← hcomm, ← mul_assoc, ← sq]
    have hXYY : X * Y * Y = X * Y ^ 2 := by rw [mul_assoc, ← sq]
    have hY2X : Y ^ 2 * X = X * Y ^ 2 := (Commute.pow_left hcomm.symm 2).eq
    have hcomm_cu : (X + Y) ^ 3 = X ^ 3 + (3 : ZMod p) • (X ^ 2 * Y) + (3 : ZMod p) • (X * Y ^ 2) + Y ^ 3 := by
      rw [pow_succ, hcomm_sq]
      simp only [add_mul, mul_add, Matrix.smul_mul, ← pow_succ, hXYX, hXYY, hY2X]
      have h3eq : (3 : ZMod p) = 1 + 2 := by norm_num
      rw [h3eq]
      simp only [add_smul, one_smul]
      abel
    have h6_3 : (6 : ZMod p)⁻¹ * 3 = (2 : ZMod p)⁻¹ := by
      have h6_eq : (6 : ZMod p) = 2 * 3 := by norm_num
      rw [h6_eq]; field_simp [h2, h3]
    simp only [expM, hcomm_sq, hcomm_cu]
    simp only [mul_add, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
      hX3Y, hX2Y2, hXY3, hX2Y3, hX3Y2, hX3Y3, smul_zero, add_zero, smul_add, smul_smul,
      inv_mul_cancel₀ h2, one_smul, h6_3]
    abel

private lemma expM_smul {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {X : Mat4 p}
    (hX4 : X ^ 4 = 0) (hp3_h : p = 3 → X ^ 3 = 0) (k : ℕ) :
    expM ((k : ZMod p) • X) = (expM X) ^ k := by
  induction k with
  | zero => simp [expM_zero]
  | succ r ih =>
    rw [Nat.cast_succ, add_smul, one_smul, pow_succ, ← ih]
    have hcomm : ((r : ZMod p) • X) * X = X * ((r : ZMod p) • X) := by
      rw [Matrix.smul_mul, Matrix.mul_smul]
    have hrX4 : ((r : ZMod p) • X) ^ 4 = 0 := by rw [smul_pow, hX4, smul_zero]
    have hrX3 : p = 3 → ((r : ZMod p) • X) ^ 3 = 0 ∧ X ^ 3 = 0 := fun h =>
      ⟨by rw [smul_pow, hp3_h h, smul_zero], hp3_h h⟩
    exact expM_add hp3 hcomm hrX4 hX4 hrX3

private lemma classify_odd_case4 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (f : Action p)
    (X₀ Y₀ : Mat4 p)
    (hL_comm : ∀ a₁ b₁ a₂ b₂ : ZMod p,
      (a₁ • X₀ + b₁ • Y₀) * (a₂ • X₀ + b₂ • Y₀) = (a₂ • X₀ + b₂ • Y₀) * (a₁ • X₀ + b₁ • Y₀))
    (hL_nilp : ∀ a b : ZMod p, (a • X₀ + b • Y₀) ^ 4 = 0 ∧ (p = 3 → (a • X₀ + b • Y₀) ^ 3 = 0))
    (hXY_li : ∀ a b : ZMod p, a • X₀ + b • Y₀ = 0 → a = 0 ∧ b = 0)
    (hgen_L : ∀ (a₁ b₁ a₂ b₂ : ZMod p), a₁ * b₂ - a₂ * b₁ ≠ 0 →
      ∃ M₁ M₂ : (Mat4 p)ˣ, M₁ ∈ f.val.range.map mulAutToGL.toMonoidHom ∧
        M₂ ∈ f.val.range.map mulAutToGL.toMonoidHom ∧
        M₁.1 = expM (a₁ • X₀ + b₁ • Y₀) ∧ M₂.1 = expM (a₂ • X₀ + b₂ • Y₀) ∧
        M₁ ≠ 1 ∧ ∀ k : ℕ, M₂ ≠ M₁ ^ k)
    (hcase4 : ∃ a b : ZMod p, (a • X₀ + b • Y₀) ^ 3 ≠ 0) :
    ∃ hp5 : 5 ≤ p, imageClass p f = imageClass p (rep11 hp5) ∨
      imageClass p f = imageClass p (rep12 hp5) := by
  have hp_prime : p.Prime := Fact.out
  have h2z : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  rcases hcase4 with ⟨a₁, b₁, hX3_ne⟩
  have hp3_ne : p ≠ 3 := fun hp3eq => hX3_ne ((hL_nilp a₁ b₁).2 hp3eq)
  have hp5 : 5 ≤ p := by
    have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp_prime (by decide)
    omega
  refine ⟨hp5, ?_⟩
  have hab1 : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
    by_contra h0; push Not at h0; rw [h0.1, h0.2] at hX3_ne; simp at hX3_ne
  obtain ⟨a₂, b₂, hdet_ab⟩ : ∃ a₂ b₂ : ZMod p, a₁ * b₂ - a₂ * b₁ ≠ 0 := by
    rcases hab1 with h | h
    · exact ⟨0, 1, by simpa using h⟩
    · exact ⟨1, 0, by simpa [neg_eq_zero] using h⟩
  let X := a₁ • X₀ + b₁ • Y₀
  let Y := a₂ • X₀ + b₂ • Y₀
  have hX4 : X ^ 4 = 0 := (hL_nilp a₁ b₁).1
  have hY4 : Y ^ 4 = 0 := (hL_nilp a₂ b₂).1
  obtain ⟨c₁, c₂, c₃, hY_poly⟩ := comm_nilp_poly_of_cube_ne_zero (hL_comm a₁ b₁ a₂ b₂) hX4 hY4 hX3_ne
  let a₂' := a₂ - c₁ * a₁
  let b₂' := b₂ - c₁ * b₁
  have hdet' : a₁ * b₂' - a₂' * b₁ ≠ 0 := by
    have : a₁ * b₂' - a₂' * b₁ = a₁ * b₂ - a₂ * b₁ := by simp only [a₂', b₂']; ring
    rw [this]; exact hdet_ab
  let Y' := a₂' • X₀ + b₂' • Y₀
  have hY'_eq : Y' = c₂ • X ^ 2 + c₃ • X ^ 3 := by
    have h1 : Y' = Y - c₁ • X := by simp only [Y', X, Y, a₂', b₂', sub_smul, smul_add, smul_smul]; abel
    rw [h1]; dsimp only [X, Y]; rw [hY_poly]; abel
  have hX_ge4 : ∀ k ≥ 4, X ^ k = 0 := fun k hk => by
    rw [← Nat.add_sub_of_le hk, pow_add, hX4, zero_mul]
  have hX11 : X * X = X ^ 2 := (sq X).symm
  have hX12 : X * X ^ 2 = X ^ 3 := (pow_succ' X 2).symm
  have hX21 : X ^ 2 * X = X ^ 3 := (pow_succ X 2).symm
  have hX13 : X * X ^ 3 = 0 := by rw [← pow_succ']; exact hX4
  have hX31 : X ^ 3 * X = 0 := by rw [← pow_succ]; exact hX4
  have hX22 : X ^ 2 * X ^ 2 = 0 := by rw [← pow_add]; exact hX4
  have hX23 : X ^ 2 * X ^ 3 = 0 := by rw [← pow_add]; exact hX_ge4 5 (by omega)
  have hX32 : X ^ 3 * X ^ 2 = 0 := by rw [← pow_add]; exact hX_ge4 5 (by omega)
  have hX33 : X ^ 3 * X ^ 3 = 0 := by rw [← pow_add]; exact hX_ge4 6 (by omega)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Vec4 p, X ^ 3 *ᵥ v₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hX3_ne; apply Matrix.ext_of_mulVec_single
    intro j; rw [Matrix.zero_mulVec]; exact hall (Pi.single j 1)
  have hJ4_li : ∀ M : Mat4 p, M ^ 4 = 0 → M ^ 3 *ᵥ v₀ ≠ 0 →
      LinearIndependent (ZMod p) ![v₀, M *ᵥ v₀, M ^ 2 *ᵥ v₀, M ^ 3 *ᵥ v₀] := by
    intro M hM4 hMv3
    have hM_ge4 : ∀ k ≥ 4, M ^ k = 0 := fun k hk => by
      rw [← Nat.add_sub_of_le hk, pow_add, hM4, zero_mul]
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hv_eq : ∑ i : Fin 4, c i • (![v₀, M *ᵥ v₀, M ^ 2 *ᵥ v₀, M ^ 3 *ᵥ v₀] i) =
        ∑ i : Fin 4, c i • (M ^ i.1 *ᵥ v₀) := by
      simp [Fin.sum_univ_four]
    rw [hv_eq] at hc
    have hmul : ∀ m : ℕ, M ^ m *ᵥ (∑ i : Fin 4, c i • (M ^ i.1 *ᵥ v₀)) =
        ∑ i : Fin 4, c i • (M ^ (m + i.1) *ᵥ v₀) := fun m => by
      rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, pow_add]
    have h0 : c 0 = 0 := by
      have h := congrArg (fun u => M ^ 3 *ᵥ u) hc
      rw [hmul 3, Matrix.mulVec_zero, Fin.sum_univ_four] at h
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl, add_zero,
        hM_ge4 4 (by omega), hM_ge4 5 (by omega), hM_ge4 6 (by omega),
        Matrix.zero_mulVec, smul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hMv3
    have h1 : c 1 = 0 := by
      have h := congrArg (fun u => M ^ 2 *ᵥ u) hc
      rw [hmul 2, Matrix.mulVec_zero, Fin.sum_univ_four] at h
      simp only [h0, zero_smul, zero_add, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
        hM_ge4 4 (by omega), hM_ge4 5 (by omega), Matrix.zero_mulVec, smul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hMv3
    have h2 : c 2 = 0 := by
      have h := congrArg (fun u => M ^ 1 *ᵥ u) hc
      rw [hmul 1, Matrix.mulVec_zero, Fin.sum_univ_four] at h
      simp only [h0, h1, zero_smul, zero_add, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
        hM_ge4 4 (by omega), Matrix.zero_mulVec, smul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hMv3
    have h3 : c 3 = 0 := by
      rw [Fin.sum_univ_four] at hc
      simp only [h0, h1, h2, zero_smul, zero_add, show (3 : Fin 4).1 = 3 by rfl] at hc
      exact (smul_eq_zero.mp hc).resolve_right hMv3
    intro i; fin_cases i <;> assumption
  by_cases hc2 : c₂ = 0
  · right
    have hc3 : c₃ ≠ 0 := by
      intro h3; rw [hc2, h3, zero_smul, zero_smul, add_zero] at hY'_eq
      obtain ⟨ha, hb⟩ := hXY_li a₂' b₂' hY'_eq; rw [ha, hb] at hdet'; simp at hdet'
    let s := c₃⁻¹
    have hdet'' : a₁ * (s * b₂') - (s * a₂') * b₁ ≠ 0 := by
      rw [show a₁ * (s * b₂') - (s * a₂') * b₁ = s * (a₁ * b₂' - a₂' * b₁) by ring]
      exact mul_ne_zero (inv_ne_zero hc3) hdet'
    obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, h1, h2⟩ := hgen_L a₁ b₁ (s * a₂') (s * b₂') hdet''
    let M := expM X - 1
    have hM_eq : M = X + (2 : ZMod p)⁻¹ • X ^ 2 + (6 : ZMod p)⁻¹ • X ^ 3 := by
      simp only [M, expM]; abel
    have hM2_tmp : M ^ 2 = X ^ 2 + X ^ 3 := by
      rw [hM_eq, sq]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hX11, hX12, hX21, hX13, hX31, hX22, hX23, hX32, hX33, smul_zero, add_zero]
      have h2inv : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := by field_simp [h2z]; ring
      calc X ^ 2 + (2 : ZMod p)⁻¹ • X ^ 3 + (2 : ZMod p)⁻¹ • X ^ 3
          = X ^ 2 + ((2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹) • X ^ 3 := by rw [add_smul]; abel
        _ = X ^ 2 + X ^ 3 := by rw [h2inv, one_smul]
    have hM3 : M ^ 3 = X ^ 3 := by
      rw [pow_succ, hM2_tmp, hM_eq]
      simp only [add_mul, mul_add, Matrix.mul_smul,
        hX21, hX22, hX23, hX31, hX32, hX33, smul_zero, add_zero]
    have hM4 : M ^ 4 = 0 := by
      rw [pow_succ, hM3, hM_eq]
      simp only [mul_add, Matrix.mul_smul, hX31, hX32, hX33, smul_zero, add_zero]
    have hY'' : (s * a₂') • X₀ + (s * b₂') • Y₀ = X ^ 3 := by
      rw [mul_smul, mul_smul, ← smul_add, show a₂' • X₀ + b₂' • Y₀ = Y' by rfl, hY'_eq, hc2,
        zero_smul, zero_add, smul_smul, inv_mul_cancel₀ hc3, one_smul]
    have hM2_sub : M₂.1 - 1 = M ^ 3 := by
      rw [hM₂_eq, hY'', expM, hM3,
        show (X ^ 3) ^ 2 = 0 from by rw [← pow_mul]; exact hX_ge4 6 (by omega),
        show (X ^ 3) ^ 3 = 0 from by rw [← pow_mul]; exact hX_ge4 9 (by omega)]
      simp
    let v := ![v₀, M *ᵥ v₀, M ^ 2 *ᵥ v₀, M ^ 3 *ᵥ v₀]
    have hv := hJ4_li M hM4 (by rw [hM3]; exact hv₀)
    refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ h1 h2 v hv matJ4 (matJ4 ^ 3)
      (mulAutToMat_actionOfNilp_e1 _ _ _ _ _ _) (mulAutToMat_actionOfNilp_e2 _ _ _ _ _ _) ?_ ?_
    · intro j; rw [hM₁_eq, show expM (a₁ • X₀ + b₁ • Y₀) - 1 = M by rfl]
      fin_cases j
      · simp [v, matJ4, matE]
      · simp [v, matJ4, matE, Matrix.mulVec_mulVec, ← sq]
      · simp [v, matJ4, matE, Matrix.mulVec_mulVec, ← pow_succ']
      · simp [v, matJ4, matE, Matrix.mulVec_mulVec, ← pow_succ', hM4]
    · intro j; rw [hM2_sub]
      fin_cases j
      · simp [v, matJ4_cube, matE]
      · simp [v, matJ4_cube, matE, Matrix.mulVec_mulVec, ← pow_succ, hM4]
      · simp [v, matJ4_cube, matE, Matrix.mulVec_mulVec, ← pow_add,
          show M ^ 5 = 0 from by rw [show (5:ℕ)=4+1 by rfl, pow_succ, hM4, zero_mul]]
      · simp [v, matJ4_cube, matE, Matrix.mulVec_mulVec, ← pow_add,
          show M ^ 6 = 0 from by rw [show (6:ℕ)=4+2 by rfl, pow_add, hM4, zero_mul]]
  · left
    let s := c₂⁻¹
    let d := s * c₃
    let Y''_a := s * a₂'
    let Y''_b := s * b₂'
    have hY'' : Y''_a • X₀ + Y''_b • Y₀ = X ^ 2 + d • X ^ 3 := by
      rw [show Y''_a • X₀ + Y''_b • Y₀ = s • Y' by simp only [Y''_a, Y''_b, Y', smul_add, smul_smul],
        hY'_eq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc2, one_smul]
    let t := (2 : ZMod p)⁻¹ * d - (2 : ZMod p)⁻¹
    let X2_a := a₁ + t * Y''_a
    let X2_b := b₁ + t * Y''_b
    have hdet'' : X2_a * Y''_b - Y''_a * X2_b ≠ 0 := by
      have : X2_a * Y''_b - Y''_a * X2_b = s * (a₁ * b₂' - a₂' * b₁) := by
        simp only [X2_a, X2_b, Y''_a, Y''_b]; ring
      rw [this]; exact mul_ne_zero (inv_ne_zero hc2) hdet'
    obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, h1, h2⟩ := hgen_L X2_a X2_b Y''_a Y''_b hdet''
    let X2 := X2_a • X₀ + X2_b • Y₀
    have hX2_eq : X2 = X + t • X ^ 2 + (t * d) • X ^ 3 := by
      have h1 : X2 = X + t • (Y''_a • X₀ + Y''_b • Y₀) := by
        simp only [X2, X, X2_a, X2_b, add_smul, smul_add, smul_smul]; abel
      rw [h1, hY'', smul_add, smul_smul]; abel
    let M := expM X2 - 1
    have hX2_sq : X2 ^ 2 = X ^ 2 + (2 * t) • X ^ 3 := by
      rw [hX2_eq, sq]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hX11, hX12, hX21, hX13, hX31, hX22, hX23, hX32, hX33, smul_zero, add_zero]
      rw [show (2 * t) • X ^ 3 = t • X ^ 3 + t • X ^ 3 by rw [two_mul, add_smul]]
      abel
    have hX2_cu : X2 ^ 3 = X ^ 3 := by
      rw [pow_succ, hX2_sq, hX2_eq]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hX21, hX22, hX23, hX31, hX32, hX33, smul_zero, add_zero]
    have hM_eq : M = X + ((2 : ZMod p)⁻¹ * d) • X ^ 2 + (t * d + (2 : ZMod p)⁻¹ * (2 * t) + (6 : ZMod p)⁻¹) • X ^ 3 := by
      dsimp only [M]
      rw [expM, hX2_sq, hX2_cu, hX2_eq]
      simp only [smul_add, smul_smul]
      have ht : t + (2 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ * d := by simp only [t]; ring
      rw [← ht]
      simp only [add_smul]; abel
    have hM2 : M ^ 2 = X ^ 2 + d • X ^ 3 := by
      rw [hM_eq, sq]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hX11, hX12, hX21, hX13, hX31, hX22, hX23, hX32, hX33, smul_zero, add_zero]
      have hd : (2 : ZMod p)⁻¹ * d + (2 : ZMod p)⁻¹ * d = d := by field_simp [h2z]; ring
      calc X ^ 2 + ((2 : ZMod p)⁻¹ * d) • X ^ 3 + ((2 : ZMod p)⁻¹ * d) • X ^ 3
          = X ^ 2 + ((2 : ZMod p)⁻¹ * d + (2 : ZMod p)⁻¹ * d) • X ^ 3 := by rw [add_smul]; abel
        _ = X ^ 2 + d • X ^ 3 := by rw [hd]
    have hM3 : M ^ 3 = X ^ 3 := by
      rw [pow_succ, hM2, hM_eq]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hX21, hX22, hX23, hX31, hX32, hX33, smul_zero, add_zero]
    have hM4 : M ^ 4 = 0 := by
      rw [pow_succ, hM3, hM_eq]
      simp only [mul_add, Matrix.mul_smul, hX31, hX32, hX33, smul_zero, add_zero]
    have hM2_sub : M₂.1 - 1 = M ^ 2 := by
      rw [hM₂_eq, hY'', expM, ← hM2,
        show (M ^ 2) ^ 2 = 0 from by rw [← pow_mul]; exact hM4,
        show (M ^ 2) ^ 3 = 0 from by rw [← pow_mul, show 2 * 3 = 4 + 2 by rfl, pow_add, hM4, zero_mul]]
      simp
    let v := ![v₀, M *ᵥ v₀, M ^ 2 *ᵥ v₀, M ^ 3 *ᵥ v₀]
    have hv := hJ4_li M hM4 (by rw [hM3]; exact hv₀)
    refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ h1 h2 v hv matJ4 (matJ4 ^ 2)
      (mulAutToMat_actionOfNilp_e1 _ _ _ _ _ _) (mulAutToMat_actionOfNilp_e2 _ _ _ _ _ _) ?_ ?_
    · intro j; rw [hM₁_eq, show expM (X2_a • X₀ + X2_b • Y₀) - 1 = M by rfl]
      fin_cases j
      · simp [v, matJ4, matE]
      · simp [v, matJ4, matE, Matrix.mulVec_mulVec, ← sq]
      · simp [v, matJ4, matE, Matrix.mulVec_mulVec, ← pow_succ']
      · simp [v, matJ4, matE, Matrix.mulVec_mulVec, ← pow_succ', hM4]
    · intro j; rw [hM2_sub]
      fin_cases j
      · simp [v, matJ4_sq, matE]
      · simp [v, matJ4_sq, matE, Matrix.mulVec_mulVec, ← pow_succ]
      · simp [v, matJ4_sq, matE, Matrix.mulVec_mulVec, ← pow_add, hM4]
      · simp [v, matJ4_sq, matE, Matrix.mulVec_mulVec, ← pow_add,
          show M ^ 5 = 0 from by rw [show (5:ℕ)=4+1 by rfl, pow_succ, hM4, zero_mul]]

private lemma classify_odd_case3 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : 3 ≤ p)
    (η : ZMod p) (hη_nsq : ¬ IsSquare η) (f : Action p)
    (X₀ Y₀ : Mat4 p)
    (hL_comm : ∀ a₁ b₁ a₂ b₂ : ZMod p,
      (a₁ • X₀ + b₁ • Y₀) * (a₂ • X₀ + b₂ • Y₀) = (a₂ • X₀ + b₂ • Y₀) * (a₁ • X₀ + b₁ • Y₀))
    (hL_nilp : ∀ a b : ZMod p, (a • X₀ + b • Y₀) ^ 4 = 0 ∧ (p = 3 → (a • X₀ + b • Y₀) ^ 3 = 0))
    (hXY_li : ∀ a b : ZMod p, a • X₀ + b • Y₀ = 0 → a = 0 ∧ b = 0)
    (hgen_L : ∀ (a₁ b₁ a₂ b₂ : ZMod p), a₁ * b₂ - a₂ * b₁ ≠ 0 →
      ∃ M₁ M₂ : (Mat4 p)ˣ, M₁ ∈ f.val.range.map mulAutToGL.toMonoidHom ∧
        M₂ ∈ f.val.range.map mulAutToGL.toMonoidHom ∧
        M₁.1 = expM (a₁ • X₀ + b₁ • Y₀) ∧ M₂.1 = expM (a₂ • X₀ + b₂ • Y₀) ∧
        M₁ ≠ 1 ∧ ∀ k : ℕ, M₂ ≠ M₁ ^ k)
    (hcase4 : ∀ a b : ZMod p, (a • X₀ + b • Y₀) ^ 3 = 0)
    (hcase3 : ∃ a b : ZMod p, (a • X₀ + b • Y₀) ^ 2 ≠ 0) :
    ∃ i : Fin 10, imageClass p f = imageClass p (repOddFn hp3 η i) := by
  rcases hcase3 with ⟨a₁, b₁, hX2_ne⟩
  have hab1 : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
    by_contra h0; push Not at h0; rw [h0.1, h0.2] at hX2_ne; simp at hX2_ne
  obtain ⟨a₂, b₂, hdet_ab⟩ : ∃ a₂ b₂ : ZMod p, a₁ * b₂ - a₂ * b₁ ≠ 0 := by
    rcases hab1 with h | h
    · exact ⟨0, 1, by simpa using h⟩
    · exact ⟨1, 0, by simpa [neg_eq_zero] using h⟩
  let X := a₁ • X₀ + b₁ • Y₀
  let Y := a₂ • X₀ + b₂ • Y₀
  have hX3 : X ^ 3 = 0 := hcase4 a₁ b₁
  have hY3 : Y ^ 3 = 0 := hcase4 a₂ b₂
  have hXY_comm : X * Y = Y * X := hL_comm a₁ b₁ a₂ b₂
  obtain ⟨hX2Y, hYX2⟩ := comm_nilp_sq_mul_eq_zero hXY_comm hX3 (hL_nilp a₂ b₂).1
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Vec4 p, X ^ 2 *ᵥ v₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hX2_ne; apply Matrix.ext_of_mulVec_single
    intro j; rw [Matrix.zero_mulVec]; exact hall (Pi.single j 1)
  let v₁ := X *ᵥ v₀
  let v₂ := X ^ 2 *ᵥ v₀
  have hv₂_ker : X *ᵥ v₂ = 0 := by
    simp only [v₂, Matrix.mulVec_mulVec, ← pow_succ', hX3, Matrix.zero_mulVec]
  have hker_fr : 2 ≤ Module.finrank (ZMod p) (LinearMap.ker X.mulVecLin) := by
    by_contra hlt
    have hker1 : Module.finrank (ZMod p) (LinearMap.ker X.mulVecLin) = 1 := by
      have hpos : 0 < Module.finrank (ZMod p) (LinearMap.ker X.mulVecLin) := by
        have hmem : v₂ ∈ LinearMap.ker X.mulVecLin := hv₂_ker
        have := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
        rw [finrank_span_singleton hv₀] at this; omega
      omega
    have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    simp only [Module.finrank_fin_fun] at hrn
    have hrg3 : Module.finrank (ZMod p) (LinearMap.range X.mulVecLin) = 3 := by omega
    let fR : LinearMap.range X.mulVecLin →ₗ[ZMod p] Vec4 p := X.mulVecLin.domRestrict _
    have hrnR := LinearMap.finrank_range_add_finrank_ker fR
    have hkerR_le : Module.finrank (ZMod p) (LinearMap.ker fR) ≤ 1 := by
      have hmap_le : (LinearMap.ker fR).map (Submodule.subtype _) ≤ LinearMap.ker X.mulVecLin := by
        rintro _ ⟨⟨u, hu⟩, hku, rfl⟩; exact hku
      have hfr := Submodule.finrank_mono hmap_le
      rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (Submodule.subtype _) (Submodule.subtype_injective _) _)] at hfr
      omega
    have hrgR_le : Module.finrank (ZMod p) (LinearMap.range fR) ≤ 1 := by
      have hle : LinearMap.range fR ≤ LinearMap.ker X.mulVecLin := by
        rintro _ ⟨⟨_, ⟨u, rfl⟩⟩, rfl⟩
        change X *ᵥ (X *ᵥ (X *ᵥ u)) = 0
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← sq, ← pow_succ, hX3, Matrix.zero_mulVec]
      exact (Submodule.finrank_mono hle).trans_eq hker1
    omega
  obtain ⟨v₃, hv₃_ker, hv₃_not⟩ : ∃ v₃ ∈ LinearMap.ker X.mulVecLin,
      v₃ ∉ Submodule.span (ZMod p) ({v₂} : Set (Vec4 p)) :=
    exists_not_mem_of_finrank_lt (by rw [finrank_span_singleton hv₀]; exact Nat.lt_of_lt_of_le (by omega) hker_fr)
  have hv₃_X : X *ᵥ v₃ = 0 := hv₃_ker
  let v : Fin 4 → Vec4 p := fun | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  have hv_li : LinearIndependent (ZMod p) v := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_four] at hc
    change c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • v₃ = 0 at hc
    have hv3_2 : X ^ 2 *ᵥ v₃ = 0 := by rw [sq, ← Matrix.mulVec_mulVec, hv₃_X, Matrix.mulVec_zero]
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun u => X ^ 2 *ᵥ u) hc
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, v₁, v₂,
        Matrix.mulVec_mulVec, ← pow_succ, hX3,
        show X ^ 2 * X ^ 2 = 0 from by rw [← pow_add]; exact (hL_nilp a₁ b₁).1,
        hv3_2, Matrix.zero_mulVec, smul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hv₀
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun u => X *ᵥ u) hc
      rw [hc0, zero_smul, zero_add] at h
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, v₁, v₂,
        Matrix.mulVec_mulVec, ← sq, ← pow_succ', hX3, Matrix.zero_mulVec, hv₃_X,
        smul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hv₀
    have hc3 : c 3 = 0 := by
      rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hc
      by_contra h3; apply hv₃_not
      have : v₃ = (-((c 3)⁻¹ * c 2)) • v₂ := by
        have hs := congrArg ((c 3)⁻¹ • ·) hc
        simp only [smul_add, smul_smul, inv_mul_cancel₀ h3, one_smul, smul_zero] at hs
        calc v₃ = ((c 3)⁻¹ * c 2) • v₂ + v₃ - ((c 3)⁻¹ * c 2) • v₂ := by abel
          _ = 0 - ((c 3)⁻¹ * c 2) • v₂ := by rw [hs]
          _ = _ := by simp only [neg_smul]; abel
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hc2 : c 2 = 0 := by
      rw [hc0, hc1, hc3, zero_smul, zero_smul, zero_smul, zero_add, zero_add, add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right hv₀
    intro i; fin_cases i <;> assumption
  have hv_span : Submodule.span (ZMod p) (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hv_li, Fintype.card_fin]; simp [Vec4])
  have hYv₂ : Y *ᵥ v₂ = 0 := by
    simp only [v₂, Matrix.mulVec_mulVec, hYX2, Matrix.zero_mulVec]
  have hYv₀_mem : Y *ᵥ v₀ ∈ Submodule.span (ZMod p) (Set.range v) := hv_span.symm ▸ trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hYv₀_mem
  rcases hYv₀_mem with ⟨r, hr⟩; rw [Fin.sum_univ_four] at hr
  change r 0 • v₀ + r 1 • v₁ + r 2 • v₂ + r 3 • v₃ = Y *ᵥ v₀ at hr
  have hYv₃_mem : Y *ᵥ v₃ ∈ Submodule.span (ZMod p) (Set.range v) := hv_span.symm ▸ trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hYv₃_mem
  rcases hYv₃_mem with ⟨q, hq⟩; rw [Fin.sum_univ_four] at hq
  change q 0 • v₀ + q 1 • v₁ + q 2 • v₂ + q 3 • v₃ = Y *ᵥ v₃ at hq
  have hXYv3 : X *ᵥ (Y *ᵥ v₃) = 0 := by
    rw [Matrix.mulVec_mulVec, hXY_comm, ← Matrix.mulVec_mulVec, hv₃_X, Matrix.mulVec_zero]
  have hq01 : q 0 = 0 ∧ q 1 = 0 := by
    rw [← hq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hv₂_ker, hv₃_X,
      smul_zero, smul_zero, add_zero, add_zero] at hXYv3
    have hcomb : ∑ i : Fin 4, (![0, q 0, q 1, 0] i) • v i = 0 := by
      rw [Fin.sum_univ_four]
      change (0 : ZMod p) • v₀ + q 0 • v₁ + q 1 • v₂ + (0 : ZMod p) • v₃ = 0
      simpa [v₁, v₂, sq, Matrix.mulVec_mulVec] using hXYv3
    have hall := Fintype.linearIndependent_iff.mp hv_li _ hcomb
    exact ⟨hall 1, hall 2⟩
  have hYv₃_eq : Y *ᵥ v₃ = q 2 • v₂ + q 3 • v₃ := by
    rw [← hq, hq01.1, hq01.2, zero_smul, zero_smul, zero_add, zero_add]
  have hq3 : q 3 = 0 := by
    have hpow : ∀ m : ℕ, 1 ≤ m → Y ^ m *ᵥ v₃ = (q 3 ^ (m - 1) * q 2) • v₂ + q 3 ^ m • v₃ := by
      intro m hm; induction m with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp [hYv₃_eq]
        | succ k' =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), Matrix.mulVec_add,
            Matrix.mulVec_smul, Matrix.mulVec_smul, hYv₂, smul_zero, zero_add, hYv₃_eq,
            smul_add, smul_smul, smul_smul, ← pow_succ]
          simp
    have h3 := hpow 3 (by omega)
    rw [hY3, Matrix.zero_mulVec] at h3
    have hcomb : ∑ i : Fin 4, (![0, 0, q 3 ^ 2 * q 2, q 3 ^ 3] i) • v i = 0 := by
      rw [Fin.sum_univ_four]
      change (0 : ZMod p) • v₀ + (0 : ZMod p) • v₁ + (q 3 ^ 2 * q 2) • v₂ + q 3 ^ 3 • v₃ = 0
      simpa using h3.symm
    exact eq_zero_of_pow_eq_zero ((Fintype.linearIndependent_iff.mp hv_li _ hcomb) 3)
  have hYv₃_simp : Y *ᵥ v₃ = q 2 • v₂ := by rw [hYv₃_eq, hq3, zero_smul, add_zero]
  have hYv₁ : Y *ᵥ v₁ = r 0 • v₁ + r 1 • v₂ := by
    calc Y *ᵥ v₁ = (Y * X) *ᵥ v₀ := by rw [Matrix.mulVec_mulVec]
      _ = (X * Y) *ᵥ v₀ := by rw [hXY_comm]
      _ = X *ᵥ (Y *ᵥ v₀) := by rw [← Matrix.mulVec_mulVec]
      _ = X *ᵥ (r 0 • v₀ + r 1 • v₁ + r 2 • v₂ + r 3 • v₃) := by rw [← hr]
      _ = r 0 • v₁ + r 1 • v₂ := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hv₂_ker, hv₃_X, smul_zero, add_zero]
        simp [v₁, v₂, sq, Matrix.mulVec_mulVec]
  have hr0 : r 0 = 0 := by
    have hY3v₀ : Y ^ 3 *ᵥ v₀ = 0 := by rw [hY3, Matrix.zero_mulVec]
    have hstep : ∀ (a0 a1 a2 a3 : ZMod p),
        Y *ᵥ (a0 • v₀ + a1 • v₁ + a2 • v₂ + a3 • v₃) =
        (a0 * r 0) • v₀ + (a0 * r 1 + a1 * r 0) • v₁ +
        (a0 * r 2 + a1 * r 1 + a3 * q 2) • v₂ + (a0 * r 3) • v₃ := fun a0 a1 a2 a3 => by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ← hr, hYv₁, hYv₂, hYv₃_simp,
        smul_add, smul_smul, smul_zero, add_zero, add_smul]
      abel
    have hY2v0 : Y ^ 2 *ᵥ v₀ = (r 0 * r 0) • v₀ + (r 0 * r 1 + r 1 * r 0) • v₁ +
        (r 0 * r 2 + r 1 * r 1 + r 3 * q 2) • v₂ + (r 0 * r 3) • v₃ := by
      rw [sq, ← Matrix.mulVec_mulVec, ← hr]; exact hstep (r 0) (r 1) (r 2) (r 3)
    have hY3v0_exp : Y ^ 3 *ᵥ v₀ = (r 0 * r 0 * r 0) • v₀ +
        (r 0 * r 0 * r 1 + (r 0 * r 1 + r 1 * r 0) * r 0) • v₁ +
        (r 0 * r 0 * r 2 + (r 0 * r 1 + r 1 * r 0) * r 1 + (r 0 * r 3) * q 2) • v₂ +
        (r 0 * r 0 * r 3) • v₃ := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, hY2v0]; exact hstep _ _ _ _
    rw [hY3v₀] at hY3v0_exp
    have hcomb : ∑ i : Fin 4, (![r 0 * r 0 * r 0, r 0 * r 0 * r 1 + (r 0 * r 1 + r 1 * r 0) * r 0,
        r 0 * r 0 * r 2 + (r 0 * r 1 + r 1 * r 0) * r 1 + (r 0 * r 3) * q 2, r 0 * r 0 * r 3] i) •
        v i = 0 := by
      rw [Fin.sum_univ_four]; exact hY3v0_exp.symm
    have hcube : r 0 * r 0 * r 0 = 0 := (Fintype.linearIndependent_iff.mp hv_li _ hcomb) 0
    have hcube' : r 0 ^ 3 = 0 := by rw [pow_succ, sq]; exact hcube
    exact eq_zero_of_pow_eq_zero hcube'
  let a₂' := a₂ - r 1 * a₁
  let b₂' := b₂ - r 1 * b₁
  let Y' := a₂' • X₀ + b₂' • Y₀
  have hdet' : a₁ * b₂' - a₂' * b₁ ≠ 0 := by
    have : a₁ * b₂' - a₂' * b₁ = a₁ * b₂ - a₂ * b₁ := by simp only [a₂', b₂']; ring
    rw [this]; exact hdet_ab
  have hY'_sub : Y' = Y - r 1 • X := by
    simp only [Y', X, Y, a₂', b₂', sub_smul, smul_add, smul_smul]; abel
  let b := r 2
  let c := r 3
  let d := q 2
  have hY'v0 : Y' *ᵥ v₀ = b • v₂ + c • v₃ := by
    rw [hY'_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, ← hr, hr0, zero_smul, zero_add]
    simp only [b, c, v₁]; abel
  have hY'v1 : Y' *ᵥ v₁ = 0 := by
    rw [hY'_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, hYv₁, hr0, zero_smul, zero_add]
    simp [v₁, v₂, sq, Matrix.mulVec_mulVec]
  have hY'v2 : Y' *ᵥ v₂ = 0 := by
    rw [hY'_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, hYv₂, hv₂_ker, smul_zero, sub_zero]
  have hY'v3 : Y' *ᵥ v₃ = d • v₂ := by
    rw [hY'_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, hYv₃_simp, hv₃_X, smul_zero, sub_zero]
  have hbcd_ne : b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by
    by_contra h0; push Not at h0
    have hY'0 : Y' = 0 := by
      apply Matrix.ext_of_mulVec_single; intro j
      have hm : Pi.single j (1 : ZMod p) ∈ Submodule.span (ZMod p) (Set.range v) := hv_span.symm ▸ trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hm
      rcases hm with ⟨u, hu⟩; rw [← hu, Fin.sum_univ_four, Matrix.zero_mulVec]
      change Y' *ᵥ (u 0 • v₀ + u 1 • v₁ + u 2 • v₂ + u 3 • v₃) = 0
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, hY'v0, hY'v1, hY'v2, hY'v3, h0.1, h0.2.1, h0.2.2]
    obtain ⟨ha, hb⟩ := hXY_li a₂' b₂' hY'0; rw [ha, hb] at hdet'; simp at hdet'
  have hX_exp : expM X - 1 = X + (2 : ZMod p)⁻¹ • X ^ 2 := by simp only [expM, hX3, smul_zero, add_zero]; abel
  have hY'_exp : ∀ (s : ZMod p), expM (s • Y') - 1 = s • Y' + ((2 : ZMod p)⁻¹ * s * s) • Y' ^ 2 := fun s => by
    have hY'3 : Y' ^ 3 = 0 := hcase4 a₂' b₂'
    rw [expM, smul_pow, smul_pow, hY'3, smul_zero, smul_zero, add_zero, smul_smul, sq s, ← mul_assoc]
    abel
  let M₁X := X + (2 : ZMod p)⁻¹ • X ^ 2
  have hM1X_v0 : M₁X *ᵥ v₀ = v₁ + (2 : ZMod p)⁻¹ • v₂ := by
    simp only [M₁X, Matrix.add_mulVec, Matrix.smul_mulVec, v₁, v₂]
  have hM1X_v1 : M₁X *ᵥ v₁ = v₂ := by
    change (X + (2 : ZMod p)⁻¹ • X ^ 2) *ᵥ (X *ᵥ v₀) = X ^ 2 *ᵥ v₀
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← sq, ← pow_succ, hX3, Matrix.zero_mulVec, smul_zero, add_zero]
  have hM1X_v2 : M₁X *ᵥ v₂ = 0 := by
    have h2 : X ^ 2 *ᵥ v₂ = 0 := by rw [sq, ← Matrix.mulVec_mulVec, hv₂_ker, Matrix.mulVec_zero]
    simp only [M₁X, Matrix.add_mulVec, Matrix.smul_mulVec, hv₂_ker, h2, smul_zero, add_zero]
  have hM1X_v3 : M₁X *ᵥ v₃ = 0 := by
    have h2 : X ^ 2 *ᵥ v₃ = 0 := by rw [sq, ← Matrix.mulVec_mulVec, hv₃_X, Matrix.mulVec_zero]
    simp only [M₁X, Matrix.add_mulVec, Matrix.smul_mulVec, hv₃_X, h2, smul_zero, add_zero]
  have hY'2_v0 : Y' ^ 2 *ᵥ v₀ = (c * d) • v₂ := by
    rw [sq, ← Matrix.mulVec_mulVec, hY'v0, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hY'v2, hY'v3, smul_zero, zero_add, smul_smul]
  have hY'2_v1 : Y' ^ 2 *ᵥ v₁ = 0 := by rw [sq, ← Matrix.mulVec_mulVec, hY'v1, Matrix.mulVec_zero]
  have hY'2_v2 : Y' ^ 2 *ᵥ v₂ = 0 := by rw [sq, ← Matrix.mulVec_mulVec, hY'v2, Matrix.mulVec_zero]
  have hY'2_v3 : Y' ^ 2 *ᵥ v₃ = 0 := by rw [sq, ← Matrix.mulVec_mulVec, hY'v3, Matrix.mulVec_smul, hY'v2, smul_zero]
  let mkW : ZMod p → ZMod p → ZMod p → Fin 4 → Vec4 p := fun α γ δ => fun
    | 0 => v₀ + α • v₃
    | 1 => v₁ + (2 : ZMod p)⁻¹ • v₂
    | 2 => v₂
    | 3 => γ • v₃ + δ • v₂
  have hchange_li : ∀ (α γ δ : ZMod p), γ ≠ 0 → LinearIndependent (ZMod p) (mkW α γ δ) := by
    intro α γ δ hγ
    rw [Fintype.linearIndependent_iff]; intro u hu; rw [Fin.sum_univ_four] at hu
    change u 0 • (v₀ + α • v₃) + u 1 • (v₁ + (2 : ZMod p)⁻¹ • v₂) + u 2 • v₂ + u 3 • (γ • v₃ + δ • v₂) = 0 at hu
    have hcomb : ∑ i : Fin 4,
        (![u 0, u 1, u 1 * (2 : ZMod p)⁻¹ + u 2 + u 3 * δ, u 0 * α + u 3 * γ] i) • v i = 0 := by
      rw [Fin.sum_univ_four]
      change u 0 • v₀ + u 1 • v₁ + (u 1 * (2 : ZMod p)⁻¹ + u 2 + u 3 * δ) • v₂ + (u 0 * α + u 3 * γ) • v₃ = 0
      rw [← hu]; simp only [smul_add, smul_smul, add_smul]; abel
    have hall := Fintype.linearIndependent_iff.mp hv_li _ hcomb
    have hu0 : u 0 = 0 := hall 0
    have hu1 : u 1 = 0 := hall 1
    have hu3 : u 3 = 0 := by
      have := hall 3; rw [hu0, zero_mul, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_right hγ
    have hu2 : u 2 = 0 := by
      have := hall 2; rw [hu1, hu3] at this; simpa using this
    intro i; fin_cases i <;> assumption
  have hX31_apply : ∀ i j : Fin 4,
      matX31 (p := p) i j = if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [matX31, matE]
  have hM1X_mkW : ∀ (α γ δ : ZMod p) (j : Fin 4),
      M₁X *ᵥ mkW α γ δ j = ∑ i : Fin 4, matX31 (p := p) i j • mkW α γ δ i := by
    intro α γ δ j
    fin_cases j
    · simp [mkW, hX31_apply, Matrix.mulVec_add, Matrix.mulVec_smul, hM1X_v0, hM1X_v3]
    · simp [mkW, hX31_apply, Matrix.mulVec_add, Matrix.mulVec_smul, hM1X_v1, hM1X_v2]
    · simp [mkW, hX31_apply, hM1X_v2]
    · simp [mkW, hX31_apply, Matrix.mulVec_add, Matrix.mulVec_smul, hM1X_v2, hM1X_v3]
  by_cases hc0 : c = 0
  · by_cases hd0 : d = 0
    · have hb0 : b ≠ 0 := by rcases hbcd_ne with h | h | h; exact h; exact absurd hc0 h; exact absurd hd0 h
      let s := b⁻¹
      have hdet'' : a₁ * (s * b₂') - (s * a₂') * b₁ ≠ 0 := by
        rw [show a₁ * (s * b₂') - (s * a₂') * b₁ = s * (a₁ * b₂' - a₂' * b₁) by ring]
        exact mul_ne_zero (inv_ne_zero hb0) hdet'
      obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, h1, h2⟩ := hgen_L a₁ b₁ (s * a₂') (s * b₂') hdet''
      refine ⟨5, ?_⟩; simp only [repOddFn]
      refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ h1 h2 (mkW 0 1 0) (hchange_li 0 1 0 one_ne_zero) matX31 (matE 2 0)
        (mulAutToMat_actionOfCubeZero_e1 _ _ _ _ _ _ _ _)
        (mulAutToMat_actionOfCubeZero_e2 _ _ _ _ _ _ _ _) ?_ ?_
      · intro j; rw [hM₁_eq, show expM (a₁ • X₀ + b₁ • Y₀) - 1 = M₁X from hX_exp]; exact hM1X_mkW 0 1 0 j
      · intro j
        rw [hM₂_eq, show (s * a₂') • X₀ + (s * b₂') • Y₀ = s • Y' by rw [mul_smul, mul_smul, ← smul_add], hY'_exp s]
        match j with
        | 0 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec,
            hY'v0, hY'2_v0, hc0, hd0, smul_smul, s, inv_mul_cancel₀ hb0]
        | 1 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec,
            Matrix.mulVec_add, Matrix.mulVec_smul, hY'v1, hY'v2, hY'2_v1, hY'2_v2]
        | 2 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec, hY'v2, hY'2_v2]
        | 3 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec,
            hY'v3, hY'2_v3, hd0]
    · let s := d⁻¹
      have hdet'' : a₁ * (s * b₂') - (s * a₂') * b₁ ≠ 0 := by
        rw [show a₁ * (s * b₂') - (s * a₂') * b₁ = s * (a₁ * b₂' - a₂' * b₁) by ring]
        exact mul_ne_zero (inv_ne_zero hd0) hdet'
      obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, h1, h2⟩ := hgen_L a₁ b₁ (s * a₂') (s * b₂') hdet''
      refine ⟨6, ?_⟩; simp only [repOddFn]
      refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ h1 h2 (mkW (-(b * d⁻¹)) 1 0) (hchange_li (-(b * d⁻¹)) 1 0 one_ne_zero) matX31 (matE 2 3)
        (mulAutToMat_actionOfCubeZero_e1 _ _ _ _ _ _ _ _)
        (mulAutToMat_actionOfCubeZero_e2 _ _ _ _ _ _ _ _) ?_ ?_
      · intro j; rw [hM₁_eq, show expM (a₁ • X₀ + b₁ • Y₀) - 1 = M₁X from hX_exp]; exact hM1X_mkW (-(b * d⁻¹)) 1 0 j
      · intro j
        rw [hM₂_eq, show (s * a₂') • X₀ + (s * b₂') • Y₀ = s • Y' by rw [mul_smul, mul_smul, ← smul_add], hY'_exp s]
        match j with
        | 0 =>
          simp only [mkW, Fin.sum_univ_four, matE, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
            and_false, ↓reduceIte, zero_smul, add_zero, Matrix.add_mulVec,
            Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hY'v0, hY'v3, hY'2_v0,
            hY'2_v3, hc0, zero_mul, smul_zero, smul_smul]
          rw [← add_smul, show s * b + -(b * d⁻¹) * (s * d) = 0 by field_simp [hd0]; ring, zero_smul]
        | 1 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec,
            Matrix.mulVec_add, Matrix.mulVec_smul, hY'v1, hY'v2, hY'2_v1, hY'2_v2]
        | 2 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec, hY'v2, hY'2_v2]
        | 3 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec,
            hY'v3, hY'2_v3, smul_smul, s, inv_mul_cancel₀ hd0]
  · by_cases hd0 : d = 0
    · obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, h1, h2⟩ := hgen_L a₁ b₁ a₂' b₂' hdet'
      refine ⟨7, ?_⟩; simp only [repOddFn]
      refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ h1 h2 (mkW 0 c b) (hchange_li 0 c b hc0) matX31 (matE 3 0)
        (mulAutToMat_actionOfCubeZero_e1 _ _ _ _ _ _ _ _)
        (mulAutToMat_actionOfCubeZero_e2 _ _ _ _ _ _ _ _) ?_ ?_
      · intro j; rw [hM₁_eq, show expM (a₁ • X₀ + b₁ • Y₀) - 1 = M₁X from hX_exp]; exact hM1X_mkW 0 c b j
      · intro j
        rw [hM₂_eq, show a₂' • X₀ + b₂' • Y₀ = (1 : ZMod p) • Y' by simp [Y'], hY'_exp 1]
        match j with
        | 0 =>
          simp only [mkW, Fin.sum_univ_four, matE, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
            false_and, and_self, ↓reduceIte, zero_smul, zero_add, add_zero, one_smul,
            Matrix.add_mulVec, Matrix.smul_mulVec, hY'v0, hY'2_v0, hd0, mul_zero, smul_zero]
          abel
        | 1 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec,
            Matrix.mulVec_add, Matrix.mulVec_smul, hY'v1, hY'v2, hY'2_v1, hY'2_v2]
        | 2 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec, hY'v2, hY'2_v2]
        | 3 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec,
            Matrix.mulVec_add, Matrix.mulVec_smul, hY'v2, hY'v3, hY'2_v2, hY'2_v3, hd0]
    · have hcd0 : c * d ≠ 0 := mul_ne_zero hc0 hd0
      by_cases hsq : IsSquare (c * d)
      · rcases hsq with ⟨t, ht⟩
        have ht0 : t ≠ 0 := fun h => hcd0 (by rw [ht, h, mul_zero])
        let s := t⁻¹
        have hdet'' : a₁ * (s * b₂') - (s * a₂') * b₁ ≠ 0 := by
          rw [show a₁ * (s * b₂') - (s * a₂') * b₁ = s * (a₁ * b₂' - a₂' * b₁) by ring]
          exact mul_ne_zero (inv_ne_zero ht0) hdet'
        obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, h1, h2⟩ := hgen_L a₁ b₁ (s * a₂') (s * b₂') hdet''
        refine ⟨8, ?_⟩; simp only [repOddFn]
        refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ h1 h2
          (mkW (-(b * d⁻¹)) (s * c) (2 : ZMod p)⁻¹)
          (hchange_li (-(b * d⁻¹)) (s * c) (2 : ZMod p)⁻¹ (mul_ne_zero (inv_ne_zero ht0) hc0))
          matX31 ((1 : ZMod p) • matE 2 3 + matE 3 0)
          (mulAutToMat_actionOfCubeZero_e1 _ _ _ _ _ _ _ _)
          (mulAutToMat_actionOfCubeZero_e2 _ _ _ _ _ _ _ _) ?_ ?_
        · intro j; rw [hM₁_eq, show expM (a₁ • X₀ + b₁ • Y₀) - 1 = M₁X from hX_exp]
          exact hM1X_mkW (-(b * d⁻¹)) (s * c) (2 : ZMod p)⁻¹ j
        · intro j
          rw [hM₂_eq, show (s * a₂') • X₀ + (s * b₂') • Y₀ = s • Y' by rw [mul_smul, mul_smul, ← smul_add], hY'_exp s]
          have hs2 : s * s * (c * d) = 1 := by simp only [s, ht]; field_simp [ht0]
          match j with
          | 0 =>
            simp only [mkW, Fin.sum_univ_four, matE, Matrix.add_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq, and_false, false_and, and_self,
              ↓reduceIte, smul_zero, zero_add, add_zero, one_smul, zero_smul, one_mul, zero_mul,
              Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
              hY'v0, hY'v3, hY'2_v0, hY'2_v3, smul_add, smul_smul]
            have hb_cancel : (s * b) • v₂ + (-(b * d⁻¹) * (s * d)) • v₂ = 0 := by
              rw [← add_smul, show s * b + -(b * d⁻¹) * (s * d) = 0 by field_simp [hd0]; ring, zero_smul]
            have h2_eq : (2 : ZMod p)⁻¹ * s * s * (c * d) = (2 : ZMod p)⁻¹ := by
              rw [mul_assoc (2 : ZMod p)⁻¹ s s, mul_assoc (2 : ZMod p)⁻¹, hs2, mul_one]
            rw [h2_eq]
            calc (s * b) • v₂ + (s * c) • v₃ + (2 : ZMod p)⁻¹ • v₂ + (-(b * d⁻¹) * (s * d)) • v₂
                = ((s * b) • v₂ + (-(b * d⁻¹) * (s * d)) • v₂) + ((s * c) • v₃ + (2 : ZMod p)⁻¹ • v₂) := by abel
              _ = (s * c) • v₃ + (2 : ZMod p)⁻¹ • v₂ := by rw [hb_cancel, zero_add]
          | 1 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec,
              Matrix.mulVec_add, Matrix.mulVec_smul, hY'v1, hY'v2, hY'2_v1, hY'2_v2]
          | 2 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec, hY'v2, hY'2_v2]
          | 3 =>
            simp only [mkW, Fin.sum_univ_four, matE, Matrix.add_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq, and_false, false_and, and_self,
              ↓reduceIte, smul_zero, zero_add, add_zero, one_smul, zero_smul,
              Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
              hY'v2, hY'v3, hY'2_v2, hY'2_v3, smul_smul]
            rw [show s * c * (s * d) = s * s * (c * d) by ring, hs2, one_smul]
      · obtain ⟨t, ht0, ht_eq⟩ := nonSquare_div_isSquare hp2 hη_nsq hsq hcd0
        let s := t⁻¹
        have hdet'' : a₁ * (s * b₂') - (s * a₂') * b₁ ≠ 0 := by
          rw [show a₁ * (s * b₂') - (s * a₂') * b₁ = s * (a₁ * b₂' - a₂' * b₁) by ring]
          exact mul_ne_zero (inv_ne_zero ht0) hdet'
        obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, h1, h2⟩ := hgen_L a₁ b₁ (s * a₂') (s * b₂') hdet''
        refine ⟨9, ?_⟩; simp only [repOddFn]
        refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ h1 h2
          (mkW (-(b * d⁻¹)) (s * c) ((2 : ZMod p)⁻¹ * η))
          (hchange_li (-(b * d⁻¹)) (s * c) ((2 : ZMod p)⁻¹ * η) (mul_ne_zero (inv_ne_zero ht0) hc0))
          matX31 (η • matE 2 3 + matE 3 0)
          (mulAutToMat_actionOfCubeZero_e1 _ _ _ _ _ _ _ _)
          (mulAutToMat_actionOfCubeZero_e2 _ _ _ _ _ _ _ _) ?_ ?_
        · intro j; rw [hM₁_eq, show expM (a₁ • X₀ + b₁ • Y₀) - 1 = M₁X from hX_exp]
          exact hM1X_mkW (-(b * d⁻¹)) (s * c) ((2 : ZMod p)⁻¹ * η) j
        · intro j
          rw [hM₂_eq, show (s * a₂') • X₀ + (s * b₂') • Y₀ = s • Y' by rw [mul_smul, mul_smul, ← smul_add], hY'_exp s]
          have hs2 : s * s * (c * d) = η := by simp only [s, ← ht_eq]; field_simp [ht0]
          match j with
          | 0 =>
            simp only [mkW, Fin.sum_univ_four, matE, Matrix.add_apply, Matrix.smul_apply,
              Matrix.of_apply, Fin.isValue, Fin.reduceEq, and_false, false_and, and_self,
              ↓reduceIte, smul_zero, zero_add, add_zero, zero_smul, one_mul, zero_mul,
              Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
              hY'v0, hY'v3, hY'2_v0, hY'2_v3, smul_add, smul_smul]
            have hb_cancel : (s * b) • v₂ + (-(b * d⁻¹) * (s * d)) • v₂ = 0 := by
              rw [← add_smul, show s * b + -(b * d⁻¹) * (s * d) = 0 by field_simp [hd0]; ring, zero_smul]
            have h2_eq : (2 : ZMod p)⁻¹ * s * s * (c * d) = (2 : ZMod p)⁻¹ * η := by
              rw [mul_assoc (2 : ZMod p)⁻¹ s s, mul_assoc (2 : ZMod p)⁻¹, hs2]
            rw [h2_eq]
            calc (s * b) • v₂ + (s * c) • v₃ + ((2 : ZMod p)⁻¹ * η) • v₂ + (-(b * d⁻¹) * (s * d)) • v₂
                = ((s * b) • v₂ + (-(b * d⁻¹) * (s * d)) • v₂) + ((s * c) • v₃ + ((2 : ZMod p)⁻¹ * η) • v₂) := by abel
              _ = (s * c) • v₃ + ((2 : ZMod p)⁻¹ * η) • v₂ := by rw [hb_cancel, zero_add]
          | 1 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec,
              Matrix.mulVec_add, Matrix.mulVec_smul, hY'v1, hY'v2, hY'2_v1, hY'2_v2]
          | 2 => simp [mkW, matE, Matrix.add_mulVec, Matrix.smul_mulVec, hY'v2, hY'2_v2]
          | 3 =>
            simp only [mkW, Fin.sum_univ_four, matE, Matrix.add_apply, Matrix.smul_apply,
              Matrix.of_apply, Fin.isValue, Fin.reduceEq, and_false, false_and, and_self,
              ↓reduceIte, smul_zero, zero_add, add_zero, zero_smul, mul_zero,
              Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
              hY'v2, hY'v3, hY'2_v2, hY'2_v3, smul_smul, smul_eq_mul, mul_one]
            rw [show s * c * (s * d) = s * s * (c * d) by ring, hs2]

private lemma classify_odd_case2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : 3 ≤ p)
    (η : ZMod p) (hη_nsq : ¬ IsSquare η) (f : Action p)
    (X₀ Y₀ : Mat4 p) (hXY0_comm : X₀ * Y₀ = Y₀ * X₀)
    (hexp_mem : ∀ a b : ZMod p, ∃ M ∈ f.val.range.map mulAutToGL.toMonoidHom, M.1 = expM (a • X₀ + b • Y₀))
    (hXY_li : ∀ a b : ZMod p, a • X₀ + b • Y₀ = 0 → a = 0 ∧ b = 0)
    (hgen_L : ∀ (a₁ b₁ a₂ b₂ : ZMod p), a₁ * b₂ - a₂ * b₁ ≠ 0 →
      ∃ M₁ M₂ : (Mat4 p)ˣ, M₁ ∈ f.val.range.map mulAutToGL.toMonoidHom ∧
        M₂ ∈ f.val.range.map mulAutToGL.toMonoidHom ∧
        M₁.1 = expM (a₁ • X₀ + b₁ • Y₀) ∧ M₂.1 = expM (a₂ • X₀ + b₂ • Y₀) ∧
        M₁ ≠ 1 ∧ ∀ k : ℕ, M₂ ≠ M₁ ^ k)
    (hcase4 : ∀ a b : ZMod p, (a • X₀ + b • Y₀) ^ 3 = 0)
    (hcase3 : ∀ a b : ZMod p, (a • X₀ + b • Y₀) ^ 2 = 0) :
    ∃ i : Fin 10, imageClass p f = imageClass p (repOddFn hp3 η i) := by
  have h2z : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp3
  have hX0_2 : X₀ ^ 2 = 0 := by simpa using hcase3 1 0
  have hY0_2 : Y₀ ^ 2 = 0 := by simpa using hcase3 0 1
  have hXY0_0 : X₀ * Y₀ = 0 := by
    have h11 : (X₀ + Y₀) ^ 2 = 0 := by simpa using hcase3 1 1
    rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq, hX0_2, hY0_2, ← hXY0_comm,
      zero_add, add_zero, ← two_smul (ZMod p)] at h11
    have := congrArg ((2 : ZMod p)⁻¹ • ·) h11
    simpa [smul_smul, inv_mul_cancel₀ h2z] using this
  have hYX0_0 : Y₀ * X₀ = 0 := hXY0_comm.symm.trans hXY0_0
  have hmem_sq : ∀ a b : ZMod p, ∃ M ∈ f.val.range.map mulAutToGL.toMonoidHom, M.1 = 1 + (a • X₀ + b • Y₀) := by
    intro a b
    obtain ⟨M, hM, hMeq⟩ := hexp_mem a b
    refine ⟨M, hM, ?_⟩
    rw [hMeq, expM, hcase3 a b, hcase4 a b, smul_zero, smul_zero, add_zero, add_zero]
  rcases classify_sq_zero_common f X₀ Y₀ hX0_2 hY0_2 hXY0_0 hYX0_0 hXY_li hmem_sq with
    h1 | h2 | h3 | h4 | ⟨v, hv, a₁, b₁, a₂, b₂, T, hdet_ab, hno_root, hA₁_v, hB₁_v⟩
  · exact ⟨0, h1⟩
  · exact ⟨1, h2⟩
  · exact ⟨2, h3⟩
  · exact ⟨3, h4⟩
  · refine ⟨4, ?_⟩; simp only [repOddFn]
    let tr2 := (2 : ZMod p)⁻¹ * (T 0 0 + T 1 1)
    let T' := T - tr2 • 1
    have htrT' : T' 0 0 + T' 1 1 = 0 := by
      simp only [T', Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        smul_eq_mul, mul_one, tr2]
      field_simp [h2z]; ring
    let Δ := -T'.det
    have hT'_sq : T' * T' = Δ • 1 := by
      ext i j
      match i, j with
      | 0, 0 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, smul_eq_mul, mul_one, Δ, Matrix.det_fin_two]
        linear_combination T' 0 0 * htrT'
      | 0, 1 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
          Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero]
        linear_combination T' 0 1 * htrT'
      | 1, 0 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
          Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero]
        linear_combination T' 1 0 * htrT'
      | 1, 1 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, smul_eq_mul, mul_one, Δ, Matrix.det_fin_two]
        linear_combination T' 1 1 * htrT'
    have hΔ_nsq : ¬ IsSquare Δ := by
      rintro ⟨r, hr⟩
      apply hno_root (tr2 + r)
      have hsub : T - (tr2 + r) • 1 = T' - r • 1 := by simp only [T', add_smul]; abel
      rw [hsub, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        Fin.isValue, Fin.reduceEq, smul_eq_mul, mul_one, mul_zero, sub_zero]
      have hdet_eq : T' 0 0 * T' 1 1 - T' 0 1 * T' 1 0 = -Δ := by simp [Δ, Matrix.det_fin_two]
      linear_combination hdet_eq - r * htrT' - hr
    have hΔ0 : Δ ≠ 0 := fun h => hΔ_nsq ⟨0, by simp [h]⟩
    obtain ⟨c, hc0, hc_eq⟩ := nonSquare_div_isSquare hp2 hη_nsq hΔ_nsq hΔ0
    let T'' := c⁻¹ • T'
    have hT''_sq : T'' * T'' = η • 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, hT'_sq, smul_smul, smul_smul]
      congr 1; rw [← hc_eq]; field_simp [hc0]
    let u₁ : Fin 2 → ZMod p := ![1, 0]
    let u₂ : Fin 2 → ZMod p := T'' *ᵥ u₁
    have hT''u₂ : T'' *ᵥ u₂ = η • u₁ := by
      rw [Matrix.mulVec_mulVec, hT''_sq, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hdu : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0 := by
      simp only [u₁, u₂, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, sub_zero,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_one, mul_zero, add_zero]
      intro h10
      have hT10 : T' 1 0 = 0 := (mul_eq_zero.mp (by simpa [T''] using h10)).resolve_left (inv_ne_zero hc0)
      apply hno_root (tr2 + T' 0 0)
      have hsub : T - (tr2 + T' 0 0) • 1 = T' - T' 0 0 • 1 := by simp only [T', add_smul]; abel
      rw [hsub, Matrix.det_fin_two]
      simp [hT10]
    let w : Fin 4 → Vec4 p := fun
      | 0 => u₁ 0 • v 0 + u₁ 1 • v 1
      | 1 => u₂ 0 • v 0 + u₂ 1 • v 1
      | 2 => u₁ 0 • v 2 + u₁ 1 • v 3
      | 3 => u₂ 0 • v 2 + u₂ 1 • v 3
    have hw : LinearIndependent (ZMod p) w := by
      rw [Fintype.linearIndependent_iff]; intro d hd; rw [Fin.sum_univ_four] at hd
      change d 0 • (u₁ 0 • v 0 + u₁ 1 • v 1) + d 1 • (u₂ 0 • v 0 + u₂ 1 • v 1) +
        d 2 • (u₁ 0 • v 2 + u₁ 1 • v 3) + d 3 • (u₂ 0 • v 2 + u₂ 1 • v 3) = 0 at hd
      have hcomb : ∑ i : Fin 4,
          (![d 0 * u₁ 0 + d 1 * u₂ 0, d 0 * u₁ 1 + d 1 * u₂ 1,
             d 2 * u₁ 0 + d 3 * u₂ 0, d 2 * u₁ 1 + d 3 * u₂ 1] i) • v i = 0 := by
        rw [Fin.sum_univ_four]
        change (d 0 * u₁ 0 + d 1 * u₂ 0) • v 0 + (d 0 * u₁ 1 + d 1 * u₂ 1) • v 1 +
          (d 2 * u₁ 0 + d 3 * u₂ 0) • v 2 + (d 2 * u₁ 1 + d 3 * u₂ 1) • v 3 = 0
        rw [← hd]; simp only [smul_add, smul_smul, add_smul]; abel
      have hall0 := Fintype.linearIndependent_iff.mp hv _ hcomb
      have h01 : d 0 = 0 ∧ d 1 = 0 := by
        have e0 : d 0 * u₁ 0 + d 1 * u₂ 0 = 0 := hall0 0
        have e1 : d 0 * u₁ 1 + d 1 * u₂ 1 = 0 := hall0 1
        exact ⟨(mul_eq_zero.mp (by linear_combination u₂ 1 * e0 - u₂ 0 * e1)).resolve_left hdu,
          (mul_eq_zero.mp (by linear_combination u₁ 0 * e1 - u₁ 1 * e0)).resolve_left hdu⟩
      have h23 : d 2 = 0 ∧ d 3 = 0 := by
        have e0 : d 2 * u₁ 0 + d 3 * u₂ 0 = 0 := hall0 2
        have e1 : d 2 * u₁ 1 + d 3 * u₂ 1 = 0 := hall0 3
        exact ⟨(mul_eq_zero.mp (by linear_combination u₂ 1 * e0 - u₂ 0 * e1)).resolve_left hdu,
          (mul_eq_zero.mp (by linear_combination u₁ 0 * e1 - u₁ 1 * e0)).resolve_left hdu⟩
      intro i; fin_cases i; exact h01.1; exact h01.2; exact h23.1; exact h23.2
    let a₂'' := c⁻¹ * (a₂ - tr2 * a₁)
    let b₂'' := c⁻¹ * (b₂ - tr2 * b₁)
    have hdet'' : a₁ * b₂'' - a₂'' * b₁ ≠ 0 := by
      have : a₁ * b₂'' - a₂'' * b₁ = c⁻¹ * (a₁ * b₂ - a₂ * b₁) := by simp only [a₂'', b₂'']; ring
      rw [this]; exact mul_ne_zero (inv_ne_zero hc0) hdet_ab
    obtain ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, h1, h2⟩ := hgen_L a₁ b₁ a₂'' b₂'' hdet''
    have hM1_sub : M₁.1 - 1 = a₁ • X₀ + b₁ • Y₀ := by
      rw [hM₁_eq, expM, hcase3 a₁ b₁, hcase4 a₁ b₁]; simp
    have hM2_sub : M₂.1 - 1 = c⁻¹ • ((a₂ • X₀ + b₂ • Y₀) - tr2 • (a₁ • X₀ + b₁ • Y₀)) := by
      rw [hM₂_eq, expM, hcase3 a₂'' b₂'', hcase4 a₂'' b₂'']
      simp only [a₂'', b₂'', smul_zero, add_zero, add_sub_cancel_left, mul_sub, sub_smul,
        smul_add, smul_sub, smul_smul]; abel
    have hB2_u : ∀ u : Fin 2 → ZMod p,
        (M₂.1 - 1) *ᵥ (u 0 • v 2 + u 1 • v 3) =
          (T'' *ᵥ u) 0 • v 0 + (T'' *ᵥ u) 1 • v 1 := fun u => by
      rw [hM2_sub, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hA₁_v.2.2.1, hA₁_v.2.2.2, hB₁_v.2.2.1, hB₁_v.2.2.2]
      simp only [T'', T', Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Fin.reduceEq, smul_eq_mul, mul_one,
        mul_zero, zero_mul, zero_smul, smul_add, smul_sub, smul_smul, add_smul, sub_mul, sub_smul]
      rw [show c⁻¹ * (u 0 * T 0 0) = c⁻¹ * T 0 0 * u 0 by ring,
        show c⁻¹ * (u 0 * T 1 0) = c⁻¹ * T 1 0 * u 0 by ring,
        show c⁻¹ * (u 1 * T 0 1) = c⁻¹ * T 0 1 * u 1 by ring,
        show c⁻¹ * (u 1 * T 1 1) = c⁻¹ * T 1 1 * u 1 by ring,
        show c⁻¹ * (tr2 * u 0) = c⁻¹ * tr2 * u 0 by ring,
        show c⁻¹ * (tr2 * u 1) = c⁻¹ * tr2 * u 1 by ring]
      abel
    refine imageClass_eq_of_conj_pair M₁ M₂ hM₁ hM₂ h1 h2 w hw
      (matE 0 2 + matE 1 3) (η • matE 0 3 + matE 1 2)
      (mulAutToMat_actionOfSqZero_e1 _ _ _ _ _ _ _)
      (mulAutToMat_actionOfSqZero_e2 _ _ _ _ _ _ _) ?_ ?_
    · intro j; rw [hM1_sub]
      match j with
      | 0 => simp [w, matE, Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_v.1, hA₁_v.2.1]
      | 1 => simp [w, matE, Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_v.1, hA₁_v.2.1]
      | 2 => simp [w, matE, Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_v.2.2.1, hA₁_v.2.2.2]
      | 3 => simp [w, matE, Matrix.mulVec_add, Matrix.mulVec_smul, hA₁_v.2.2.1, hA₁_v.2.2.2]
    · intro j
      match j with
      | 0 =>
        dsimp only [w]
        rw [hM2_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.smul_mulVec, hA₁_v.1, hA₁_v.2.1, hB₁_v.1, hB₁_v.2.1]
        simp [matE]
      | 1 =>
        dsimp only [w]
        rw [hM2_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.smul_mulVec, hA₁_v.1, hA₁_v.2.1, hB₁_v.1, hB₁_v.2.1]
        simp [matE]
      | 2 => simp only [w, Fin.sum_univ_four, matE, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply, Fin.isValue, Fin.reduceEq, and_false, false_and, and_self, ↓reduceIte,
          smul_zero, zero_add, add_zero, one_smul, zero_smul, hB2_u u₁, u₂]
      | 3 => simp only [w, Fin.sum_univ_four, matE, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply, Fin.isValue, Fin.reduceEq, and_false, false_and, and_self, ↓reduceIte,
          add_zero, smul_eq_mul, mul_one, mul_zero, zero_mul, zero_smul,
          hB2_u u₂, hT''u₂, Pi.smul_apply, smul_add, smul_smul]

private lemma classify_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : 3 ≤ p)
    (η : ZMod p) (hη_nsq : ¬ IsSquare η) (f : Action p) :
    (∃ i : Fin 10, imageClass p f = imageClass p (repOddFn hp3 η i)) ∨
    (∃ hp5 : 5 ≤ p, imageClass p f = imageClass p (rep11 hp5) ∨
      imageClass p f = imageClass p (rep12 hp5)) := by
  let Gf := f.val.range.map mulAutToGL.toMonoidHom
  let g₁ := mulAutToGL (f.val (Multiplicative.ofAdd ![1, 0]))
  let g₂ := mulAutToGL (f.val (Multiplicative.ofAdd ![0, 1]))
  have hg₁ : g₁ ∈ Gf := ⟨f.val (Multiplicative.ofAdd ![1, 0]), ⟨Multiplicative.ofAdd ![1, 0], rfl⟩, rfl⟩
  have hg₂ : g₂ ∈ Gf := ⟨f.val (Multiplicative.ofAdd ![0, 1]), ⟨Multiplicative.ofAdd ![0, 1], rfl⟩, rfl⟩
  have hg_pow_p : ∀ M ∈ Gf, M ^ p = 1 := fun M hM => action_range_gl_pow_p f hM
  have hnilp : ∀ M ∈ Gf, (M.1 - 1) ^ 4 = 0 ∧ (p = 3 → (M.1 - 1) ^ 3 = 0) := by
    intro M hM
    have hMp : (M.1 - 1) ^ p = 0 := by
      have h1 : (1 + (M.1 - 1)) ^ p = 1 := by
        rw [add_sub_cancel, ← Units.val_pow_eq_pow_val, hg_pow_p M hM]; rfl
      rw [one_add_pow_p] at h1
      exact add_eq_left.mp h1
    exact ⟨nilp_pow4_eq_zero hMp, fun hp3eq => hp3eq ▸ hMp⟩
  let N₁ := g₁.1 - 1
  let N₂ := g₂.1 - 1
  have hN1_nilp := hnilp g₁ hg₁
  have hN2_nilp := hnilp g₂ hg₂
  have hcomm_g : g₁ * g₂ = g₂ * g₁ := by
    simp only [g₁, g₂, ← map_mul, mul_comm]
  have hN_comm : N₁ * N₂ = N₂ * N₁ := by
    have h1 : (1 + N₁) * (1 + N₂) = (1 + N₂) * (1 + N₁) := by
      rw [show 1 + N₁ = g₁.1 by simp [N₁], show 1 + N₂ = g₂.1 by simp [N₂],
        ← Units.val_mul, ← Units.val_mul, hcomm_g]
    simp only [mul_add, add_mul, mul_one, one_mul] at h1
    calc N₁ * N₂ = (1 + N₁ + (N₂ + N₁ * N₂)) - (1 + N₁ + N₂) := by abel
      _ = (1 + N₂ + (N₁ + N₂ * N₁)) - (1 + N₁ + N₂) := by rw [h1]
      _ = N₂ * N₁ := by abel
  let X₀ := logM N₁
  let Y₀ := logM N₂
  have hpow_nilp : ∀ {N : Mat4 p}, N ^ 4 = 0 → (p = 3 → N ^ 3 = 0) →
      (logM N) ^ 4 = 0 ∧ (p = 3 → (logM N) ^ 3 = 0) := by
    intro N hN4 hN3
    have hN_ge4 : ∀ k ≥ 4, N ^ k = 0 := fun k hk => by
      rw [← Nat.add_sub_of_le hk, pow_add, hN4, zero_mul]
    have h11 : N * N = N ^ 2 := (sq N).symm
    have h12 : N * N ^ 2 = N ^ 3 := (pow_succ' N 2).symm
    have h21 : N ^ 2 * N = N ^ 3 := (pow_succ N 2).symm
    have h13 : N * N ^ 3 = 0 := by rw [← pow_succ']; exact hN4
    have h31 : N ^ 3 * N = 0 := by rw [← pow_succ]; exact hN4
    have h22 : N ^ 2 * N ^ 2 = 0 := by rw [← pow_add]; exact hN4
    have h23 : N ^ 2 * N ^ 3 = 0 := by rw [← pow_add]; exact hN_ge4 5 (by omega)
    have h32 : N ^ 3 * N ^ 2 = 0 := by rw [← pow_add]; exact hN_ge4 5 (by omega)
    have h33 : N ^ 3 * N ^ 3 = 0 := by rw [← pow_add]; exact hN_ge4 6 (by omega)
    have hlog3 : p = 3 → (logM N) ^ 3 = 0 := fun hp3eq => by
      have h3 := hN3 hp3eq
      have h1 : logM N = N - (2 : ZMod p)⁻¹ • N ^ 2 := by simp [logM, h3]
      rw [h1, pow_succ, sq]
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        h11, h12, h21, h22, h3, smul_zero, sub_zero]
    have hlog4 : (logM N) ^ 4 = 0 := by
      have hlog2 : (logM N) ^ 2 = N ^ 2 - (2 : ZMod p)⁻¹ • N ^ 3 - (2 : ZMod p)⁻¹ • N ^ 3 := by
        rw [logM, sq]
        simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          h11, h12, h21, h13, h31, h22, h23, h32, h33, smul_zero, add_zero, sub_zero]
      calc (logM N) ^ 4 = (logM N) ^ 2 * (logM N) ^ 2 := by rw [← pow_add]
        _ = 0 := by
          rw [hlog2]
          simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            h22, h23, h32, h33, smul_zero, sub_zero]
    exact ⟨hlog4, hlog3⟩
  have hX0_nilp := hpow_nilp hN1_nilp.1 hN1_nilp.2
  have hY0_nilp := hpow_nilp hN2_nilp.1 hN2_nilp.2
  have hXY0_comm : X₀ * Y₀ = Y₀ * X₀ := by
    have h12 : N₁ * N₂ ^ 2 = N₂ ^ 2 * N₁ := (Commute.pow_right hN_comm 2).eq
    have h13 : N₁ * N₂ ^ 3 = N₂ ^ 3 * N₁ := (Commute.pow_right hN_comm 3).eq
    have h21 : N₁ ^ 2 * N₂ = N₂ * N₁ ^ 2 := (Commute.pow_left hN_comm 2).eq
    have h22 : N₁ ^ 2 * N₂ ^ 2 = N₂ ^ 2 * N₁ ^ 2 := (Commute.pow_right (Commute.pow_left hN_comm 2) 2).eq
    have h23 : N₁ ^ 2 * N₂ ^ 3 = N₂ ^ 3 * N₁ ^ 2 := (Commute.pow_right (Commute.pow_left hN_comm 2) 3).eq
    have h31 : N₁ ^ 3 * N₂ = N₂ * N₁ ^ 3 := (Commute.pow_left hN_comm 3).eq
    have h32 : N₁ ^ 3 * N₂ ^ 2 = N₂ ^ 2 * N₁ ^ 3 := (Commute.pow_right (Commute.pow_left hN_comm 3) 2).eq
    have h33 : N₁ ^ 3 * N₂ ^ 3 = N₂ ^ 3 * N₁ ^ 3 := (Commute.pow_right (Commute.pow_left hN_comm 3) 3).eq
    simp only [X₀, Y₀, logM, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hN_comm, h12, h13, h21, h22, h23, h31, h32, h33]
    rw [mul_comm (2 : ZMod p)⁻¹ (3 : ZMod p)⁻¹]
    abel
  have hL_comm : ∀ a₁ b₁ a₂ b₂ : ZMod p,
      (a₁ • X₀ + b₁ • Y₀) * (a₂ • X₀ + b₂ • Y₀) = (a₂ • X₀ + b₂ • Y₀) * (a₁ • X₀ + b₁ • Y₀) := by
    intro a₁ b₁ a₂ b₂
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hXY0_comm, smul_smul]
    rw [mul_comm a₁ a₂, mul_comm a₁ b₂, mul_comm b₁ a₂, mul_comm b₁ b₂]
    abel
  have hL_nilp : ∀ a b : ZMod p, (a • X₀ + b • Y₀) ^ 4 = 0 ∧ (p = 3 → (a • X₀ + b • Y₀) ^ 3 = 0) := by
    intro a b
    have h1 : (a • X₀) ^ 4 = 0 := by rw [smul_pow, hX0_nilp.1, smul_zero]
    have h2 : (b • Y₀) ^ 4 = 0 := by rw [smul_pow, hY0_nilp.1, smul_zero]
    have hc : (a • X₀) * (b • Y₀) = (b • Y₀) * (a • X₀) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hXY0_comm, smul_comm]
    have h3 : p = 3 → (a • X₀ + b • Y₀) ^ 3 = 0 := fun hp3eq => by
      have hX3 := hX0_nilp.2 hp3eq; have hY3 := hY0_nilp.2 hp3eq
      obtain ⟨hX2Y, _⟩ := comm_nilp_sq_mul_eq_zero hXY0_comm hX3 hY0_nilp.1
      obtain ⟨_, hXY2⟩ := comm_nilp_sq_mul_eq_zero hXY0_comm.symm hY3 hX0_nilp.1
      have h30 : (a • X₀) ^ 3 = 0 := by rw [smul_pow, hX3, smul_zero]
      have h03 : (b • Y₀) ^ 3 = 0 := by rw [smul_pow, hY3, smul_zero]
      have h21 : (a • X₀) ^ 2 * (b • Y₀) = 0 := by
        rw [smul_pow, Matrix.smul_mul, Matrix.mul_smul, hX2Y, smul_zero, smul_zero]
      have h12 : (a • X₀) * (b • Y₀) ^ 2 = 0 := by
        rw [smul_pow, Matrix.smul_mul, Matrix.mul_smul, hXY2, smul_zero, smul_zero]
      have hcomm3 : (a • X₀ + b • Y₀) ^ 3 = ∑ k ∈ Finset.range 4,
          (a • X₀) ^ k * (b • Y₀) ^ (3 - k) * ((3 : ℕ).choose k : Mat4 p) := (Commute.add_pow hc 3)
      rw [hcomm3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      simp [h30, h03, h21, h12]
    have h4 : (a • X₀ + b • Y₀) ^ 4 = 0 := by
      obtain ⟨h31, h22, h13⟩ := comm_nilp_deg4_zero hc h1 h2
      have hcomm4 : (a • X₀ + b • Y₀) ^ 4 = ∑ k ∈ Finset.range 5,
          (a • X₀) ^ k * (b • Y₀) ^ (4 - k) * ((4 : ℕ).choose k : Mat4 p) := (Commute.add_pow hc 4)
      rw [hcomm4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp [h1, h2, h31, h22, h13]
    exact ⟨h4, h3⟩
  have hexp_mem : ∀ a b : ZMod p, ∃ M ∈ Gf, M.1 = expM (a • X₀ + b • Y₀) := by
    intro a b
    refine ⟨g₁ ^ a.val * g₂ ^ b.val, Subgroup.mul_mem _ (Subgroup.pow_mem _ hg₁ _) (Subgroup.pow_mem _ hg₂ _), ?_⟩
    have hc : (a • X₀) * (b • Y₀) = (b • Y₀) * (a • X₀) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hXY0_comm, smul_comm]
    rw [expM_add hp3 hc (by rw [smul_pow, hX0_nilp.1, smul_zero])
        (by rw [smul_pow, hY0_nilp.1, smul_zero])
        (fun h => ⟨by rw [smul_pow, hX0_nilp.2 h, smul_zero], by rw [smul_pow, hY0_nilp.2 h, smul_zero]⟩)]
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b,
      expM_smul hp3 hX0_nilp.1 hX0_nilp.2, expM_smul hp3 hY0_nilp.1 hY0_nilp.2,
      expM_logM hp3 hN1_nilp.1 hN1_nilp.2, expM_logM hp3 hN2_nilp.1 hN2_nilp.2]
    simp
  have hXY_li : ∀ a b : ZMod p, a • X₀ + b • Y₀ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hM1 : g₁ ^ a.val * g₂ ^ b.val = 1 := by
      apply Units.ext
      have hc : (a • X₀) * (b • Y₀) = (b • Y₀) * (a • X₀) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hXY0_comm, smul_comm]
      have hEq : (g₁ ^ a.val * g₂ ^ b.val).1 = expM (a • X₀ + b • Y₀) := by
        rw [expM_add hp3 hc (by rw [smul_pow, hX0_nilp.1, smul_zero])
            (by rw [smul_pow, hY0_nilp.1, smul_zero])
            (fun h => ⟨by rw [smul_pow, hX0_nilp.2 h, smul_zero], by rw [smul_pow, hY0_nilp.2 h, smul_zero]⟩)]
        rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b,
          expM_smul hp3 hX0_nilp.1 hX0_nilp.2, expM_smul hp3 hY0_nilp.1 hY0_nilp.2,
          expM_logM hp3 hN1_nilp.1 hN1_nilp.2, expM_logM hp3 hN2_nilp.1 hN2_nilp.2]
        simp
      rw [hEq, hab, expM_zero]; rfl
    have hx : (Multiplicative.ofAdd ![1, 0] : H p) ^ a.val * (Multiplicative.ofAdd ![0, 1]) ^ b.val = 1 :=
      f.2 (mulAutToGL.injective (by simpa [g₁, g₂, map_mul, map_pow] using hM1))
    have h0 := congrArg (fun z : H p => Multiplicative.toAdd z 0) hx
    have h1 := congrArg (fun z : H p => Multiplicative.toAdd z 1) hx
    rw [toAdd_mul, toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, toAdd_one] at h0 h1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    simp only [nsmul_eq_mul, mul_one, mul_zero, add_zero, zero_add, ZMod.natCast_zmod_val] at h0 h1
    exact ⟨h0, h1⟩
  have hgen_L : ∀ (a₁ b₁ a₂ b₂ : ZMod p), a₁ * b₂ - a₂ * b₁ ≠ 0 →
      ∃ M₁ M₂ : (Mat4 p)ˣ, M₁ ∈ Gf ∧ M₂ ∈ Gf ∧
        M₁.1 = expM (a₁ • X₀ + b₁ • Y₀) ∧ M₂.1 = expM (a₂ • X₀ + b₂ • Y₀) ∧
        M₁ ≠ 1 ∧ ∀ k : ℕ, M₂ ≠ M₁ ^ k := by
    intro a₁ b₁ a₂ b₂ hdet
    obtain ⟨M₁, hM₁, hM₁_eq⟩ := hexp_mem a₁ b₁
    obtain ⟨M₂, hM₂, hM₂_eq⟩ := hexp_mem a₂ b₂
    have h1_nilp := hL_nilp a₁ b₁
    have hM₁_ne : M₁ ≠ 1 := fun h1 => by
      let Z := a₁ • X₀ + b₁ • Y₀
      have hEq : expM Z = 1 := hM₁_eq.symm.trans (congrArg Units.val h1)
      have hsub : Z + (2 : ZMod p)⁻¹ • Z ^ 2 + (6 : ZMod p)⁻¹ • Z ^ 3 = 0 := by
        simpa [expM, add_assoc] using sub_eq_zero.mpr hEq
      have hZ4 : Z ^ 4 = 0 := h1_nilp.1
      have hZ5 : Z ^ 5 = 0 := by rw [show (5:ℕ)=4+1 by rfl, pow_succ, hZ4, zero_mul]
      have hZ3 : Z ^ 3 = 0 := by
        have := congrArg (· * Z ^ 2) hsub
        simp only [add_mul, Matrix.smul_mul, zero_mul, ← pow_succ', ← pow_add,
          hZ4, hZ5, smul_zero, add_zero] at this
        exact this
      have hZ2 : Z ^ 2 = 0 := by
        have := congrArg (· * Z) hsub
        simp only [add_mul, Matrix.smul_mul, zero_mul, ← sq, ← pow_succ, hZ3, smul_zero, add_zero] at this
        exact this
      have h0 : a₁ • X₀ + b₁ • Y₀ = 0 := by simpa [Z, hZ2, hZ3] using hsub
      obtain ⟨ha, hb⟩ := hXY_li a₁ b₁ h0
      rw [ha, hb] at hdet; simp at hdet
    have hM₂_ne : ∀ k : ℕ, M₂ ≠ M₁ ^ k := fun k hk => by
      let Z₁ := a₂ • X₀ + b₂ • Y₀
      let Z₂ := (k : ZMod p) • (a₁ • X₀ + b₁ • Y₀)
      have hZ2_eq : expM Z₂ = (M₁ ^ k).1 := by
        rw [show Z₂ = (k : ZMod p) • (a₁ • X₀ + b₁ • Y₀) by rfl,
          expM_smul hp3 h1_nilp.1 h1_nilp.2, ← hM₁_eq, Units.val_pow_eq_pow_val]
      have hEq : expM Z₁ = expM Z₂ := by rw [← hM₂_eq, hk, hZ2_eq]
      let D := Z₁ - Z₂
      have hD_eq : D = (a₂ - (k : ZMod p) * a₁) • X₀ + (b₂ - (k : ZMod p) * b₁) • Y₀ := by
        simp only [D, Z₁, Z₂, smul_add, smul_smul, sub_smul]; abel
      have hD_nilp : D ^ 4 = 0 ∧ (p = 3 → D ^ 3 = 0) := by
        rw [hD_eq]; exact hL_nilp _ _
      have hcommD : D * Z₂ = Z₂ * D := by
        rw [hD_eq]; simp only [Z₂, smul_add, smul_smul]; exact hL_comm _ _ _ _
      have hexpD : expM D = 1 := by
        have h1 : expM D * expM Z₂ = expM Z₂ := by
          rw [← expM_add hp3 hcommD hD_nilp.1 (by rw [smul_pow, h1_nilp.1, smul_zero])
            (fun h => ⟨hD_nilp.2 h, by rw [smul_pow, h1_nilp.2 h, smul_zero]⟩),
            show D + Z₂ = Z₁ by simp [D], hEq]
        have hinv : expM Z₂ * (M₁ ^ k)⁻¹.1 = 1 := by
          rw [hZ2_eq]; exact congrArg Units.val (mul_inv_cancel (M₁ ^ k))
        calc expM D = expM D * 1 := (mul_one _).symm
          _ = expM D * (expM Z₂ * (M₁ ^ k)⁻¹.1) := by rw [hinv]
          _ = (expM D * expM Z₂) * (M₁ ^ k)⁻¹.1 := by rw [← Matrix.mul_assoc]
          _ = expM Z₂ * (M₁ ^ k)⁻¹.1 := by rw [h1]
          _ = 1 := hinv
      have hsub : D + (2 : ZMod p)⁻¹ • D ^ 2 + (6 : ZMod p)⁻¹ • D ^ 3 = 0 := by
        simpa [expM, add_assoc] using sub_eq_zero.mpr hexpD
      have hD5 : D ^ 5 = 0 := by rw [show (5:ℕ)=4+1 by rfl, pow_succ, hD_nilp.1, zero_mul]
      have hD3 : D ^ 3 = 0 := by
        have := congrArg (· * D ^ 2) hsub
        simp only [add_mul, Matrix.smul_mul, zero_mul, ← pow_succ', ← pow_add,
          hD_nilp.1, hD5, smul_zero, add_zero] at this
        exact this
      have hD2 : D ^ 2 = 0 := by
        have := congrArg (· * D) hsub
        simp only [add_mul, Matrix.smul_mul, zero_mul, ← sq, ← pow_succ, hD3, smul_zero, add_zero] at this
        exact this
      have hD0 : D = 0 := by simpa [hD2, hD3] using hsub
      rw [hD_eq] at hD0
      obtain ⟨ha, hb⟩ := hXY_li _ _ hD0
      apply hdet; rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb]; ring
    exact ⟨M₁, M₂, hM₁, hM₂, hM₁_eq, hM₂_eq, hM₁_ne, hM₂_ne⟩
  by_cases hcase4 : ∃ a b : ZMod p, (a • X₀ + b • Y₀) ^ 3 ≠ 0
  · exact Or.inr (classify_odd_case4 hp3 f X₀ Y₀ hL_comm hL_nilp hXY_li hgen_L hcase4)
  · push Not at hcase4
    left
    by_cases hcase3 : ∃ a b : ZMod p, (a • X₀ + b • Y₀) ^ 2 ≠ 0
    · exact classify_odd_case3 hp2 hp3 η hη_nsq f X₀ Y₀ hL_comm hL_nilp hXY_li hgen_L hcase4 hcase3
    · push Not at hcase3
      exact classify_odd_case2 hp2 hp3 η hη_nsq f X₀ Y₀ hXY0_comm hexp_mem hXY_li hgen_L hcase4 hcase3

/-! ### Part 6: Upper Bound Assembly and Main Theorem via Sandwich -/

private lemma card_imageClass_le {p : ℕ} [Fact p.Prime] :
    Nat.card (Set.range (imageClass p)) ≤
      (if p = 2 then 6 else if p = 3 then 10 else 12) := by
  have hp_prime : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte]
    let φ : Fin 6 → Set.range (imageClass 2) := fun i => ⟨imageClass 2 (rep2Fn i), ⟨rep2Fn i, rfl⟩⟩
    have hsurj : Function.Surjective φ := by
      rintro ⟨_, ⟨f, rfl⟩⟩
      obtain ⟨i, hi⟩ := classify_p2 f
      exact ⟨i, Subtype.ext hi.symm⟩
    have hle := Nat.card_le_card_of_surjective φ hsurj
    simpa [Nat.card_eq_fintype_card] using hle
  · have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    obtain ⟨η, hη_nsq, _, _⟩ := nonSquare_exists (p := p) hp2
    by_cases hp3eq : p = 3
    · simp only [hp3eq, ↓reduceIte]
      let φ : Fin 10 → Set.range (imageClass p) :=
        fun i => ⟨imageClass p (repOddFn hp3 η i), ⟨repOddFn hp3 η i, rfl⟩⟩
      have hsurj : Function.Surjective φ := by
        rintro ⟨_, ⟨f, rfl⟩⟩
        rcases classify_odd hp2 hp3 η hη_nsq f with ⟨i, hi⟩ | ⟨hp5, _⟩
        · exact ⟨i, Subtype.ext hi.symm⟩
        · omega
      have hle := Nat.card_le_card_of_surjective φ hsurj
      simpa [Nat.card_eq_fintype_card] using hle
    · simp only [hp2, hp3eq, ↓reduceIte]
      have hp5 : 5 ≤ p := by
        have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp_prime (by decide)
        omega
      let reps12 : Fin 12 → Action p := fun i =>
        if h : i.1 < 10 then repOddFn hp3 η ⟨i.1, h⟩
        else if i.1 = 10 then rep11 hp5
        else rep12 hp5
      let φ : Fin 12 → Set.range (imageClass p) :=
        fun i => ⟨imageClass p (reps12 i), ⟨reps12 i, rfl⟩⟩
      have hsurj : Function.Surjective φ := by
        rintro ⟨_, ⟨f, rfl⟩⟩
        rcases classify_odd hp2 hp3 η hη_nsq f with ⟨i, hi⟩ | ⟨_, h11 | h12⟩
        · refine ⟨⟨i.1, by omega⟩, Subtype.ext ?_⟩
          simp only [φ, reps12, i.2, ↓reduceDIte]; exact hi.symm
        · refine ⟨⟨10, by omega⟩, Subtype.ext ?_⟩
          simp only [φ, reps12, show ¬ (10 : ℕ) < 10 by omega, ↓reduceDIte, ↓reduceIte]; exact h11.symm
        · refine ⟨⟨11, by omega⟩, Subtype.ext ?_⟩
          simp only [φ, reps12, show ¬ (11 : ℕ) < 10 by omega, show (11 : ℕ) ≠ 10 by omega,
            ↓reduceDIte, ↓reduceIte]; exact h12.symm
      have hle := Nat.card_le_card_of_surjective φ hsurj
      simpa [Nat.card_eq_fintype_card] using hle

theorem solution : type_of% @OMA.S_mo_375835.main := by
  intro p hp
  have hge := @card_abstractClass_ge p ⟨hp⟩
  have hmid := @card_abstractClass_le_imageClass p ⟨hp⟩
  have hle := @card_imageClass_le p ⟨hp⟩
  exact ⟨le_antisymm (le_trans hmid hle) hge, le_antisymm hle (le_trans hge hmid)⟩

end OMA.P_mo_375835

theorem OMA.solution : type_of% @OMA.S_mo_375835.main := OMA.P_mo_375835.solution
