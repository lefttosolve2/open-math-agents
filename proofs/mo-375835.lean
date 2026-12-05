import OMAStatements.S_mo_375835

-- Problem: How many conjugacy classes of elementary abelian subgroups of order $p^2$ does $\operatorname{GL}_{4}(\Bbb Z / p\Bbb Z)$ have?
-- Upstream: formal-conjectures statements/mo-375835.lean:0 (declaration OMA.S_mo_375835.main)
-- Credit: @nnkostov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA_mo_375835

open OMA.S_mo_375835

/-! ### Section 1: Sandwich Theorem & Pure Group-Isomorphism Invariants -/

section Sandwich

variable {p : ℕ}

lemma imageClass_refl (f : Action p) : f ∈ imageClass p f := by
  refine ⟨1, ?_⟩
  ext x
  simp [MulAut.conj]

lemma imageClass_symm {f g : Action p} (h : g ∈ imageClass p f) : f ∈ imageClass p g := by
  rcases h with ⟨u, hu⟩
  refine ⟨u⁻¹, ?_⟩
  rw [← hu, Subgroup.map_map]
  ext x
  simp [MulAut.conj, mul_assoc]

lemma imageClass_trans {f g k : Action p} (h₁ : g ∈ imageClass p f) (h₂ : k ∈ imageClass p g) :
    k ∈ imageClass p f := by
  rcases h₁ with ⟨u, hu⟩
  rcases h₂ with ⟨v, hv⟩
  refine ⟨v * u, ?_⟩
  rw [← hv, ← hu, Subgroup.map_map]
  ext x
  simp [MulAut.conj, mul_assoc]

lemma imageClass_eq_iff {f g : Action p} :
    imageClass p f = imageClass p g ↔ g ∈ imageClass p f := by
  constructor
  · intro h
    rw [h]
    exact imageClass_refl g
  · intro h
    ext k
    exact ⟨fun hk => imageClass_trans (imageClass_symm h) hk, fun hk => imageClass_trans h hk⟩

lemma abstractClass_refl (f : Action p) : f ∈ abstractClass p f :=
  ⟨MulEquiv.refl _⟩

lemma abstractClass_symm {f g : Action p} (h : g ∈ abstractClass p f) :
    f ∈ abstractClass p g :=
  h.map MulEquiv.symm

lemma abstractClass_trans {f g k : Action p}
    (h₁ : g ∈ abstractClass p f) (h₂ : k ∈ abstractClass p g) :
    k ∈ abstractClass p f :=
  ⟨h₁.some.trans h₂.some⟩

lemma abstractClass_eq_iff {f g : Action p} :
    abstractClass p f = abstractClass p g ↔ g ∈ abstractClass p f := by
  constructor
  · intro h
    rw [h]
    exact abstractClass_refl g
  · intro h
    ext k
    exact ⟨fun hk => abstractClass_trans (abstractClass_symm h) hk,
      fun hk => abstractClass_trans h hk⟩

/-- Conjugacy of images implies isomorphism of the corresponding semidirect products. -/
lemma imageClass_subset_abstractClass {f g : Action p} (h : g ∈ imageClass p f) :
    g ∈ abstractClass p f := by
  rcases h with ⟨u, hu⟩
  have hf_bij : Function.Bijective f.val.rangeRestrict :=
    ⟨fun a b hab => f.prop (congrArg Subtype.val hab), f.val.rangeRestrict_surjective⟩
  have hg_bij : Function.Bijective g.val.rangeRestrict :=
    ⟨fun a b hab => g.prop (congrArg Subtype.val hab), g.val.rangeRestrict_surjective⟩
  let ef : H p ≃* f.val.range := MulEquiv.ofBijective f.val.rangeRestrict hf_bij
  let eg : H p ≃* g.val.range := MulEquiv.ofBijective g.val.rangeRestrict hg_bij
  have hmap_mem : ∀ x : f.val.range, MulAut.conj u x.1 ∈ g.val.range := by
    intro x
    rw [← hu]
    exact ⟨x.1, x.2, rfl⟩
  have hinv_mem : ∀ y : g.val.range, MulAut.conj u⁻¹ y.1 ∈ f.val.range := by
    intro y
    have hy : y.1 ∈ f.val.range.map (MulAut.conj u).toMonoidHom := hu.symm ▸ y.2
    rcases hy with ⟨z, hz, hzu⟩
    rw [← hzu]
    change MulAut.conj u⁻¹ (MulAut.conj u z) ∈ f.val.range
    have : MulAut.conj u⁻¹ (MulAut.conj u z) = z := by
      simp [MulAut.conj, mul_assoc]
    rw [this]
    exact hz
  let ec : f.val.range ≃* g.val.range :=
    { toFun := fun x => ⟨MulAut.conj u x.1, hmap_mem x⟩
      invFun := fun y => ⟨MulAut.conj u⁻¹ y.1, hinv_mem y⟩
      left_inv := fun x => by ext; simp [MulAut.conj, mul_assoc]
      right_inv := fun y => by ext; simp [MulAut.conj, mul_assoc]
      map_mul' := fun x y => by ext; simp }
  let α : H p ≃* H p := (ef.trans ec).trans eg.symm
  have hα : ∀ x : H p, g.val (α x) = MulAut.conj u (f.val x) := by
    intro x
    have h1 : g.val.rangeRestrict (α x) = ec (ef x) := eg.apply_symm_apply (ec (ef x))
    exact congrArg Subtype.val h1
  have hα_apply : ∀ (x : H p) (v : V p), g.val (α x) (u v) = u (f.val x v) := by
    intro x v
    rw [hα x]
    change (u * f.val x * u⁻¹) (u v) = u (f.val x v)
    simp
  refine ⟨{
    toFun := fun z => ⟨u z.left, α z.right⟩
    invFun := fun z => ⟨u⁻¹ z.left, α⁻¹ z.right⟩
    left_inv := fun z => by cases z; simp
    right_inv := fun z => by cases z; simp
    map_mul' := fun x y => by
      ext
      · simp only [SemidirectProduct.mul_left, map_mul, hα_apply]
      · simp only [SemidirectProduct.mul_right, map_mul]
  }⟩

/-- Master Sandwich Theorem: `n` canonical actions that cover `imageClass` and produce pairwise
non-isomorphic semidirect products simultaneously determine both `Nat.card` counts. -/
theorem sandwich_card {n : ℕ} (canon : Fin n → Action p)
    (hsurj : ∀ f : Action p, ∃ i : Fin n, f ∈ imageClass p (canon i))
    (hinj : ∀ i j : Fin n, i ≠ j →
      ¬ Nonempty ((V p ⋊[(canon i).val] H p) ≃* (V p ⋊[(canon j).val] H p))) :
    Nat.card (Set.range (abstractClass p)) = n ∧ Nat.card (Set.range (imageClass p)) = n := by
  constructor
  · let φ : Fin n → Set.range (abstractClass p) := fun i => ⟨abstractClass p (canon i), canon i, rfl⟩
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro i j hij
        by_contra hne
        have heq : abstractClass p (canon i) = abstractClass p (canon j) :=
          congrArg Subtype.val hij
        have hmem : canon j ∈ abstractClass p (canon i) := abstractClass_eq_iff.mp heq
        exact hinj i j hne hmem
      · rintro ⟨S, f, rfl⟩
        rcases hsurj f with ⟨i, hi⟩
        refine ⟨i, Subtype.ext ?_⟩
        exact abstractClass_eq_iff.mpr (imageClass_subset_abstractClass hi)
    rw [← Nat.card_congr (Equiv.ofBijective φ hφ_bij), Nat.card_fin]
  · let ψ : Fin n → Set.range (imageClass p) := fun i => ⟨imageClass p (canon i), canon i, rfl⟩
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro i j hij
        by_contra hne
        have heq : imageClass p (canon i) = imageClass p (canon j) :=
          congrArg Subtype.val hij
        have hmem : canon j ∈ imageClass p (canon i) := imageClass_eq_iff.mp heq
        exact hinj i j hne (imageClass_subset_abstractClass hmem)
      · rintro ⟨S, f, rfl⟩
        rcases hsurj f with ⟨i, hi⟩
        refine ⟨i, Subtype.ext ?_⟩
        exact imageClass_eq_iff.mpr hi
    rw [← Nat.card_congr (Equiv.ofBijective ψ hψ_bij), Nat.card_fin]

end Sandwich

/-! ### Pure Group-Isomorphism Invariants -/

section Invariants

def comm {G : Type*} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

lemma map_comm {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (x y : G₁) :
    e (comm x y) = comm (e x) (e y) := by
  simp [comm]

def centerSet (G : Type*) [Group G] : Set G := {x | ∀ y, x * y = y * x}

lemma card_centerSet_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Nat.card (centerSet G₁) = Nat.card (centerSet G₂) := by
  apply Nat.card_congr
  exact
    { toFun := fun ⟨x, hx⟩ => ⟨e x, fun y => by
        have := congrArg e (hx (e.symm y))
        simpa using this⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, fun x => by
        have := congrArg e.symm (hy (e x))
        simpa using this⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨y, _⟩ => by ext; simp }

def lcs (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | n + 1 => Subgroup.closure {z : G | ∃ x ∈ lcs G n, ∃ y : G, z = comm x y}

lemma lcs_map {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    ∀ n, (lcs G₁ n).map e.toMonoidHom = lcs G₂ n
  | 0 => by
    ext y
    simp only [lcs, Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
    exact ⟨e.symm y, by simp⟩
  | n + 1 => by
    simp only [lcs, MonoidHom.map_closure]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨x, hx, y, rfl⟩, rfl⟩
      refine ⟨e x, ?_, e y, map_comm e x y⟩
      rw [← lcs_map e n]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, y, rfl⟩
      rw [← lcs_map e n] at hx
      rcases hx with ⟨x₀, hx₀, rfl⟩
      exact ⟨comm x₀ (e.symm y), ⟨x₀, hx₀, e.symm y, rfl⟩, by simp [map_comm]⟩

lemma card_lcs_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (n : ℕ) :
    Nat.card (lcs G₁ n) = Nat.card (lcs G₂ n) := by
  rw [← lcs_map e n]
  exact Nat.card_congr (e.subgroupMap (lcs G₁ n)).toEquiv

def commImage {G : Type*} [Group G] (x : G) : Set G := Set.range (fun y => comm x y)

lemma card_commImage_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (x : G₁) :
    Nat.card (commImage x) = Nat.card (commImage (e x)) := by
  apply Nat.card_congr
  refine
    { toFun := fun ⟨z, hz⟩ => ⟨e z, by
        rcases hz with ⟨y, rfl⟩
        exact ⟨e y, (map_comm e x y).symm⟩⟩
      invFun := fun ⟨z, hz⟩ => ⟨e.symm z, by
        rcases hz with ⟨y, rfl⟩
        exact ⟨e.symm y, by simp [map_comm]⟩⟩
      left_inv := fun ⟨z, _⟩ => by ext; simp
      right_inv := fun ⟨z, _⟩ => by ext; simp }

def lowCommSet (G : Type*) [Group G] (k : ℕ) : Set G :=
  {x | Nat.card (commImage x) ≤ k}

lemma card_lowCommSet_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (k : ℕ) :
    Nat.card (lowCommSet G₁ k) = Nat.card (lowCommSet G₂ k) := by
  apply Nat.card_congr
  refine
    { toFun := fun ⟨x, hx⟩ => ⟨e x, by
        change Nat.card (commImage (e x)) ≤ k
        rw [← card_commImage_congr e x]
        exact hx⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by
        change Nat.card (commImage (e.symm y)) ≤ k
        rw [card_commImage_congr e (e.symm y), e.apply_symm_apply]
        exact hy⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨y, _⟩ => by ext; simp }

def engel2Set (G : Type*) [Group G] : Set G :=
  {x | ∀ y, comm (comm y x) x = 1}

lemma card_engel2Set_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Nat.card (engel2Set G₁) = Nat.card (engel2Set G₂) := by
  apply Nat.card_congr
  refine
    { toFun := fun ⟨x, hx⟩ => ⟨e x, fun y => by
        have := congrArg e (hx (e.symm y))
        simpa [map_comm] using this⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, fun x => by
        have := congrArg e.symm (hy (e x))
        simpa [map_comm] using this⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨y, _⟩ => by ext; simp }

def center2Set (G : Type*) [Group G] : Set G :=
  {x | ∀ y, comm x y ∈ centerSet G}

lemma card_center2Set_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Nat.card (center2Set G₁) = Nat.card (center2Set G₂) := by
  apply Nat.card_congr
  refine
    { toFun := fun ⟨x, hx⟩ => ⟨e x, fun y z => by
        have := congrArg e (hx (e.symm y) (e.symm z))
        simpa [map_comm] using this⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, fun x z => by
        have := congrArg e.symm (hy (e x) (e z))
        simpa [map_comm] using this⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨y, _⟩ => by ext; simp }

end Invariants

/-! ### Section 2: Linearization into `GL₄(ZMod p)`, Nilpotency, and Truncated Exp/Log -/

section Linearization

abbrev Vec (p : ℕ) := Fin 4 → ZMod p
abbrev Mat (p : ℕ) := Matrix (Fin 4) (Fin 4) (ZMod p)
abbrev GL4 (p : ℕ) := (Mat p)ˣ

def E {p : ℕ} (i j : Fin 4) : Mat p := Matrix.single i j (1 : ZMod p)

lemma E_apply {p : ℕ} (i j r c : Fin 4) :
    (E (p := p) i j) r c = if r = i ∧ c = j then 1 else 0 := by
  simp [E, Matrix.single, eq_comm]

lemma E_mul_E {p : ℕ} (i j k l : Fin 4) :
    (E (p := p) i j) * (E (p := p) k l) = if j = k then E i l else 0 := by
  ext r c
  simp only [Matrix.mul_apply, E_apply]
  split_ifs with hjk
  · subst hjk
    rw [Finset.sum_eq_single j]
    · by_cases hr : r = i <;> by_cases hc : c = l <;> simp [hr, hc, E_apply]
    · intro x _ hxj
      simp [hxj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [Finset.sum_eq_zero]
    · rfl
    · intro x _
      by_cases hxj : x = j
      · subst hxj; simp [hjk]
      · simp [hxj]

lemma E_mulVec {p : ℕ} (i j : Fin 4) (v : Vec p) :
    (E (p := p) i j).mulVec v = Pi.single i (v j) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, E_apply, Pi.single_apply]
  by_cases hri : r = i
  · subst hri
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj; simp [hxj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · simp [hri]

variable {p : ℕ} [Fact p.Prime]

lemma addMonoidHom_zmod_smul (φ : Vec p →+ Vec p) (c : ZMod p) (v : Vec p) :
    φ (c • v) = c • φ v := by
  have hsmul : ∀ (w : Vec p), c • w = c.val • w := by
    intro w
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [hsmul v, map_nsmul, ← hsmul (φ v)]

def mulAutToAddHom (u : MulAut (V p)) : Vec p →+ Vec p where
  toFun v := Multiplicative.toAdd (u (Multiplicative.ofAdd v))
  map_zero' := by simp
  map_add' x y := by simp

def mulAutToMat (u : MulAut (V p)) : Mat p :=
  Matrix.of fun i j => mulAutToAddHom u (Pi.single j 1) i

lemma mulAutToMat_mulVec (u : MulAut (V p)) (v : Vec p) :
    (mulAutToMat u).mulVec v = mulAutToAddHom u v := by
  have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : ZMod p) := by
    ext i
    simp [Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  ext i
  simp only [Matrix.mulVec, dotProduct, mulAutToMat, Matrix.of_apply, Finset.sum_apply,
    addMonoidHom_zmod_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma mulAutToMat_one : mulAutToMat (1 : MulAut (V p)) = 1 := by
  ext i j
  simp [mulAutToMat, mulAutToAddHom, Pi.single_apply, Matrix.one_apply]

lemma mulAutToMat_mul (u₁ u₂ : MulAut (V p)) :
    mulAutToMat (u₁ * u₂) = mulAutToMat u₁ * mulAutToMat u₂ := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, mulAutToMat_mulVec, mulAutToMat_mulVec, mulAutToMat_mulVec]
  rfl

def matToMulAut (M : GL4 p) : MulAut (V p) where
  toFun x := Multiplicative.ofAdd (M.val.mulVec (Multiplicative.toAdd x))
  invFun x := Multiplicative.ofAdd (M.inv.mulVec (Multiplicative.toAdd x))
  left_inv x := by simp [Matrix.mulVec_mulVec]
  right_inv x := by simp [Matrix.mulVec_mulVec]
  map_mul' x y := by simp [Matrix.mulVec_add]

def mulAutEquivGL : MulAut (V p) ≃* GL4 p where
  toFun u :=
    { val := mulAutToMat u
      inv := mulAutToMat u⁻¹
      val_inv := by rw [← mulAutToMat_mul, mul_inv_cancel, mulAutToMat_one]
      inv_val := by rw [← mulAutToMat_mul, inv_mul_cancel, mulAutToMat_one] }
  invFun M := matToMulAut M
  left_inv u := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd ((mulAutToMat u).mulVec (Multiplicative.toAdd x)) = u x
    rw [mulAutToMat_mulVec]
    simp [mulAutToAddHom]
  right_inv M := by
    ext i j
    change (M.val.mulVec (Pi.single j 1)) i = M.val i j
    simp [Matrix.mulVec_single]
  map_mul' u₁ u₂ := by
    ext i j
    exact congrFun (congrFun (mulAutToMat_mul u₁ u₂) i) j

lemma mulAutEquivGL_apply_mulVec (u : MulAut (V p)) (v : Vec p) :
    (mulAutEquivGL u).val.mulVec v = Multiplicative.toAdd (u (Multiplicative.ofAdd v)) :=
  mulAutToMat_mulVec u v

lemma mulAutEquivGL_symm_apply (M : GL4 p) (v : Vec p) :
    Multiplicative.toAdd ((mulAutEquivGL.symm M) (Multiplicative.ofAdd v)) = M.val.mulVec v :=
  rfl

def e0 : H p := Multiplicative.ofAdd (Pi.single 0 (1 : ZMod p))
def e1 : H p := Multiplicative.ofAdd (Pi.single 1 (1 : ZMod p))

lemma e0_pow_p : (e0 (p := p)) ^ p = 1 := by
  change Multiplicative.ofAdd (p • (Pi.single 0 (1 : ZMod p) : Fin 2 → ZMod p)) =
    Multiplicative.ofAdd 0
  congr 1
  ext i
  simp

lemma e1_pow_p : (e1 (p := p)) ^ p = 1 := by
  change Multiplicative.ofAdd (p • (Pi.single 1 (1 : ZMod p) : Fin 2 → ZMod p)) =
    Multiplicative.ofAdd 0
  congr 1
  ext i
  simp

lemma e0_mul_e1 : (e0 (p := p)) * e1 = e1 * e0 := mul_comm _ _

lemma h_decomp (h : H p) :
    h = (e0 (p := p)) ^ (Multiplicative.toAdd h 0).val * e1 ^ (Multiplicative.toAdd h 1).val := by
  change Multiplicative.ofAdd (Multiplicative.toAdd h) =
    Multiplicative.ofAdd ((Multiplicative.toAdd h 0).val • Pi.single 0 (1 : ZMod p) +
      (Multiplicative.toAdd h 1).val • Pi.single 1 (1 : ZMod p))
  congr 1
  ext i
  fin_cases i
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    simp [nsmul_eq_mul]
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    simp [nsmul_eq_mul]

lemma pow_zmod_add {G : Type*} [Group G] (g : G) (hg : g ^ p = 1) (a b : ZMod p) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add]
  have hmod : (a + b).val ≡ a.val + b.val [MOD p] := by
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _
  have h1 : g ^ (a + b).val = g ^ ((a + b).val % p) := by
    conv_lhs => rw [← Nat.div_add_mod (a + b).val p]
    rw [pow_add, pow_mul, hg, one_pow, one_mul]
  have h2 : g ^ (a.val + b.val) = g ^ ((a.val + b.val) % p) := by
    conv_lhs => rw [← Nat.div_add_mod (a.val + b.val) p]
    rw [pow_add, pow_mul, hg, one_pow, one_mul]
  rw [h1, h2]
  exact congrArg (g ^ ·) hmod

def mkHom (U₀ U₁ : GL4 p) (hcomm : U₀ * U₁ = U₁ * U₀)
    (h0 : U₀ ^ p = 1) (h1 : U₁ ^ p = 1) : H p →* MulAut (V p) where
  toFun h :=
    mulAutEquivGL.symm (U₀ ^ (Multiplicative.toAdd h 0).val * U₁ ^ (Multiplicative.toAdd h 1).val)
  map_one' := by simp
  map_mul' x y := by
    rw [← map_mul]
    congr 1
    simp only [toAdd_mul, Pi.add_apply]
    rw [pow_zmod_add U₀ h0, pow_zmod_add U₁ h1]
    have hc : Commute (U₀ ^ (Multiplicative.toAdd y 0).val) (U₁ ^ (Multiplicative.toAdd x 1).val) :=
      (Commute.pow_right (Commute.pow_left hcomm _) _)
    calc U₀ ^ (Multiplicative.toAdd x 0).val * U₀ ^ (Multiplicative.toAdd y 0).val *
          (U₁ ^ (Multiplicative.toAdd x 1).val * U₁ ^ (Multiplicative.toAdd y 1).val)
        = U₀ ^ (Multiplicative.toAdd x 0).val *
          (U₀ ^ (Multiplicative.toAdd y 0).val * U₁ ^ (Multiplicative.toAdd x 1).val) *
          U₁ ^ (Multiplicative.toAdd y 1).val := by group
      _ = U₀ ^ (Multiplicative.toAdd x 0).val *
          (U₁ ^ (Multiplicative.toAdd x 1).val * U₀ ^ (Multiplicative.toAdd y 0).val) *
          U₁ ^ (Multiplicative.toAdd y 1).val := by rw [hc.eq]
      _ = U₀ ^ (Multiplicative.toAdd x 0).val * U₁ ^ (Multiplicative.toAdd x 1).val *
          (U₀ ^ (Multiplicative.toAdd y 0).val * U₁ ^ (Multiplicative.toAdd y 1).val) := by group

lemma mkHom_e0 (U₀ U₁ : GL4 p) (hcomm : U₀ * U₁ = U₁ * U₀)
    (h0 : U₀ ^ p = 1) (h1 : U₁ ^ p = 1) :
    mulAutEquivGL (mkHom U₀ U₁ hcomm h0 h1 e0) = U₀ := by
  simp [mkHom, e0, ZMod.val_one]

lemma mkHom_e1 (U₀ U₁ : GL4 p) (hcomm : U₀ * U₁ = U₁ * U₀)
    (h0 : U₀ ^ p = 1) (h1 : U₁ ^ p = 1) :
    mulAutEquivGL (mkHom U₀ U₁ hcomm h0 h1 e1) = U₁ := by
  simp [mkHom, e1, ZMod.val_one]

def mkAction (U₀ U₁ : GL4 p) (hcomm : U₀ * U₁ = U₁ * U₀)
    (h0 : U₀ ^ p = 1) (h1 : U₁ ^ p = 1)
    (hinj : ∀ a b : ZMod p, U₀ ^ a.val * U₁ ^ b.val = 1 → a = 0 ∧ b = 0) : Action p :=
  ⟨mkHom U₀ U₁ hcomm h0 h1, by
    rw [injective_iff_map_eq_one]
    intro h hh
    have hmul : U₀ ^ (Multiplicative.toAdd h 0).val * U₁ ^ (Multiplicative.toAdd h 1).val = 1 := by
      have := congrArg mulAutEquivGL hh
      simpa [mkHom] using this
    obtain ⟨ha, hb⟩ := hinj _ _ hmul
    change Multiplicative.ofAdd (Multiplicative.toAdd h) = Multiplicative.ofAdd 0
    congr 1
    ext i
    fin_cases i
    · exact ha
    · exact hb⟩

/-- To prove `f ∈ imageClass p g`, it suffices to conjugate `g`'s two generators into `f`'s range
by some `P : GL4 p`. -/
lemma mem_imageClass_of_conj_gens {f g : Action p} (P : GL4 p)
    (h0 : ∃ a b : ZMod p,
      P.val * (mulAutEquivGL (g.val e0)).val * P.inv =
        (mulAutEquivGL (f.val e0)).val ^ a.val * (mulAutEquivGL (f.val e1)).val ^ b.val)
    (h1 : ∃ a b : ZMod p,
      P.val * (mulAutEquivGL (g.val e1)).val * P.inv =
        (mulAutEquivGL (f.val e0)).val ^ a.val * (mulAutEquivGL (f.val e1)).val ^ b.val) :
    f ∈ imageClass p g := by
  let u : MulAut (V p) := mulAutEquivGL.symm P
  refine ⟨u, ?_⟩
  have hle : g.val.range.map (MulAut.conj u).toMonoidHom ≤ f.val.range := by
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    have hgen : ∀ k ∈ ({e0, e1} : Set (H p)),
        MulAut.conj u (g.val k) ∈ f.val.range := by
      intro k hk
      rcases hk with rfl | rfl
      · rcases h0 with ⟨a, b, hab⟩
        refine ⟨e0 ^ a.val * e1 ^ b.val, ?_⟩
        apply mulAutEquivGL.injective
        ext i j
        have : (mulAutEquivGL (MulAut.conj u (g.val e0))).val =
            P.val * (mulAutEquivGL (g.val e0)).val * P.inv := by
          simp [u, MulAut.conj, mul_assoc]
        rw [this, hab]
        simp [map_mul, map_pow]
      · rcases h1 with ⟨a, b, hab⟩
        refine ⟨e0 ^ a.val * e1 ^ b.val, ?_⟩
        apply mulAutEquivGL.injective
        ext i j
        have : (mulAutEquivGL (MulAut.conj u (g.val e1))).val =
            P.val * (mulAutEquivGL (g.val e1)).val * P.inv := by
          simp [u, MulAut.conj, mul_assoc]
        rw [this, hab]
        simp [map_mul, map_pow]
    rw [h_decomp h, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
    exact f.val.range.mul_mem
      (f.val.range.pow_mem (hgen e0 (Set.mem_insert _ _)) _)
      (f.val.range.pow_mem (hgen e1 (Set.mem_insert_of_mem _ rfl)) _)
  have hcard_g : Nat.card (g.val.range.map (MulAut.conj u).toMonoidHom) = Nat.card (H p) := by
    have heq1 : Nat.card (g.val.range.map (MulAut.conj u).toMonoidHom) = Nat.card g.val.range :=
      Nat.card_congr ((MulAut.conj u).subgroupMap g.val.range).toEquiv.symm
    rw [heq1]
    exact (Nat.card_congr (Equiv.ofBijective g.val.rangeRestrict
      ⟨fun a b hab => g.prop (congrArg Subtype.val hab), g.val.rangeRestrict_surjective⟩)).symm
  have hcard_f : Nat.card f.val.range = Nat.card (H p) :=
    (Nat.card_congr (Equiv.ofBijective f.val.rangeRestrict
      ⟨fun a b hab => f.prop (congrArg Subtype.val hab), f.val.rangeRestrict_surjective⟩)).symm
  have hset : (g.val.range.map (MulAut.conj u).toMonoidHom : Set (MulAut (V p))) =
      (f.val.range : Set (MulAut (V p))) := by
    apply Set.eq_of_subset_of_ncard_le hle
    change Nat.card f.val.range ≤ Nat.card (g.val.range.map (MulAut.conj u).toMonoidHom)
    rw [hcard_f, hcard_g]
  exact SetLike.coe_injective hset

/-! ### Unipotency and Commuting Nilpotent 4×4 Matrix Lemmas -/

lemma sub_one_pow_prime_eq_zero {M : Mat p} (hMp : M ^ p = 1) : (M - 1) ^ p = 0 := by
  have hp : p.Prime := Fact.out
  have hcomm : Commute (M - 1) (1 : Mat p) := Commute.one_right _
  have hadd : (M - 1 + 1) ^ p = (M - 1) ^ p + 1 := by
    rw [hcomm.add_pow, Finset.sum_range_succ]
    have hsplit : ∑ k ∈ Finset.range p,
        (M - 1) ^ k * (1 : Mat p) ^ (p - k) * (p.choose k : Mat p) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        rw [Finset.mem_range] at hk
        have hdvd : p ∣ p.choose k := hp.dvd_choose_self hk0 hk
        rcases hdvd with ⟨q, hq⟩
        have hp0 : (p : Mat p) = 0 := by
          ext i j; simp [Matrix.natCast_apply]
        rw [hq, Nat.cast_mul, hp0, zero_mul, mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr hp.pos) h0
    rw [hsplit]
    simp [add_comm]
  rw [sub_add_cancel, hMp] at hadd
  exact add_right_cancel (hadd.symm.trans (zero_add 1).symm)

/-- Ascending common-kernel chain for two matrices `A, B : Mat p`. -/
def commKerChain (A B : Mat p) : ℕ → Submodule (ZMod p) (Vec p)
  | 0 => ⊥
  | k + 1 =>
    (commKerChain A B k).comap A.mulVecLin ⊓ (commKerChain A B k).comap B.mulVecLin

lemma commKerChain_mono (A B : Mat p) : ∀ k, commKerChain A B k ≤ commKerChain A B (k + 1)
  | 0 => bot_le
  | k + 1 => by
    intro v hv
    exact ⟨commKerChain_mono A B k hv.1, commKerChain_mono A B k hv.2⟩

lemma commKerChain_invariant_A (A B : Mat p) (k : ℕ) {v : Vec p}
    (hv : v ∈ commKerChain A B k) : A.mulVec v ∈ commKerChain A B k := by
  cases k with
  | zero =>
    rw [commKerChain, Submodule.mem_bot] at hv ⊢
    rw [hv, Matrix.mulVec_zero]
  | succ k =>
    exact commKerChain_mono A B k hv.1

lemma commKerChain_invariant_B (A B : Mat p) (k : ℕ) {v : Vec p}
    (hv : v ∈ commKerChain A B k) : B.mulVec v ∈ commKerChain A B k := by
  cases k with
  | zero =>
    rw [commKerChain, Submodule.mem_bot] at hv ⊢
    rw [hv, Matrix.mulVec_zero]
  | succ k =>
    exact commKerChain_mono A B k hv.2

lemma commKerChain_invariant_B_pow (A B : Mat p) (k : ℕ) :
    ∀ s {v : Vec p}, v ∈ commKerChain A B k → (B ^ s).mulVec v ∈ commKerChain A B k
  | 0, v, hv => by simpa using hv
  | s + 1, v, hv => by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact commKerChain_invariant_B A B k (commKerChain_invariant_B_pow A B k s hv)

lemma commKerChain_strict_step {A B : Mat p} (hcomm : A * B = B * A)
    {n m : ℕ} (hA : A ^ n = 0) (hB : B ^ m = 0) (k : ℕ)
    (hne : commKerChain A B k ≠ ⊤) :
    commKerChain A B k < commKerChain A B (k + 1) := by
  classical
  refine lt_of_le_of_ne (commKerChain_mono A B k) ?_
  intro heq
  have hex : ∃ v : Vec p, v ∉ commKerChain A B k := by
    by_contra hall
    push Not at hall
    apply hne
    exact eq_top_iff.mpr (fun v _ => hall v)
  rcases hex with ⟨v₀, hv₀⟩
  have hexA : ∃ r, (A ^ (r + 1)).mulVec v₀ ∈ commKerChain A B k := by
    refine ⟨n, ?_⟩
    rw [pow_succ, hA, zero_mul, Matrix.zero_mulVec]
    exact Submodule.zero_mem _
  let r := Nat.find hexA
  have hr_mem : (A ^ (r + 1)).mulVec v₀ ∈ commKerChain A B k := Nat.find_spec hexA
  let v₁ : Vec p := (A ^ r).mulVec v₀
  have hv₁_not : v₁ ∉ commKerChain A B k := by
    cases hr : r with
    | zero => simpa [v₁, hr] using hv₀
    | succ r' =>
      have hmin := Nat.find_min hexA (m := r') (by omega)
      simpa [v₁, hr] using hmin
  have hv₁_A : A.mulVec v₁ ∈ commKerChain A B k := by
    have hmul : A.mulVec v₁ = (A ^ (r + 1)).mulVec v₀ := by
      dsimp [v₁]
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [hmul]
    exact hr_mem
  have hexB : ∃ s, (B ^ (s + 1)).mulVec v₁ ∈ commKerChain A B k := by
    refine ⟨m, ?_⟩
    rw [pow_succ, hB, zero_mul, Matrix.zero_mulVec]
    exact Submodule.zero_mem _
  let s := Nat.find hexB
  have hs_mem : (B ^ (s + 1)).mulVec v₁ ∈ commKerChain A B k := Nat.find_spec hexB
  let v₂ : Vec p := (B ^ s).mulVec v₁
  have hv₂_not : v₂ ∉ commKerChain A B k := by
    cases hs : s with
    | zero => simpa [v₂, hs] using hv₁_not
    | succ s' =>
      have hmin := Nat.find_min hexB (m := s') (by omega)
      simpa [v₂, hs] using hmin
  have hv₂_B : B.mulVec v₂ ∈ commKerChain A B k := by
    have hmul : B.mulVec v₂ = (B ^ (s + 1)).mulVec v₁ := by
      dsimp [v₂]
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [hmul]
    exact hs_mem
  have hv₂_A : A.mulVec v₂ ∈ commKerChain A B k := by
    have hcomm_pow : A * B ^ s = B ^ s * A := (Commute.pow_right hcomm s).eq
    have hmul : A.mulVec v₂ = (B ^ s).mulVec (A.mulVec v₁) := by
      dsimp [v₂]
      rw [Matrix.mulVec_mulVec, hcomm_pow, ← Matrix.mulVec_mulVec]
    rw [hmul]
    exact commKerChain_invariant_B_pow A B k s hv₁_A
  have hv₂_next : v₂ ∈ commKerChain A B (k + 1) := ⟨hv₂_A, hv₂_B⟩
  rw [← heq] at hv₂_next
  exact hv₂_not hv₂_next

lemma commKerChain_four_eq_top {A B : Mat p} (hcomm : A * B = B * A)
    {n m : ℕ} (hA : A ^ n = 0) (hB : B ^ m = 0) :
    commKerChain A B 4 = ⊤ := by
  have hdim : ∀ k, commKerChain A B k = ⊤ ∨ k ≤ Module.finrank (ZMod p) (commKerChain A B k) := by
    intro k
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rcases ih with htop | hle
      · left
        exact eq_top_iff.mpr (htop ▸ commKerChain_mono A B k)
      · by_cases htop : commKerChain A B k = ⊤
        · left
          exact eq_top_iff.mpr (htop ▸ commKerChain_mono A B k)
        · right
          have hlt := commKerChain_strict_step hcomm hA hB k htop
          have hfin := Submodule.finrank_lt_finrank_of_lt hlt
          omega
  rcases hdim 4 with htop | hle
  · exact htop
  · apply Submodule.eq_top_of_finrank_eq
    have hle4 : Module.finrank (ZMod p) (commKerChain A B 4) ≤
        Module.finrank (ZMod p) (Vec p) := Submodule.finrank_le _
    have h4 : Module.finrank (ZMod p) (Vec p) = 4 := by simp
    omega

lemma commKerChain_annihilates {A B : Mat p} :
    ∀ k i j, i + j = k → ∀ v ∈ commKerChain A B k, (A ^ i * B ^ j).mulVec v = 0
  | 0, i, j, hij, v, hv => by
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    rw [commKerChain, Submodule.mem_bot] at hv
    simp [hv]
  | k + 1, i, j, hij, v, hv => by
    cases j with
    | zero =>
      cases i with
      | zero => omega
      | succ i' =>
        have h : (A ^ (i' + 1) * B ^ 0).mulVec v = (A ^ i' * B ^ 0).mulVec (A.mulVec v) := by
          simp [pow_succ, ← Matrix.mulVec_mulVec]
        rw [h]
        exact commKerChain_annihilates k i' 0 (by omega) (A.mulVec v) hv.1
    | succ j' =>
      have h : (A ^ i * B ^ (j' + 1)).mulVec v = (A ^ i * B ^ j').mulVec (B.mulVec v) := by
        rw [pow_succ, ← mul_assoc, ← Matrix.mulVec_mulVec]
      rw [h]
      exact commKerChain_annihilates k i j' (by omega) (B.mulVec v) hv.2

/-- Key Lemma 1: Any two commuting nilpotent 4×4 matrices satisfy `A^i * B^j = 0` for `i + j ≥ 4`. -/
lemma comm_nilp_four_eq_zero {A B : Mat p} (hcomm : A * B = B * A)
    {n m : ℕ} (hA : A ^ n = 0) (hB : B ^ m = 0) {i j : ℕ} (hij : 4 ≤ i + j) :
    A ^ i * B ^ j = 0 := by
  have htop := commKerChain_four_eq_top hcomm hA hB
  obtain ⟨i', j', hi', hj', hsum⟩ : ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i' + j' = 4 := by
    by_cases hi4 : 4 ≤ i
    · exact ⟨4, 0, hi4, Nat.zero_le _, rfl⟩
    · exact ⟨i, 4 - i, le_refl _, by omega, by omega⟩
  have h4 : A ^ i' * B ^ j' = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro c
    rw [Matrix.zero_mulVec]
    exact commKerChain_annihilates 4 i' j' hsum _ (htop.symm ▸ Submodule.mem_top)
  have hdecomp : A ^ i * B ^ j = A ^ (i - i') * B ^ (j - j') * (A ^ i' * B ^ j') := by
    have hc : Commute (B ^ (j - j')) (A ^ i') := (Commute.pow_right (Commute.pow_left hcomm.symm _) _)
    calc A ^ i * B ^ j
        = (A ^ (i - i') * A ^ i') * (B ^ (j - j') * B ^ j') := by
          rw [← pow_add, ← pow_add, Nat.sub_add_cancel hi', Nat.sub_add_cancel hj']
      _ = A ^ (i - i') * (A ^ i' * B ^ (j - j')) * B ^ j' := by simp [mul_assoc]
      _ = A ^ (i - i') * (B ^ (j - j') * A ^ i') * B ^ j' := by rw [hc.eq]
      _ = A ^ (i - i') * B ^ (j - j') * (A ^ i' * B ^ j') := by simp [mul_assoc]
  rw [hdecomp, h4, mul_zero]

lemma four_vec_span_of_linIndep {v : Fin 4 → Vec p} (hli : LinearIndependent (ZMod p) v) :
    Submodule.span (ZMod p) (Set.range v) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  simp [finrank_span_eq_card hli]

/-- Key Lemma 2: If commuting nilpotent 4×4 matrices satisfy `A^3 = 0`, then `A^2 * B = 0`. -/
lemma comm_cube_zero_sq_mul_eq_zero {A B : Mat p} (hcomm : A * B = B * A)
    (hA3 : A ^ 3 = 0) {m : ℕ} (hBm : B ^ m = 0) :
    A ^ 2 * B = 0 := by
  have hA2B2 : A ^ 2 * B ^ 2 = 0 := comm_nilp_four_eq_zero hcomm hA3 hBm (by omega)
  have hA3B : A ^ 3 * B = 0 := by rw [hA3, zero_mul]
  have hA3B2 : A ^ 3 * B ^ 2 = 0 := by rw [hA3, zero_mul]
  have hA4B : A ^ 4 * B = 0 := by
    have : A ^ 4 = A ^ 3 * A := pow_succ A 3
    rw [this, hA3, zero_mul, zero_mul]
  have hA4B2 : A ^ 4 * B ^ 2 = 0 := by rw [sq, ← mul_assoc, hA4B, zero_mul]
  by_contra hne
  have hex : ∃ v : Vec p, (A ^ 2 * B).mulVec v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    apply Matrix.ext_of_mulVec_single
    intro j; rw [Matrix.zero_mulVec]; exact hall _
  rcases hex with ⟨v, hv⟩
  let vs : Fin 4 → Vec p := ![(A ^ 2 * B).mulVec v, (A * B).mulVec v, B.mulVec v, v]
  have hli : LinearIndependent (ZMod p) vs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • (A ^ 2 * B).mulVec v + c 1 • (A * B).mulVec v +
        c 2 • B.mulVec v + c 3 • v = 0 := by
      simpa [vs, Fin.sum_univ_four, add_assoc] using hc
    have hc3 : c 3 = 0 := by
      have h := congrArg (A ^ 2 * B).mulVec hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h
      have h0 : (A ^ 2 * B) * (A ^ 2 * B) = 0 := by
        have : (A ^ 2 * B) * (A ^ 2 * B) = A ^ 4 * B ^ 2 := by
          have hc1 : B * A ^ 2 = A ^ 2 * B := (Commute.pow_right hcomm.symm 2).eq
          calc A ^ 2 * B * (A ^ 2 * B) = A ^ 2 * (B * A ^ 2) * B := by simp [mul_assoc]
            _ = A ^ 2 * (A ^ 2 * B) * B := by rw [hc1]
            _ = (A ^ 2 * A ^ 2) * (B * B) := by simp [mul_assoc]
            _ = A ^ 4 * B ^ 2 := by rw [← pow_add, ← sq]
        rw [this, hA4B2]
      have h1 : (A ^ 2 * B) * (A * B) = 0 := by
        have : (A ^ 2 * B) * (A * B) = A ^ 3 * B ^ 2 := by
          calc A ^ 2 * B * (A * B) = A ^ 2 * (B * A) * B := by simp [mul_assoc]
            _ = A ^ 2 * (A * B) * B := by rw [hcomm.symm]
            _ = (A ^ 2 * A) * (B * B) := by simp [mul_assoc]
            _ = A ^ 3 * B ^ 2 := by rw [← pow_succ, ← sq]
        rw [this, hA3B2]
      have h2 : (A ^ 2 * B) * B = 0 := by rw [mul_assoc, ← sq, hA2B2]
      rw [h0, h1, h2, Matrix.zero_mulVec, smul_zero, smul_zero, smul_zero, zero_add, zero_add,
        zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hv
    rw [hc3, zero_smul, add_zero] at hsum
    have hc2 : c 2 = 0 := by
      have h := congrArg (A ^ 2).mulVec hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h
      have h0 : A ^ 2 * (A ^ 2 * B) = 0 := by rw [← mul_assoc, ← pow_add, hA4B]
      have h1 : A ^ 2 * (A * B) = 0 := by rw [← mul_assoc, ← pow_succ, hA3B]
      rw [h0, h1, Matrix.zero_mulVec, smul_zero, smul_zero, zero_add, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hv
    rw [hc2, zero_smul, add_zero] at hsum
    have hc1 : c 1 = 0 := by
      have h := congrArg A.mulVec hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h
      have h0 : A * (A ^ 2 * B) = 0 := by rw [← mul_assoc, ← pow_succ', hA3B]
      have h1 : A * (A * B) = A ^ 2 * B := by rw [← mul_assoc, ← sq]
      rw [h0, h1, Matrix.zero_mulVec, smul_zero, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hv
    rw [hc1, zero_smul, add_zero] at hsum
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv
    intro i; fin_cases i <;> assumption
  have hmem : A.mulVec v ∈ Submodule.span (ZMod p) (Set.range vs) := by
    rw [four_vec_span_of_linIndep hli]
    exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨a, ha⟩
  have hAv : a 0 • (A ^ 2 * B).mulVec v + a 1 • (A * B).mulVec v +
      a 2 • B.mulVec v + a 3 • v = A.mulVec v := by
    simpa [vs, Fin.sum_univ_four, add_assoc] using ha
  have ha3 : a 3 = 0 := by
    have h := congrArg (A ^ 2 * B).mulVec hAv
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h
    have h0 : (A ^ 2 * B) * (A ^ 2 * B) = 0 := by
      have : (A ^ 2 * B) * (A ^ 2 * B) = A ^ 4 * B ^ 2 := by
        have hc1 : B * A ^ 2 = A ^ 2 * B := (Commute.pow_right hcomm.symm 2).eq
        calc A ^ 2 * B * (A ^ 2 * B) = A ^ 2 * (B * A ^ 2) * B := by simp [mul_assoc]
          _ = A ^ 2 * (A ^ 2 * B) * B := by rw [hc1]
          _ = (A ^ 2 * A ^ 2) * (B * B) := by simp [mul_assoc]
          _ = A ^ 4 * B ^ 2 := by rw [← pow_add, ← sq]
      rw [this, hA4B2]
    have h1 : (A ^ 2 * B) * (A * B) = 0 := by
      have : (A ^ 2 * B) * (A * B) = A ^ 3 * B ^ 2 := by
        calc A ^ 2 * B * (A * B) = A ^ 2 * (B * A) * B := by simp [mul_assoc]
          _ = A ^ 2 * (A * B) * B := by rw [hcomm.symm]
          _ = (A ^ 2 * A) * (B * B) := by simp [mul_assoc]
          _ = A ^ 3 * B ^ 2 := by rw [← pow_succ, ← sq]
      rw [this, hA3B2]
    have h2 : (A ^ 2 * B) * B = 0 := by rw [mul_assoc, ← sq, hA2B2]
    have hr : (A ^ 2 * B) * A = 0 := by
      rw [mul_assoc, hcomm.symm, ← mul_assoc, ← pow_succ, hA3B]
    rw [h0, h1, h2, hr, Matrix.zero_mulVec, smul_zero, smul_zero, smul_zero, zero_add, zero_add,
      zero_add] at h
    exact (smul_eq_zero.mp h).resolve_right hv
  rw [ha3, zero_smul, add_zero] at hAv
  have ha2 : a 2 = 0 := by
    have h := congrArg (A ^ 2).mulVec hAv
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h
    have h0 : A ^ 2 * (A ^ 2 * B) = 0 := by rw [← mul_assoc, ← pow_add, hA4B]
    have h1 : A ^ 2 * (A * B) = 0 := by rw [← mul_assoc, ← pow_succ, hA3B]
    have hr : A ^ 2 * A = 0 := by rw [← pow_succ, hA3]
    rw [h0, h1, hr, Matrix.zero_mulVec, smul_zero, smul_zero, zero_add, zero_add] at h
    exact (smul_eq_zero.mp h).resolve_right hv
  rw [ha2, zero_smul, add_zero] at hAv
  have hfin := congrArg (A * B).mulVec hAv
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at hfin
  have hl0 : (A * B) * (A ^ 2 * B) = 0 := by
    have : (A * B) * (A ^ 2 * B) = A ^ 3 * B ^ 2 := by
      have hc1 : B * A ^ 2 = A ^ 2 * B := (Commute.pow_right hcomm.symm 2).eq
      calc A * B * (A ^ 2 * B) = A * (B * A ^ 2) * B := by simp [mul_assoc]
        _ = A * (A ^ 2 * B) * B := by rw [hc1]
        _ = (A * A ^ 2) * (B * B) := by simp [mul_assoc]
        _ = A ^ 3 * B ^ 2 := by rw [← pow_succ', ← sq]
    rw [this, hA3B2]
  have hl1 : (A * B) * (A * B) = 0 := by
    have : (A * B) * (A * B) = A ^ 2 * B ^ 2 := by
      calc A * B * (A * B) = A * (B * A) * B := by simp [mul_assoc]
        _ = A * (A * B) * B := by rw [hcomm.symm]
        _ = (A * A) * (B * B) := by simp [mul_assoc]
        _ = A ^ 2 * B ^ 2 := by rw [← sq, ← sq]
    rw [this, hA2B2]
  have hr : (A * B) * A = A ^ 2 * B := by
    rw [mul_assoc, hcomm.symm, ← mul_assoc, ← sq]
  rw [hl0, hl1, hr, Matrix.zero_mulVec, smul_zero, smul_zero, add_zero] at hfin
  exact hv hfin.symm

/-! ### Quadratic Residues in `(ZMod p)ˣ` for Odd Primes -/

lemma two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hp : p.Prime := Fact.out
  have : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one
  exact hp2 this

lemma three_ne_zero_zmod (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
  have hp : p.Prime := Fact.out
  have : p = 3 := (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left hp.ne_one
  exact hp3 this

lemma six_ne_zero_zmod (hp2 : p ≠ 2) (hp3 : p ≠ 3) : (6 : ZMod p) ≠ 0 := by
  have h23 : (6 : ZMod p) = 2 * 3 := by norm_num
  rw [h23]
  exact mul_ne_zero (two_ne_zero_zmod hp2) (three_ne_zero_zmod hp3)

lemma exists_nonsquare (hp2 : p ≠ 2) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∀ x : ZMod p, x ^ 2 ≠ d := by
  let sqHom : (ZMod p)ˣ →* (ZMod p)ˣ :=
    { toFun := fun u => u ^ 2
      map_one' := by simp
      map_mul' := fun a b => mul_pow a b 2 }
  have hnot_inj : ¬ Function.Injective sqHom := by
    intro hinj
    have h1 : sqHom (-1) = sqHom 1 := by simp [sqHom]
    have hneg : (-1 : (ZMod p)ˣ) = 1 := hinj h1
    have hval : (-1 : ZMod p) = 1 := congrArg Units.val hneg
    have h2 : (2 : ZMod p) = 0 := by
      have := congrArg (· + (1 : ZMod p)) hval
      ring_nf at this ⊢
      exact this.symm
    exact two_ne_zero_zmod hp2 h2
  have hnot_surj : ¬ Function.Surjective sqHom := by
    rwa [← Finite.injective_iff_surjective]
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  rcases hnot_surj with ⟨u, hu⟩
  refine ⟨u.val, u.ne_zero, ?_⟩
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h0; subst h0; simp at hx; exact u.ne_zero hx.symm
  apply hu (Units.mk0 x hx0)
  ext
  simpa [sqHom] using hx

noncomputable def nonSq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ZMod p :=
  Classical.choose (exists_nonsquare (p := p) hp2)

lemma nonSq_ne_zero (hp2 : p ≠ 2) : nonSq p hp2 ≠ 0 :=
  (Classical.choose_spec (exists_nonsquare (p := p) hp2)).1

lemma nonSq_not_sq (hp2 : p ≠ 2) (x : ZMod p) : x ^ 2 ≠ nonSq p hp2 :=
  (Classical.choose_spec (exists_nonsquare (p := p) hp2)).2 x

/-- The quotient of any two non-squares in `(ZMod p)ˣ` is a square. -/
lemma nonsquare_div_isSquare (hp2 : p ≠ 2) {c : ZMod p} (hc0 : c ≠ 0)
    (hns : ∀ x : ZMod p, x ^ 2 ≠ c) :
    ∃ s : ZMod p, s ≠ 0 ∧ c = nonSq p hp2 * s ^ 2 := by
  let G := (ZMod p)ˣ
  let sqHom : G →* G :=
    { toFun := fun u => u ^ 2
      map_one' := by simp
      map_mul' := fun a b => mul_pow a b 2 }
  let S : Subgroup G := sqHom.range
  have hker : ∀ u : G, u ∈ sqHom.ker ↔ u = 1 ∨ u = -1 := by
    intro u
    simp only [MonoidHom.mem_ker, sqHom, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro h
      have hv : (u.val - 1) * (u.val + 1) = 0 := by
        have h1 : u.val ^ 2 = 1 := congrArg Units.val h
        linear_combination h1
      rcases mul_eq_zero.mp hv with h1 | h2
      · left; ext; exact sub_eq_zero.mp h1
      · right; ext; exact eq_neg_of_add_eq_zero_left h2
    · rintro (rfl | rfl)
      · simp
      · exact neg_one_sq
  have hneg_ne : (-1 : G) ≠ 1 := by
    intro h
    have hv : (-1 : ZMod p) = 1 := congrArg Units.val h
    have h2 : (2 : ZMod p) = 0 := by
      have := congrArg (· + (1 : ZMod p)) hv
      ring_nf at this ⊢; exact this.symm
    exact two_ne_zero_zmod hp2 h2
  have hcard_ker : Nat.card sqHom.ker = 2 := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun u : G => u ∈ sqHom.ker) = ({1, -1} : Finset G) := by
      ext u; simp [hker]
    rw [hfilt, Finset.card_pair hneg_ne.symm]
  have hcard_S : 2 * Nat.card S = Nat.card G := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqHom.ker
    have hq : Nat.card (G ⧸ sqHom.ker) = Nat.card S :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [hq, hcard_ker, mul_comm] at h1
    exact h1.symm
  let ud : G := Units.mk0 (nonSq p hp2) (nonSq_ne_zero hp2)
  have hud_not : ud ∉ S := by
    rintro ⟨w, hw⟩
    exact nonSq_not_sq hp2 w.val (congrArg Units.val hw)
  let uc : G := Units.mk0 c hc0
  have huc_not : uc ∉ S := by
    rintro ⟨w, hw⟩
    exact hns w.val (congrArg Units.val hw)
  classical
  let fS : Finset G := Finset.univ.filter (· ∈ S)
  let fdS : Finset G := fS.image (ud * ·)
  have hdisj : Disjoint fS fdS := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    rw [Finset.mem_filter] at hy
    have : ud ∈ S := by
      have hmul := S.mul_mem hx1.2 (S.inv_mem hy.2)
      simpa [mul_assoc] using hmul
    exact hud_not this
  have hcard_fS : fS.card = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_fdS : fdS.card = fS.card :=
    Finset.card_image_of_injective fS (mul_right_injective ud)
  have hunion : fS ∪ fdS = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hcard_fdS, ← two_mul, hcard_fS, hcard_S,
      Nat.card_eq_fintype_card]
  have huc_mem : uc ∈ fS ∪ fdS := by rw [hunion]; exact Finset.mem_univ _
  rw [Finset.mem_union] at huc_mem
  rcases huc_mem with h1 | h2
  · rw [Finset.mem_filter] at h1
    exact absurd h1.2 huc_not
  · rw [Finset.mem_image] at h2
    rcases h2 with ⟨y, hy, hyu⟩
    rw [Finset.mem_filter] at hy
    rcases hy.2 with ⟨w, hw⟩
    refine ⟨w.val, w.ne_zero, ?_⟩
    have hval : (ud * y).val = uc.val := congrArg Units.val hyu
    rw [← hw] at hval
    have hsq : (sqHom w).val = w.val ^ 2 := Units.val_pow_eq_pow_val w 2
    rw [Units.val_mul, hsq] at hval
    simpa [uc, ud] using hval.symm

/-! ### Truncated Exponential and Logarithm for Odd Primes `p ≥ 3` -/

def expOdd (p : ℕ) (X : Mat p) : Mat p :=
  1 + X + (2 : ZMod p)⁻¹ • X ^ 2 + (if p = 3 then 0 else (6 : ZMod p)⁻¹ • X ^ 3)

def logOdd (p : ℕ) (N : Mat p) : Mat p :=
  N - (2 : ZMod p)⁻¹ • N ^ 2 + (if p = 3 then 0 else (3 : ZMod p)⁻¹ • N ^ 3)

lemma expOdd_zero : expOdd p (0 : Mat p) = 1 := by
  simp [expOdd]

lemma expOdd_eq_of_sq_zero {X : Mat p} (hX2 : X ^ 2 = 0) : expOdd p X = 1 + X := by
  have hX3 : X ^ 3 = 0 := by rw [pow_succ, hX2, zero_mul]
  simp [expOdd, hX2, hX3]

lemma expOdd_eq_of_cube_zero {X : Mat p} (hX3 : X ^ 3 = 0) :
    expOdd p X = 1 + X + (2 : ZMod p)⁻¹ • X ^ 2 := by
  simp [expOdd, hX3]

lemma expOdd_conj (P : GL4 p) (X : Mat p) :
    expOdd p (P.val * X * P.inv) = P.val * expOdd p X * P.inv := by
  have hsq : (P.val * X * P.inv) ^ 2 = P.val * X ^ 2 * P.inv := by
    simp [sq, mul_assoc]
  have hcb : (P.val * X * P.inv) ^ 3 = P.val * X ^ 3 * P.inv := by
    simp [pow_succ, mul_assoc]
  simp only [expOdd, hsq, hcb, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one]
  split_ifs <;> simp [mul_assoc]

lemma expOdd_mul (hp2 : p ≠ 2) {X Y : Mat p} (hcomm : X * Y = Y * X)
    (hXp : X ^ p = 0) (hYp : Y ^ p = 0) :
    expOdd p X * expOdd p Y = expOdd p (X + Y) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have h4 : ∀ i j, 4 ≤ i + j → X ^ i * Y ^ j = 0 :=
    fun i j hij => comm_nilp_four_eq_zero hcomm hXp hYp hij
  have hX3Y : X ^ 3 * Y = 0 := by simpa using h4 3 1 (by omega)
  have hX2Y2 : X ^ 2 * Y ^ 2 = 0 := by simpa using h4 2 2 (by omega)
  have hXY3 : X * Y ^ 3 = 0 := by simpa using h4 1 3 (by omega)
  have hX3Y2 : X ^ 3 * Y ^ 2 = 0 := by simpa using h4 3 2 (by omega)
  have hX2Y3 : X ^ 2 * Y ^ 3 = 0 := by simpa using h4 2 3 (by omega)
  have hX3Y3 : X ^ 3 * Y ^ 3 = 0 := by simpa using h4 3 3 (by omega)
  have hsqXY : (X + Y) ^ 2 = X ^ 2 + (2 : ZMod p) • (X * Y) + Y ^ 2 := by
    rw [sq, add_mul, mul_add, mul_add, ← hcomm, ← sq, ← sq, two_smul]
    abel
  by_cases hp3 : p = 3
  · subst hp3
    have hX3 : X ^ 3 = 0 := hXp
    have hY3 : Y ^ 3 = 0 := hYp
    have hX2Y : X ^ 2 * Y = 0 := comm_cube_zero_sq_mul_eq_zero hcomm hX3 hY3
    have hXY2 : X * Y ^ 2 = 0 := by
      have := comm_cube_zero_sq_mul_eq_zero hcomm.symm hY3 hX3
      have hcomm2 : X * Y ^ 2 = Y ^ 2 * X := (Commute.pow_right hcomm 2).eq
      rw [hcomm2, this]
    simp only [expOdd, ↓reduceIte, add_zero, hsqXY]
    have h2inv : (2 : ZMod 3)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
    calc (1 + X + (2 : ZMod 3)⁻¹ • X ^ 2) * (1 + Y + (2 : ZMod 3)⁻¹ • Y ^ 2)
        = 1 + Y + (2 : ZMod 3)⁻¹ • Y ^ 2 +
          (X + X * Y + (2 : ZMod 3)⁻¹ • (X * Y ^ 2)) +
          ((2 : ZMod 3)⁻¹ • X ^ 2 + (2 : ZMod 3)⁻¹ • (X ^ 2 * Y) +
            ((2 : ZMod 3)⁻¹ * (2 : ZMod 3)⁻¹) • (X ^ 2 * Y ^ 2)) := by
          simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul]
          abel
      _ = 1 + (X + Y) + (2 : ZMod 3)⁻¹ • (X ^ 2 + (2 : ZMod 3) • (X * Y) + Y ^ 2) := by
          rw [hX2Y, hXY2, hX2Y2]
          simp only [smul_zero, add_zero, smul_add, smul_smul, h2inv, one_smul]
          abel
  · have h6 : (6 : ZMod p) ≠ 0 := six_ne_zero_zmod hp2 hp3
    have hcbXY : (X + Y) ^ 3 =
        X ^ 3 + (3 : ZMod p) • (X ^ 2 * Y) + (3 : ZMod p) • (X * Y ^ 2) + Y ^ 3 := by
      have h1 : (X + Y) ^ 3 = (X + Y) ^ 2 * (X + Y) := pow_succ (X + Y) 2
      rw [h1, hsqXY, add_mul, add_mul, mul_add, mul_add, mul_add]
      have hc1 : X * Y * X = X ^ 2 * Y := by rw [mul_assoc, ← hcomm, ← mul_assoc, ← sq]
      have hc2 : X * Y * Y = X * Y ^ 2 := by rw [mul_assoc, ← sq]
      have hc3 : Y ^ 2 * X = X * Y ^ 2 := (Commute.pow_right hcomm 2).eq.symm
      rw [Matrix.smul_mul, Matrix.smul_mul, hc1, hc2, hc3, ← pow_succ, ← pow_succ]
      have h3eq : (3 : ZMod p) = 1 + 2 := by norm_num
      rw [h3eq, add_smul, one_smul, add_smul, one_smul]
      abel
    have h2inv : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
    have h6inv3 : (6 : ZMod p)⁻¹ * 3 = (2 : ZMod p)⁻¹ := by
      apply mul_left_cancel₀ h6
      rw [← mul_assoc, mul_inv_cancel₀ h6, one_mul]
      have : (6 : ZMod p) = 3 * 2 := by norm_num
      rw [this, mul_assoc, mul_inv_cancel₀ h2, mul_one]
    simp only [expOdd, hp3, ↓reduceIte, hsqXY, hcbXY]
    have expand :
        (1 + X + (2 : ZMod p)⁻¹ • X ^ 2 + (6 : ZMod p)⁻¹ • X ^ 3) *
        (1 + Y + (2 : ZMod p)⁻¹ • Y ^ 2 + (6 : ZMod p)⁻¹ • Y ^ 3) =
        1 + (X + Y) + ((2 : ZMod p)⁻¹ • X ^ 2 + X * Y + (2 : ZMod p)⁻¹ • Y ^ 2) +
        ((6 : ZMod p)⁻¹ • X ^ 3 + (2 : ZMod p)⁻¹ • (X ^ 2 * Y) +
          (2 : ZMod p)⁻¹ • (X * Y ^ 2) + (6 : ZMod p)⁻¹ • Y ^ 3) := by
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        hX3Y, hX2Y2, hXY3, hX3Y2, hX2Y3, hX3Y3, smul_zero, add_zero]
      abel
    rw [expand]
    simp only [smul_add, smul_smul, h2inv, h6inv3, one_smul]

lemma expOdd_pow (hp2 : p ≠ 2) {X : Mat p} (hXp : X ^ p = 0) :
    ∀ k : ℕ, (expOdd p X) ^ k = expOdd p ((k : ZMod p) • X)
  | 0 => by simp [expOdd_zero]
  | k + 1 => by
    rw [pow_succ, expOdd_pow hp2 hXp k]
    have hcomm : ((k : ZMod p) • X) * X = X * ((k : ZMod p) • X) := by
      simp
    have hkp : ((k : ZMod p) • X) ^ p = 0 := by
      rw [smul_pow, hXp, smul_zero]
    rw [expOdd_mul hp2 hcomm hkp hXp, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

lemma expOdd_pow_p (hp2 : p ≠ 2) {X : Mat p} (hXp : X ^ p = 0) :
    (expOdd p X) ^ p = 1 := by
  rw [expOdd_pow hp2 hXp p, ZMod.natCast_self, zero_smul, expOdd_zero]

lemma expOdd_logOdd (hp2 : p ≠ 2) {N : Mat p} (hNp : N ^ p = 0) :
    expOdd p (logOdd p N) = 1 + N := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have hN4 : N ^ 4 = 0 := by
    simpa using comm_nilp_four_eq_zero (rfl : N * N = N * N) hNp hNp (i := 4) (j := 0) (by omega)
  have hN5 : N ^ 5 = 0 := by rw [pow_succ, hN4, zero_mul]
  have hN6 : N ^ 6 = 0 := by rw [pow_succ, hN5, zero_mul]
  by_cases hp3 : p = 3
  · subst hp3
    have hN3 : N ^ 3 = 0 := hNp
    simp only [expOdd, logOdd, ↓reduceIte, add_zero]
    have hsq : (N - (2 : ZMod 3)⁻¹ • N ^ 2) ^ 2 = N ^ 2 := by
      rw [sq, sub_mul, mul_sub, mul_sub]
      have p2 : N * N = N ^ 2 := (sq N).symm
      have p3a : N * ((2 : ZMod 3)⁻¹ • N ^ 2) = 0 := by
        rw [Matrix.mul_smul, ← pow_succ', hN3, smul_zero]
      have p3b : ((2 : ZMod 3)⁻¹ • N ^ 2) * N = 0 := by
        rw [Matrix.smul_mul, ← pow_succ, hN3, smul_zero]
      have p4 : ((2 : ZMod 3)⁻¹ • N ^ 2) * ((2 : ZMod 3)⁻¹ • N ^ 2) = 0 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_add, hN4, smul_zero, smul_zero]
      rw [p2, p3a, p3b, p4]
      simp
    rw [hsq]
    abel
  · have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp3
    have h6 : (6 : ZMod p) ≠ 0 := six_ne_zero_zmod hp2 hp3
    simp only [expOdd, logOdd, hp3, ↓reduceIte]
    have h2inv : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := by
      have : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
      linear_combination this
    have hsq : (N - (2 : ZMod p)⁻¹ • N ^ 2 + (3 : ZMod p)⁻¹ • N ^ 3) ^ 2 = N ^ 2 - N ^ 3 := by
      rw [sq]
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have p2 : N * N = N ^ 2 := (sq N).symm
      have p3a : N * N ^ 2 = N ^ 3 := (pow_succ' N 2).symm
      have p3b : N ^ 2 * N = N ^ 3 := (pow_succ N 2).symm
      have p4a : N * N ^ 3 = 0 := by rw [← pow_succ', hN4]
      have p4b : N ^ 2 * N ^ 2 = 0 := by rw [← pow_add, hN4]
      have p4c : N ^ 3 * N = 0 := by rw [← pow_succ, hN4]
      have p5a : N ^ 2 * N ^ 3 = 0 := by rw [← pow_add, hN5]
      have p5b : N ^ 3 * N ^ 2 = 0 := by rw [← pow_add, hN5]
      have p6 : N ^ 3 * N ^ 3 = 0 := by rw [← pow_add, hN6]
      rw [p2, p3a, p3b, p4a, p4b, p4c, p5a, p5b, p6]
      simp only [smul_zero, add_zero, sub_zero]
      rw [sub_sub, ← add_smul, h2inv, one_smul]
    have hcb : (N - (2 : ZMod p)⁻¹ • N ^ 2 + (3 : ZMod p)⁻¹ • N ^ 3) ^ 3 = N ^ 3 := by
      rw [pow_succ, hsq]
      simp only [sub_mul, mul_add, mul_sub, Matrix.mul_smul]
      have p3 : N ^ 2 * N = N ^ 3 := (pow_succ N 2).symm
      have p4a : N ^ 2 * N ^ 2 = 0 := by rw [← pow_add, hN4]
      have p4b : N ^ 3 * N = 0 := by rw [← pow_succ, hN4]
      have p5a : N ^ 2 * N ^ 3 = 0 := by rw [← pow_add, hN5]
      have p5b : N ^ 3 * N ^ 2 = 0 := by rw [← pow_add, hN5]
      have p6 : N ^ 3 * N ^ 3 = 0 := by rw [← pow_add, hN6]
      rw [p3, p4a, p4b, p5a, p5b, p6]
      simp
    rw [hsq, hcb, smul_sub]
    have hcoeff : (3 : ZMod p)⁻¹ - (2 : ZMod p)⁻¹ + (6 : ZMod p)⁻¹ = 0 := by
      field_simp
      ring
    have hcomb : (3 : ZMod p)⁻¹ • N ^ 3 - (2 : ZMod p)⁻¹ • N ^ 3 + (6 : ZMod p)⁻¹ • N ^ 3 = 0 := by
      rw [← sub_smul, ← add_smul, hcoeff, zero_smul]
    calc 1 + (N - (2 : ZMod p)⁻¹ • N ^ 2 + (3 : ZMod p)⁻¹ • N ^ 3) +
          ((2 : ZMod p)⁻¹ • N ^ 2 - (2 : ZMod p)⁻¹ • N ^ 3) + (6 : ZMod p)⁻¹ • N ^ 3
        = 1 + N + ((3 : ZMod p)⁻¹ • N ^ 3 - (2 : ZMod p)⁻¹ • N ^ 3 + (6 : ZMod p)⁻¹ • N ^ 3) := by
          abel
      _ = 1 + N := by rw [hcomb, add_zero]

lemma logOdd_pow_p_eq_zero (hp2 : p ≠ 2) {N : Mat p} (hNp : N ^ p = 0) :
    (logOdd p N) ^ p = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hp3 : p = 3
  · subst hp3
    have hN3 : N ^ 3 = 0 := hNp
    have hN4 : N ^ 4 = 0 := by rw [pow_succ, hN3, zero_mul]
    simp only [logOdd, ↓reduceIte, add_zero]
    have hsq : (N - (2 : ZMod 3)⁻¹ • N ^ 2) ^ 2 = N ^ 2 := by
      rw [sq, sub_mul, mul_sub, mul_sub]
      have p2 : N * N = N ^ 2 := (sq N).symm
      have p3a : N * ((2 : ZMod 3)⁻¹ • N ^ 2) = 0 := by
        rw [Matrix.mul_smul, ← pow_succ', hN3, smul_zero]
      have p3b : ((2 : ZMod 3)⁻¹ • N ^ 2) * N = 0 := by
        rw [Matrix.smul_mul, ← pow_succ, hN3, smul_zero]
      have p4 : ((2 : ZMod 3)⁻¹ • N ^ 2) * ((2 : ZMod 3)⁻¹ • N ^ 2) = 0 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_add, hN4, smul_zero, smul_zero]
      rw [p2, p3a, p3b, p4]
      simp
    rw [pow_succ, hsq, mul_sub, Matrix.mul_smul, ← pow_succ, ← pow_add, hN3, hN4]
    simp
  · have hp4 : 4 ≤ p := by
      have := hp.two_le
      omega
    have hN4 : N ^ 4 = 0 := by
      simpa using comm_nilp_four_eq_zero (rfl : N * N = N * N) hNp hNp (i := 4) (j := 0) (by omega)
    have hN5 : N ^ 5 = 0 := by rw [pow_succ, hN4, zero_mul]
    have hN6 : N ^ 6 = 0 := by rw [pow_succ, hN5, zero_mul]
    have hL4 : (logOdd p N) ^ 4 = 0 := by
      simp only [logOdd, hp3, ↓reduceIte]
      have hsq : (N - (2 : ZMod p)⁻¹ • N ^ 2 + (3 : ZMod p)⁻¹ • N ^ 3) ^ 2 = N ^ 2 - N ^ 3 := by
        have h2inv : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := by
          have : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ (two_ne_zero_zmod hp2)
          linear_combination this
        rw [sq]
        simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have p2 : N * N = N ^ 2 := (sq N).symm
        have p3a : N * N ^ 2 = N ^ 3 := (pow_succ' N 2).symm
        have p3b : N ^ 2 * N = N ^ 3 := (pow_succ N 2).symm
        have p4a : N * N ^ 3 = 0 := by rw [← pow_succ', hN4]
        have p4b : N ^ 2 * N ^ 2 = 0 := by rw [← pow_add, hN4]
        have p4c : N ^ 3 * N = 0 := by rw [← pow_succ, hN4]
        have p5a : N ^ 2 * N ^ 3 = 0 := by rw [← pow_add, hN5]
        have p5b : N ^ 3 * N ^ 2 = 0 := by rw [← pow_add, hN5]
        have p6 : N ^ 3 * N ^ 3 = 0 := by rw [← pow_add, hN6]
        rw [p2, p3a, p3b, p4a, p4b, p4c, p5a, p5b, p6]
        simp only [smul_zero, add_zero, sub_zero]
        rw [sub_sub, ← add_smul, h2inv, one_smul]
      have h4eq : (N - (2 : ZMod p)⁻¹ • N ^ 2 + (3 : ZMod p)⁻¹ • N ^ 3) ^ 4 =
          ((N - (2 : ZMod p)⁻¹ • N ^ 2 + (3 : ZMod p)⁻¹ • N ^ 3) ^ 2) ^ 2 := by
        rw [← pow_mul]
      rw [h4eq, hsq, sq]
      simp only [sub_mul, mul_sub]
      have p4 : N ^ 2 * N ^ 2 = 0 := by rw [← pow_add, hN4]
      have p5a : N ^ 2 * N ^ 3 = 0 := by rw [← pow_add, hN5]
      have p5b : N ^ 3 * N ^ 2 = 0 := by rw [← pow_add, hN5]
      have p6 : N ^ 3 * N ^ 3 = 0 := by rw [← pow_add, hN6]
      rw [p4, p5a, p5b, p6]
      simp
    have hpeq : (logOdd p N) ^ p = (logOdd p N) ^ 4 * (logOdd p N) ^ (p - 4) := by
      rw [← pow_add, Nat.add_sub_of_le hp4]
    rw [hpeq, hL4, zero_mul]

lemma logOdd_comm {M N : Mat p} (hcomm : M * N = N * M) :
    logOdd p M * logOdd p N = logOdd p N * logOdd p M := by
  have hc : Commute M N := hcomm
  have hc12 : M * N ^ 2 = N ^ 2 * M := (hc.pow_right 2).eq
  have hc21 : M ^ 2 * N = N * M ^ 2 := (hc.pow_left 2).eq
  have hc22 : M ^ 2 * N ^ 2 = N ^ 2 * M ^ 2 := ((hc.pow_left 2).pow_right 2).eq
  have hc13 : M * N ^ 3 = N ^ 3 * M := (hc.pow_right 3).eq
  have hc31 : M ^ 3 * N = N * M ^ 3 := (hc.pow_left 3).eq
  have hc23 : M ^ 2 * N ^ 3 = N ^ 3 * M ^ 2 := ((hc.pow_left 2).pow_right 3).eq
  have hc32 : M ^ 3 * N ^ 2 = N ^ 2 * M ^ 3 := ((hc.pow_left 3).pow_right 2).eq
  have hc33 : M ^ 3 * N ^ 3 = N ^ 3 * M ^ 3 := ((hc.pow_left 3).pow_right 3).eq
  simp only [logOdd]
  split_ifs
  · simp only [add_zero, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hcomm, hc12, hc21, hc22]
    abel
  · simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hcomm, hc12, hc21, hc22, hc13, hc31, hc23, hc32, hc33]
    simp only [mul_comm ((2 : ZMod p)⁻¹) ((3 : ZMod p)⁻¹)]
    abel

def expOddUnit (hp2 : p ≠ 2) (X : Mat p) (hXp : X ^ p = 0) : GL4 p where
  val := expOdd p X
  inv := expOdd p (-X)
  val_inv := by
    have hcomm : X * (-X) = (-X) * X := by simp
    have hneg : (-X) ^ p = 0 := by rw [neg_pow, hXp, mul_zero]
    rw [expOdd_mul hp2 hcomm hXp hneg, add_neg_cancel, expOdd_zero]
  inv_val := by
    have hcomm : (-X) * X = X * (-X) := by simp
    have hneg : (-X) ^ p = 0 := by rw [neg_pow, hXp, mul_zero]
    rw [expOdd_mul hp2 hcomm hneg hXp, neg_add_cancel, expOdd_zero]

lemma add_pow_prime_eq_zero_of_comm {U W : Mat p} (hc : U * W = W * U)
    (hUp : U ^ p = 0) (hWp : W ^ p = 0) : (U + W) ^ p = 0 := by
  have h4 : ∀ i j, 4 ≤ i + j → U ^ i * W ^ j = 0 :=
    fun i j hij => comm_nilp_four_eq_zero hc hUp hWp hij
  by_cases hp2 : p = 2
  · subst hp2
    have h20 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    have hsq : (U + W) ^ 2 = U ^ 2 + (2 : ZMod 2) • (U * W) + W ^ 2 := by
      rw [sq, add_mul, mul_add, mul_add, ← hc, ← sq, ← sq, two_smul]; abel
    rw [hsq, hUp, hWp, h20, zero_smul, add_zero, zero_add]
  · by_cases hp3 : p = 3
    · subst hp3
      have h1 : U ^ 2 * W = 0 := comm_cube_zero_sq_mul_eq_zero hc hUp hWp
      have h2 : U * W ^ 2 = 0 := by
        have := comm_cube_zero_sq_mul_eq_zero hc.symm hWp hUp
        have hcm : U * W ^ 2 = W ^ 2 * U := (Commute.pow_right hc 2).eq
        rw [hcm, this]
      have hsq : (U + W) ^ 2 = U ^ 2 + (2 : ZMod 3) • (U * W) + W ^ 2 := by
        rw [sq, add_mul, mul_add, mul_add, ← hc, ← sq, ← sq, two_smul]; abel
      rw [pow_succ, hsq, add_mul, add_mul, mul_add, mul_add, mul_add]
      have hc1 : U * W * U = U ^ 2 * W := by rw [mul_assoc, ← hc, ← mul_assoc, ← sq]
      have hc2 : U * W * W = U * W ^ 2 := by rw [mul_assoc, ← sq]
      have hc3 : W ^ 2 * U = U * W ^ 2 := (Commute.pow_right hc 2).eq.symm
      rw [Matrix.smul_mul, Matrix.smul_mul, hc1, hc2, hc3, ← pow_succ, ← pow_succ,
        hUp, hWp, h1, h2]
      simp
    · have hp4 : 4 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
      have hZ4 : (U + W) ^ 4 = 0 := by
        have hcommZ : Commute U W := hc
        rw [hcommZ.add_pow]
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_range] at hk
        rw [h4 k (4 - k) (by omega), zero_mul]
      have hpeq : (U + W) ^ p = (U + W) ^ 4 * (U + W) ^ (p - 4) := by
        rw [← pow_add, Nat.add_sub_of_le hp4]
      rw [hpeq, hZ4, zero_mul]

lemma expOdd_eq_one_iff {Z : Mat p} (hZp : Z ^ p = 0) :
    expOdd p Z = 1 ↔ Z = 0 := by
  constructor
  · intro hval
    have hZ4 : Z ^ 4 = 0 := by
      simpa using comm_nilp_four_eq_zero (rfl : Z * Z = Z * Z) hZp hZp (i := 4) (j := 0) (by omega)
    have hZ_eq : Z = -((2 : ZMod p)⁻¹ • Z ^ 2 +
        (if p = 3 then 0 else (6 : ZMod p)⁻¹ • Z ^ 3)) := by
      have : 1 + (Z + ((2 : ZMod p)⁻¹ • Z ^ 2 +
          (if p = 3 then 0 else (6 : ZMod p)⁻¹ • Z ^ 3))) = 1 := by
        simpa [expOdd, add_assoc] using hval
      have h0 := add_left_cancel (this.trans (add_zero 1).symm)
      exact eq_neg_of_add_eq_zero_left h0
    have hZ3 : Z ^ 3 = 0 := by
      calc Z ^ 3 = Z * Z ^ 2 := pow_succ' Z 2
        _ = -((2 : ZMod p)⁻¹ • Z ^ 2 +
              (if p = 3 then 0 else (6 : ZMod p)⁻¹ • Z ^ 3)) * Z ^ 2 :=
            congrArg (· * Z ^ 2) hZ_eq
        _ = 0 := by
          rw [neg_mul, add_mul, Matrix.smul_mul, ← pow_add, hZ4, smul_zero, zero_add]
          split_ifs
          · simp
          · rw [Matrix.smul_mul, ← pow_add, pow_succ Z 4, hZ4, zero_mul, smul_zero, neg_zero]
    have hZ2 : Z ^ 2 = 0 := by
      calc Z ^ 2 = Z * Z := sq Z
        _ = -((2 : ZMod p)⁻¹ • Z ^ 2 +
              (if p = 3 then 0 else (6 : ZMod p)⁻¹ • Z ^ 3)) * Z :=
            congrArg (· * Z) hZ_eq
        _ = 0 := by
          rw [hZ3]
          split_ifs <;> simp [← pow_succ, hZ3]
    rw [hZ_eq, hZ2, hZ3]
    split_ifs <;> simp
  · rintro rfl
    exact expOdd_zero

/-- Build an `Action p` for odd prime `p` from two linearly independent commuting nilpotent
matrices `X, Y` with `X^p = Y^p = 0`. -/
def mkActionOdd (hp2 : p ≠ 2) (X Y : Mat p) (hcomm : X * Y = Y * X)
    (hXp : X ^ p = 0) (hYp : Y ^ p = 0)
    (hli : ∀ a b : ZMod p, a • X + b • Y = 0 → a = 0 ∧ b = 0) : Action p :=
  mkAction (expOddUnit hp2 X hXp) (expOddUnit hp2 Y hYp)
    (by
      ext i j
      change (expOdd p X * expOdd p Y) i j = (expOdd p Y * expOdd p X) i j
      rw [expOdd_mul hp2 hcomm hXp hYp, expOdd_mul hp2 hcomm.symm hYp hXp, add_comm])
    (by
      ext i j
      change ((expOdd p X) ^ p) i j = (1 : Mat p) i j
      rw [expOdd_pow_p hp2 hXp])
    (by
      ext i j
      change ((expOdd p Y) ^ p) i j = (1 : Mat p) i j
      rw [expOdd_pow_p hp2 hYp])
    (by
      intro a b hab
      have hval : (expOdd p X) ^ a.val * (expOdd p Y) ^ b.val = 1 :=
        congrArg Units.val hab
      rw [expOdd_pow hp2 hXp, expOdd_pow hp2 hYp, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hval
      have hc : (a • X) * (b • Y) = (b • Y) * (a • X) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hcomm, smul_comm]
      have hap : (a • X) ^ p = 0 := by rw [smul_pow, hXp, smul_zero]
      have hbp : (b • Y) ^ p = 0 := by rw [smul_pow, hYp, smul_zero]
      rw [expOdd_mul hp2 hc hap hbp] at hval
      have hZp : (a • X + b • Y) ^ p = 0 := add_pow_prime_eq_zero_of_comm hc hap hbp
      exact hli a b ((expOdd_eq_one_iff hZp).mp hval))

lemma mkActionOdd_mat_apply (hp2 : p ≠ 2) (X Y : Mat p) (hcomm : X * Y = Y * X)
    (hXp : X ^ p = 0) (hYp : Y ^ p = 0)
    (hli : ∀ a b : ZMod p, a • X + b • Y = 0 → a = 0 ∧ b = 0) (h : H p) :
    (mulAutEquivGL ((mkActionOdd hp2 X Y hcomm hXp hYp hli).val h)).val =
      expOdd p (Multiplicative.toAdd h 0 • X + Multiplicative.toAdd h 1 • Y) := by
  have h1 : mulAutEquivGL ((mkActionOdd hp2 X Y hcomm hXp hYp hli).val h) =
      (expOddUnit hp2 X hXp) ^ (Multiplicative.toAdd h 0).val *
      (expOddUnit hp2 Y hYp) ^ (Multiplicative.toAdd h 1).val := by
    simp [mkActionOdd, mkAction, mkHom]
  rw [h1]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  change (expOdd p X) ^ (Multiplicative.toAdd h 0).val *
    (expOdd p Y) ^ (Multiplicative.toAdd h 1).val = _
  rw [expOdd_pow hp2 hXp, expOdd_pow hp2 hYp, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hc : (Multiplicative.toAdd h 0 • X) * (Multiplicative.toAdd h 1 • Y) =
      (Multiplicative.toAdd h 1 • Y) * (Multiplicative.toAdd h 0 • X) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hcomm, smul_comm]
  exact expOdd_mul hp2 hc (by rw [smul_pow, hXp, smul_zero]) (by rw [smul_pow, hYp, smul_zero])

end Linearization

/-! ### Section 3: Basis Changes, Zero-Product Classification (`C1–C5`), and `p = 2` -/

section Classification

variable {p : ℕ} [Fact p.Prime]

lemma mem_span_pair_iff {M A B : Mat p} :
    M ∈ Submodule.span (ZMod p) ({A, B} : Set (Mat p)) ↔
      ∃ a b : ZMod p, M = a • A + b • B := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩; exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨a, b, rfl⟩

lemma conj_mem_span_of_pair {Q : GL4 p} {X Y X' Y' A B : Mat p}
    (hX : X ∈ Submodule.span (ZMod p) ({X', Y'} : Set (Mat p)))
    (hY : Y ∈ Submodule.span (ZMod p) ({X', Y'} : Set (Mat p)))
    (hX' : Q.inv * X' * Q.val ∈ Submodule.span (ZMod p) ({A, B} : Set (Mat p)))
    (hY' : Q.inv * Y' * Q.val ∈ Submodule.span (ZMod p) ({A, B} : Set (Mat p))) :
    Q.inv * X * Q.val ∈ Submodule.span (ZMod p) ({A, B} : Set (Mat p)) ∧
    Q.inv * Y * Q.val ∈ Submodule.span (ZMod p) ({A, B} : Set (Mat p)) := by
  have hstep : ∀ Z ∈ Submodule.span (ZMod p) ({X', Y'} : Set (Mat p)),
      Q.inv * Z * Q.val ∈ Submodule.span (ZMod p) ({A, B} : Set (Mat p)) := by
    intro Z hZ
    rcases mem_span_pair_iff.mp hZ with ⟨a, b, rfl⟩
    have heq : Q.inv * (a • X' + b • Y') * Q.val =
        a • (Q.inv * X' * Q.val) + b • (Q.inv * Y' * Q.val) := by
      simp [mul_add, add_mul]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a hX') (Submodule.smul_mem _ b hY')
  exact ⟨hstep X hX, hstep Y hY⟩

/-! #### 4×4 Column-Matrix Basis Change -/

def colMat (v : Fin 4 → Vec p) : Mat p :=
  Matrix.of fun i j => v j i

lemma colMat_mulVec_single (v : Fin 4 → Vec p) (j : Fin 4) :
    (colMat v).mulVec (Pi.single j 1) = v j := by
  ext i
  simp [colMat, Matrix.mulVec_single]

lemma colMat_mulVec_vec (v : Fin 4 → Vec p) (c : Vec p) :
    (colMat v).mulVec c = ∑ j : Fin 4, c j • v j := by
  ext i
  simp [colMat, Matrix.mulVec, dotProduct, mul_comm]

noncomputable def colMatUnit {v : Fin 4 → Vec p} (hli : LinearIndependent (ZMod p) v) : GL4 p := by
  let b : Module.Basis (Fin 4) (ZMod p) (Vec p) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let e : Vec p ≃ₗ[ZMod p] Vec p := b.equivFun.symm
  let Q : Mat p := Matrix.of fun i j => e.symm (Pi.single j 1) i
  have he_single : ∀ j : Fin 4, e (Pi.single j 1) = v j := by
    intro j
    have h1 : b.equivFun (v j) = Pi.single j 1 := by
      have hbv : b j = v j := by simp [b]
      rw [← hbv]
      ext k
      simp [Pi.single_apply, eq_comm]
    calc e (Pi.single j 1) = b.equivFun.symm (b.equivFun (v j)) := by rw [h1]
      _ = v j := b.equivFun.symm_apply_apply (v j)
  have hcol_e : ∀ w : Vec p, (colMat v).mulVec w = e w := by
    intro w
    have hw : w = ∑ j : Fin 4, w j • Pi.single j (1 : ZMod p) := by
      ext i; simp [Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum, colMat_mulVec_vec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, he_single]
  have hQ_esymm : ∀ w : Vec p, Q.mulVec w = e.symm w := by
    intro w
    have hw : w = ∑ j : Fin 4, w j • Pi.single j (1 : ZMod p) := by
      ext i; simp [Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum]
    ext i
    simp [Q, Matrix.mulVec, dotProduct, mul_comm]
  exact
    { val := colMat v
      inv := Q
      val_inv := by
        apply Matrix.ext_of_mulVec_single
        intro j
        rw [← Matrix.mulVec_mulVec, hQ_esymm, hcol_e, e.apply_symm_apply, Matrix.one_mulVec]
      inv_val := by
        apply Matrix.ext_of_mulVec_single
        intro j
        rw [← Matrix.mulVec_mulVec, hcol_e, hQ_esymm, e.symm_apply_apply, Matrix.one_mulVec] }

lemma colMatUnit_val {v : Fin 4 → Vec p} (hli : LinearIndependent (ZMod p) v) :
    (colMatUnit hli).val = colMat v := rfl

lemma conj_colMat_eq {v : Fin 4 → Vec p} (hli : LinearIndependent (ZMod p) v) (A M : Mat p)
    (h : ∀ j : Fin 4, A.mulVec (v j) = ∑ i : Fin 4, M i j • v i) :
    (colMatUnit hli).inv * A * (colMatUnit hli).val = M := by
  have hmul : A * (colMatUnit hli).val = (colMatUnit hli).val * M := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, colMatUnit_val, colMat_mulVec_single, h j]
    have hMs : M.mulVec (Pi.single j 1) = fun i => M i j := by
      ext i; simp [Matrix.mulVec_single]
    rw [hMs, colMat_mulVec_vec]
  calc (colMatUnit hli).inv * A * (colMatUnit hli).val
      = (colMatUnit hli).inv * (A * (colMatUnit hli).val) := by rw [mul_assoc]
    _ = (colMatUnit hli).inv * ((colMatUnit hli).val * M) := by rw [hmul]
    _ = ((colMatUnit hli).inv * (colMatUnit hli).val) * M := by rw [← mul_assoc]
    _ = M := by rw [(colMatUnit hli).inv_val, one_mul]

/-! #### 2×2 Block Matrices for `C3–C5` -/

abbrev Vec2 (p : ℕ) := Fin 2 → ZMod p
abbrev Mat2 (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)
abbrev GL2 (p : ℕ) := (Mat2 p)ˣ

def colMat2 (u : Fin 2 → Vec2 p) : Mat2 p :=
  Matrix.of fun i j => u j i

lemma colMat2_mulVec_single (u : Fin 2 → Vec2 p) (j : Fin 2) :
    (colMat2 u).mulVec (Pi.single j 1) = u j := by
  ext i; simp [colMat2, Matrix.mulVec_single]

lemma colMat2_mulVec_vec (u : Fin 2 → Vec2 p) (c : Vec2 p) :
    (colMat2 u).mulVec c = ∑ j : Fin 2, c j • u j := by
  ext i; simp [colMat2, Matrix.mulVec, dotProduct, mul_comm]

noncomputable def colMat2Unit {u : Fin 2 → Vec2 p} (hli : LinearIndependent (ZMod p) u) : GL2 p := by
  let b : Module.Basis (Fin 2) (ZMod p) (Vec2 p) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let e : Vec2 p ≃ₗ[ZMod p] Vec2 p := b.equivFun.symm
  let Q : Mat2 p := Matrix.of fun i j => e.symm (Pi.single j 1) i
  have he_single : ∀ j : Fin 2, e (Pi.single j 1) = u j := by
    intro j
    have h1 : b.equivFun (u j) = Pi.single j 1 := by
      have hbu : b j = u j := by simp [b]
      rw [← hbu]; ext k; simp [Pi.single_apply, eq_comm]
    calc e (Pi.single j 1) = b.equivFun.symm (b.equivFun (u j)) := by rw [h1]
      _ = u j := b.equivFun.symm_apply_apply (u j)
  have hcol_e : ∀ w : Vec2 p, (colMat2 u).mulVec w = e w := by
    intro w
    have hw : w = ∑ j : Fin 2, w j • Pi.single j (1 : ZMod p) := by
      ext i; simp [Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum, colMat2_mulVec_vec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, he_single]
  have hQ_esymm : ∀ w : Vec2 p, Q.mulVec w = e.symm w := by
    intro w
    have hw : w = ∑ j : Fin 2, w j • Pi.single j (1 : ZMod p) := by
      ext i; simp [Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum]
    ext i
    simp [Q, Matrix.mulVec, dotProduct, mul_comm]
  exact
    { val := colMat2 u
      inv := Q
      val_inv := by
        apply Matrix.ext_of_mulVec_single; intro j
        rw [← Matrix.mulVec_mulVec, hQ_esymm, hcol_e, e.apply_symm_apply, Matrix.one_mulVec]
      inv_val := by
        apply Matrix.ext_of_mulVec_single; intro j
        rw [← Matrix.mulVec_mulVec, hcol_e, hQ_esymm, e.symm_apply_apply, Matrix.one_mulVec] }

lemma conj_colMat2_eq {u : Fin 2 → Vec2 p} (hli : LinearIndependent (ZMod p) u) (A M : Mat2 p)
    (h : ∀ j : Fin 2, A.mulVec (u j) = ∑ i : Fin 2, M i j • u i) :
    (colMat2Unit hli).inv * A * (colMat2Unit hli).val = M := by
  have hmul : A * (colMat2Unit hli).val = (colMat2Unit hli).val * M := by
    apply Matrix.ext_of_mulVec_single; intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change A.mulVec ((colMat2 u).mulVec (Pi.single j 1)) = (colMat2 u).mulVec (M.mulVec (Pi.single j 1))
    rw [colMat2_mulVec_single, h j]
    have hMs : M.mulVec (Pi.single j 1) = fun i => M i j := by ext i; simp [Matrix.mulVec_single]
    rw [hMs, colMat2_mulVec_vec]
  calc (colMat2Unit hli).inv * A * (colMat2Unit hli).val
      = (colMat2Unit hli).inv * (A * (colMat2Unit hli).val) := by rw [mul_assoc]
    _ = (colMat2Unit hli).inv * ((colMat2Unit hli).val * M) := by rw [hmul]
    _ = ((colMat2Unit hli).inv * (colMat2Unit hli).val) * M := by rw [← mul_assoc]
    _ = M := by rw [(colMat2Unit hli).inv_val, one_mul]

def mat2UnitOfDet {M : Mat2 p} (hdet : M.det ≠ 0) : GL2 p :=
  let invM : Mat2 p := M.det⁻¹ • !![M 1 1, -M 0 1; -M 1 0, M 0 0]
  { val := M
    inv := invM
    val_inv := by
      rw [Matrix.det_fin_two] at hdet
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [invM, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.one_apply, ↓reduceIte, smul_eq_mul]
        calc M 0 0 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 1 1) +
              M 0 1 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * -M 1 0)
            = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ hdet
      · simp [invM, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]; ring
      · simp [invM, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]; ring
      · simp only [invM, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.one_apply, ↓reduceIte, smul_eq_mul]
        calc M 1 0 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * -M 0 1) +
              M 1 1 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 0 0)
            = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ hdet
    inv_val := by
      rw [Matrix.det_fin_two] at hdet
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [invM, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.one_apply, ↓reduceIte, smul_eq_mul]
        calc (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 1 1 * M 0 0 +
              (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * -M 0 1 * M 1 0
            = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ hdet
      · simp [invM, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]; ring
      · simp [invM, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]; ring
      · simp only [invM, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.one_apply, ↓reduceIte, smul_eq_mul]
        calc (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * -M 1 0 * M 0 1 +
              (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 0 0 * M 1 1
            = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ hdet }

lemma mat2_cayley_hamilton (M : Mat2 p) :
    M ^ 2 - (M 0 0 + M 1 1) • M + M.det • (1 : Mat2 p) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

def blockTR (M : Mat2 p) : Mat p :=
  M 0 0 • E 0 2 + M 0 1 • E 0 3 + M 1 0 • E 1 2 + M 1 1 • E 1 3

lemma blockTR_add (M N : Mat2 p) : blockTR (M + N) = blockTR M + blockTR N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockTR, E_apply]

lemma blockTR_smul (c : ZMod p) (M : Mat2 p) : blockTR (c • M) = c • blockTR M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockTR, E_apply]

def blockDiagMat (R S : Mat2 p) : Mat p :=
  R 0 0 • E 0 0 + R 0 1 • E 0 1 + R 1 0 • E 1 0 + R 1 1 • E 1 1 +
  (S 0 0 • E 2 2 + S 0 1 • E 2 3 + S 1 0 • E 3 2 + S 1 1 • E 3 3)

lemma blockDiagMat_mul (R₁ S₁ R₂ S₂ : Mat2 p) :
    blockDiagMat R₁ S₁ * blockDiagMat R₂ S₂ = blockDiagMat (R₁ * R₂) (S₁ * S₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiagMat, Matrix.mul_apply, E_apply, Fin.sum_univ_four, Fin.sum_univ_two]

lemma blockDiagMat_one : blockDiagMat (1 : Mat2 p) (1 : Mat2 p) = (1 : Mat p) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiagMat, E_apply]

def blockDiag (R S : GL2 p) : GL4 p where
  val := blockDiagMat R.val S.val
  inv := blockDiagMat R.inv S.inv
  val_inv := by rw [blockDiagMat_mul, R.val_inv, S.val_inv, blockDiagMat_one]
  inv_val := by rw [blockDiagMat_mul, R.inv_val, S.inv_val, blockDiagMat_one]

lemma conj_blockDiag_blockTR (R S : GL2 p) (M : Mat2 p) :
    (blockDiag R S).inv * blockTR M * (blockDiag R S).val = blockTR (R.inv * M * S.val) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag, blockDiagMat, blockTR, Matrix.mul_apply, E_apply,
      Fin.sum_univ_four, Fin.sum_univ_two]

lemma blockTR_mulVec (M : Mat2 p) (v : Vec p) :
    (blockTR M).mulVec v = ![M 0 0 * v 2 + M 0 1 * v 3, M 1 0 * v 2 + M 1 1 * v 3, 0, 0] := by
  ext i; fin_cases i <;>
    simp [blockTR, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

/-! #### Canonical Zero-Product Pairs (`C1–C5`) and Classification -/

noncomputable def canonZeroPair (p : ℕ) [Fact p.Prime] : Fin 5 → Mat p × Mat p
  | ⟨0, _⟩ => (E 0 2, E 0 3)
  | ⟨1, _⟩ => (E 0 3, E 1 3)
  | ⟨2, _⟩ => (E 0 2, E 1 3)
  | ⟨3, _⟩ => (E 0 2 + E 1 3, E 0 3)
  | ⟨4, _⟩ =>
      if h : p = 2 then (E 0 2 + E 1 3, E 0 3 + E 1 2 + E 1 3)
      else (E 0 2 + E 1 3, nonSq p h • E 0 3 + E 1 2)

/-- Helper: classify a 2×2 matrix `M` not in `K·I₂` up to similarity and affine shift `a•M + b•1`. -/
lemma classify_mat2_nonscalar {M : Mat2 p} (hns : ∀ a b : ZMod p, a • (1 : Mat2 p) + b • M = 0 → a = 0 ∧ b = 0) :
    ∃ (i : Fin 3) (Q : GL2 p),
      let target : Mat2 p × Mat2 p :=
        match i with
        | ⟨0, _⟩ => (!![1, 0; 0, 0], !![0, 0; 0, 1])
        | ⟨1, _⟩ => (1, !![0, 1; 0, 0])
        | ⟨2, _⟩ =>
            if h : p = 2 then (1, !![0, 1; 1, 1])
            else (1, !![0, nonSq p h; 1, 0])
      (Q.inv * (1 : Mat2 p) * Q.val) ∈ Submodule.span (ZMod p) ({target.1, target.2} : Set (Mat2 p)) ∧
      (Q.inv * M * Q.val) ∈ Submodule.span (ZMod p) ({target.1, target.2} : Set (Mat2 p)) := by
  have hM_not_scalar : ∀ c : ZMod p, M ≠ c • (1 : Mat2 p) := by
    intro c hc
    have h0 : (-c) • (1 : Mat2 p) + (1 : ZMod p) • M = 0 := by rw [hc]; simp
    exact one_ne_zero (hns (-c) 1 h0).2
  -- Split on whether char poly t^2 - tr(M)*t + det(M) has a root in ZMod p
  let trM : ZMod p := M 0 0 + M 1 1
  by_cases hroot : ∃ l : ZMod p, l ^ 2 - trM * l + M.det = 0
  · rcases hroot with ⟨l₁, hl₁⟩
    let l₂ : ZMod p := trM - l₁
    have hl₂_mul : l₁ * l₂ = M.det := by
      have : l₁ * (trM - l₁) = M.det := by linear_combination -hl₁
      exact this
    have hl₂_root : l₂ ^ 2 - trM * l₂ + M.det = 0 := by
      rw [← hl₂_mul]; dsimp [l₂]; ring
    by_cases hne : l₁ ≠ l₂
    · -- Case C3: Two distinct eigenvalues l₁ ≠ l₂
      have heig : ∀ l : ZMod p, l ^ 2 - trM * l + M.det = 0 →
          ∃ v : Vec2 p, v ≠ 0 ∧ M.mulVec v = l • v := by
        intro l hl
        let N := M - l • (1 : Mat2 p)
        have hdetN : N.det = 0 := by
          simp only [N, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
            sub_zero]
          have : (M 0 0 - l) * (M 1 1 - l) - M 0 1 * M 1 0 = l ^ 2 - trM * l + M.det := by
            simp [trM, Matrix.det_fin_two]; ring
          rw [this, hl]
        by_cases hrow0 : N 0 0 = 0 ∧ N 0 1 = 0
        · by_cases hrow1 : N 1 0 = 0 ∧ N 1 1 = 0
          · -- N = 0 impossible since M ≠ l • 1
            exfalso; apply hM_not_scalar l
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [N, sub_eq_zero] at hrow0 hrow1 ⊢ <;> tauto
          · refine ⟨![-N 1 1, N 1 0], ?_, ?_⟩
            · intro hv
              apply hrow1
              have h0 := congrFun hv 0
              have h1 := congrFun hv 1
              simp at h0 h1
              exact ⟨h1, h0⟩
            · have hNv : N.mulVec ![-N 1 1, N 1 0] = 0 := by
                ext i; fin_cases i
                · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2]
                · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
              have hsub : M.mulVec ![-N 1 1, N 1 0] - l • ![-N 1 1, N 1 0] = 0 := by
                simpa [N, Matrix.sub_mulVec, Matrix.smul_mulVec] using hNv
              exact sub_eq_zero.mp hsub
        · refine ⟨![-N 0 1, N 0 0], ?_, ?_⟩
          · intro hv
            apply hrow0
            have h0 := congrFun hv 0
            have h1 := congrFun hv 1
            simp at h0 h1
            exact ⟨h1, h0⟩
          · have hNv : N.mulVec ![-N 0 1, N 0 0] = 0 := by
              ext i; fin_cases i
              · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
              · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
                simp only [Matrix.det_fin_two] at hdetN
                linear_combination hdetN
            have hsub : M.mulVec ![-N 0 1, N 0 0] - l • ![-N 0 1, N 0 0] = 0 := by
              simpa [N, Matrix.sub_mulVec, Matrix.smul_mulVec] using hNv
            exact sub_eq_zero.mp hsub
      rcases heig l₁ hl₁ with ⟨u₀, hu₀_ne, hu₀⟩
      rcases heig l₂ hl₂_root with ⟨u₁, hu₁_ne, hu₁⟩
      let us : Fin 2 → Vec2 p := ![u₀, u₁]
      have hli : LinearIndependent (ZMod p) us := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : c 0 • u₀ + c 1 • u₁ = 0 := by simpa [us, Fin.sum_univ_two] using hc
        have hMsum := congrArg M.mulVec hsum
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu₀, hu₁, Matrix.mulVec_zero] at hMsum
        have hsub : (c 1 * (l₂ - l₁)) • u₁ = 0 := by
          have : c 0 • (l₁ • u₀) + c 1 • (l₂ • u₁) - l₁ • (c 0 • u₀ + c 1 • u₁) = 0 := by
            rw [hMsum, hsum, smul_zero, sub_zero]
          have h2 : c 0 • (l₁ • u₀) + c 1 • (l₂ • u₁) - l₁ • (c 0 • u₀ + c 1 • u₁) =
              (c 1 * (l₂ - l₁)) • u₁ := by
            ext k; simp; ring
          rw [← h2]; exact this
        have hc1 : c 1 = 0 := by
          rcases smul_eq_zero.mp hsub with h | h
          · exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne.symm)
          · exact absurd h hu₁_ne
        rw [hc1, zero_smul, add_zero] at hsum
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hu₀_ne
        intro i; fin_cases i <;> assumption
      let Q : GL2 p := colMat2Unit hli
      have hQM : Q.inv * M * Q.val = !![l₁, 0; 0, l₂] := by
        apply conj_colMat2_eq hli
        intro j; fin_cases j
        · simp [us, Fin.sum_univ_two, hu₀]
        · simp [us, Fin.sum_univ_two, hu₁]
      refine ⟨⟨0, by decide⟩, Q, ?_, ?_⟩
      · have h1 : Q.inv * (1 : Mat2 p) * Q.val = 1 := by simp
        rw [h1, Submodule.mem_span_pair]
        refine ⟨1, 1, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp
      · rw [hQM, Submodule.mem_span_pair]
        refine ⟨l₁, l₂, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp
    · -- Case C4: Repeated root l₁ = l₂, so N = M - l₁ • 1 satisfies N^2 = 0, N ≠ 0
      push Not at hne
      let N : Mat2 p := M - l₁ • (1 : Mat2 p)
      have htrN : N 0 0 + N 1 1 = 0 := by
        have : trM = l₁ + l₁ := by dsimp [l₂] at hne; linear_combination -hne
        simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
          smul_eq_mul, mul_one]
        dsimp [trM] at this
        linear_combination this
      have hdetN : N.det = 0 := by
        simp only [N, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
          sub_zero]
        have : (M 0 0 - l₁) * (M 1 1 - l₁) - M 0 1 * M 1 0 = l₁ ^ 2 - trM * l₁ + M.det := by
          simp [trM, Matrix.det_fin_two]; ring
        rw [this, hl₁]
      have hN2 : N ^ 2 = 0 := by
        have hch := mat2_cayley_hamilton N
        rw [htrN, hdetN, zero_smul, zero_smul, sub_zero, add_zero] at hch
        exact hch
      have hN_ne : N ≠ 0 := fun h => hM_not_scalar l₁ (sub_eq_zero.mp h)
      have hex : ∃ u₁ : Vec2 p, N.mulVec u₁ ≠ 0 := by
        by_contra hall; push Not at hall
        apply hN_ne; apply Matrix.ext_of_mulVec_single; intro j
        rw [Matrix.zero_mulVec]; exact hall _
      rcases hex with ⟨u₁, hu₁⟩
      let u₀ : Vec2 p := N.mulVec u₁
      have hNu₀ : N.mulVec u₀ = 0 := by
        dsimp [u₀]; rw [Matrix.mulVec_mulVec, ← sq, hN2, Matrix.zero_mulVec]
      let us : Fin 2 → Vec2 p := ![u₀, u₁]
      have hli : LinearIndependent (ZMod p) us := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : c 0 • u₀ + c 1 • u₁ = 0 := by simpa [us, Fin.sum_univ_two] using hc
        have hNsum := congrArg N.mulVec hsum
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNu₀, smul_zero, zero_add,
          Matrix.mulVec_zero] at hNsum
        have hc1 : c 1 = 0 := (smul_eq_zero.mp hNsum).resolve_right hu₁
        rw [hc1, zero_smul, add_zero] at hsum
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hu₁
        intro i; fin_cases i <;> assumption
      let Q : GL2 p := colMat2Unit hli
      have hQN : Q.inv * N * Q.val = !![0, 1; 0, 0] := by
        apply conj_colMat2_eq hli
        intro j; fin_cases j
        · simp [us, Fin.sum_univ_two, hNu₀]
        · simp [us, Fin.sum_univ_two, u₀]
      have hQM : Q.inv * M * Q.val = l₁ • (1 : Mat2 p) + !![0, 1; 0, 0] := by
        have hM_eq : M = l₁ • (1 : Mat2 p) + N := by simp [N]
        rw [hM_eq, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, Q.inv_val, hQN]
      refine ⟨⟨1, by decide⟩, Q, ?_, ?_⟩
      · have h1 : Q.inv * (1 : Mat2 p) * Q.val = 1 := by simp
        rw [h1, Submodule.mem_span_pair]
        exact ⟨1, 0, by simp⟩
      · rw [hQM, Submodule.mem_span_pair]
        exact ⟨l₁, 1, by simp⟩
  · -- Case C5: Characteristic polynomial has NO root in ZMod p
    push Not at hroot
    have hno_eig : ∀ (l : ZMod p) (v : Vec2 p), v ≠ 0 → M.mulVec v ≠ l • v := by
      intro l v hv hMv
      -- If M v = l v, then (M - l I) v = 0, so det(M - l I) = 0, contradicting hroot l
      have hdet0 : (M - l • (1 : Mat2 p)).det = 0 := by
        by_contra hd
        let U := mat2UnitOfDet hd
        have h0 : U.val.mulVec v = 0 := by
          change (M - l • (1 : Mat2 p)).mulVec v = 0
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv, sub_self]
        have hv0 : v = 0 := by
          calc v = (U.inv * U.val).mulVec v := by rw [U.inv_val, Matrix.one_mulVec]
            _ = U.inv.mulVec (U.val.mulVec v) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [h0, Matrix.mulVec_zero]
        exact hv hv0
      apply hroot l
      have heq : (M - l • (1 : Mat2 p)).det = l ^ 2 - trM * l + M.det := by
        simp [trM, Matrix.det_fin_two]; ring
      rw [← heq, hdet0]
    by_cases hp2 : p = 2
    · subst hp2
      -- Over ZMod 2, the only quadratic with no roots in {0, 1} is t^2 + t + 1
      have htr1 : trM = 1 := by
        have h0 := hroot 0
        have h1 := hroot 1
        rcases zmod2_eq_zero_or_one trM with ht | ht <;>
          rcases zmod2_eq_zero_or_one M.det with hd | hd
        · simp [ht, hd] at h0
        · rw [ht, hd] at h1
          have h11 : (1 : ZMod 2) ^ 2 - 0 * 1 + 1 = 0 := by
            have h20 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
            calc (1 : ZMod 2) ^ 2 - 0 * 1 + 1 = 2 := by ring
              _ = 0 := h20
          exact absurd h11 h1
        · simp [ht, hd] at h0
        · exact ht
      have hdet1 : M.det = 1 := by
        have h0 := hroot 0
        rcases zmod2_eq_zero_or_one M.det with hd | hd
        · simp [hd] at h0
        · exact hd
      have hM2 : M ^ 2 = M + (1 : Mat2 2) := by
        have hch := mat2_cayley_hamilton M
        change M ^ 2 - trM • M + M.det • (1 : Mat2 2) = 0 at hch
        rw [htr1, hdet1, one_smul, one_smul] at hch
        have hneg : -(1 : Mat2 2) = 1 := by ext i j; simp
        have h1 : M ^ 2 - M = -(1 : Mat2 2) := eq_neg_of_add_eq_zero_left hch
        have h2 : M ^ 2 = M + -(1 : Mat2 2) := eq_add_of_sub_eq' h1
        rw [h2, hneg]
      let u₀ : Vec2 2 := ![1, 0]
      have hu₀ : u₀ ≠ 0 := by intro h; have := congrFun h 0; simp [u₀] at this
      let u₁ : Vec2 2 := M.mulVec u₀
      let us : Fin 2 → Vec2 2 := ![u₀, u₁]
      have hli : LinearIndependent (ZMod 2) us := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : c 0 • u₀ + c 1 • u₁ = 0 := by simpa [us, Fin.sum_univ_two] using hc
        have hc1 : c 1 = 0 := by
          by_contra hc1
          have hMv : M.mulVec u₀ = (-(c 1)⁻¹ * c 0) • u₀ := by
            have h1 : c 1 • u₁ = -(c 0 • u₀) := eq_neg_of_add_eq_zero_right hsum
            have h2 := congrArg ((c 1)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_neg, smul_smul, ← neg_smul] at h2
            simpa [u₁, neg_mul] using h2
          exact hno_eig (-(c 1)⁻¹ * c 0) u₀ hu₀ hMv
        rw [hc1, zero_smul, add_zero] at hsum
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hu₀
        intro i; fin_cases i <;> assumption
      let Q : GL2 2 := colMat2Unit hli
      have hQM : Q.inv * M * Q.val = !![0, 1; 1, 1] := by
        apply conj_colMat2_eq hli
        intro j; fin_cases j
        · simp [us, Fin.sum_univ_two, u₁]
        · simp only [us, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.of_apply]
          dsimp [u₁]
          rw [Matrix.mulVec_mulVec, ← sq, hM2, Matrix.add_mulVec, Matrix.one_mulVec,
            one_smul, one_smul, add_comm]
      refine ⟨⟨2, by decide⟩, Q, ?_, ?_⟩
      · simp only [↓reduceDIte]
        have h1 : Q.inv * (1 : Mat2 2) * Q.val = 1 := by simp
        rw [h1, Submodule.mem_span_pair]
        exact ⟨1, 0, by simp⟩
      · simp only [↓reduceDIte]
        rw [hQM, Submodule.mem_span_pair]
        exact ⟨0, 1, by simp⟩
    · -- Odd p: complete the square M' = M - (2⁻¹ * trM) • 1
      have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
      let shift : ZMod p := (2 : ZMod p)⁻¹ * trM
      let M' : Mat2 p := M - shift • (1 : Mat2 p)
      have htrM' : M' 0 0 + M' 1 1 = 0 := by
        simp only [M', Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
          smul_eq_mul, mul_one]
        dsimp [shift, trM]
        field_simp
        ring
      let c : ZMod p := -M'.det
      have hc_ns : ∀ x : ZMod p, x ^ 2 ≠ c := by
        intro x hx
        apply hroot (x + shift)
        have hdet_eq : M'.det = shift ^ 2 - trM * shift + M.det := by
          simp only [M', Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
            sub_zero]
          dsimp [trM]; ring
        have h2s : 2 * shift = trM := by dsimp [shift]; field_simp
        have hpoly : (x + shift) ^ 2 - trM * (x + shift) + M.det = x ^ 2 + M'.det := by
          rw [hdet_eq, ← h2s]; ring
        rw [hpoly, hx]; simp [c]
      have hc0 : c ≠ 0 := by
        intro h0; exact hc_ns 0 (by simp [h0])
      rcases nonsquare_div_isSquare hp2 hc0 hc_ns with ⟨s, hs0, hcs⟩
      let M'' : Mat2 p := s⁻¹ • M'
      have hM''2 : M'' ^ 2 = nonSq p hp2 • (1 : Mat2 p) := by
        have hM'2 : M' ^ 2 = c • (1 : Mat2 p) := by
          have hch := mat2_cayley_hamilton M'
          rw [htrM', zero_smul, sub_zero] at hch
          have : M' ^ 2 = -(M'.det • (1 : Mat2 p)) := eq_neg_of_add_eq_zero_left hch
          simpa [c, neg_smul] using this
        calc M'' ^ 2 = (s⁻¹ ^ 2) • M' ^ 2 := by rw [smul_pow]
          _ = (s⁻¹ ^ 2 * c) • (1 : Mat2 p) := by rw [hM'2, smul_smul]
          _ = nonSq p hp2 • (1 : Mat2 p) := by
            congr 1; rw [hcs]; field_simp
      let u₀ : Vec2 p := ![1, 0]
      have hu₀ : u₀ ≠ 0 := by intro h; have := congrFun h 0; simp [u₀] at this
      let u₁ : Vec2 p := M''.mulVec u₀
      let us : Fin 2 → Vec2 p := ![u₀, u₁]
      have hli : LinearIndependent (ZMod p) us := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have hsum : a 0 • u₀ + a 1 • u₁ = 0 := by simpa [us, Fin.sum_univ_two] using ha
        have ha1 : a 1 = 0 := by
          by_contra ha1
          have hM''v : M''.mulVec u₀ = (-(a 1)⁻¹ * a 0) • u₀ := by
            have h1 : a 1 • u₁ = -(a 0 • u₀) := eq_neg_of_add_eq_zero_right hsum
            have h2 := congrArg ((a 1)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ ha1, one_smul, smul_neg, smul_smul, ← neg_smul] at h2
            simpa [u₁, neg_mul] using h2
          have hsqv := congrArg M''.mulVec hM''v
          rw [Matrix.mulVec_mulVec, ← sq, hM''2, Matrix.smul_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_smul, hM''v, smul_smul, ← sq] at hsqv
          have hneq : (-(a 1)⁻¹ * a 0) ^ 2 = nonSq p hp2 := by
            have h0 := congrFun hsqv 0
            simpa [u₀] using h0.symm
          exact nonSq_not_sq hp2 _ hneq
        rw [ha1, zero_smul, add_zero] at hsum
        have ha0 : a 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hu₀
        intro i; fin_cases i <;> assumption
      let Q : GL2 p := colMat2Unit hli
      have hQM'' : Q.inv * M'' * Q.val = !![0, nonSq p hp2; 1, 0] := by
        apply conj_colMat2_eq hli
        intro j; fin_cases j
        · simp [us, Fin.sum_univ_two, u₁]
        · simp only [us, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.of_apply]
          dsimp [u₁]
          rw [Matrix.mulVec_mulVec, ← sq, hM''2, Matrix.smul_mulVec, Matrix.one_mulVec,
            zero_smul, add_zero]
      have hQM : Q.inv * M * Q.val = shift • (1 : Mat2 p) + s • !![0, nonSq p hp2; 1, 0] := by
        have hM_eq : M = shift • (1 : Mat2 p) + s • M'' := by
          dsimp [M'', M']; rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]; abel
        rw [hM_eq, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, mul_one, Q.inv_val, hQM'']
      refine ⟨⟨2, by decide⟩, Q, ?_, ?_⟩
      · simp only [hp2, ↓reduceDIte]
        have h1 : Q.inv * (1 : Mat2 p) * Q.val = 1 := by simp
        rw [h1, Submodule.mem_span_pair]
        exact ⟨1, 0, by simp⟩
      · simp only [hp2, ↓reduceDIte]
        rw [hQM, Submodule.mem_span_pair]
        exact ⟨shift, s, rfl⟩

/-- Pure 2×2 pencil lemma: if `MX, MY : Mat2 p` are nonzero, have trivial common kernel, and
their combined image is not contained in a 1-dimensional line, then one of `MX, MY, MX + MY` is invertible. -/
lemma exists_det_ne_zero_of_pencil {MX MY : Mat2 p}
    (hMX_ne : MX ≠ 0)
    (hker : ∀ w : Vec2 p, MX.mulVec w = 0 → MY.mulVec w = 0 → w = 0)
    (him : ∀ v : Vec2 p, v ≠ 0 →
      ∃ w : Vec2 p, MX.mulVec w 0 * v 1 - MX.mulVec w 1 * v 0 ≠ 0 ∨
        MY.mulVec w 0 * v 1 - MY.mulVec w 1 * v 0 ≠ 0) :
    ∃ a₁ b₁ : ZMod p, (a₁ • MX + b₁ • MY).det ≠ 0 := by
  by_contra hall; push Not at hall
  have hdX : MX.det = 0 := by simpa using hall 1 0
  have hdY : MY.det = 0 := by simpa using hall 0 1
  have hdXY : (MX + MY).det = 0 := by simpa using hall 1 1
  have hex_wX : ∃ wX : Vec2 p, wX ≠ 0 ∧ MX.mulVec wX = 0 := by
    by_cases hr0 : MX 0 0 = 0 ∧ MX 0 1 = 0
    · refine ⟨![-MX 1 1, MX 1 0], ?_, ?_⟩
      · intro h; apply hMX_ne; ext i j; fin_cases i <;> fin_cases j
        · exact hr0.1
        · exact hr0.2
        · simpa using congrFun h 1
        · simpa using congrFun h 0
      · ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hr0.1, hr0.2]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · refine ⟨![-MX 0 1, MX 0 0], ?_, ?_⟩
      · intro h; apply hr0
        exact ⟨by simpa using congrFun h 1, by simpa using congrFun h 0⟩
      · ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          simp only [Matrix.det_fin_two] at hdX
          linear_combination hdX
  rcases hex_wX with ⟨wX, hwX_ne, hMX_wX⟩
  have hMY_wX_ne : MY.mulVec wX ≠ 0 := fun h => hwX_ne (hker wX hMX_wX h)
  have hex_wX' : ∃ wX' : Vec2 p, wX 0 * wX' 1 - wX 1 * wX' 0 ≠ 0 := by
    by_cases h0 : wX 0 ≠ 0
    · exact ⟨![0, 1], by simp [h0]⟩
    · push Not at h0
      have h1 : wX 1 ≠ 0 := by
        intro h1; apply hwX_ne; ext i; fin_cases i <;> assumption
      exact ⟨![1, 0], by simp [h0, h1]⟩
  rcases hex_wX' with ⟨wX', hwX'_det⟩
  let u := MX.mulVec wX'
  let v := MY.mulVec wX
  let P : Mat2 p := colMat2 ![wX, wX']
  have hdetP : P.det ≠ 0 := by
    intro h; apply hwX'_det
    simp only [P, colMat2, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    linear_combination h
  have hdetMP : ((MX + MY) * P).det = 0 := by rw [Matrix.det_mul, hdXY, zero_mul]
  have hdetYP : (MY * P).det = 0 := by rw [Matrix.det_mul, hdY, zero_mul]
  have hYP_col0 : ∀ i, (MY * P) i 0 = v i := fun i => by
    fin_cases i <;> simp [v, P, colMat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hYP_col1 : ∀ i, (MY * P) i 1 = (MY.mulVec wX') i := fun i => by
    fin_cases i <;> simp [P, colMat2, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hMP_col0 : ∀ i, ((MX + MY) * P) i 0 = v i := fun i => by
    have h0 : (MX.mulVec wX) i = 0 := congrFun hMX_wX i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    simp only [v, P, colMat2, Matrix.mul_apply, Matrix.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero]
    linear_combination h0
  have hMP_col1 : ∀ i, ((MX + MY) * P) i 1 = u i + (MY * P) i 1 := fun i => by
    simp only [u, P, colMat2, Matrix.mul_apply, Matrix.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hMY_col : u 0 * v 1 - u 1 * v 0 = 0 := by
    simp only [Matrix.det_fin_two] at hdetMP hdetYP
    rw [hMP_col0 0, hMP_col0 1, hMP_col1 0, hMP_col1 1] at hdetMP
    rw [hYP_col0 0, hYP_col0 1] at hdetYP
    linear_combination -hdetMP + hdetYP
  have hMYwX' : (MY.mulVec wX') 0 * v 1 - (MY.mulVec wX') 1 * v 0 = 0 := by
    simp only [Matrix.det_fin_two] at hdetYP
    rw [hYP_col0 0, hYP_col0 1, hYP_col1 0, hYP_col1 1] at hdetYP
    linear_combination -hdetYP
  rcases him v hMY_wX_ne with ⟨w, hw⟩
  let PU := mat2UnitOfDet hdetP
  let c := PU.inv.mulVec w
  have hw_eq : w = c 0 • wX + c 1 • wX' := by
    have h1 : w = P.mulVec c := by
      dsimp [c]; rw [Matrix.mulVec_mulVec]; change w = (PU.val * PU.inv).mulVec w
      rw [PU.val_inv, Matrix.one_mulVec]
    rw [h1, colMat2_mulVec_vec, Fin.sum_univ_two]; rfl
  rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMX_wX,
    smul_zero, zero_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hw
  rcases hw with h1 | h2
  · apply h1
    simp only [Pi.smul_apply, smul_eq_mul]
    change c 1 * u 0 * v 1 - c 1 * u 1 * v 0 = 0
    linear_combination c 1 * hMY_col
  · apply h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (c 0 * v 0 + c 1 * (MY.mulVec wX') 0) * v 1 - (c 0 * v 1 + c 1 * (MY.mulVec wX') 1) * v 0 = 0
    linear_combination c 1 * hMYwX'

/-- Second half of `classify_zero_prod_dim2` factored with opaque `MX, MY : Mat2 p` so `simp`
never unfolds `finBasisOfFinrankEq`. -/
lemma classify_zero_prod_of_blockTR {X Y : Mat p} (Q₀ : GL4 p) (MX MY : Mat2 p)
    (hQX : Q₀.inv * X * Q₀.val = blockTR MX)
    (hQY : Q₀.inv * Y * Q₀.val = blockTR MY)
    (hM_li : ∀ a b : ZMod p, a • MX + b • MY = 0 → a = 0 ∧ b = 0)
    (hex_inv : ∃ a₁ b₁ : ZMod p, (a₁ • MX + b₁ • MY).det ≠ 0) :
    ∃ (i : Fin 5) (Q : GL4 p),
      Q.inv * X * Q.val ∈ Submodule.span (ZMod p) ({(canonZeroPair p i).1, (canonZeroPair p i).2} : Set (Mat p)) ∧
      Q.inv * Y * Q.val ∈ Submodule.span (ZMod p) ({(canonZeroPair p i).1, (canonZeroPair p i).2} : Set (Mat p)) := by
  rcases hex_inv with ⟨a₁, b₁, hdet₁⟩
  let M₁ : Mat2 p := a₁ • MX + b₁ • MY
  let U₁ : GL2 p := mat2UnitOfDet hdet₁
  have hM₁_ne : M₁ ≠ 0 := fun h => hdet₁ (by change M₁.det = 0; rw [h, Matrix.det_zero])
  have hab₁_ne : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
    by_contra h0; push Not at h0; apply hM₁_ne; simp [M₁, h0.1, h0.2]
  let M₂ : Mat2 p := if a₁ = 0 then MX else MY
  have hspan_eq : MX ∈ Submodule.span (ZMod p) ({M₁, M₂} : Set (Mat2 p)) ∧
      MY ∈ Submodule.span (ZMod p) ({M₁, M₂} : Set (Mat2 p)) := by
    by_cases ha₁ : a₁ = 0
    · have hb₁ : b₁ ≠ 0 := hab₁_ne.resolve_left (by simp [ha₁])
      have hM₁_eq : M₁ = b₁ • MY := by simp [M₁, ha₁]
      refine ⟨?_, ?_⟩
      · rw [Submodule.mem_span_pair]; exact ⟨0, 1, by simp [M₂, ha₁]⟩
      · rw [Submodule.mem_span_pair]; refine ⟨b₁⁻¹, 0, ?_⟩
        rw [hM₁_eq, smul_smul, inv_mul_cancel₀ hb₁, one_smul, zero_smul, add_zero]
    · refine ⟨?_, ?_⟩
      · rw [Submodule.mem_span_pair]; refine ⟨a₁⁻¹, -(a₁⁻¹ * b₁), ?_⟩
        dsimp [M₁, M₂]; rw [if_neg ha₁, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha₁, one_smul]
        rw [neg_smul]; abel
      · rw [Submodule.mem_span_pair]; exact ⟨0, 1, by simp [M₂, ha₁]⟩
  have hM₁₂_li : ∀ c d : ZMod p, c • M₁ + d • M₂ = 0 → c = 0 ∧ d = 0 := by
    intro c d hcd
    by_cases ha₁ : a₁ = 0
    · have hb₁ : b₁ ≠ 0 := hab₁_ne.resolve_left (by simp [ha₁])
      have h : d • MX + (c * b₁) • MY = 0 := by
        dsimp [M₁, M₂] at hcd; rw [ha₁, if_pos rfl] at hcd
        simpa [smul_smul, add_comm] using hcd
      obtain ⟨hd, hcb⟩ := hM_li d (c * b₁) h
      exact ⟨(mul_eq_zero.mp hcb).resolve_right hb₁, hd⟩
    · have h : (c * a₁) • MX + (c * b₁ + d) • MY = 0 := by
        dsimp [M₁, M₂] at hcd; rw [if_neg ha₁] at hcd
        rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul] at hcd
        exact hcd
      obtain ⟨hca, hcbd⟩ := hM_li (c * a₁) (c * b₁ + d) h
      have hc : c = 0 := (mul_eq_zero.mp hca).resolve_right ha₁
      rw [hc, zero_mul, zero_add] at hcbd
      exact ⟨hc, hcbd⟩
  let M : Mat2 p := M₂ * U₁.inv
  have hM_ns : ∀ c d : ZMod p, c • (1 : Mat2 p) + d • M = 0 → c = 0 ∧ d = 0 := by
    intro c d hcd
    apply hM₁₂_li c d
    have hmul := congrArg (· * U₁.val) hcd
    simp only [add_mul, Matrix.smul_mul, one_mul, zero_mul] at hmul
    have hM_mul : M * U₁.val = M₂ := by
      change M₂ * U₁.inv * U₁.val = M₂; rw [mul_assoc, U₁.inv_val, mul_one]
    rw [hM_mul] at hmul
    exact hmul
  rcases classify_mat2_nonscalar hM_ns with ⟨i3, Q2, hQ2_1, hQ2_M⟩
  let Q : GL4 p := Q₀ * blockDiag Q2 (U₁⁻¹ * Q2)
  have hconj_block : ∀ A : Mat2 p,
      (blockDiag Q2 (U₁⁻¹ * Q2)).inv * blockTR A * (blockDiag Q2 (U₁⁻¹ * Q2)).val =
        blockTR (Q2.inv * (A * U₁.inv) * Q2.val) := by
    intro A; rw [conj_blockDiag_blockTR]; congr 1; simp [mul_assoc]
  have hconj_M₁ : (blockDiag Q2 (U₁⁻¹ * Q2)).inv * blockTR M₁ * (blockDiag Q2 (U₁⁻¹ * Q2)).val =
      blockTR (Q2.inv * (1 : Mat2 p) * Q2.val) := by
    rw [hconj_block]; have : M₁ * U₁.inv = 1 := U₁.val_inv; rw [this]
  have hconj_M₂ : (blockDiag Q2 (U₁⁻¹ * Q2)).inv * blockTR M₂ * (blockDiag Q2 (U₁⁻¹ * Q2)).val =
      blockTR (Q2.inv * M * Q2.val) := hconj_block M₂
  let i5 : Fin 5 := ⟨i3.val + 2, by omega⟩
  let pair : Mat2 p × Mat2 p :=
    match i3 with
    | ⟨0, _⟩ => (!![1, 0; 0, 0], !![0, 0; 0, 1])
    | ⟨1, _⟩ => (1, !![0, 1; 0, 0])
    | ⟨2, _⟩ => if h : p = 2 then (1, !![0, 1; 1, 1]) else (1, !![0, nonSq p h; 1, 0])
  have htarget_eq : ∀ N : Mat2 p,
      N ∈ Submodule.span (ZMod p) ({pair.1, pair.2} : Set (Mat2 p)) →
      blockTR N ∈ Submodule.span (ZMod p) ({(canonZeroPair p i5).1, (canonZeroPair p i5).2} : Set (Mat p)) := by
    intro N hN
    rw [Submodule.mem_span_pair] at hN
    rcases hN with ⟨c, d, rfl⟩
    rw [blockTR_add, blockTR_smul, blockTR_smul, mem_span_pair_iff]
    refine ⟨c, d, ?_⟩
    fin_cases i3
    · have hb1 : blockTR (!![1, 0; 0, 0] : Mat2 p) = E 0 2 := by
        ext r s; fin_cases r <;> fin_cases s <;> simp [blockTR, E_apply]
      have hb2 : blockTR (!![0, 0; 0, 1] : Mat2 p) = E 1 3 := by
        ext r s; fin_cases r <;> fin_cases s <;> simp [blockTR, E_apply]
      simp [pair, i5, canonZeroPair, hb1, hb2]
    · have hb1 : blockTR (1 : Mat2 p) = E 0 2 + E 1 3 := by
        ext r s; fin_cases r <;> fin_cases s <;> simp [blockTR, E_apply]
      have hb2 : blockTR (!![0, 1; 0, 0] : Mat2 p) = E 0 3 := by
        ext r s; fin_cases r <;> fin_cases s <;> simp [blockTR, E_apply]
      simp [pair, i5, canonZeroPair, hb1, hb2]
    · by_cases hp2 : p = 2
      · subst hp2
        have hb1 : blockTR (1 : Mat2 2) = E 0 2 + E 1 3 := by
          ext r s; fin_cases r <;> fin_cases s <;> simp [blockTR, E_apply]
        have hb2 : blockTR (!![0, 1; 1, 1] : Mat2 2) = E 0 3 + E 1 2 + E 1 3 := by
          ext r s; fin_cases r <;> fin_cases s <;> simp [blockTR, E_apply]
        simp [pair, i5, canonZeroPair, hb1, hb2]
      · have hb1 : blockTR (1 : Mat2 p) = E 0 2 + E 1 3 := by
          ext r s; fin_cases r <;> fin_cases s <;> simp [blockTR, E_apply]
        have hb2 : blockTR (!![0, nonSq p hp2; 1, 0] : Mat2 p) = nonSq p hp2 • E 0 3 + E 1 2 := by
          ext r s; fin_cases r <;> fin_cases s <;> simp [blockTR, E_apply]
        simp [pair, i5, canonZeroPair, hp2, hb1, hb2]
  have hQX_final : Q.inv * X * Q.val =
      (blockDiag Q2 (U₁⁻¹ * Q2)).inv * blockTR MX * (blockDiag Q2 (U₁⁻¹ * Q2)).val := by
    have hQinv : Q.inv = (blockDiag Q2 (U₁⁻¹ * Q2)).inv * Q₀.inv := rfl
    have hQval : Q.val = Q₀.val * (blockDiag Q2 (U₁⁻¹ * Q2)).val := rfl
    rw [hQinv, hQval]
    calc (blockDiag Q2 (U₁⁻¹ * Q2)).inv * Q₀.inv * X * (Q₀.val * (blockDiag Q2 (U₁⁻¹ * Q2)).val)
        = (blockDiag Q2 (U₁⁻¹ * Q2)).inv * (Q₀.inv * X * Q₀.val) * (blockDiag Q2 (U₁⁻¹ * Q2)).val := by
          simp [mul_assoc]
      _ = _ := by rw [hQX]
  have hQY_final : Q.inv * Y * Q.val =
      (blockDiag Q2 (U₁⁻¹ * Q2)).inv * blockTR MY * (blockDiag Q2 (U₁⁻¹ * Q2)).val := by
    have hQinv : Q.inv = (blockDiag Q2 (U₁⁻¹ * Q2)).inv * Q₀.inv := rfl
    have hQval : Q.val = Q₀.val * (blockDiag Q2 (U₁⁻¹ * Q2)).val := rfl
    rw [hQinv, hQval]
    calc (blockDiag Q2 (U₁⁻¹ * Q2)).inv * Q₀.inv * Y * (Q₀.val * (blockDiag Q2 (U₁⁻¹ * Q2)).val)
        = (blockDiag Q2 (U₁⁻¹ * Q2)).inv * (Q₀.inv * Y * Q₀.val) * (blockDiag Q2 (U₁⁻¹ * Q2)).val := by
          simp [mul_assoc]
      _ = _ := by rw [hQY]
  have hQ2_1' : Q2.inv * (1 : Mat2 p) * Q2.val ∈ Submodule.span (ZMod p) ({pair.1, pair.2} : Set (Mat2 p)) := by
    fin_cases i3 <;> exact hQ2_1
  have hQ2_M' : Q2.inv * M * Q2.val ∈ Submodule.span (ZMod p) ({pair.1, pair.2} : Set (Mat2 p)) := by
    fin_cases i3 <;> exact hQ2_M
  have hM₁_in : (blockDiag Q2 (U₁⁻¹ * Q2)).inv * blockTR M₁ * (blockDiag Q2 (U₁⁻¹ * Q2)).val ∈
      Submodule.span (ZMod p) ({(canonZeroPair p i5).1, (canonZeroPair p i5).2} : Set (Mat p)) := by
    rw [hconj_M₁]; exact htarget_eq _ hQ2_1'
  have hM₂_in : (blockDiag Q2 (U₁⁻¹ * Q2)).inv * blockTR M₂ * (blockDiag Q2 (U₁⁻¹ * Q2)).val ∈
      Submodule.span (ZMod p) ({(canonZeroPair p i5).1, (canonZeroPair p i5).2} : Set (Mat p)) := by
    rw [hconj_M₂]; exact htarget_eq _ hQ2_M'
  have hMX_sp : blockTR MX ∈ Submodule.span (ZMod p) ({blockTR M₁, blockTR M₂} : Set (Mat p)) := by
    rcases Submodule.mem_span_pair.mp hspan_eq.1 with ⟨c, d, hcd⟩
    rw [mem_span_pair_iff]; refine ⟨c, d, ?_⟩
    rw [← blockTR_smul, ← blockTR_smul, ← blockTR_add, hcd]
  have hMY_sp : blockTR MY ∈ Submodule.span (ZMod p) ({blockTR M₁, blockTR M₂} : Set (Mat p)) := by
    rcases Submodule.mem_span_pair.mp hspan_eq.2 with ⟨c, d, hcd⟩
    rw [mem_span_pair_iff]; refine ⟨c, d, ?_⟩
    rw [← blockTR_smul, ← blockTR_smul, ← blockTR_add, hcd]
  obtain ⟨h1, h2⟩ := conj_mem_span_of_pair hMX_sp hMY_sp hM₁_in hM₂_in
  refine ⟨i5, Q, ?_, ?_⟩
  · rwa [hQX_final]
  · rwa [hQY_final]

/-- Existence of an invertible combination in `(MX, MY)` factored with opaque `Q₀, MX, MY`
so `whnf` never unfolds `finBasisOfFinrankEq` or `colMatUnit`. -/
lemma exists_det_ne_zero_of_blockTR {X Y : Mat p} (Q₀ : GL4 p) (MX MY : Mat2 p)
    (hQX : Q₀.inv * X * Q₀.val = blockTR MX)
    (hQY : Q₀.inv * Y * Q₀.val = blockTR MY)
    (hM_li : ∀ a b : ZMod p, a • MX + b • MY = 0 → a = 0 ∧ b = 0)
    (hcol_ker : ∀ wX : Vec2 p,
      X.mulVec (Q₀.val.mulVec ![0, 0, wX 0, wX 1]) = 0 →
      Y.mulVec (Q₀.val.mulVec ![0, 0, wX 0, wX 1]) = 0 → wX = 0)
    (hU2 : Module.finrank (ZMod p) ↥(LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin) = 2) :
    ∃ a₁ b₁ : ZMod p, (a₁ • MX + b₁ • MY).det ≠ 0 := by
  have hX_eq : X = Q₀.val * blockTR MX * Q₀.inv := by
    calc X = Q₀.val * (Q₀.inv * X * Q₀.val) * Q₀.inv := by simp [mul_assoc]
      _ = Q₀.val * blockTR MX * Q₀.inv := by rw [hQX]
  have hY_eq : Y = Q₀.val * blockTR MY * Q₀.inv := by
    calc Y = Q₀.val * (Q₀.inv * Y * Q₀.val) * Q₀.inv := by simp [mul_assoc]
      _ = Q₀.val * blockTR MY * Q₀.inv := by rw [hQY]
  have hblk_mulVec : ∀ (M : Mat2 p) (z : Vec p),
      (blockTR M).mulVec z = ![(M.mulVec ![z 2, z 3]) 0, (M.mulVec ![z 2, z 3]) 1, 0, 0] := by
    intro M z; ext i; fin_cases i <;>
      simp [blockTR, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  apply exists_det_ne_zero_of_pencil
  · exact fun h => one_ne_zero (hM_li 1 0 (by simp [h])).1
  · intro wX hMX_wX hMY_wX
    apply hcol_ker wX
    · rw [hX_eq, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ Q₀.inv Q₀.val, Q₀.inv_val,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      have h0 : (blockTR MX).mulVec ![0, 0, wX 0, wX 1] = 0 := by
        rw [hblk_mulVec]; ext i; fin_cases i
        · simpa using congrFun hMX_wX 0
        · simpa using congrFun hMX_wX 1
        · rfl
        · rfl
      rw [h0, Matrix.mulVec_zero]
    · rw [hY_eq, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ Q₀.inv Q₀.val, Q₀.inv_val,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      have h0 : (blockTR MY).mulVec ![0, 0, wX 0, wX 1] = 0 := by
        rw [hblk_mulVec]; ext i; fin_cases i
        · simpa using congrFun hMY_wX 0
        · simpa using congrFun hMY_wX 1
        · rfl
        · rfl
      rw [h0, Matrix.mulVec_zero]
  · intro v hv_ne
    by_contra hall; push Not at hall
    let v4 : Vec p := Q₀.val.mulVec ![v 0, v 1, 0, 0]
    have hprop_span : ∀ u : Vec2 p, u 0 * v 1 - u 1 * v 0 = 0 →
        Q₀.val.mulVec ![u 0, u 1, 0, 0] ∈ Submodule.span (ZMod p) ({v4} : Set (Vec p)) := by
      intro u hu
      rw [Submodule.mem_span_singleton]
      by_cases hv0 : v 0 ≠ 0
      · refine ⟨u 0 * (v 0)⁻¹, ?_⟩
        have h1 : u 1 = u 0 * (v 0)⁻¹ * v 1 := by field_simp; linear_combination -hu
        have hvec : ![u 0, u 1, 0, 0] = (u 0 * (v 0)⁻¹) • ![v 0, v 1, 0, 0] := by
          ext i; fin_cases i
          · simp; field_simp
          · simp [h1]
          · simp
          · simp
        rw [hvec, Matrix.mulVec_smul]
      · push Not at hv0
        have hv1 : v 1 ≠ 0 := by
          intro h1; apply hv_ne; ext i; fin_cases i <;> assumption
        have h0 : u 0 = 0 := by
          rw [hv0, mul_zero, sub_zero] at hu
          exact (mul_eq_zero.mp hu).resolve_right hv1
        refine ⟨u 1 * (v 1)⁻¹, ?_⟩
        have hvec : ![u 0, u 1, 0, 0] = (u 1 * (v 1)⁻¹) • ![v 0, v 1, 0, 0] := by
          ext i; fin_cases i
          · simp [h0, hv0]
          · simp; field_simp
          · simp
          · simp
        rw [hvec, Matrix.mulVec_smul]
    have hU_sub : (LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin) ≤
        Submodule.span (ZMod p) ({v4} : Set (Vec p)) := by
      refine sup_le ?_ ?_
      · rintro _ ⟨z, rfl⟩
        show X.mulVec z ∈ _
        rw [hX_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hblk_mulVec]
        exact hprop_span _ (hall ![Q₀.inv.mulVec z 2, Q₀.inv.mulVec z 3]).1
      · rintro _ ⟨z, rfl⟩
        show Y.mulVec z ∈ _
        rw [hY_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hblk_mulVec]
        exact hprop_span _ (hall ![Q₀.inv.mulVec z 2, Q₀.inv.mulVec z 3]).2
    have hdim_le := Submodule.finrank_mono hU_sub
    have hsp1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({v4} : Set (Vec p))) ≤ 1 := by
      simpa using finrank_span_le_card ({v4} : Set (Vec p))
    have hle : 2 ≤ 1 := hU2 ▸ hdim_le.trans hsp1
    omega

lemma classify_zero_prod_dim2 {X Y : Mat p}
    (hX2 : X ^ 2 = 0) (hY2 : Y ^ 2 = 0) (hXY : X * Y = 0) (hYX : Y * X = 0)
    (hli : ∀ a b : ZMod p, a • X + b • Y = 0 → a = 0 ∧ b = 0)
    (hU2 : Module.finrank (ZMod p) ↥(LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin) = 2)
    (hN2 : Module.finrank (ZMod p) ↥(LinearMap.ker X.mulVecLin ⊓ LinearMap.ker Y.mulVecLin) = 2) :
    ∃ (i : Fin 5) (Q : GL4 p),
      Q.inv * X * Q.val ∈ Submodule.span (ZMod p) ({(canonZeroPair p i).1, (canonZeroPair p i).2} : Set (Mat p)) ∧
      Q.inv * Y * Q.val ∈ Submodule.span (ZMod p) ({(canonZeroPair p i).1, (canonZeroPair p i).2} : Set (Mat p)) := by
  let U : Submodule (ZMod p) (Vec p) := LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin
  let N : Submodule (ZMod p) (Vec p) := LinearMap.ker X.mulVecLin ⊓ LinearMap.ker Y.mulVecLin
  have hNX : ∀ v ∈ N, X.mulVec v = 0 := fun v hv => hv.1
  have hNY : ∀ v ∈ N, Y.mulVec v = 0 := fun v hv => hv.2
  have hUN : U ≤ N := by
    refine sup_le ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨?_, ?_⟩
      · show X.mulVec (X.mulVec v) = 0
        rw [Matrix.mulVec_mulVec, ← sq, hX2, Matrix.zero_mulVec]
      · show Y.mulVec (X.mulVec v) = 0
        rw [Matrix.mulVec_mulVec, hYX, Matrix.zero_mulVec]
    · rintro _ ⟨v, rfl⟩
      refine ⟨?_, ?_⟩
      · show X.mulVec (Y.mulVec v) = 0
        rw [Matrix.mulVec_mulVec, hXY, Matrix.zero_mulVec]
      · show Y.mulVec (Y.mulVec v) = 0
        rw [Matrix.mulVec_mulVec, ← sq, hY2, Matrix.zero_mulVec]
  rcases Submodule.exists_isCompl N with ⟨W, hNW⟩
  have hW2 : Module.finrank (ZMod p) W = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hNW
    have hN2' : Module.finrank (ZMod p) N = 2 := hN2
    have h4 : Module.finrank (ZMod p) (Vec p) = 4 := by simp
    omega
  let bN : Module.Basis (Fin 2) (ZMod p) N := Module.finBasisOfFinrankEq (ZMod p) N hN2
  let bW : Module.Basis (Fin 2) (ZMod p) W := Module.finBasisOfFinrankEq (ZMod p) W hW2
  let vs : Fin 4 → Vec p := ![(bN 0).val, (bN 1).val, (bW 0).val, (bW 1).val]
  have hvs_li : LinearIndependent (ZMod p) vs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 • (bN 0).val + c 1 • (bN 1).val) +
        (c 2 • (bW 0).val + c 3 • (bW 1).val) = 0 := by
      simpa [vs, Fin.sum_univ_four, add_assoc] using hc
    have hNmem : c 0 • (bN 0).val + c 1 • (bN 1).val ∈ N :=
      N.add_mem (N.smul_mem _ (bN 0).prop) (N.smul_mem _ (bN 1).prop)
    have hWmem : c 2 • (bW 0).val + c 3 • (bW 1).val ∈ W :=
      W.add_mem (W.smul_mem _ (bW 0).prop) (W.smul_mem _ (bW 1).prop)
    have heq_neg : c 0 • (bN 0).val + c 1 • (bN 1).val = -(c 2 • (bW 0).val + c 3 • (bW 1).val) :=
      eq_neg_of_add_eq_zero_left hsum
    have hboth : c 0 • (bN 0).val + c 1 • (bN 1).val ∈ N ⊓ W :=
      ⟨hNmem, heq_neg.symm ▸ W.neg_mem hWmem⟩
    rw [hNW.inf_eq_bot, Submodule.mem_bot] at hboth
    have hW0 : c 2 • (bW 0).val + c 3 • (bW 1).val = 0 := by
      rw [hboth, zero_add] at hsum; exact hsum
    have hN_sub : c 0 • bN 0 + c 1 • bN 1 = 0 := Subtype.ext hboth
    have hW_sub : c 2 • bW 0 + c 3 • bW 1 = 0 := Subtype.ext hW0
    have hcN := Fintype.linearIndependent_iff.mp bN.linearIndependent ![c 0, c 1]
      (by simpa [Fin.sum_univ_two] using hN_sub)
    have hcW := Fintype.linearIndependent_iff.mp bW.linearIndependent ![c 2, c 3]
      (by simpa [Fin.sum_univ_two] using hW_sub)
    intro i; fin_cases i
    · exact hcN 0
    · exact hcN 1
    · exact hcW 0
    · exact hcW 1
  let Q₀ : GL4 p := colMatUnit hvs_li
  let MX : Mat2 p := Matrix.of fun i j => bN.repr ⟨X.mulVec (bW j).val, hUN (Submodule.mem_sup_left ⟨_, rfl⟩)⟩ i
  let MY : Mat2 p := Matrix.of fun i j => bN.repr ⟨Y.mulVec (bW j).val, hUN (Submodule.mem_sup_right ⟨_, rfl⟩)⟩ i
  have hQX : Q₀.inv * X * Q₀.val = blockTR MX := by
    apply conj_colMat_eq hvs_li
    intro j; fin_cases j
    · simp [vs, blockTR, E_apply, hNX _ (bN 0).prop]
    · simp [vs, blockTR, E_apply, hNX _ (bN 1).prop]
    · have hrep := congrArg Subtype.val (bN.sum_repr ⟨X.mulVec (bW 0).val, hUN (Submodule.mem_sup_left ⟨_, rfl⟩)⟩)
      simp only [Fin.sum_univ_two] at hrep
      dsimp [vs]; rw [← hrep]; simp [blockTR, MX, E_apply, Fin.sum_univ_four]
    · have hrep := congrArg Subtype.val (bN.sum_repr ⟨X.mulVec (bW 1).val, hUN (Submodule.mem_sup_left ⟨_, rfl⟩)⟩)
      simp only [Fin.sum_univ_two] at hrep
      dsimp [vs]; rw [← hrep]; simp [blockTR, MX, E_apply, Fin.sum_univ_four]
  have hQY : Q₀.inv * Y * Q₀.val = blockTR MY := by
    apply conj_colMat_eq hvs_li
    intro j; fin_cases j
    · simp [vs, blockTR, E_apply, hNY _ (bN 0).prop]
    · simp [vs, blockTR, E_apply, hNY _ (bN 1).prop]
    · have hrep := congrArg Subtype.val (bN.sum_repr ⟨Y.mulVec (bW 0).val, hUN (Submodule.mem_sup_right ⟨_, rfl⟩)⟩)
      simp only [Fin.sum_univ_two] at hrep
      dsimp [vs]; rw [← hrep]; simp [blockTR, MY, E_apply, Fin.sum_univ_four]
    · have hrep := congrArg Subtype.val (bN.sum_repr ⟨Y.mulVec (bW 1).val, hUN (Submodule.mem_sup_right ⟨_, rfl⟩)⟩)
      simp only [Fin.sum_univ_two] at hrep
      dsimp [vs]; rw [← hrep]; simp [blockTR, MY, E_apply, Fin.sum_univ_four]
  have hM_li : ∀ a b : ZMod p, a • MX + b • MY = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    apply hli a b
    have hblk : Q₀.inv * (a • X + b • Y) * Q₀.val = 0 := by
      rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        hQX, hQY, ← blockTR_smul, ← blockTR_smul, ← blockTR_add, hab]
      simp [blockTR]
    calc a • X + b • Y = Q₀.val * (Q₀.inv * (a • X + b • Y) * Q₀.val) * Q₀.inv := by
          simp [mul_assoc]
      _ = 0 := by rw [hblk, mul_zero, zero_mul]
  have hcol_ker : ∀ wX : Vec2 p,
      X.mulVec (Q₀.val.mulVec ![0, 0, wX 0, wX 1]) = 0 →
      Y.mulVec (Q₀.val.mulVec ![0, 0, wX 0, wX 1]) = 0 → wX = 0 := by
    intro wX hXw hYw
    let w4 : Vec p := ![0, 0, wX 0, wX 1]
    have hcol : Q₀.val.mulVec w4 = wX 0 • (bW 0).val + wX 1 • (bW 1).val := by
      change (colMat vs).mulVec w4 = _
      rw [colMat_mulVec_vec, Fin.sum_univ_four]
      have hw0 : w4 0 = 0 := rfl
      have hw1 : w4 1 = 0 := rfl
      have hw2 : w4 2 = wX 0 := rfl
      have hw3 : w4 3 = wX 1 := rfl
      rw [hw0, hw1, hw2, hw3, zero_smul, zero_smul, zero_add, zero_add]; rfl
    have hbot : Q₀.val.mulVec w4 ∈ N ⊓ W :=
      ⟨⟨hXw, hYw⟩, hcol.symm ▸ W.add_mem (W.smul_mem _ (bW 0).prop) (W.smul_mem _ (bW 1).prop)⟩
    rw [hNW.inf_eq_bot, Submodule.mem_bot] at hbot
    rw [hcol] at hbot
    have hsub : wX 0 • bW 0 + wX 1 • bW 1 = 0 := Subtype.ext hbot
    exact funext (Fintype.linearIndependent_iff.mp bW.linearIndependent wX
      (by simpa [Fin.sum_univ_two] using hsub))
  have hex_inv : ∃ a₁ b₁ : ZMod p, (a₁ • MX + b₁ • MY).det ≠ 0 :=
    exists_det_ne_zero_of_blockTR Q₀ MX MY hQX hQY hM_li hcol_ker hU2
  exact classify_zero_prod_of_blockTR Q₀ MX MY hQX hQY hM_li hex_inv

/-- Unified classification of 2-dim zero-product subspaces (`C1–C5`), valid for ALL primes `p`. -/
theorem classify_zero_prod {X Y : Mat p}
    (hX2 : X ^ 2 = 0) (hY2 : Y ^ 2 = 0) (hXY : X * Y = 0) (hYX : Y * X = 0)
    (hli : ∀ a b : ZMod p, a • X + b • Y = 0 → a = 0 ∧ b = 0) :
    ∃ (i : Fin 5) (Q : GL4 p),
      Q.inv * X * Q.val ∈ Submodule.span (ZMod p) ({(canonZeroPair p i).1, (canonZeroPair p i).2} : Set (Mat p)) ∧
      Q.inv * Y * Q.val ∈ Submodule.span (ZMod p) ({(canonZeroPair p i).1, (canonZeroPair p i).2} : Set (Mat p)) := by
  let U : Submodule (ZMod p) (Vec p) := LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin
  let N : Submodule (ZMod p) (Vec p) := LinearMap.ker X.mulVecLin ⊓ LinearMap.ker Y.mulVecLin
  have hNX : ∀ v ∈ N, X.mulVec v = 0 := fun v hv => hv.1
  have hNY : ∀ v ∈ N, Y.mulVec v = 0 := fun v hv => hv.2
  have hUN : U ≤ N := by
    refine sup_le ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨?_, ?_⟩
      · show X.mulVec (X.mulVec v) = 0
        rw [Matrix.mulVec_mulVec, ← sq, hX2, Matrix.zero_mulVec]
      · show Y.mulVec (X.mulVec v) = 0
        rw [Matrix.mulVec_mulVec, hYX, Matrix.zero_mulVec]
    · rintro _ ⟨v, rfl⟩
      refine ⟨?_, ?_⟩
      · show X.mulVec (Y.mulVec v) = 0
        rw [Matrix.mulVec_mulVec, hXY, Matrix.zero_mulVec]
      · show Y.mulVec (Y.mulVec v) = 0
        rw [Matrix.mulVec_mulVec, ← sq, hY2, Matrix.zero_mulVec]
  have hXne : X ≠ 0 := fun h => one_ne_zero (hli 1 0 (by simp [h])).1
  have hUne : U ≠ ⊥ := by
    intro hU
    apply hXne; apply Matrix.ext_of_mulVec_single; intro j
    have hm : X.mulVec (Pi.single j 1) ∈ U := Submodule.mem_sup_left ⟨Pi.single j 1, rfl⟩
    rw [hU, Submodule.mem_bot] at hm
    rw [Matrix.zero_mulVec]; exact hm
  have hNne : N ≠ ⊤ := by
    intro hN
    apply hXne; apply Matrix.ext_of_mulVec_single; intro j
    have hm : Pi.single j (1 : ZMod p) ∈ N := hN.symm ▸ Submodule.mem_top
    rw [Matrix.zero_mulVec]; exact hm.1
  have hdimU_pos : 1 ≤ Module.finrank (ZMod p) U := by
    have hpos : 0 < Module.finrank (ZMod p) U := by
      by_contra h0
      have h0' : Module.finrank (ZMod p) U = 0 := by omega
      exact hUne (Submodule.finrank_eq_zero.mp h0')
    omega
  have hdimN_le : Module.finrank (ZMod p) N ≤ 3 := by
    have hlt : Module.finrank (ZMod p) N < Module.finrank (ZMod p) (Vec p) :=
      Submodule.finrank_lt hNne
    have h4 : Module.finrank (ZMod p) (Vec p) = 4 := by simp
    omega
  have hdimUN : Module.finrank (ZMod p) U ≤ Module.finrank (ZMod p) N := Submodule.finrank_mono hUN
  -- Split into: dim U = 1 (C1), dim N = 3 (C2), or dim U = dim N = 2 (C3-C5)
  by_cases hU1 : Module.finrank (ZMod p) U = 1
  · -- Case C1: dim U = 1
    let bU : Module.Basis (Fin 1) (ZMod p) U := Module.finBasisOfFinrankEq (ZMod p) U hU1
    let v₀ : Vec p := (bU 0).val
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have : bU 0 = 0 := Subtype.ext h0
      exact bU.ne_zero 0 this
    have hv₀_N : v₀ ∈ N := hUN (bU 0).prop
    let coord : U →ₗ[ZMod p] ZMod p :=
      (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin 1 => ZMod p) 0).comp
        bU.equivFun.toLinearMap
    have hcoord_eq : ∀ u : U, u.val = coord u • v₀ := by
      intro u
      have hu := bU.sum_repr u
      simp only [Fin.sum_univ_one] at hu
      exact (congrArg Subtype.val hu).symm
    let φ : Vec p →ₗ[ZMod p] ZMod p :=
      coord.comp (X.mulVecLin.codRestrict U (fun w => Submodule.mem_sup_left ⟨w, rfl⟩))
    let ψ : Vec p →ₗ[ZMod p] ZMod p :=
      coord.comp (Y.mulVecLin.codRestrict U (fun w => Submodule.mem_sup_right ⟨w, rfl⟩))
    have hXφ : ∀ w : Vec p, X.mulVec w = φ w • v₀ := fun w =>
      hcoord_eq ⟨X.mulVec w, Submodule.mem_sup_left ⟨w, rfl⟩⟩
    have hYψ : ∀ w : Vec p, Y.mulVec w = ψ w • v₀ := fun w =>
      hcoord_eq ⟨Y.mulVec w, Submodule.mem_sup_right ⟨w, rfl⟩⟩
    let Φ : Vec p →ₗ[ZMod p] Vec2 p := LinearMap.pi ![φ, ψ]
    have hΦ_surj : Function.Surjective Φ := by
      by_contra hns
      have hne_top : LinearMap.range Φ ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
      have hlt : Module.finrank (ZMod p) (LinearMap.range Φ) < 2 := by
        have := Submodule.finrank_lt hne_top
        simpa using this
      have hex_ab : ∃ α β : ZMod p, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ w : Vec p, α * φ w + β * ψ w = 0 := by
        by_cases hbot : LinearMap.range Φ = ⊥
        · refine ⟨1, 0, Or.inl one_ne_zero, fun w => ?_⟩
          have hw : Φ w = 0 := by
            have hm : Φ w ∈ LinearMap.range Φ := ⟨w, rfl⟩
            rwa [hbot, Submodule.mem_bot] at hm
          have h0 := congrFun hw 0
          simpa [Φ] using h0
        · have hdim1 : Module.finrank (ZMod p) (LinearMap.range Φ) = 1 := by
            have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range Φ) := by
              by_contra h0
              exact hbot (Submodule.finrank_eq_zero.mp (by omega))
            omega
          let bR := Module.finBasisOfFinrankEq (ZMod p) (LinearMap.range Φ) hdim1
          let r : Vec2 p := (bR 0).val
          have hr_ne : r ≠ 0 := fun h => bR.ne_zero 0 (Subtype.ext h)
          refine ⟨-r 1, r 0, ?_, fun w => ?_⟩
          · by_contra h0; push Not at h0
            apply hr_ne; ext i; fin_cases i
            · exact h0.2
            · exact neg_eq_zero.mp h0.1
          · have hw : (⟨Φ w, ⟨w, rfl⟩⟩ : LinearMap.range Φ) = (bR.repr ⟨Φ w, ⟨w, rfl⟩⟩ 0) • bR 0 := by
              simpa [Fin.sum_univ_one] using (bR.sum_repr ⟨Φ w, ⟨w, rfl⟩⟩).symm
            have hw0 : φ w = bR.repr ⟨Φ w, ⟨w, rfl⟩⟩ 0 * r 0 := by
              have := congrFun (congrArg Subtype.val hw) 0
              simpa [Φ, r] using this
            have hw1 : ψ w = bR.repr ⟨Φ w, ⟨w, rfl⟩⟩ 0 * r 1 := by
              have := congrFun (congrArg Subtype.val hw) 1
              simpa [Φ, r] using this
            rw [hw0, hw1]; ring
      rcases hex_ab with ⟨α, β, hab_ne, hab_zero⟩
      have hcomb : α • X + β • Y = 0 := by
        apply Matrix.ext_of_mulVec_single; intro j
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hXφ, hYψ,
          smul_smul, smul_smul, ← add_smul, hab_zero, zero_smul, Matrix.zero_mulVec]
      obtain ⟨hα, hβ⟩ := hli α β hcomb
      rcases hab_ne with h | h <;> contradiction
    rcases hΦ_surj ![1, 0] with ⟨v₂, hv₂⟩
    rcases hΦ_surj ![0, 1] with ⟨v₃, hv₃⟩
    have hv₂_φ : φ v₂ = 1 := by simpa [Φ] using congrFun hv₂ 0
    have hv₂_ψ : ψ v₂ = 0 := by simpa [Φ] using congrFun hv₂ 1
    have hv₃_φ : φ v₃ = 0 := by simpa [Φ] using congrFun hv₃ 0
    have hv₃_ψ : ψ v₃ = 1 := by simpa [Φ] using congrFun hv₃ 1
    -- ker Φ has dim 2 and contains v₀ ≠ 0; pick v₁ ∈ ker Φ independent of v₀
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker Φ) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Φ
      have hrg : Module.finrank (ZMod p) (LinearMap.range Φ) = 2 := by
        rw [LinearMap.range_eq_top.mpr hΦ_surj]; simp
      have h4 : Module.finrank (ZMod p) (Vec p) = 4 := by simp
      omega
    have hv₀_ker : v₀ ∈ LinearMap.ker Φ := by
      ext i; fin_cases i
      · change φ v₀ = 0
        have h0 : X.mulVec v₀ = 0 := hv₀_N.1
        rw [hXφ] at h0; exact (smul_eq_zero.mp h0).resolve_right hv₀_ne
      · change ψ v₀ = 0
        have h0 : Y.mulVec v₀ = 0 := hv₀_N.2
        rw [hYψ] at h0; exact (smul_eq_zero.mp h0).resolve_right hv₀_ne
    have hex_v₁ : ∃ v₁ ∈ LinearMap.ker Φ, v₁ ∉ Submodule.span (ZMod p) ({v₀} : Set (Vec p)) := by
      by_contra hall; push Not at hall
      have hle : LinearMap.ker Φ ≤ Submodule.span (ZMod p) ({v₀} : Set (Vec p)) := hall
      have hdim_le := Submodule.finrank_mono hle
      have hsp : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({v₀} : Set (Vec p))) ≤ 1 := by
        simpa using finrank_span_le_card ({v₀} : Set (Vec p))
      omega
    rcases hex_v₁ with ⟨v₁, hv₁_ker, hv₁_not⟩
    have hv₁_φ : φ v₁ = 0 := by simpa [Φ] using congrFun hv₁_ker 0
    have hv₁_ψ : ψ v₁ = 0 := by simpa [Φ] using congrFun hv₁_ker 1
    have hv₀_φ : φ v₀ = 0 := by simpa [Φ] using congrFun hv₀_ker 0
    have hv₀_ψ : ψ v₀ = 0 := by simpa [Φ] using congrFun hv₀_ker 1
    let vs : Fin 4 → Vec p := ![v₀, v₁, v₂, v₃]
    have hvs_li : LinearIndependent (ZMod p) vs := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • v₃ = 0 := by
        simpa [vs, Fin.sum_univ_four, add_assoc] using hc
      have hc2 : c 2 = 0 := by
        have h := congrArg φ hsum
        simp [hv₀_φ, hv₁_φ, hv₂_φ, hv₃_φ] at h; exact h
      have hc3 : c 3 = 0 := by
        have h := congrArg ψ hsum
        simp [hv₀_ψ, hv₁_ψ, hv₂_ψ, hv₃_ψ] at h; exact h
      rw [hc2, hc3, zero_smul, zero_smul, add_zero, add_zero] at hsum
      have hc1 : c 1 = 0 := by
        by_contra hc1
        apply hv₁_not
        rw [Submodule.mem_span_singleton]
        refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
        have h1 : c 1 • v₁ = -(c 0 • v₀) := eq_neg_of_add_eq_zero_right hsum
        have h2 := congrArg ((c 1)⁻¹ • ·) h1
        simp only [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_neg] at h2
        simpa [neg_mul] using h2.symm
      rw [hc1, zero_smul, add_zero] at hsum
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv₀_ne
      intro i; fin_cases i <;> assumption
    let Q := colMatUnit hvs_li
    have hQX : Q.inv * X * Q.val = E 0 2 := by
      apply conj_colMat_eq hvs_li
      intro j; fin_cases j <;>
        simp [vs, E_apply, hXφ, hv₀_φ, hv₁_φ, hv₂_φ, hv₃_φ]
    have hQY : Q.inv * Y * Q.val = E 0 3 := by
      apply conj_colMat_eq hvs_li
      intro j; fin_cases j <;>
        simp [vs, E_apply, hYψ, hv₀_ψ, hv₁_ψ, hv₂_ψ, hv₃_ψ]
    refine ⟨⟨0, by decide⟩, Q, ?_, ?_⟩
    · rw [hQX]; exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [hQY]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  · by_cases hN3 : Module.finrank (ZMod p) N = 3
    · -- Case C2: dim N = 3
      have hex_v₃ : ∃ v₃ : Vec p, v₃ ∉ N := by
        by_contra hall; push Not at hall
        exact hNne (eq_top_iff.mpr fun v _ => hall v)
      rcases hex_v₃ with ⟨v₃, hv₃_not⟩
      let v₀ : Vec p := X.mulVec v₃
      let v₁ : Vec p := Y.mulVec v₃
      have hv₀_N : v₀ ∈ N := hUN (Submodule.mem_sup_left ⟨v₃, rfl⟩)
      have hv₁_N : v₁ ∈ N := hUN (Submodule.mem_sup_right ⟨v₃, rfl⟩)
      have hv₀₁_li : ∀ a b : ZMod p, a • v₀ + b • v₁ = 0 → a = 0 ∧ b = 0 := by
        intro a b hab
        apply hli a b
        have htop : N ⊔ Submodule.span (ZMod p) ({v₃} : Set (Vec p)) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have hlt : N < N ⊔ Submodule.span (ZMod p) ({v₃} : Set (Vec p)) := by
            refine lt_of_le_of_ne le_sup_left ?_
            intro heq
            have : v₃ ∈ N := heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)
            exact hv₃_not this
          have h1 := Submodule.finrank_lt_finrank_of_lt hlt
          have h2 : Module.finrank (ZMod p) (↥(N ⊔ Submodule.span (ZMod p) ({v₃} : Set (Vec p)))) ≤ 4 := by
            have hle := Submodule.finrank_le (N ⊔ Submodule.span (ZMod p) ({v₃} : Set (Vec p)))
            have h4 : Module.finrank (ZMod p) (Vec p) = 4 := by simp
            omega
          have h4 : Module.finrank (ZMod p) (Vec p) = 4 := by simp
          omega
        apply Matrix.ext_of_mulVec_single; intro j
        have hm : Pi.single j (1 : ZMod p) ∈ N ⊔ Submodule.span (ZMod p) ({v₃} : Set (Vec p)) :=
          htop.symm ▸ Submodule.mem_top
        rw [Submodule.mem_sup] at hm
        rcases hm with ⟨w, hwN, z, hz, hsum⟩
        rw [Submodule.mem_span_singleton] at hz
        rcases hz with ⟨c, rfl⟩
        have hXw : X.mulVec w = 0 := hwN.1
        have hYw : Y.mulVec w = 0 := hwN.2
        rw [← hsum, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          hXw, hYw, smul_zero, smul_zero, add_zero, zero_add]
        have : a • X.mulVec v₃ + b • Y.mulVec v₃ = 0 := hab
        rw [this, smul_zero, Matrix.zero_mulVec]
      have hex_v₂ : ∃ v₂ ∈ N, v₂ ∉ Submodule.span (ZMod p) ({v₀, v₁} : Set (Vec p)) := by
        by_contra hall; push Not at hall
        have hdim_le := Submodule.finrank_mono (show N ≤ Submodule.span (ZMod p) ({v₀, v₁} : Set (Vec p)) from hall)
        have hsp : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({v₀, v₁} : Set (Vec p))) ≤ 2 := by
          classical
          calc Module.finrank (ZMod p) (Submodule.span (ZMod p) ({v₀, v₁} : Set (Vec p)))
              ≤ ({v₀, v₁} : Set (Vec p)).toFinset.card := finrank_span_le_card _
            _ ≤ 2 := by
              have hfin : ({v₀, v₁} : Finset (Vec p)).card ≤ 2 := Finset.card_le_two
              simpa using hfin
        omega
      rcases hex_v₂ with ⟨v₂, hv₂_N, hv₂_not⟩
      let vs : Fin 4 → Vec p := ![v₀, v₁, v₂, v₃]
      have hvs_li : LinearIndependent (ZMod p) vs := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • v₃ = 0 := by
          simpa [vs, Fin.sum_univ_four, add_assoc] using hc
        have hc3 : c 3 = 0 := by
          by_contra hc3
          apply hv₃_not
          have h1 : c 3 • v₃ = -(c 0 • v₀ + c 1 • v₁ + c 2 • v₂) := eq_neg_of_add_eq_zero_right hsum
          have h2 : v₃ = (-(c 3)⁻¹) • (c 0 • v₀ + c 1 • v₁ + c 2 • v₂) := by
            rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hc3, one_smul]
          rw [h2]
          exact N.smul_mem _ (N.add_mem (N.add_mem (N.smul_mem _ hv₀_N) (N.smul_mem _ hv₁_N))
            (N.smul_mem _ hv₂_N))
        rw [hc3, zero_smul, add_zero] at hsum
        have hc2 : c 2 = 0 := by
          by_contra hc2
          apply hv₂_not
          rw [Submodule.mem_span_pair]
          refine ⟨-(c 2)⁻¹ * c 0, -(c 2)⁻¹ * c 1, ?_⟩
          have h1 : c 2 • v₂ = -(c 0 • v₀ + c 1 • v₁) := eq_neg_of_add_eq_zero_right hsum
          have h2 : v₂ = (-(c 2)⁻¹) • (c 0 • v₀ + c 1 • v₁) := by
            rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hc2, one_smul]
          rw [h2, smul_add, smul_smul, smul_smul]
        rw [hc2, zero_smul, add_zero] at hsum
        obtain ⟨hc0, hc1⟩ := hv₀₁_li (c 0) (c 1) hsum
        intro i; fin_cases i <;> assumption
      let Q := colMatUnit hvs_li
      have hQX : Q.inv * X * Q.val = E 0 3 := by
        apply conj_colMat_eq hvs_li
        intro j; fin_cases j
        · simp [vs, E_apply, hNX v₀ hv₀_N]
        · simp [vs, E_apply, hNX v₁ hv₁_N]
        · simp [vs, E_apply, hNX v₂ hv₂_N]
        · simp [vs, E_apply, v₀]
      have hQY : Q.inv * Y * Q.val = E 1 3 := by
        apply conj_colMat_eq hvs_li
        intro j; fin_cases j
        · simp [vs, E_apply, hNY v₀ hv₀_N]
        · simp [vs, E_apply, hNY v₁ hv₁_N]
        · simp [vs, E_apply, hNY v₂ hv₂_N]
        · simp [vs, E_apply, v₁]
      refine ⟨⟨1, by decide⟩, Q, ?_, ?_⟩
      · rw [hQX]; exact Submodule.subset_span (Set.mem_insert _ _)
      · rw [hQY]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    · -- Case C3–C5: dim U = 2 and dim N = 2
      have hU2 : Module.finrank (ZMod p) U = 2 := by omega
      have hN2 : Module.finrank (ZMod p) N = 2 := by omega
      exact classify_zero_prod_dim2 hX2 hY2 hXY hYX hli hU2 hN2

/-! #### Characteristic `p = 2`: Canonical Actions (`Fin 6`) and Classification -/

def unipUnitTwo (A : Mat 2) (hA2 : A ^ 2 = 0) : GL4 2 where
  val := 1 + A
  inv := 1 + A
  val_inv := by
    have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    calc (1 + A) * (1 + A) = 1 + (2 : ZMod 2) • A + A ^ 2 := by
          simp only [add_mul, mul_add, one_mul, mul_one]; rw [← sq, two_smul]; abel
      _ = 1 := by rw [h2, zero_smul, hA2, add_zero, add_zero]
  inv_val := by
    have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    calc (1 + A) * (1 + A) = 1 + (2 : ZMod 2) • A + A ^ 2 := by
          simp only [add_mul, mul_add, one_mul, mul_one]; rw [← sq, two_smul]; abel
      _ = 1 := by rw [h2, zero_smul, hA2, add_zero, add_zero]

def mkActionTwo (A B : Mat 2) (hcomm : A * B = B * A)
    (hA2 : A ^ 2 = 0) (hB2 : B ^ 2 = 0)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAB0 : A + B + A * B ≠ 0) : Action 2 :=
  mkAction (unipUnitTwo A hA2) (unipUnitTwo B hB2)
    (by
      apply Units.ext
      change (1 + A) * (1 + B) = (1 + B) * (1 + A)
      simp only [add_mul, mul_add, one_mul, mul_one, hcomm]
      abel)
    (by
      apply Units.ext
      change (1 + A) ^ 2 = (1 : Mat 2)
      rw [sq]
      exact (unipUnitTwo A hA2).val_inv)
    (by
      apply Units.ext
      change (1 + B) ^ 2 = (1 : Mat 2)
      rw [sq]
      exact (unipUnitTwo B hB2).val_inv)
    (by
      intro a b hab
      have hval : (1 + A) ^ a.val * (1 + B) ^ b.val = 1 := congrArg Units.val hab
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · simp only [ZMod.val_zero, pow_zero, one_mul, ZMod.val_one, pow_one] at hval
        exact absurd (add_left_cancel (hval.trans (add_zero 1).symm)) hB0
      · simp only [ZMod.val_zero, pow_zero, mul_one, ZMod.val_one, pow_one] at hval
        exact absurd (add_left_cancel (hval.trans (add_zero 1).symm)) hA0
      · simp only [ZMod.val_one, pow_one] at hval
        have h1 : 1 + (A + B + A * B) = 1 := by
          simp only [add_mul, mul_add, one_mul, mul_one] at hval
          have : 1 + (A + B + A * B) = 1 + A + (B + A * B) := by abel
          rw [this]; exact hval
        exact absurd (add_left_cancel (h1.trans (add_zero 1).symm)) hAB0)

lemma mkActionTwo_mat_apply (A B : Mat 2) (hcomm : A * B = B * A)
    (hA2 : A ^ 2 = 0) (hB2 : B ^ 2 = 0)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAB0 : A + B + A * B ≠ 0) (h : H 2) :
    (mulAutEquivGL ((mkActionTwo A B hcomm hA2 hB2 hA0 hB0 hAB0).val h)).val =
      (1 + A) ^ (Multiplicative.toAdd h 0).val * (1 + B) ^ (Multiplicative.toAdd h 1).val := by
  have h1 : mulAutEquivGL ((mkActionTwo A B hcomm hA2 hB2 hA0 hB0 hAB0).val h) =
      (unipUnitTwo A hA2) ^ (Multiplicative.toAdd h 0).val *
      (unipUnitTwo B hB2) ^ (Multiplicative.toAdd h 1).val := by
    simp [mkActionTwo, mkAction, mkHom]
  rw [h1]
  simp [unipUnitTwo]

lemma canonZeroPair_two_props (i : Fin 5) :
    let A := (canonZeroPair 2 i).1
    let B := (canonZeroPair 2 i).2
    A * B = 0 ∧ B * A = 0 ∧ A ^ 2 = 0 ∧ B ^ 2 = 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ A + B + A * B ≠ 0 := by
  fin_cases i
  · refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, sq, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, sq, E_apply, Matrix.mul_apply],
            fun h => by have := congrFun (congrFun h 0) 2; simp [canonZeroPair, E_apply] at this,
            fun h => by have := congrFun (congrFun h 0) 3; simp [canonZeroPair, E_apply] at this,
            fun h => by have := congrFun (congrFun h 0) 2; simp [canonZeroPair, E_apply, Matrix.mul_apply] at this⟩
  · refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, sq, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, sq, E_apply, Matrix.mul_apply],
            fun h => by have := congrFun (congrFun h 0) 3; simp [canonZeroPair, E_apply] at this,
            fun h => by have := congrFun (congrFun h 1) 3; simp [canonZeroPair, E_apply] at this,
            fun h => by have := congrFun (congrFun h 0) 3; simp [canonZeroPair, E_apply, Matrix.mul_apply] at this⟩
  · refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, sq, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, sq, E_apply, Matrix.mul_apply],
            fun h => by have := congrFun (congrFun h 0) 2; simp [canonZeroPair, E_apply] at this,
            fun h => by have := congrFun (congrFun h 1) 3; simp [canonZeroPair, E_apply] at this,
            fun h => by have := congrFun (congrFun h 0) 2; simp [canonZeroPair, E_apply, Matrix.mul_apply] at this⟩
  · refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, sq, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, sq, E_apply, Matrix.mul_apply],
            fun h => by have := congrFun (congrFun h 0) 2; simp [canonZeroPair, E_apply] at this,
            fun h => by have := congrFun (congrFun h 0) 3; simp [canonZeroPair, E_apply] at this,
            fun h => by have := congrFun (congrFun h 0) 2; simp [canonZeroPair, E_apply, Matrix.mul_apply] at this⟩
  · refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, sq, E_apply, Matrix.mul_apply],
            by ext r c; fin_cases r <;> fin_cases c <;> simp [canonZeroPair, sq, E_apply, Matrix.mul_apply, Fin.sum_univ_four],
            fun h => by have := congrFun (congrFun h 0) 2; simp [canonZeroPair, E_apply] at this,
            fun h => by have := congrFun (congrFun h 0) 3; simp [canonZeroPair, E_apply] at this,
            fun h => by have := congrFun (congrFun h 0) 2; simp [canonZeroPair, E_apply, Matrix.mul_apply] at this⟩

def canonTwoPair : Fin 6 → Mat 2 × Mat 2
  | ⟨0, _⟩ => (E 0 2, E 0 3)
  | ⟨1, _⟩ => (E 0 3, E 1 3)
  | ⟨2, _⟩ => (E 0 2, E 1 3)
  | ⟨3, _⟩ => (E 0 2 + E 1 3, E 0 3)
  | ⟨4, _⟩ => (E 0 2 + E 1 3, E 0 3 + E 1 2 + E 1 3)
  | ⟨5, _⟩ => (E 0 2 + E 1 3, E 0 1 + E 2 3)

noncomputable def canonTwo (i : Fin 6) : Action 2 :=
  match i with
  | ⟨0, _⟩ =>
    let h := canonZeroPair_two_props ⟨0, by decide⟩
    mkActionTwo _ _ (h.1.trans h.2.1.symm) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  | ⟨1, _⟩ =>
    let h := canonZeroPair_two_props ⟨1, by decide⟩
    mkActionTwo _ _ (h.1.trans h.2.1.symm) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  | ⟨2, _⟩ =>
    let h := canonZeroPair_two_props ⟨2, by decide⟩
    mkActionTwo _ _ (h.1.trans h.2.1.symm) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  | ⟨3, _⟩ =>
    let h := canonZeroPair_two_props ⟨3, by decide⟩
    mkActionTwo _ _ (h.1.trans h.2.1.symm) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  | ⟨4, _⟩ =>
    let h := canonZeroPair_two_props ⟨4, by decide⟩
    mkActionTwo _ _ (h.1.trans h.2.1.symm) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  | ⟨5, _⟩ =>
    mkActionTwo (E 0 2 + E 1 3) (E 0 1 + E 2 3)
      (by ext r c; fin_cases r <;> fin_cases c <;> simp [E_apply, Matrix.mul_apply])
      (by ext r c; fin_cases r <;> fin_cases c <;> simp [sq, E_apply, Matrix.mul_apply])
      (by ext r c; fin_cases r <;> fin_cases c <;> simp [sq, E_apply, Matrix.mul_apply])
      (fun h => by have := congrFun (congrFun h 0) 2; simp [E_apply] at this)
      (fun h => by have := congrFun (congrFun h 0) 1; simp [E_apply] at this)
      (fun h => by have := congrFun (congrFun h 0) 2; simp [E_apply, Matrix.mul_apply] at this)

/-- Surjectivity onto `imageClass 2` for `p = 2` (6 canonical actions). -/
theorem surj_two (f : Action 2) : ∃ i : Fin 6, f ∈ imageClass 2 (canonTwo i) := by
  let M₀ : Mat 2 := (mulAutEquivGL (f.val e0)).val
  let M₁ : Mat 2 := (mulAutEquivGL (f.val e1)).val
  have hM₀2 : M₀ ^ 2 = 1 := by
    have h : (mulAutEquivGL (f.val e0)) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, e0_pow_p, map_one, map_one]
    exact congrArg Units.val h
  have hM₁2 : M₁ ^ 2 = 1 := by
    have h : (mulAutEquivGL (f.val e1)) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, e1_pow_p, map_one, map_one]
    exact congrArg Units.val h
  have hMcomm : M₀ * M₁ = M₁ * M₀ := by
    have h : mulAutEquivGL (f.val e0) * mulAutEquivGL (f.val e1) =
        mulAutEquivGL (f.val e1) * mulAutEquivGL (f.val e0) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, e0_mul_e1]
    exact congrArg Units.val h
  let A : Mat 2 := M₀ - 1
  let B : Mat 2 := M₁ - 1
  have hA2 : A ^ 2 = 0 := sub_one_pow_prime_eq_zero hM₀2
  have hB2 : B ^ 2 = 0 := sub_one_pow_prime_eq_zero hM₁2
  have hABcomm : A * B = B * A := by
    simp only [A, B, sub_mul, mul_sub, one_mul, mul_one, hMcomm]
    abel
  have hA0 : A ≠ 0 := by
    intro hA
    have hM : M₀ = 1 := sub_eq_zero.mp hA
    have hf : f.val e0 = f.val 1 := by
      apply mulAutEquivGL.injective
      rw [map_one, map_one]
      exact Units.ext hM
    have he : (e0 (p := 2)) = 1 := f.prop hf
    have : (Multiplicative.toAdd (e0 (p := 2))) 0 = 0 := by rw [he]; rfl
    simp [e0] at this
  have hB0 : B ≠ 0 := by
    intro hB
    have hM : M₁ = 1 := sub_eq_zero.mp hB
    have hf : f.val e1 = f.val 1 := by
      apply mulAutEquivGL.injective
      rw [map_one, map_one]
      exact Units.ext hM
    have he : (e1 (p := 2)) = 1 := f.prop hf
    have : (Multiplicative.toAdd (e1 (p := 2))) 1 = 0 := by rw [he]; rfl
    simp [e1] at this
  have hM₀_eq : M₀ = 1 + A := by simp [A]
  have hM₁_eq : M₁ = 1 + B := by simp [B]
  have hAB_ne : A + B + A * B ≠ 0 := by
    intro h0
    have hM : M₀ * M₁ = 1 := by
      rw [hM₀_eq, hM₁_eq]
      simp only [add_mul, mul_add, one_mul, mul_one]
      have : 1 + A + (B + A * B) = 1 + (A + B + A * B) := by abel
      rw [this, h0, add_zero]
    have hf : f.val (e0 * e1) = f.val 1 := by
      apply mulAutEquivGL.injective
      rw [map_mul, map_mul, map_one, map_one]
      exact Units.ext hM
    have he : (e0 (p := 2)) * e1 = 1 := f.prop hf
    have h0' : (Multiplicative.toAdd (α := Fin 2 → ZMod 2) ((e0 (p := 2)) * e1)) 0 = 0 := by
      rw [he]; rfl
    simp [e0, e1] at h0'
  by_cases hAB : A * B = 0
  · have hBA : B * A = 0 := hABcomm.symm.trans hAB
    have hli : ∀ a b : ZMod 2, a • A + b • B = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · simp only [zero_smul, zero_add, one_smul] at hab; exact absurd hab hB0
      · simp only [zero_smul, add_zero, one_smul] at hab; exact absurd hab hA0
      · simp only [one_smul] at hab
        rw [hAB, add_zero] at hAB_ne
        exact absurd hab hAB_ne
    rcases classify_zero_prod hA2 hB2 hAB hBA hli with ⟨i5, Q, hQA, hQB⟩
    let i6 : Fin 6 := ⟨i5.val, by omega⟩
    refine ⟨i6, imageClass_symm ?_⟩
    have hcanon_e0 : (mulAutEquivGL ((canonTwo i6).val e0)).val = 1 + (canonZeroPair 2 i5).1 := by
      fin_cases i5 <;> simp [i6, canonTwo, mkActionTwo, mkAction, mkHom_e0, unipUnitTwo, canonZeroPair]
    have hcanon_e1 : (mulAutEquivGL ((canonTwo i6).val e1)).val = 1 + (canonZeroPair 2 i5).2 := by
      fin_cases i5 <;> simp [i6, canonTwo, mkActionTwo, mkAction, mkHom_e1, unipUnitTwo, canonZeroPair]
    have hzero_c : (canonZeroPair 2 i5).1 * (canonZeroPair 2 i5).2 = 0 :=
      (canonZeroPair_two_props i5).1
    have hpow_comb : ∀ a b : ZMod 2,
        (1 + (canonZeroPair 2 i5).1) ^ a.val * (1 + (canonZeroPair 2 i5).2) ^ b.val =
          1 + a • (canonZeroPair 2 i5).1 + b • (canonZeroPair 2 i5).2 := by
      intro a b
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl
      · simp
      · simp [ZMod.val_one]
      · simp [ZMod.val_one]
      · simp only [ZMod.val_one, pow_one, one_smul, add_mul, mul_add, one_mul, mul_one,
          hzero_c, add_zero]
    apply mem_imageClass_of_conj_gens Q⁻¹
    · rcases mem_span_pair_iff.mp hQA with ⟨a, b, hab⟩
      refine ⟨a, b, ?_⟩
      rw [hcanon_e0, hcanon_e1, hpow_comb]
      change Q.inv * M₀ * Q.val = _
      rw [hM₀_eq, mul_add, add_mul, mul_one, Q.inv_val, hab, add_assoc]
    · rcases mem_span_pair_iff.mp hQB with ⟨a, b, hab⟩
      refine ⟨a, b, ?_⟩
      rw [hcanon_e0, hcanon_e1, hpow_comb]
      change Q.inv * M₁ * Q.val = _
      rw [hM₁_eq, mul_add, add_mul, mul_one, Q.inv_val, hab, add_assoc]
  · -- Regular-module case AB ≠ 0 → canonTwo 5
    have hex : ∃ v : Vec 2, (A * B).mulVec v ≠ 0 := by
      by_contra hall; push Not at hall
      apply hAB; apply Matrix.ext_of_mulVec_single; intro j
      rw [Matrix.zero_mulVec]; exact hall _
    rcases hex with ⟨v, hv⟩
    let v₀ := (A * B).mulVec v
    let v₁ := A.mulVec v
    let v₂ := B.mulVec v
    let vs : Fin 4 → Vec 2 := ![v₀, v₁, v₂, v]
    have hvs_li : LinearIndependent (ZMod 2) vs := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • v = 0 := by
        simpa [vs, Fin.sum_univ_four, add_assoc] using hc
      have hAv₀ : A.mulVec v₀ = 0 := by
        dsimp [v₀]; rw [Matrix.mulVec_mulVec, ← mul_assoc, ← sq, hA2, zero_mul, Matrix.zero_mulVec]
      have hBv₀ : B.mulVec v₀ = 0 := by
        dsimp [v₀]; rw [Matrix.mulVec_mulVec, hABcomm, ← mul_assoc, ← sq, hB2, zero_mul, Matrix.zero_mulVec]
      have hAv₁ : A.mulVec v₁ = 0 := by
        dsimp [v₁]; rw [Matrix.mulVec_mulVec, ← sq, hA2, Matrix.zero_mulVec]
      have hBv₂ : B.mulVec v₂ = 0 := by
        dsimp [v₂]; rw [Matrix.mulVec_mulVec, ← sq, hB2, Matrix.zero_mulVec]
      have hAv₂ : A.mulVec v₂ = v₀ := by
        dsimp [v₀, v₂]; rw [Matrix.mulVec_mulVec]
      have hBv₁ : B.mulVec v₁ = v₀ := by
        dsimp [v₀, v₁]; rw [Matrix.mulVec_mulVec, hABcomm]
      have hc3 : c 3 = 0 := by
        have h := congrArg (A * B).mulVec hsum
        have hABv₀ : (A * B).mulVec v₀ = 0 := by rw [← Matrix.mulVec_mulVec, hBv₀, Matrix.mulVec_zero]
        have hABv₁ : (A * B).mulVec v₁ = 0 := by rw [← Matrix.mulVec_mulVec, hBv₁, hAv₀]
        have hABv₂ : (A * B).mulVec v₂ = 0 := by rw [← Matrix.mulVec_mulVec, hBv₂, Matrix.mulVec_zero]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hABv₀, hABv₁, hABv₂, Matrix.mulVec_zero,
          smul_zero, zero_add] at h
        exact (smul_eq_zero.mp h).resolve_right hv
      rw [hc3, zero_smul, add_zero] at hsum
      have hc2 : c 2 = 0 := by
        have h := congrArg A.mulVec hsum
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hAv₀, hAv₁, hAv₂, Matrix.mulVec_zero,
          smul_zero, zero_add] at h
        exact (smul_eq_zero.mp h).resolve_right hv
      rw [hc2, zero_smul, add_zero] at hsum
      have hc1 : c 1 = 0 := by
        have h := congrArg B.mulVec hsum
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hBv₀, hBv₁, Matrix.mulVec_zero,
          smul_zero, zero_add] at h
        exact (smul_eq_zero.mp h).resolve_right hv
      rw [hc1, zero_smul, add_zero] at hsum
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv
      intro i; fin_cases i <;> assumption
    let Q := colMatUnit hvs_li
    have hQA : Q.inv * A * Q.val = E 0 2 + E 1 3 := by
      apply conj_colMat_eq hvs_li
      intro j; fin_cases j
      · have hAv₀ : A.mulVec v₀ = 0 := by
          dsimp [v₀]; rw [Matrix.mulVec_mulVec, ← mul_assoc, ← sq, hA2, zero_mul, Matrix.zero_mulVec]
        simp [vs, E_apply, hAv₀]
      · have hAv₁ : A.mulVec v₁ = 0 := by
          dsimp [v₁]; rw [Matrix.mulVec_mulVec, ← sq, hA2, Matrix.zero_mulVec]
        simp [vs, E_apply, hAv₁]
      · have hAv₂ : A.mulVec v₂ = v₀ := by dsimp [v₀, v₂]; rw [Matrix.mulVec_mulVec]
        simp [vs, E_apply, hAv₂]
      · simp [vs, E_apply, v₁]
    have hQB : Q.inv * B * Q.val = E 0 1 + E 2 3 := by
      apply conj_colMat_eq hvs_li
      intro j; fin_cases j
      · have hBv₀ : B.mulVec v₀ = 0 := by
          dsimp [v₀]; rw [Matrix.mulVec_mulVec, hABcomm, ← mul_assoc, ← sq, hB2, zero_mul, Matrix.zero_mulVec]
        simp [vs, E_apply, hBv₀]
      · have hBv₁ : B.mulVec v₁ = v₀ := by dsimp [v₀, v₁]; rw [Matrix.mulVec_mulVec, hABcomm]
        simp [vs, E_apply, hBv₁]
      · have hBv₂ : B.mulVec v₂ = 0 := by
          dsimp [v₂]; rw [Matrix.mulVec_mulVec, ← sq, hB2, Matrix.zero_mulVec]
        simp [vs, E_apply, hBv₂]
      · simp [vs, E_apply, v₂]
    refine ⟨⟨5, by decide⟩, imageClass_symm ?_⟩
    have hc50 : (mulAutEquivGL ((canonTwo ⟨5, by decide⟩).val e0)).val = 1 + (E 0 2 + E 1 3) := by
      simp [canonTwo, mkActionTwo, mkAction, mkHom_e0, unipUnitTwo]
    have hc51 : (mulAutEquivGL ((canonTwo ⟨5, by decide⟩).val e1)).val = 1 + (E 0 1 + E 2 3) := by
      simp [canonTwo, mkActionTwo, mkAction, mkHom_e1, unipUnitTwo]
    apply mem_imageClass_of_conj_gens Q⁻¹
    · refine ⟨1, 0, ?_⟩
      change Q.inv * M₀ * Q.val = _
      rw [hc50, hc51, hM₀_eq, mul_add, add_mul, mul_one, Q.inv_val, hQA]
      simp [ZMod.val_one]
    · refine ⟨0, 1, ?_⟩
      change Q.inv * M₁ * Q.val = _
      rw [hc50, hc51, hM₁_eq, mul_add, add_mul, mul_one, Q.inv_val, hQB]
      simp [ZMod.val_one]

/-! #### Odd Primes `p ≥ 3`: Size-3 Blocks (`C6–C10`), Size-4 Blocks (`C11–C12`), and Surjectivity -/

def J3 {p : ℕ} : Mat p := E 0 1 + E 1 2
def J4 {p : ℕ} : Mat p := E 0 1 + E 1 2 + E 2 3

noncomputable def canonOddPair (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : Fin 12 → Mat p × Mat p
  | ⟨0, _⟩ => (E 0 2, E 0 3)
  | ⟨1, _⟩ => (E 0 3, E 1 3)
  | ⟨2, _⟩ => (E 0 2, E 1 3)
  | ⟨3, _⟩ => (E 0 2 + E 1 3, E 0 3)
  | ⟨4, _⟩ => (E 0 2 + E 1 3, nonSq p hp2 • E 0 3 + E 1 2)
  | ⟨5, _⟩ => (J3, E 0 3)
  | ⟨6, _⟩ => (J3, E 0 2)
  | ⟨7, _⟩ => (J3, E 3 2)
  | ⟨8, _⟩ => (J3, E 0 3 - E 3 2)
  | ⟨9, _⟩ => (J3, E 0 3 - nonSq p hp2 • E 3 2)
  | ⟨10, _⟩ => (J4, E 0 3)
  | ⟨11, _⟩ => (J4, E 0 2 + E 1 3)

lemma canonZeroPair_eq_canonOddPair (hp2 : p ≠ 2) (i : Fin 5) :
    canonZeroPair p i = canonOddPair p hp2 ⟨i.val, by omega⟩ := by
  fin_cases i <;> simp [canonZeroPair, canonOddPair, hp2]

lemma J3_sq : (J3 (p := p)) ^ 2 = E 0 2 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [J3, sq, E_apply, Matrix.mul_apply]

lemma J3_cube : (J3 (p := p)) ^ 3 = 0 := by
  rw [pow_succ, J3_sq]
  ext r c; fin_cases r <;> fin_cases c <;> simp [J3, E_apply, Matrix.mul_apply]

lemma J4_sq : (J4 (p := p)) ^ 2 = E 0 2 + E 1 3 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [J4, sq, E_apply, Matrix.mul_apply]

lemma J4_cube : (J4 (p := p)) ^ 3 = E 0 3 := by
  rw [pow_succ, J4_sq]
  ext r c; fin_cases r <;> fin_cases c <;> simp [J4, E_apply, Matrix.mul_apply]

lemma J4_pow_four : (J4 (p := p)) ^ 4 = 0 := by
  rw [pow_succ, J4_cube]
  ext r c; fin_cases r <;> fin_cases c <;> simp [J4, E_apply, Matrix.mul_apply]

lemma pow_p_of_pow_le {M : Mat p} {k : ℕ} (hk : k ≤ p) (hM : M ^ k = 0) : M ^ p = 0 := by
  have h : M ^ p = M ^ k * M ^ (p - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [h, hM, zero_mul]

lemma canonOddPair_props (hp2 : p ≠ 2) (i : Fin 12) (hi : i.val < 10 ∨ p ≠ 3) :
    let X := (canonOddPair p hp2 i).1
    let Y := (canonOddPair p hp2 i).2
    X * Y = Y * X ∧ X ^ p = 0 ∧ Y ^ p = 0 ∧
      (∀ a b : ZMod p, a • X + b • Y = 0 → a = 0 ∧ b = 0) := by
  have hp3_le : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hp2_le : 2 ≤ p := by omega
  fin_cases i
  · -- 0: (E 0 2, E 0 3)
    refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, E_apply, Matrix.mul_apply],
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      fun a b h => ⟨by simpa [canonOddPair, E_apply] using congrFun (congrFun h 0) 2,
                    by simpa [canonOddPair, E_apply] using congrFun (congrFun h 0) 3⟩⟩
  · -- 1: (E 0 3, E 1 3)
    refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, E_apply, Matrix.mul_apply],
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      fun a b h => ⟨by simpa [canonOddPair, E_apply] using congrFun (congrFun h 0) 3,
                    by simpa [canonOddPair, E_apply] using congrFun (congrFun h 1) 3⟩⟩
  · -- 2: (E 0 2, E 1 3)
    refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, E_apply, Matrix.mul_apply],
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      fun a b h => ⟨by simpa [canonOddPair, E_apply] using congrFun (congrFun h 0) 2,
                    by simpa [canonOddPair, E_apply] using congrFun (congrFun h 1) 3⟩⟩
  · -- 3: (E 0 2 + E 1 3, E 0 3)
    refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, E_apply, Matrix.mul_apply],
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      fun a b h => ⟨by simpa [canonOddPair, E_apply] using congrFun (congrFun h 0) 2,
                    by simpa [canonOddPair, E_apply] using congrFun (congrFun h 0) 3⟩⟩
  · -- 4: (E 0 2 + E 1 3, d E 0 3 + E 1 2)
    refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, E_apply, Matrix.mul_apply],
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      fun a b h => ⟨by simpa [canonOddPair, E_apply] using congrFun (congrFun h 0) 2,
                    by simpa [canonOddPair, E_apply] using congrFun (congrFun h 1) 2⟩⟩
  · -- 5: (J3, E 0 3)
    refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, J3, E_apply, Matrix.mul_apply],
      pow_p_of_pow_le hp3_le J3_cube,
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      fun a b h => ⟨by simpa [canonOddPair, J3, E_apply] using congrFun (congrFun h 0) 1,
                    by simpa [canonOddPair, J3, E_apply] using congrFun (congrFun h 0) 3⟩⟩
  · -- 6: (J3, E 0 2)
    refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, J3, E_apply, Matrix.mul_apply],
      pow_p_of_pow_le hp3_le J3_cube,
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      fun a b h => ⟨by simpa [canonOddPair, J3, E_apply] using congrFun (congrFun h 0) 1,
                    by simpa [canonOddPair, J3, E_apply] using congrFun (congrFun h 0) 2⟩⟩
  · -- 7: (J3, E 3 2)
    refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, J3, E_apply, Matrix.mul_apply],
      pow_p_of_pow_le hp3_le J3_cube,
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      fun a b h => ⟨by simpa [canonOddPair, J3, E_apply] using congrFun (congrFun h 0) 1,
                    by simpa [canonOddPair, J3, E_apply] using congrFun (congrFun h 3) 2⟩⟩
  · -- 8: (J3, E 0 3 - E 3 2)
    refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, J3, E_apply, Matrix.mul_apply],
      pow_p_of_pow_le hp3_le J3_cube,
      pow_p_of_pow_le hp3_le (by
        have hsq : (E (p := p) 0 3 - E 3 2) ^ 2 = -(E 0 2) := by
          ext r c; fin_cases r <;> fin_cases c <;> simp [sq, E_apply, Matrix.mul_apply]
        change (E 0 3 - E 3 2) ^ 3 = 0
        rw [pow_succ, hsq]
        ext r c; fin_cases r <;> fin_cases c <;> simp [E_apply, Matrix.mul_apply]),
      fun a b h => ⟨by simpa [canonOddPair, J3, E_apply] using congrFun (congrFun h 0) 1,
                    by simpa [canonOddPair, J3, E_apply] using congrFun (congrFun h 0) 3⟩⟩
  · -- 9: (J3, E 0 3 - d E 3 2)
    refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, J3, E_apply, Matrix.mul_apply],
      pow_p_of_pow_le hp3_le J3_cube,
      pow_p_of_pow_le hp3_le (by
        have hsq : (E (p := p) 0 3 - nonSq p hp2 • E 3 2) ^ 2 = -(nonSq p hp2 • E 0 2) := by
          ext r c; fin_cases r <;> fin_cases c <;> simp [sq, E_apply, Matrix.mul_apply]
        change (E 0 3 - nonSq p hp2 • E 3 2) ^ 3 = 0
        rw [pow_succ, hsq]
        ext r c; fin_cases r <;> fin_cases c <;> simp [E_apply, Matrix.mul_apply]),
      fun a b h => ⟨by simpa [canonOddPair, J3, E_apply] using congrFun (congrFun h 0) 1,
                    by simpa [canonOddPair, J3, E_apply] using congrFun (congrFun h 0) 3⟩⟩
  · -- 10: (J4, E 0 3), p ≥ 5
    have hp4 : 4 ≤ p := by
      rcases hi with h | h
      · simp at h
      · omega
    refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, J4, E_apply, Matrix.mul_apply],
      pow_p_of_pow_le hp4 J4_pow_four,
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      fun a b h => ⟨by simpa [canonOddPair, J4, E_apply] using congrFun (congrFun h 0) 1,
                    by simpa [canonOddPair, J4, E_apply] using congrFun (congrFun h 0) 3⟩⟩
  · -- 11: (J4, E 0 2 + E 1 3), p ≥ 5
    have hp4 : 4 ≤ p := by
      rcases hi with h | h
      · simp at h
      · omega
    refine ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, J4, E_apply, Matrix.mul_apply],
      pow_p_of_pow_le hp4 J4_pow_four,
      pow_p_of_pow_le hp2_le (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply]),
      fun a b h => ⟨by simpa [canonOddPair, J4, E_apply] using congrFun (congrFun h 0) 1,
                    by simpa [canonOddPair, J4, E_apply] using congrFun (congrFun h 0) 2⟩⟩

noncomputable def canonThree (i : Fin 10) : Action 3 :=
  let h := canonOddPair_props (p := 3) (by decide) ⟨i.val, by omega⟩ (Or.inl i.isLt)
  mkActionOdd (by decide) _ _ h.1 h.2.1 h.2.2.1 h.2.2.2

noncomputable def canonGe5 (hp2 : p ≠ 2) (hp3 : p ≠ 3) (i : Fin 12) : Action p :=
  let h := canonOddPair_props (p := p) hp2 i (Or.inr hp3)
  mkActionOdd hp2 _ _ h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Put any 4×4 matrix `X` with `X^2 ≠ 0, X^3 = 0` into `J3 = E 0 1 + E 1 2`. -/
lemma conj_to_J3 {X : Mat p} (hX2 : X ^ 2 ≠ 0) (hX3 : X ^ 3 = 0) :
    ∃ P : GL4 p, P.inv * X * P.val = J3 := by
  have hex : ∃ v : Vec p, (X ^ 2).mulVec v ≠ 0 := by
    by_contra hall; push Not at hall
    apply hX2; apply Matrix.ext_of_mulVec_single; intro j
    rw [Matrix.zero_mulVec]; exact hall _
  rcases hex with ⟨v, hv⟩
  let v₀ := (X ^ 2).mulVec v
  let v₁ := X.mulVec v
  let v₂ := v
  have hXv₀ : X.mulVec v₀ = 0 := by
    dsimp [v₀]; rw [Matrix.mulVec_mulVec, ← pow_succ', hX3, Matrix.zero_mulVec]
  have hXv₁ : X.mulVec v₁ = v₀ := by
    dsimp [v₀, v₁]; rw [Matrix.mulVec_mulVec, ← sq]
  have hX2v₁ : (X ^ 2).mulVec v₁ = 0 := by
    dsimp [v₁]; rw [Matrix.mulVec_mulVec, ← pow_succ, hX3, Matrix.zero_mulVec]
  have hX2v₀ : (X ^ 2).mulVec v₀ = 0 := by
    rw [sq, ← Matrix.mulVec_mulVec, hXv₀, Matrix.mulVec_zero]
  have hv012_li : ∀ c₀ c₁ c₂ : ZMod p, c₀ • v₀ + c₁ • v₁ + c₂ • v₂ = 0 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro c₀ c₁ c₂ hsum
    have hc₂ : c₂ = 0 := by
      have h := congrArg (X ^ 2).mulVec hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hX2v₀, hX2v₁, Matrix.mulVec_zero,
        smul_zero, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hv
    rw [hc₂, zero_smul, add_zero] at hsum
    have hc₁ : c₁ = 0 := by
      have h := congrArg X.mulVec hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hXv₀, hXv₁, Matrix.mulVec_zero,
        smul_zero, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hv
    rw [hc₁, zero_smul, add_zero] at hsum
    have hc₀ : c₀ = 0 := (smul_eq_zero.mp hsum).resolve_right hv
    exact ⟨hc₀, hc₁, hc₂⟩
  -- Pick w ∉ span {v₀, v₁, v₂}
  let S : Submodule (ZMod p) (Vec p) := Submodule.span (ZMod p) ({v₀, v₁, v₂} : Set (Vec p))
  have hSne : S ≠ ⊤ := by
    intro htop
    have hdimS : Module.finrank (ZMod p) S ≤ 3 := by
      classical
      calc Module.finrank (ZMod p) S
          ≤ ({v₀, v₁, v₂} : Set (Vec p)).toFinset.card := finrank_span_le_card _
        _ ≤ 3 := by
          have h1 : ({v₀, v₁, v₂} : Finset (Vec p)).card ≤ 3 := by
            calc ({v₀, v₁, v₂} : Finset (Vec p)).card
                ≤ ({v₁, v₂} : Finset (Vec p)).card + 1 := Finset.card_insert_le _ _
              _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
          simpa using h1
    have h4 : Module.finrank (ZMod p) S = 4 := by rw [htop]; simp
    omega
  have hex_w : ∃ w : Vec p, w ∉ S := by
    by_contra hall; push Not at hall
    exact hSne (eq_top_iff.mpr fun w _ => hall w)
  rcases hex_w with ⟨w, hw_not⟩
  let ws : Fin 4 → Vec p := ![v₀, v₁, v₂, w]
  have hws_li : LinearIndependent (ZMod p) ws := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • w = 0 := by
      simpa [ws, Fin.sum_univ_four, add_assoc] using hc
    have hc3 : c 3 = 0 := by
      by_contra hc3
      apply hw_not
      have h1 : c 3 • w = -(c 0 • v₀ + c 1 • v₁ + c 2 • v₂) := eq_neg_of_add_eq_zero_right hsum
      have h2 : w = (-(c 3)⁻¹) • (c 0 • v₀ + c 1 • v₁ + c 2 • v₂) := by
        rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hc3, one_smul]
      rw [h2]
      exact S.smul_mem _ (S.add_mem (S.add_mem (S.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (S.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
        (S.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))))
    rw [hc3, zero_smul, add_zero] at hsum
    obtain ⟨hc0, hc1, hc2⟩ := hv012_li (c 0) (c 1) (c 2) hsum
    intro i; fin_cases i <;> assumption
  -- Express X w in basis ![v₀, v₁, v₂, w]
  have hXw_mem : X.mulVec w ∈ Submodule.span (ZMod p) (Set.range ws) := by
    rw [four_vec_span_of_linIndep hws_li]; exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hXw_mem
  rcases hXw_mem with ⟨α, hα⟩
  have hXw : X.mulVec w = α 0 • v₀ + α 1 • v₁ + α 2 • v₂ + α 3 • w := by
    simpa [ws, Fin.sum_univ_four, add_assoc] using hα.symm
  have hX2w : (X ^ 2).mulVec w =
      (α 1 + α 3 * α 0) • v₀ + (α 2 + α 3 * α 1) • v₁ + (α 3 * α 2) • v₂ + (α 3 * α 3) • w := by
    rw [sq, ← Matrix.mulVec_mulVec, hXw]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hXv₀, hXv₁, smul_zero, zero_add]
    change α 1 • v₀ + α 2 • v₁ + α 3 • X.mulVec w = _
    rw [hXw]
    ext i; simp; ring
  have hX3w : (0 : Vec p) =
      (α 2 + α 3 * α 1 + α 3 * α 3 * α 0) • v₀ +
      (α 3 * α 2 + α 3 * α 3 * α 1) • v₁ +
      (α 3 * α 3 * α 2) • v₂ + (α 3 ^ 3) • w := by
    have h0 : (X ^ 3).mulVec w = 0 := by rw [hX3, Matrix.zero_mulVec]
    rw [← h0, pow_succ', ← Matrix.mulVec_mulVec, hX2w]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hXv₀, hXv₁, smul_zero, zero_add]
    change (α 2 + α 3 * α 1) • v₀ + (α 3 * α 2) • v₁ + (α 3 * α 3) • X.mulVec w = _
    rw [hXw]
    ext i; simp; ring
  have hcoeff := Fintype.linearIndependent_iff.mp hws_li
    ![α 2 + α 3 * α 1 + α 3 * α 3 * α 0, α 3 * α 2 + α 3 * α 3 * α 1, α 3 * α 3 * α 2, α 3 ^ 3]
    (by simpa [ws, Fin.sum_univ_four, add_assoc] using hX3w.symm)
  have hα3 : α 3 = 0 := eq_zero_of_pow_eq_zero (hcoeff 3)
  have hα2 : α 2 = 0 := by
    have h0 := hcoeff 0
    simpa [hα3] using h0
  rw [hα2, hα3, zero_smul, zero_smul, add_zero, add_zero] at hXw
  -- Set v₃ := w - α 0 • v₁ - α 1 • v₂ so X v₃ = 0
  let v₃ : Vec p := w - α 0 • v₁ - α 1 • v₂
  have hXv₃ : X.mulVec v₃ = 0 := by
    dsimp [v₃]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hXv₁]
    change X.mulVec w - α 0 • v₀ - α 1 • v₁ = 0
    rw [hXw]; abel
  let vs : Fin 4 → Vec p := ![v₀, v₁, v₂, v₃]
  have hvs_li : LinearIndependent (ZMod p) vs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • v₃ = 0 := by
      simpa [vs, Fin.sum_univ_four, add_assoc] using hc
    have hsum' : c 0 • v₀ + (c 1 - c 3 * α 0) • v₁ + (c 2 - c 3 * α 1) • v₂ + c 3 • w = 0 := by
      have : c 0 • v₀ + (c 1 - c 3 * α 0) • v₁ + (c 2 - c 3 * α 1) • v₂ + c 3 • w =
          c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • v₃ := by
        dsimp [v₃]; ext i; simp; ring
      rw [this, hsum]
    have hzero := Fintype.linearIndependent_iff.mp hws_li
      ![c 0, c 1 - c 3 * α 0, c 2 - c 3 * α 1, c 3]
      (by simpa [ws, Fin.sum_univ_four, add_assoc] using hsum')
    have hc3 : c 3 = 0 := hzero 3
    have hc0 : c 0 = 0 := hzero 0
    have hc1 : c 1 = 0 := by have := hzero 1; simpa [hc3] using this
    have hc2 : c 2 = 0 := by have := hzero 2; simpa [hc3] using this
    intro i; fin_cases i <;> assumption
  refine ⟨colMatUnit hvs_li, ?_⟩
  apply conj_colMat_eq hvs_li
  intro j; fin_cases j
  · simp [vs, J3, E_apply, hXv₀]
  · simp [vs, J3, E_apply, hXv₁]
  · simp [vs, J3, E_apply, v₁, v₂]
  · simp [vs, J3, E_apply, hXv₃]

/-- Normal form of any nilpotent matrix commuting with `J3`. -/
lemma cent_J3_nilp {Y : Mat p} (hcomm : J3 * Y = Y * J3) (hY3 : Y ^ 3 = 0) :
    Y = Y 0 1 • J3 + Y 0 2 • E 0 2 + Y 0 3 • E 0 3 + Y 3 2 • E 3 2 := by
  have he : ∀ r c : Fin 4, (J3 * Y : Mat p) r c = (Y * J3 : Mat p) r c :=
    fun r c => congrFun (congrFun hcomm r) c
  have h10 : Y 1 0 = 0 := by simpa [J3, E_apply, Matrix.mul_apply] using he 0 0
  have h20 : Y 2 0 = 0 := by simpa [J3, E_apply, Matrix.mul_apply] using he 1 0
  have h21 : Y 2 1 = 0 := by simpa [J3, E_apply, Matrix.mul_apply, h10] using he 1 1
  have h13 : Y 1 3 = 0 := by simpa [J3, E_apply, Matrix.mul_apply] using he 0 3
  have h23 : Y 2 3 = 0 := by simpa [J3, E_apply, Matrix.mul_apply] using he 1 3
  have h30 : Y 3 0 = 0 := by simpa [J3, E_apply, Matrix.mul_apply] using (he 3 1).symm
  have h31 : Y 3 1 = 0 := by simpa [J3, E_apply, Matrix.mul_apply] using (he 3 2).symm
  have h11 : Y 1 1 = Y 0 0 := by simpa [J3, E_apply, Matrix.mul_apply] using he 0 1
  have h22 : Y 2 2 = Y 1 1 := by simpa [J3, E_apply, Matrix.mul_apply] using he 1 2
  have h12 : Y 1 2 = Y 0 1 := by simpa [J3, E_apply, Matrix.mul_apply] using he 0 2
  have h00 : Y 0 0 = 0 := by
    have h0 := congrFun (congrFun hY3 0) 0
    have hpow : (Y ^ 3) 0 0 = Y 0 0 ^ 3 := by
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four, h10, h20, h30, h21, h31]
    rw [hpow] at h0
    exact eq_zero_of_pow_eq_zero h0
  have h33 : Y 3 3 = 0 := by
    have h3 := congrFun (congrFun hY3 3) 3
    have hpow : (Y ^ 3) 3 3 = Y 3 3 ^ 3 := by
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four, h13, h23, h30, h31, h20]
    rw [hpow] at h3
    exact eq_zero_of_pow_eq_zero h3
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [J3, E_apply, h10, h20, h21, h13, h23, h30, h31, h11, h22, h12, h00, h33]

/-- Classification of size-3 block commuting nilpotent 2-dim subspaces (`C6–C10`) for odd `p`. -/
theorem classify_size3 (hp2 : p ≠ 2) {X Y : Mat p} (hcomm : X * Y = Y * X)
    (hX2 : X ^ 2 ≠ 0) (hX3 : X ^ 3 = 0) (hY3 : Y ^ 3 = 0) :
    ∃ (i : Fin 10) (Q : GL4 p),
      Q.inv * X * Q.val ∈ Submodule.span (ZMod p) ({(canonOddPair p hp2 ⟨i.val, by omega⟩).1,
        (canonOddPair p hp2 ⟨i.val, by omega⟩).2} : Set (Mat p)) ∧
      Q.inv * Y * Q.val ∈ Submodule.span (ZMod p) ({(canonOddPair p hp2 ⟨i.val, by omega⟩).1,
        (canonOddPair p hp2 ⟨i.val, by omega⟩).2} : Set (Mat p)) := by
  rcases conj_to_J3 hX2 hX3 with ⟨P₀, hP₀X⟩
  let Y' : Mat p := P₀.inv * Y * P₀.val
  have hY'_comm : J3 * Y' = Y' * J3 := by
    rw [← hP₀X]; dsimp [Y']
    calc P₀.inv * X * P₀.val * (P₀.inv * Y * P₀.val) = P₀.inv * (X * Y) * P₀.val := by simp [mul_assoc]
      _ = P₀.inv * (Y * X) * P₀.val := by rw [hcomm]
      _ = P₀.inv * Y * P₀.val * (P₀.inv * X * P₀.val) := by simp [mul_assoc]
  have hY'3 : Y' ^ 3 = 0 := by
    have hpow : Y' ^ 3 = P₀.inv * Y ^ 3 * P₀.val := by simp [Y', pow_succ, mul_assoc]
    rw [hpow, hY3, mul_zero, zero_mul]
  have hY'_form := cent_J3_nilp hY'_comm hY'3
  let μ := Y' 0 1
  let a := Y' 0 2
  let b := Y' 0 3
  let c := Y' 3 2
  let Y'' : Mat p := a • E 0 2 + b • E 0 3 + c • E 3 2
  have hY'_eq : Y' = μ • J3 + Y'' := by
    dsimp [μ, a, b, c, Y'']
    rw [← add_assoc, ← add_assoc]
    exact hY'_form
  have finish : ∀ (i : Fin 10) (Q₁ : GL4 p),
      Q₁.inv * J3 * Q₁.val = J3 →
      Q₁.inv * Y'' * Q₁.val ∈ Submodule.span (ZMod p) ({(canonOddPair p hp2 ⟨i.val, by omega⟩).1,
        (canonOddPair p hp2 ⟨i.val, by omega⟩).2} : Set (Mat p)) →
      (canonOddPair p hp2 ⟨i.val, by omega⟩).1 = J3 →
      ∃ (j : Fin 10) (Q : GL4 p),
        Q.inv * X * Q.val ∈ Submodule.span (ZMod p) ({(canonOddPair p hp2 ⟨j.val, by omega⟩).1,
          (canonOddPair p hp2 ⟨j.val, by omega⟩).2} : Set (Mat p)) ∧
        Q.inv * Y * Q.val ∈ Submodule.span (ZMod p) ({(canonOddPair p hp2 ⟨j.val, by omega⟩).1,
          (canonOddPair p hp2 ⟨j.val, by omega⟩).2} : Set (Mat p)) := by
    intro i Q₁ hQ₁J hQ₁Y hfst
    refine ⟨i, P₀ * Q₁, ?_, ?_⟩
    · have hXeq : (P₀ * Q₁).inv * X * (P₀ * Q₁).val = J3 := by
        simp only [Units.val_mul, Units.inv_eq_val_inv, mul_inv_rev]
        calc Q₁.inv * P₀.inv * X * (P₀.val * Q₁.val) = Q₁.inv * (P₀.inv * X * P₀.val) * Q₁.val := by
              simp [mul_assoc]
          _ = J3 := by rw [hP₀X, hQ₁J]
      rw [hXeq, ← hfst]; exact Submodule.subset_span (Set.mem_insert _ _)
    · have hYeq : (P₀ * Q₁).inv * Y * (P₀ * Q₁).val = μ • J3 + Q₁.inv * Y'' * Q₁.val := by
        simp only [Units.val_mul, Units.inv_eq_val_inv, mul_inv_rev]
        calc Q₁.inv * P₀.inv * Y * (P₀.val * Q₁.val) = Q₁.inv * Y' * Q₁.val := by
              simp [Y', mul_assoc]
          _ = Q₁.inv * (μ • J3 + Y'') * Q₁.val := by rw [hY'_eq]
          _ = μ • (Q₁.inv * J3 * Q₁.val) + Q₁.inv * Y'' * Q₁.val := by simp [mul_add, add_mul]
          _ = μ • J3 + Q₁.inv * Y'' * Q₁.val := by rw [hQ₁J]
      rw [hYeq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ μ (hfst ▸ Submodule.subset_span (Set.mem_insert _ _))) hQ₁Y
  -- Fast algebraic units in Cent(J3) via E_mul_E!
  let mkE03Unit (t : ZMod p) : GL4 p :=
    { val := 1 + t • E 0 3
      inv := 1 - t • E 0 3
      val_inv := by
        simp only [add_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, E_mul_E]
        simp
      inv_val := by
        simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, E_mul_E]
        simp }
  let mkE32Unit (t : ZMod p) : GL4 p :=
    { val := 1 - t • E 3 2
      inv := 1 + t • E 3 2
      val_inv := by
        simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, E_mul_E]
        simp
      inv_val := by
        simp only [add_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, E_mul_E]
        simp }
  have hE03_J3 : ∀ t : ZMod p, (mkE03Unit t).inv * J3 * (mkE03Unit t).val = J3 := by
    intro t
    simp only [mkE03Unit, J3, sub_mul, add_mul, mul_add, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, E_mul_E]
    simp
  have hE32_J3 : ∀ t : ZMod p, (mkE32Unit t).inv * J3 * (mkE32Unit t).val = J3 := by
    intro t
    simp only [mkE32Unit, J3, add_mul, mul_add, mul_sub, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, E_mul_E]
    simp
  have hE03_Y'' : ∀ t : ZMod p,
      (mkE03Unit t).inv * Y'' * (mkE03Unit t).val = (a - t * c) • E 0 2 + b • E 0 3 + c • E 3 2 := by
    intro t
    simp only [mkE03Unit, Y'', sub_mul, add_mul, mul_add, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, E_mul_E]
    simp only [Fin.isValue, show (3 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      ↓reduceIte, zero_mul, E_mul_E, smul_zero, sub_zero]
    rw [sub_smul, mul_comm t c]
    abel
  have hE32_Y''_c0 (hc : c = 0) : ∀ t : ZMod p,
      (mkE32Unit t).inv * Y'' * (mkE32Unit t).val = (a - b * t) • E 0 2 + b • E 0 3 := by
    intro t
    simp only [mkE32Unit, Y'', hc, zero_smul, add_zero, add_mul, mul_add, mul_sub,
      one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, E_mul_E]
    simp only [Fin.isValue, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 3 by decide,
      ↓reduceIte, zero_mul, smul_zero, add_zero, zero_add]
    rw [sub_smul, mul_comm b t]
    abel
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · apply finish ⟨6, by decide⟩ 1 (by simp) _ rfl
      have hY'' : (1 : GL4 p).inv * Y'' * (1 : GL4 p).val = a • E 0 2 := by
        simp [Y'', hb, hc]
      rw [hY'', mem_span_pair_iff]
      exact ⟨0, a, by simp [canonOddPair]⟩
    · let Q₁ := mkE03Unit (a * c⁻¹)
      apply finish ⟨7, by decide⟩ Q₁ (hE03_J3 _) _ rfl
      have hY'' : Q₁.inv * Y'' * Q₁.val = c • E 3 2 := by
        rw [hE03_Y'', hb, zero_smul, add_zero, mul_assoc, inv_mul_cancel₀ hc, mul_one,
          sub_self, zero_smul, zero_add]
      rw [hY'', mem_span_pair_iff]
      exact ⟨0, c, by simp [canonOddPair]⟩
  · by_cases hc : c = 0
    · let Q₁ := mkE32Unit (a * b⁻¹)
      apply finish ⟨5, by decide⟩ Q₁ (hE32_J3 _) _ rfl
      have hY'' : Q₁.inv * Y'' * Q₁.val = b • E 0 3 := by
        rw [hE32_Y''_c0 hc]
        have hbt : b * (a * b⁻¹) = a := by rw [mul_comm a b⁻¹, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
        rw [hbt, sub_self, zero_smul, zero_add]
      rw [hY'', mem_span_pair_iff]
      exact ⟨0, b, by simp [canonOddPair]⟩
    · let Q₁ := mkE03Unit (a * c⁻¹)
      have hQ₁J : Q₁.inv * J3 * Q₁.val = J3 := hE03_J3 _
      have hQ₁Y : Q₁.inv * Y'' * Q₁.val = b • E 0 3 + c • E 3 2 := by
        rw [hE03_Y'', mul_assoc, inv_mul_cancel₀ hc, mul_one, sub_self, zero_smul, zero_add]
      let mkScale (s : ZMod p) (hs : s ≠ 0) : GL4 p :=
        { val := 1 + (s - 1) • E 3 3
          inv := 1 + (s⁻¹ - 1) • E 3 3
          val_inv := by
            simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, E_mul_E, ↓reduceIte]
            have hcoeff : (s - 1) + ((s⁻¹ - 1) + (s⁻¹ - 1) * (s - 1)) = 0 := by
              have h1 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
              linear_combination h1
            rw [add_assoc, ← add_smul, ← add_smul, hcoeff, zero_smul, add_zero]
          inv_val := by
            simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, E_mul_E, ↓reduceIte]
            have hcoeff : (s⁻¹ - 1) + ((s - 1) + (s - 1) * (s⁻¹ - 1)) = 0 := by
              have h1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
              linear_combination h1
            rw [add_assoc, ← add_smul, ← add_smul, hcoeff, zero_smul, add_zero] }
      have hscaleJ : ∀ (s : ZMod p) (hs : s ≠ 0),
          (mkScale s hs).inv * J3 * (mkScale s hs).val = J3 := by
        intro s hs
        simp only [mkScale, J3, add_mul, mul_add, one_mul, mul_one,
          Matrix.smul_mul, Matrix.mul_smul, E_mul_E]
        simp
      have hscaleY : ∀ (s : ZMod p) (hs : s ≠ 0),
          (mkScale s hs).inv * (b • E 0 3 + c • E 3 2) * (mkScale s hs).val =
            (b * s) • E 0 3 + (c * s⁻¹) • E 3 2 := by
        intro s hs
        simp only [mkScale, add_mul, mul_add, one_mul, mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, E_mul_E]
        simp only [Fin.isValue, show (3 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 3 by decide,
          ↓reduceIte, zero_mul, E_mul_E, smul_zero, add_zero]
        have h1 : b • E (p := p) 0 3 + ((s - 1) * b) • E 0 3 = (b * s) • E 0 3 := by
          rw [← add_smul]; congr 1; ring
        have h2 : c • E (p := p) 3 2 + (c * (s⁻¹ - 1)) • E 3 2 = (c * s⁻¹) • E 3 2 := by
          rw [← add_smul]; congr 1; ring
        calc b • E 0 3 + (c • E 3 2 + (c * (s⁻¹ - 1)) • E 3 2) + ((s - 1) * b) • E 0 3
            = (b • E 0 3 + ((s - 1) * b) • E 0 3) + (c • E 3 2 + (c * (s⁻¹ - 1)) • E 3 2) := by abel
          _ = (b * s) • E 0 3 + (c * s⁻¹) • E 3 2 := by rw [h1, h2]
      let q : ZMod p := -c * b⁻¹
      have hq0 : q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc) (inv_ne_zero hb)
      by_cases hsq : ∃ s : ZMod p, s ^ 2 = q
      · rcases hsq with ⟨s, hs⟩
        have hs0 : s ≠ 0 := by intro h0; subst h0; simp at hs; exact hq0 hs.symm
        let Q₂ := mkScale s hs0
        apply finish ⟨8, by decide⟩ (Q₁ * Q₂)
          (by
            simp only [Units.val_mul, Units.inv_eq_val_inv, mul_inv_rev]
            calc Q₂.inv * Q₁.inv * J3 * (Q₁.val * Q₂.val) = Q₂.inv * (Q₁.inv * J3 * Q₁.val) * Q₂.val := by
                  simp [mul_assoc]
              _ = J3 := by rw [hQ₁J, hscaleJ s hs0])
          _ rfl
        have hY_conj : (Q₁ * Q₂).inv * Y'' * (Q₁ * Q₂).val = (b * s) • (E 0 3 - E 3 2) := by
          simp only [Units.val_mul, Units.inv_eq_val_inv, mul_inv_rev]
          calc Q₂.inv * Q₁.inv * Y'' * (Q₁.val * Q₂.val)
              = Q₂.inv * (Q₁.inv * Y'' * Q₁.val) * Q₂.val := by simp [mul_assoc]
            _ = (b * s) • E 0 3 + (c * s⁻¹) • E 3 2 := by rw [hQ₁Y, hscaleY s hs0]
            _ = (b * s) • (E 0 3 - E 3 2) := by
                have hcs : c * s⁻¹ = -(b * s) := by
                  have h1 : b * s ^ 2 = -c := by rw [hs]; dsimp [q]; field_simp
                  field_simp
                  linear_combination h1
                rw [hcs, smul_sub, neg_smul, sub_eq_add_neg]
        rw [hY_conj, mem_span_pair_iff]
        exact ⟨0, b * s, by simp [canonOddPair]⟩
      · push Not at hsq
        rcases nonsquare_div_isSquare hp2 hq0 hsq with ⟨s, hs0, hqs⟩
        let Q₂ := mkScale s hs0
        apply finish ⟨9, by decide⟩ (Q₁ * Q₂)
          (by
            simp only [Units.val_mul, Units.inv_eq_val_inv, mul_inv_rev]
            calc Q₂.inv * Q₁.inv * J3 * (Q₁.val * Q₂.val) = Q₂.inv * (Q₁.inv * J3 * Q₁.val) * Q₂.val := by
                  simp [mul_assoc]
              _ = J3 := by rw [hQ₁J, hscaleJ s hs0])
          _ rfl
        have hY_conj : (Q₁ * Q₂).inv * Y'' * (Q₁ * Q₂).val =
            (b * s) • (E 0 3 - nonSq p hp2 • E 3 2) := by
          simp only [Units.val_mul, Units.inv_eq_val_inv, mul_inv_rev]
          calc Q₂.inv * Q₁.inv * Y'' * (Q₁.val * Q₂.val)
              = Q₂.inv * (Q₁.inv * Y'' * Q₁.val) * Q₂.val := by simp [mul_assoc]
            _ = (b * s) • E 0 3 + (c * s⁻¹) • E 3 2 := by rw [hQ₁Y, hscaleY s hs0]
            _ = (b * s) • (E 0 3 - nonSq p hp2 • E 3 2) := by
                have hcs : c * s⁻¹ = -(b * s * nonSq p hp2) := by
                  have h1 : b * (nonSq p hp2 * s ^ 2) = -c := by
                    rw [← hqs]; dsimp [q]; field_simp
                  field_simp
                  linear_combination h1
                rw [hcs, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
        rw [hY_conj, mem_span_pair_iff]
        exact ⟨0, b * s, by simp [canonOddPair]⟩

/-- Put any 4×4 matrix `X` with `X^3 ≠ 0, X^4 = 0` into `J4 = E 0 1 + E 1 2 + E 2 3`. -/
lemma conj_to_J4 {X : Mat p} (hX3 : X ^ 3 ≠ 0) (hX4 : X ^ 4 = 0) :
    ∃ P : GL4 p, P.inv * X * P.val = J4 := by
  have hex : ∃ v : Vec p, (X ^ 3).mulVec v ≠ 0 := by
    by_contra hall; push Not at hall
    apply hX3; apply Matrix.ext_of_mulVec_single; intro j
    rw [Matrix.zero_mulVec]; exact hall _
  rcases hex with ⟨v, hv⟩
  let v₀ := (X ^ 3).mulVec v
  let v₁ := (X ^ 2).mulVec v
  let v₂ := X.mulVec v
  let v₃ := v
  have hXv₀ : X.mulVec v₀ = 0 := by
    dsimp [v₀]; rw [Matrix.mulVec_mulVec, ← pow_succ', hX4, Matrix.zero_mulVec]
  have hXv₁ : X.mulVec v₁ = v₀ := by dsimp [v₀, v₁]; rw [Matrix.mulVec_mulVec, ← pow_succ']
  have hXv₂ : X.mulVec v₂ = v₁ := by dsimp [v₁, v₂]; rw [Matrix.mulVec_mulVec, ← sq]
  have hX2v₀ : (X ^ 2).mulVec v₀ = 0 := by rw [sq, ← Matrix.mulVec_mulVec, hXv₀, Matrix.mulVec_zero]
  have hX2v₁ : (X ^ 2).mulVec v₁ = 0 := by rw [sq, ← Matrix.mulVec_mulVec, hXv₁, hXv₀]
  have hX2v₂ : (X ^ 2).mulVec v₂ = v₀ := by rw [sq, ← Matrix.mulVec_mulVec, hXv₂, hXv₁]
  have hX3v₀ : (X ^ 3).mulVec v₀ = 0 := by rw [pow_succ', ← Matrix.mulVec_mulVec, hX2v₀, Matrix.mulVec_zero]
  have hX3v₁ : (X ^ 3).mulVec v₁ = 0 := by rw [pow_succ', ← Matrix.mulVec_mulVec, hX2v₁, Matrix.mulVec_zero]
  have hX3v₂ : (X ^ 3).mulVec v₂ = 0 := by rw [pow_succ', ← Matrix.mulVec_mulVec, hX2v₂, hXv₀]
  let vs : Fin 4 → Vec p := ![v₀, v₁, v₂, v₃]
  have hvs_li : LinearIndependent (ZMod p) vs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • v₃ = 0 := by
      simpa [vs, Fin.sum_univ_four, add_assoc] using hc
    have hc3 : c 3 = 0 := by
      have h := congrArg (X ^ 3).mulVec hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hX3v₀, hX3v₁, hX3v₂, Matrix.mulVec_zero,
        smul_zero, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hv
    rw [hc3, zero_smul, add_zero] at hsum
    have hc2 : c 2 = 0 := by
      have h := congrArg (X ^ 2).mulVec hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hX2v₀, hX2v₁, hX2v₂, Matrix.mulVec_zero,
        smul_zero, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hv
    rw [hc2, zero_smul, add_zero] at hsum
    have hc1 : c 1 = 0 := by
      have h := congrArg X.mulVec hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hXv₀, hXv₁, Matrix.mulVec_zero,
        smul_zero, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hv
    rw [hc1, zero_smul, add_zero] at hsum
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv
    intro i; fin_cases i <;> assumption
  refine ⟨colMatUnit hvs_li, ?_⟩
  apply conj_colMat_eq hvs_li
  intro j; fin_cases j
  · simp [vs, J4, E_apply, hXv₀]
  · simp [vs, J4, E_apply, hXv₁]
  · simp [vs, J4, E_apply, hXv₂]
  · simp [vs, J4, E_apply, v₂, v₃]

/-- Normal form of any nilpotent matrix commuting with `J4`. -/
lemma cent_J4_nilp {Y : Mat p} (hcomm : J4 * Y = Y * J4) (hY4 : Y ^ 4 = 0) :
    Y = Y 0 1 • J4 + Y 0 2 • (E 0 2 + E 1 3) + Y 0 3 • E 0 3 := by
  have he : ∀ r c : Fin 4, (J4 * Y : Mat p) r c = (Y * J4 : Mat p) r c :=
    fun r c => congrFun (congrFun hcomm r) c
  have h10 : Y 1 0 = 0 := by simpa [J4, E_apply, Matrix.mul_apply] using he 0 0
  have h20 : Y 2 0 = 0 := by simpa [J4, E_apply, Matrix.mul_apply] using he 1 0
  have h30 : Y 3 0 = 0 := by simpa [J4, E_apply, Matrix.mul_apply] using he 2 0
  have h21 : Y 2 1 = 0 := by simpa [J4, E_apply, Matrix.mul_apply, h10] using he 1 1
  have h31 : Y 3 1 = 0 := by simpa [J4, E_apply, Matrix.mul_apply, h20] using he 2 1
  have h32 : Y 3 2 = 0 := by simpa [J4, E_apply, Matrix.mul_apply, h21] using he 2 2
  have h11 : Y 1 1 = Y 0 0 := by simpa [J4, E_apply, Matrix.mul_apply] using he 0 1
  have h22 : Y 2 2 = Y 1 1 := by simpa [J4, E_apply, Matrix.mul_apply] using he 1 2
  have h33 : Y 3 3 = Y 2 2 := by simpa [J4, E_apply, Matrix.mul_apply] using he 2 3
  have h12 : Y 1 2 = Y 0 1 := by simpa [J4, E_apply, Matrix.mul_apply] using he 0 2
  have h23 : Y 2 3 = Y 1 2 := by simpa [J4, E_apply, Matrix.mul_apply] using he 1 3
  have h13 : Y 1 3 = Y 0 2 := by simpa [J4, E_apply, Matrix.mul_apply] using he 0 3
  have h00 : Y 0 0 = 0 := by
    have h0 := congrFun (congrFun hY4 0) 0
    have hpow : (Y ^ 4) 0 0 = Y 0 0 ^ 4 := by
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four, h10, h20, h30, h21, h31, h32]
    rw [hpow] at h0
    exact eq_zero_of_pow_eq_zero h0
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [J4, E_apply, h10, h20, h30, h21, h31, h32, h11, h22, h33, h12, h23, h13, h00]

/-- Classification of size-4 block commuting nilpotent 2-dim subspaces (`C11–C12`) for `p ≥ 5`. -/
theorem classify_size4 (hp2 : p ≠ 2) {X Y : Mat p} (hcomm : X * Y = Y * X)
    (hX3 : X ^ 3 ≠ 0) (hX4 : X ^ 4 = 0) (hY4 : Y ^ 4 = 0) :
    ∃ (i : Fin 12) (Q : GL4 p),
      Q.inv * X * Q.val ∈ Submodule.span (ZMod p) ({(canonOddPair p hp2 i).1,
        (canonOddPair p hp2 i).2} : Set (Mat p)) ∧
      Q.inv * Y * Q.val ∈ Submodule.span (ZMod p) ({(canonOddPair p hp2 i).1,
        (canonOddPair p hp2 i).2} : Set (Mat p)) := by
  rcases conj_to_J4 hX3 hX4 with ⟨P₀, hP₀X⟩
  let Y' : Mat p := P₀.inv * Y * P₀.val
  have hY'_comm : J4 * Y' = Y' * J4 := by
    rw [← hP₀X]; dsimp [Y']
    calc P₀.inv * X * P₀.val * (P₀.inv * Y * P₀.val) = P₀.inv * (X * Y) * P₀.val := by simp [mul_assoc]
      _ = P₀.inv * (Y * X) * P₀.val := by rw [hcomm]
      _ = P₀.inv * Y * P₀.val * (P₀.inv * X * P₀.val) := by simp [mul_assoc]
  have hY'4 : Y' ^ 4 = 0 := by
    have hpow : Y' ^ 4 = P₀.inv * Y ^ 4 * P₀.val := by simp [Y', pow_succ, mul_assoc]
    rw [hpow, hY4, mul_zero, zero_mul]
  have hY'_form := cent_J4_nilp hY'_comm hY'4
  let μ := Y' 0 1
  let a := Y' 0 2
  let b := Y' 0 3
  by_cases ha : Y' 0 2 = 0
  · refine ⟨⟨10, by decide⟩, P₀, ?_, ?_⟩
    · rw [hP₀X]; exact Submodule.subset_span (Set.mem_insert _ _)
    · change Y' ∈ _
      rw [hY'_form, ha, zero_smul, add_zero, mem_span_pair_iff]
      exact ⟨Y' 0 1, Y' 0 3, rfl⟩
  · let c : ZMod p := (Y' 0 2)⁻¹ * Y' 0 3
    let Y3 : Mat p := (E 0 2 + E 1 3) + c • E 0 3
    let X' : Mat p := J4 + ((2 : ZMod p)⁻¹ * c) • Y3
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
    have hX'2 : X' ^ 2 = Y3 := by
      ext r s; fin_cases r <;> fin_cases s <;>
        (simp [X', Y3, J4, sq, E_apply, Matrix.mul_apply, Fin.sum_univ_four]; try (field_simp; ring))
    have hX'3 : X' ^ 3 = E 0 3 := by
      rw [pow_succ, hX'2]
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [X', Y3, J4, E_apply, Matrix.mul_apply, Fin.sum_univ_four]
    have hX'3_ne : X' ^ 3 ≠ 0 := by
      rw [hX'3]; intro h; have := congrFun (congrFun h 0) 3; simp [E_apply] at this
    have hX'4 : X' ^ 4 = 0 := by
      rw [pow_succ, hX'3]
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [X', Y3, J4, E_apply, Matrix.mul_apply]
    rcases conj_to_J4 hX'3_ne hX'4 with ⟨Q₁, hQ₁X'⟩
    have hQ₁Y3 : Q₁.inv * Y3 * Q₁.val = E 0 2 + E 1 3 := by
      rw [← hX'2]
      have hsq : Q₁.inv * X' ^ 2 * Q₁.val = (Q₁.inv * X' * Q₁.val) ^ 2 := by
        simp [sq, mul_assoc]
      rw [hsq, hQ₁X', J4_sq]
    have hJ4_in : J4 ∈ Submodule.span (ZMod p) ({X', Y3} : Set (Mat p)) := by
      rw [mem_span_pair_iff]
      refine ⟨1, -((2 : ZMod p)⁻¹ * c), ?_⟩
      dsimp [X']; rw [one_smul, neg_smul]; abel
    have hY'_in : Y' ∈ Submodule.span (ZMod p) ({X', Y3} : Set (Mat p)) := by
      have hY'_eq : Y' = Y' 0 1 • J4 + Y' 0 2 • Y3 := by
        dsimp [Y3, c]
        rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, ← add_assoc]
        exact hY'_form
      rw [hY'_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ (Y' 0 1) hJ4_in)
        (Submodule.smul_mem _ (Y' 0 2) (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hQ₁X'_mem : Q₁.inv * X' * Q₁.val ∈
        Submodule.span (ZMod p) ({(canonOddPair p hp2 ⟨11, by decide⟩).1,
          (canonOddPair p hp2 ⟨11, by decide⟩).2} : Set (Mat p)) := by
      rw [hQ₁X']; exact Submodule.subset_span (Set.mem_insert _ _)
    have hQ₁Y3_mem : Q₁.inv * Y3 * Q₁.val ∈
        Submodule.span (ZMod p) ({(canonOddPair p hp2 ⟨11, by decide⟩).1,
          (canonOddPair p hp2 ⟨11, by decide⟩).2} : Set (Mat p)) := by
      rw [hQ₁Y3]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    obtain ⟨h1, h2'⟩ := conj_mem_span_of_pair hJ4_in hY'_in hQ₁X'_mem hQ₁Y3_mem
    refine ⟨⟨11, by decide⟩, P₀ * Q₁, ?_, ?_⟩
    · have hXeq : (P₀ * Q₁).inv * X * (P₀ * Q₁).val = Q₁.inv * J4 * Q₁.val := by
        simp only [Units.val_mul, Units.inv_eq_val_inv, mul_inv_rev]
        calc Q₁.inv * P₀.inv * X * (P₀.val * Q₁.val) = Q₁.inv * (P₀.inv * X * P₀.val) * Q₁.val := by
              simp [mul_assoc]
          _ = Q₁.inv * J4 * Q₁.val := by rw [hP₀X]
      rwa [hXeq]
    · have hYeq : (P₀ * Q₁).inv * Y * (P₀ * Q₁).val = Q₁.inv * Y' * Q₁.val := by
        simp only [Units.val_mul, Units.inv_eq_val_inv, mul_inv_rev, Y', mul_assoc]
      rwa [hYeq]

/-- Unified Lie-algebra classification for any odd prime `p`. -/
theorem classify_odd_subspace (hp2 : p ≠ 2) {X Y : Mat p} (hcomm : X * Y = Y * X)
    (hXp : X ^ p = 0) (hYp : Y ^ p = 0)
    (hli : ∀ a b : ZMod p, a • X + b • Y = 0 → a = 0 ∧ b = 0) :
    ∃ (i : Fin 12) (Q : GL4 p), (p = 3 → i.val < 10) ∧
      Q.inv * X * Q.val ∈ Submodule.span (ZMod p) ({(canonOddPair p hp2 i).1,
        (canonOddPair p hp2 i).2} : Set (Mat p)) ∧
      Q.inv * Y * Q.val ∈ Submodule.span (ZMod p) ({(canonOddPair p hp2 i).1,
        (canonOddPair p hp2 i).2} : Set (Mat p)) := by
  let W : Submodule (ZMod p) (Mat p) := Submodule.span (ZMod p) ({X, Y} : Set (Mat p))
  have hW_comm : ∀ A ∈ W, ∀ B ∈ W, A * B = B * A := by
    intro A hA B hB
    rcases mem_span_pair_iff.mp hA with ⟨a₁, b₁, rfl⟩
    rcases mem_span_pair_iff.mp hB with ⟨a₂, b₂, rfl⟩
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcomm]
    have hmul : ∀ u v : ZMod p, u * v = v * u := mul_comm
    rw [hmul a₁ a₂, hmul b₁ b₂, hmul a₁ b₂, hmul b₁ a₂]
    abel
  have hW_pow_p : ∀ Z ∈ W, Z ^ p = 0 := by
    intro Z hZ
    rcases mem_span_pair_iff.mp hZ with ⟨a, b, rfl⟩
    have hc : (a • X) * (b • Y) = (b • Y) * (a • X) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hcomm, smul_comm]
    exact add_pow_prime_eq_zero_of_comm hc (by rw [smul_pow, hXp, smul_zero])
      (by rw [smul_pow, hYp, smul_zero])
  have hW_pow_4 : ∀ Z ∈ W, Z ^ 4 = 0 := fun Z hZ => by
    have hZp := hW_pow_p Z hZ
    simpa using comm_nilp_four_eq_zero (rfl : Z * Z = Z * Z) hZp hZp (i := 4) (j := 0) (by omega)
  -- Helper: extend any nonzero Z ∈ W to a basis {Z, Z'} of W
  have extend_basis : ∀ Z ∈ W, Z ≠ 0 → ∃ Z' ∈ W,
      (X ∈ Submodule.span (ZMod p) ({Z, Z'} : Set (Mat p)) ∧
       Y ∈ Submodule.span (ZMod p) ({Z, Z'} : Set (Mat p))) ∧
      (∀ c d : ZMod p, c • Z + d • Z' = 0 → c = 0 ∧ d = 0) := by
    intro Z hZ hZ0
    rcases mem_span_pair_iff.mp hZ with ⟨a, b, rfl⟩
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h; apply hZ0; simp [h.1, h.2]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (by simp [ha])
      refine ⟨X, Submodule.subset_span (Set.mem_insert _ _), ⟨?_, ?_⟩, ?_⟩
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      · rw [mem_span_pair_iff]; refine ⟨b⁻¹, 0, ?_⟩
        rw [ha, zero_smul, zero_add, smul_smul, inv_mul_cancel₀ hb, one_smul, add_zero]
      · intro c d hcd
        rw [ha, zero_smul, zero_add, smul_smul, add_comm] at hcd
        obtain ⟨hd, hcb⟩ := hli d (c * b) hcd
        exact ⟨(mul_eq_zero.mp hcb).resolve_right hb, hd⟩
    · refine ⟨Y, Submodule.subset_span (Set.mem_insert_of_mem _ rfl), ⟨?_, ?_⟩, ?_⟩
      · rw [mem_span_pair_iff]; refine ⟨a⁻¹, -(a⁻¹ * b), ?_⟩
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, neg_smul]; abel
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      · intro c d hcd
        rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul] at hcd
        obtain ⟨hca, hcbd⟩ := hli (c * a) (c * b + d) hcd
        have hc : c = 0 := (mul_eq_zero.mp hca).resolve_right ha
        rw [hc, zero_mul, zero_add] at hcbd
        exact ⟨hc, hcbd⟩
  by_cases hcube : ∃ Z ∈ W, Z ^ 3 ≠ 0
  · -- Case 3: Size-4 block (automatically p ≠ 3!)
    rcases hcube with ⟨Z, hZ, hZ3⟩
    have hp3 : p ≠ 3 := by
      intro h3; subst h3; exact hZ3 (hW_pow_p Z hZ)
    have hZ0 : Z ≠ 0 := fun h => hZ3 (by rw [h]; simp)
    rcases extend_basis Z hZ hZ0 with ⟨Z', hZ', ⟨hX_sp, hY_sp⟩, _⟩
    rcases classify_size4 hp2 (hW_comm Z hZ Z' hZ') hZ3 (hW_pow_4 Z hZ) (hW_pow_4 Z' hZ') with
      ⟨i, Q, hQZ, hQZ'⟩
    obtain ⟨hQX, hQY⟩ := conj_mem_span_of_pair hX_sp hY_sp hQZ hQZ'
    exact ⟨i, Q, fun h => absurd h hp3, hQX, hQY⟩
  · push Not at hcube
    by_cases hsq : ∃ Z ∈ W, Z ^ 2 ≠ 0
    · -- Case 2: Size-3 block (C6–C10)
      rcases hsq with ⟨Z, hZ, hZ2⟩
      have hZ0 : Z ≠ 0 := fun h => hZ2 (by rw [h]; simp)
      rcases extend_basis Z hZ hZ0 with ⟨Z', hZ', ⟨hX_sp, hY_sp⟩, _⟩
      rcases classify_size3 hp2 (hW_comm Z hZ Z' hZ') hZ2 (hcube Z hZ) (hcube Z' hZ') with
        ⟨i10, Q, hQZ, hQZ'⟩
      obtain ⟨hQX, hQY⟩ := conj_mem_span_of_pair hX_sp hY_sp hQZ hQZ'
      exact ⟨⟨i10.val, by omega⟩, Q, fun _ => i10.isLt, hQX, hQY⟩
    · -- Case 1: Zero-product (C1–C5)
      push Not at hsq
      have hX2 : X ^ 2 = 0 := hsq X (Submodule.subset_span (Set.mem_insert _ _))
      have hY2 : Y ^ 2 = 0 := hsq Y (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      have hXY2 : (X + Y) ^ 2 = 0 :=
        hsq (X + Y) (W.add_mem (Submodule.subset_span (Set.mem_insert _ _))
          (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      have hXY : X * Y = 0 := by
        have h2XY : (2 : ZMod p) • (X * Y) = 0 := by
          have hexp : (X + Y) ^ 2 = X ^ 2 + (2 : ZMod p) • (X * Y) + Y ^ 2 := by
            rw [sq, add_mul, mul_add, mul_add, ← hcomm, ← sq, ← sq, two_smul]; abel
          rw [hX2, hY2, zero_add, add_zero] at hexp
          rw [← hexp, hXY2]
        exact (smul_eq_zero.mp h2XY).resolve_left (two_ne_zero_zmod hp2)
      have hYX : Y * X = 0 := hcomm.symm.trans hXY
      rcases classify_zero_prod hX2 hY2 hXY hYX hli with ⟨i5, Q, hQX, hQY⟩
      have hi5 : i5.val < 10 := by omega
      refine ⟨⟨i5.val, by omega⟩, Q, fun _ => hi5, ?_, ?_⟩
      · rwa [← canonZeroPair_eq_canonOddPair hp2 i5]
      · rwa [← canonZeroPair_eq_canonOddPair hp2 i5]

/-- From an arbitrary `f : Action p` (odd prime `p`), extract its Lie algebra generators `(X, Y)`
and conjugate them into one of the canonical odd-prime pairs. -/
lemma surj_odd_core (hp2 : p ≠ 2) (f : Action p) :
    ∃ (i : Fin 12) (hi : p = 3 → i.val < 10),
      let canon : Action p :=
        let h := canonOddPair_props (p := p) hp2 i (by by_cases h3 : p = 3; exact Or.inl (hi h3); exact Or.inr h3)
        mkActionOdd hp2 _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
      f ∈ imageClass p canon := by
  let M₀ : Mat p := (mulAutEquivGL (f.val e0)).val
  let M₁ : Mat p := (mulAutEquivGL (f.val e1)).val
  have hM₀p : M₀ ^ p = 1 := by
    have h : (mulAutEquivGL (f.val e0)) ^ p = 1 := by
      rw [← map_pow, ← map_pow, e0_pow_p, map_one, map_one]
    exact congrArg Units.val h
  have hM₁p : M₁ ^ p = 1 := by
    have h : (mulAutEquivGL (f.val e1)) ^ p = 1 := by
      rw [← map_pow, ← map_pow, e1_pow_p, map_one, map_one]
    exact congrArg Units.val h
  have hMcomm : M₀ * M₁ = M₁ * M₀ := by
    have h : mulAutEquivGL (f.val e0) * mulAutEquivGL (f.val e1) =
        mulAutEquivGL (f.val e1) * mulAutEquivGL (f.val e0) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, e0_mul_e1]
    exact congrArg Units.val h
  let N₀ : Mat p := M₀ - 1
  let N₁ : Mat p := M₁ - 1
  have hN₀p : N₀ ^ p = 0 := sub_one_pow_prime_eq_zero hM₀p
  have hN₁p : N₁ ^ p = 0 := sub_one_pow_prime_eq_zero hM₁p
  have hNcomm : N₀ * N₁ = N₁ * N₀ := by
    simp only [N₀, N₁, sub_mul, mul_sub, one_mul, mul_one, hMcomm]; abel
  let X : Mat p := logOdd p N₀
  let Y : Mat p := logOdd p N₁
  have hXcomm : X * Y = Y * X := logOdd_comm hNcomm
  have hXp : X ^ p = 0 := logOdd_pow_p_eq_zero hp2 hN₀p
  have hYp : Y ^ p = 0 := logOdd_pow_p_eq_zero hp2 hN₁p
  have hexpX : expOdd p X = M₀ := by
    dsimp [X]; rw [expOdd_logOdd hp2 hN₀p]; simp [N₀]
  have hexpY : expOdd p Y = M₁ := by
    dsimp [Y]; rw [expOdd_logOdd hp2 hN₁p]; simp [N₁]
  have hli : ∀ a b : ZMod p, a • X + b • Y = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hprod : M₀ ^ a.val * M₁ ^ b.val = 1 := by
      rw [← hexpX, ← hexpY, expOdd_pow hp2 hXp, expOdd_pow hp2 hYp,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hc : (a • X) * (b • Y) = (b • Y) * (a • X) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hXcomm, smul_comm]
      rw [expOdd_mul hp2 hc (by rw [smul_pow, hXp, smul_zero]) (by rw [smul_pow, hYp, smul_zero]),
        hab, expOdd_zero]
    have hf : f.val (e0 ^ a.val * e1 ^ b.val) = f.val 1 := by
      apply mulAutEquivGL.injective
      rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, map_one, map_one]
      exact Units.ext hprod
    have he : (e0 (p := p)) ^ a.val * e1 ^ b.val = 1 := f.prop hf
    have h0 : (Multiplicative.toAdd (α := Fin 2 → ZMod p) ((e0 (p := p)) ^ a.val * e1 ^ b.val)) 0 = 0 := by
      rw [he]; rfl
    have h1 : (Multiplicative.toAdd (α := Fin 2 → ZMod p) ((e0 (p := p)) ^ a.val * e1 ^ b.val)) 1 = 0 := by
      rw [he]; rfl
    rw [toAdd_mul, toAdd_pow, toAdd_pow, Pi.add_apply, Pi.smul_apply, Pi.smul_apply] at h0 h1
    simp [e0, e1, nsmul_eq_mul] at h0 h1
    exact ⟨h0, h1⟩
  rcases classify_odd_subspace hp2 hXcomm hXp hYp hli with ⟨i, Q, hi, hQX, hQY⟩
  refine ⟨i, hi, imageClass_symm ?_⟩
  let hi' : i.val < 10 ∨ p ≠ 3 := by
    by_cases h3 : p = 3; exact Or.inl (hi h3); exact Or.inr h3
  let hprop := canonOddPair_props (p := p) hp2 i hi'
  let Xc := (canonOddPair p hp2 i).1
  let Yc := (canonOddPair p hp2 i).2
  let canon : Action p := mkActionOdd hp2 Xc Yc hprop.1 hprop.2.1 hprop.2.2.1 hprop.2.2.2
  have hc0 : (mulAutEquivGL (canon.val e0)).val = expOdd p Xc := by
    rw [mkActionOdd_mat_apply]; simp [e0]
  have hc1 : (mulAutEquivGL (canon.val e1)).val = expOdd p Yc := by
    rw [mkActionOdd_mat_apply]; simp [e1]
  apply mem_imageClass_of_conj_gens Q⁻¹
  · rcases mem_span_pair_iff.mp hQX with ⟨a, b, hab⟩
    refine ⟨a, b, ?_⟩
    rw [hc0, hc1, expOdd_pow hp2 hprop.2.1, expOdd_pow hp2 hprop.2.2.1,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hcc : (a • Xc) * (b • Yc) = (b • Yc) * (a • Xc) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hprop.1, smul_comm]
    rw [expOdd_mul hp2 hcc (by rw [smul_pow, hprop.2.1, smul_zero])
      (by rw [smul_pow, hprop.2.2.1, smul_zero]), ← hab]
    change Q.inv * M₀ * Q.val = expOdd p (Q.inv * X * Q.val)
    rw [← hexpX]
    exact (expOdd_conj Q⁻¹ X).symm
  · rcases mem_span_pair_iff.mp hQY with ⟨a, b, hab⟩
    refine ⟨a, b, ?_⟩
    rw [hc0, hc1, expOdd_pow hp2 hprop.2.1, expOdd_pow hp2 hprop.2.2.1,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hcc : (a • Xc) * (b • Yc) = (b • Yc) * (a • Xc) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hprop.1, smul_comm]
    rw [expOdd_mul hp2 hcc (by rw [smul_pow, hprop.2.1, smul_zero])
      (by rw [smul_pow, hprop.2.2.1, smul_zero]), ← hab]
    change Q.inv * M₁ * Q.val = expOdd p (Q.inv * Y * Q.val)
    rw [← hexpY]
    exact (expOdd_conj Q⁻¹ Y).symm

theorem surj_three (f : Action 3) : ∃ i : Fin 10, f ∈ imageClass 3 (canonThree i) := by
  rcases surj_odd_core (p := 3) (by decide) f with ⟨i, hi, hmem⟩
  exact ⟨⟨i.val, hi rfl⟩, hmem⟩

theorem surj_ge5 (hp2 : p ≠ 2) (hp3 : p ≠ 3) (f : Action p) :
    ∃ i : Fin 12, f ∈ imageClass p (canonGe5 hp2 hp3 i) := by
  rcases surj_odd_core (p := p) hp2 f with ⟨i, _, hmem⟩
  exact ⟨i, hmem⟩

end Classification

/-! ### Section 4: Pure Group-Isomorphism Invariants Separating All Canonical Semidirect Products -/

section Separation

local instance instFiniteSemidirect {q : ℕ} [NeZero q] (f : H q →* MulAut (V q)) :
    Finite (V q ⋊[f] H q) :=
  Finite.of_equiv ((Fin 4 → ZMod q) × (Fin 2 → ZMod q))
    { toFun := fun ⟨v, h⟩ => ⟨Multiplicative.ofAdd v, Multiplicative.ofAdd h⟩
      invFun := fun x => (Multiplicative.toAdd x.left, Multiplicative.toAdd x.right)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

variable {p : ℕ} [Fact p.Prime]

def actMat (f : Action p) (h : H p) : Mat p := (mulAutEquivGL (f.val h)).val

lemma actMat_one (f : Action p) : actMat f 1 = 1 := by
  simp [actMat]

lemma actMat_mul (f : Action p) (h₁ h₂ : H p) :
    actMat f (h₁ * h₂) = actMat f h₁ * actMat f h₂ := by
  simp [actMat, map_mul]

lemma actMat_mulVec (f : Action p) (h : H p) (v : V p) :
    Multiplicative.toAdd (f.val h v) = (actMat f h).mulVec (Multiplicative.toAdd v) := by
  have := mulAutEquivGL_apply_mulVec (f.val h) (Multiplicative.toAdd v)
  simpa [actMat] using this.symm

lemma actMat_inv_mul (f : Action p) (h : H p) : actMat f h⁻¹ * actMat f h = 1 := by
  rw [← actMat_mul, inv_mul_cancel, actMat_one]

lemma actMat_mul_inv (f : Action p) (h : H p) : actMat f h * actMat f h⁻¹ = 1 := by
  rw [← actMat_mul, mul_inv_cancel, actMat_one]

lemma actMat_comm (f : Action p) (h₁ h₂ : H p) :
    actMat f h₁ * actMat f h₂ = actMat f h₂ * actMat f h₁ := by
  rw [← actMat_mul, ← actMat_mul, mul_comm]

/-- Exact commutator formula in `V p ⋊[f.val] H p`:
`[(v₁, h₁), (v₂, h₂)] = ((1 - M_{h₂}) v₁ + (M_{h₁} - 1) v₂, 1)`. -/
lemma semidirect_comm (f : Action p) (x y : V p ⋊[f.val] H p) :
    (comm x y).right = 1 ∧
    Multiplicative.toAdd (comm x y).left =
      (1 - actMat f y.right).mulVec (Multiplicative.toAdd x.left) +
      (actMat f x.right - 1).mulVec (Multiplicative.toAdd y.left) := by
  have hr : (comm x y).right = 1 := by
    simp only [comm, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    rw [mul_comm x.right y.right]
    group
  refine ⟨hr, ?_⟩
  simp only [comm, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_left, SemidirectProduct.inv_right, toAdd_mul, actMat_mulVec, toAdd_inv]
  have h1 : actMat f (x.right * y.right) * actMat f x.right⁻¹ = actMat f y.right := by
    rw [← actMat_mul, mul_comm x.right y.right, mul_assoc, mul_inv_cancel, mul_one]
  have h2 : actMat f (x.right * y.right * x.right⁻¹) * actMat f y.right⁻¹ = 1 := by
    rw [← actMat_mul, show x.right * y.right * x.right⁻¹ * y.right⁻¹ = 1 by
      rw [mul_comm x.right y.right, mul_assoc y.right, mul_inv_cancel, mul_one, mul_inv_cancel],
      actMat_one]
  rw [Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, h2,
    Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
  abel

lemma semidirect_comm_comm (f : Action p) (y x : V p ⋊[f.val] H p) :
    (comm (comm y x) x).right = 1 ∧
    Multiplicative.toAdd (comm (comm y x) x).left =
      (1 - actMat f x.right).mulVec
        ((1 - actMat f x.right).mulVec (Multiplicative.toAdd y.left) +
          (actMat f y.right - 1).mulVec (Multiplicative.toAdd x.left)) := by
  have h1 := semidirect_comm f y x
  have h2 := semidirect_comm f (comm y x) x
  refine ⟨h2.1, ?_⟩
  rw [h2.2, h1.1, h1.2, actMat_one, sub_self, Matrix.zero_mulVec, add_zero]

lemma semidirect_ext_iff {f : Action p} {x y : V p ⋊[f.val] H p} :
    x = y ↔ Multiplicative.toAdd x.left = Multiplicative.toAdd y.left ∧ x.right = y.right := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hl, hr⟩
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective hl) hr

/-! #### Center, Lower Central Series, and Coordinate Subspaces -/

lemma mem_centerSet_iff (f : Action p) (x : V p ⋊[f.val] H p) :
    x ∈ centerSet (V p ⋊[f.val] H p) ↔
      x.right = 1 ∧
      (actMat f e0 - 1).mulVec (Multiplicative.toAdd x.left) = 0 ∧
      (actMat f e1 - 1).mulVec (Multiplicative.toAdd x.left) = 0 := by
  have hcomm_iff : (∀ y, x * y = y * x) ↔ ∀ y, comm x y = 1 := by
    constructor
    · intro h y; simp [comm, h y]
    · intro h y
      have hy := h y
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = y * x := by rw [show x * y * x⁻¹ * y⁻¹ = comm x y from rfl, hy, one_mul]
  change (∀ y, x * y = y * x) ↔ _
  rw [hcomm_iff]
  constructor
  · intro h
    have hx_right : x.right = 1 := by
      have hM : actMat f x.right = 1 := by
        apply Matrix.ext_of_mulVec_single; intro j
        have hy := h ⟨Multiplicative.ofAdd (Pi.single j 1), 1⟩
        have hl := congrArg (fun z => Multiplicative.toAdd z.left) hy
        rw [(semidirect_comm f x _).2] at hl
        simp only [actMat_one, sub_self, Matrix.zero_mulVec, zero_add, toAdd_ofAdd,
          SemidirectProduct.one_left, toAdd_one] at hl
        rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hl
        rw [Matrix.one_mulVec]
        exact sub_eq_zero.mp hl
      apply f.prop
      apply mulAutEquivGL.injective
      rw [map_one, map_one]
      exact Units.ext hM
    refine ⟨hx_right, ?_, ?_⟩
    · have hy := h ⟨1, e0⟩
      have hl := congrArg (fun z => Multiplicative.toAdd z.left) hy
      rw [(semidirect_comm f x _).2, hx_right, actMat_one, sub_self, Matrix.zero_mulVec,
        add_zero, SemidirectProduct.one_left, toAdd_one] at hl
      have hneg : (actMat f e0 - 1).mulVec (Multiplicative.toAdd x.left) =
          -((1 - actMat f e0).mulVec (Multiplicative.toAdd x.left)) := by
        rw [← Matrix.neg_mulVec]; congr 1; abel
      rw [hneg, hl, neg_zero]
    · have hy := h ⟨1, e1⟩
      have hl := congrArg (fun z => Multiplicative.toAdd z.left) hy
      rw [(semidirect_comm f x _).2, hx_right, actMat_one, sub_self, Matrix.zero_mulVec,
        add_zero, SemidirectProduct.one_left, toAdd_one] at hl
      have hneg : (actMat f e1 - 1).mulVec (Multiplicative.toAdd x.left) =
          -((1 - actMat f e1).mulVec (Multiplicative.toAdd x.left)) := by
        rw [← Matrix.neg_mulVec]; congr 1; abel
      rw [hneg, hl, neg_zero]
  · rintro ⟨hr, h0, h1⟩ y
    rw [semidirect_ext_iff]
    refine ⟨?_, (semidirect_comm f x y).1⟩
    rw [(semidirect_comm f x y).2, hr, actMat_one, sub_self, Matrix.zero_mulVec, add_zero]
    have hfix0 : (actMat f e0).mulVec (Multiplicative.toAdd x.left) = Multiplicative.toAdd x.left := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h0; exact sub_eq_zero.mp h0
    have hfix1 : (actMat f e1).mulVec (Multiplicative.toAdd x.left) = Multiplicative.toAdd x.left := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1; exact sub_eq_zero.mp h1
    have hfix_pow : ∀ (M : Mat p) (v : Vec p), M.mulVec v = v → ∀ n : ℕ, (M ^ n).mulVec v = v := by
      intro M v hMv n; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hMv]
    have hfix_y : (actMat f y.right).mulVec (Multiplicative.toAdd x.left) =
        Multiplicative.toAdd x.left := by
      conv_lhs => rw [h_decomp y.right]
      have hpow : ∀ (g : H p) (n : ℕ), actMat f (g ^ n) = (actMat f g) ^ n := by
        intro g n; induction n with
        | zero => simp [actMat_one]
        | succ n ih => rw [pow_succ, pow_succ, actMat_mul, ih]
      rw [actMat_mul, hpow, hpow, ← Matrix.mulVec_mulVec, hfix_pow _ _ hfix1, hfix_pow _ _ hfix0]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix_y, sub_self]
    rfl

lemma card_centerSet_eq_ker (f : Action p) :
    Nat.card (centerSet (V p ⋊[f.val] H p)) =
      Nat.card {v : Vec p | (actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0} := by
  apply Nat.card_congr
  exact
    { toFun := fun ⟨x, hx⟩ =>
        let h := (mem_centerSet_iff f x).mp hx
        ⟨Multiplicative.toAdd x.left, h.2⟩
      invFun := fun ⟨v, hv⟩ =>
        ⟨⟨Multiplicative.ofAdd v, 1⟩, (mem_centerSet_iff f _).mpr ⟨rfl, hv⟩⟩
      left_inv := fun ⟨x, hx⟩ =>
        Subtype.ext (SemidirectProduct.ext rfl ((mem_centerSet_iff f x).mp hx).1.symm)
      right_inv := fun ⟨v, _⟩ => by ext; rfl }

def lcsSub (A B : Mat p) : ℕ → Submodule (ZMod p) (Vec p)
  | 0 => ⊤
  | k + 1 => (lcsSub A B k).map A.mulVecLin ⊔ (lcsSub A B k).map B.mulVecLin

lemma lcsSub_mono (A B : Mat p) : ∀ k, lcsSub A B (k + 1) ≤ lcsSub A B k
  | 0 => le_top
  | k + 1 => sup_le_sup (Submodule.map_mono (lcsSub_mono A B k))
      (Submodule.map_mono (lcsSub_mono A B k))

lemma lcsSub_inv_A (A B : Mat p) (k : ℕ) {v : Vec p} (hv : v ∈ lcsSub A B k) :
    A.mulVec v ∈ lcsSub A B k :=
  lcsSub_mono A B k (Submodule.mem_sup_left ⟨v, hv, rfl⟩)

lemma lcsSub_inv_B (A B : Mat p) (k : ℕ) {v : Vec p} (hv : v ∈ lcsSub A B k) :
    B.mulVec v ∈ lcsSub A B k :=
  lcsSub_mono A B k (Submodule.mem_sup_right ⟨v, hv, rfl⟩)

lemma pow_add_one_sub_one_mem_lcsSub {A B : Mat p} (k : ℕ) {v : Vec p} (hv : v ∈ lcsSub A B k) :
    ∀ n : ℕ, ((1 + A) ^ n - 1).mulVec v ∈ lcsSub A B (k + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_add_one_sub_one_mem_lcsSub k hv n
    have hdecomp : (1 + A) ^ (n + 1) - 1 = ((1 + A) ^ n - 1) + A * ((1 + A) ^ n - 1) + A := by
      rw [pow_succ']
      simp only [add_mul, mul_sub, one_mul, mul_one]
      abel
    rw [hdecomp, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    exact Submodule.add_mem _ (Submodule.add_mem _ ih (lcsSub_inv_A A B (k + 1) ih))
      (Submodule.mem_sup_left ⟨v, hv, rfl⟩)

lemma pow_add_one_sub_one_mem_lcsSub_B {A B : Mat p} (k : ℕ) {v : Vec p} (hv : v ∈ lcsSub A B k) :
    ∀ n : ℕ, ((1 + B) ^ n - 1).mulVec v ∈ lcsSub A B (k + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_add_one_sub_one_mem_lcsSub_B k hv n
    have hdecomp : (1 + B) ^ (n + 1) - 1 = ((1 + B) ^ n - 1) + B * ((1 + B) ^ n - 1) + B := by
      rw [pow_succ']
      simp only [add_mul, mul_sub, one_mul, mul_one]
      abel
    rw [hdecomp, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    exact Submodule.add_mem _ (Submodule.add_mem _ ih (lcsSub_inv_B A B (k + 1) ih))
      (Submodule.mem_sup_right ⟨v, hv, rfl⟩)

lemma actMat_sub_one_mem_lcsSub (f : Action p) (k : ℕ) (h : H p) {v : Vec p}
    (hv : v ∈ lcsSub (actMat f e0 - 1) (actMat f e1 - 1) k) :
    (actMat f h - 1).mulVec v ∈ lcsSub (actMat f e0 - 1) (actMat f e1 - 1) (k + 1) := by
  let A := actMat f e0 - 1
  let B := actMat f e1 - 1
  have hpow : ∀ (g : H p) (n : ℕ), actMat f (g ^ n) = (actMat f g) ^ n := by
    intro g n; induction n with
    | zero => simp [actMat_one]
    | succ n ih => rw [pow_succ, pow_succ, actMat_mul, ih]
  have hMh : actMat f h = (1 + A) ^ (Multiplicative.toAdd h 0).val *
      (1 + B) ^ (Multiplicative.toAdd h 1).val := by
    conv_lhs => rw [h_decomp h]
    rw [actMat_mul, hpow, hpow]
    have h0 : actMat f e0 = 1 + A := by simp [A]
    have h1 : actMat f e1 = 1 + B := by simp [B]
    rw [h0, h1]
  have hsplit : actMat f h - 1 =
      ((1 + A) ^ (Multiplicative.toAdd h 0).val - 1) * ((1 + B) ^ (Multiplicative.toAdd h 1).val - 1) +
      ((1 + A) ^ (Multiplicative.toAdd h 0).val - 1) +
      ((1 + B) ^ (Multiplicative.toAdd h 1).val - 1) := by
    rw [hMh]
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [hsplit, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  have hBv : ((1 + B) ^ (Multiplicative.toAdd h 1).val - 1).mulVec v ∈ lcsSub A B (k + 1) :=
    pow_add_one_sub_one_mem_lcsSub_B k hv _
  have hAv : ((1 + A) ^ (Multiplicative.toAdd h 0).val - 1).mulVec v ∈ lcsSub A B (k + 1) :=
    pow_add_one_sub_one_mem_lcsSub k hv _
  have hABv : ((1 + A) ^ (Multiplicative.toAdd h 0).val - 1).mulVec
      (((1 + B) ^ (Multiplicative.toAdd h 1).val - 1).mulVec v) ∈ lcsSub A B (k + 1) :=
    lcsSub_mono A B (k + 1) (pow_add_one_sub_one_mem_lcsSub (k + 1) hBv _)
  exact Submodule.add_mem _ (Submodule.add_mem _ hABv hAv) hBv

def embedSub (f : Action p) (S : Submodule (ZMod p) (Vec p)) : Subgroup (V p ⋊[f.val] H p) where
  carrier := {x | x.right = 1 ∧ Multiplicative.toAdd x.left ∈ S}
  one_mem' := ⟨rfl, S.zero_mem⟩
  mul_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨by simp [hx1, hy1], ?_⟩
    simp only [SemidirectProduct.mul_left, hx1, map_one, MulAut.one_apply, toAdd_mul]
    exact S.add_mem hx2 hy2
  inv_mem' := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨by simp [hx1], ?_⟩
    simp only [SemidirectProduct.inv_left, hx1, inv_one, map_one, MulAut.one_apply, toAdd_inv]
    exact S.neg_mem hx2

lemma lcs_eq_embedSub (f : Action p) :
    ∀ k : ℕ, lcs (V p ⋊[f.val] H p) (k + 1) =
      embedSub f (lcsSub (actMat f e0 - 1) (actMat f e1 - 1) (k + 1))
  | 0 => by
    let A := actMat f e0 - 1
    let B := actMat f e1 - 1
    apply le_antisymm
    · rw [lcs, Subgroup.closure_le]
      rintro z ⟨x, _, y, rfl⟩
      refine ⟨(semidirect_comm f x y).1, ?_⟩
      rw [(semidirect_comm f x y).2]
      have h1 : (1 - actMat f y.right).mulVec (Multiplicative.toAdd x.left) =
          -((actMat f y.right - 1).mulVec (Multiplicative.toAdd x.left)) := by
        rw [← Matrix.neg_mulVec]; congr 1; abel
      rw [h1]
      exact Submodule.add_mem _
        (Submodule.neg_mem _ (actMat_sub_one_mem_lcsSub f 0 y.right Submodule.mem_top))
        (actMat_sub_one_mem_lcsSub f 0 x.right Submodule.mem_top)
    · rintro ⟨v, h⟩ ⟨hr, hv⟩
      dsimp at hr hv
      subst hr
      rw [lcsSub, Submodule.mem_sup] at hv
      rcases hv with ⟨u₁, ⟨w₁, _, rfl⟩, u₂, ⟨w₂, _, rfl⟩, hsum⟩
      have hA_mem : (⟨Multiplicative.ofAdd (A.mulVec w₁), 1⟩ : V p ⋊[f.val] H p) ∈
          lcs (V p ⋊[f.val] H p) 1 := by
        have heq : (⟨Multiplicative.ofAdd (A.mulVec w₁), 1⟩ : V p ⋊[f.val] H p) =
            comm ⟨1, e0⟩ ⟨Multiplicative.ofAdd w₁, 1⟩ := by
          rw [semidirect_ext_iff]
          refine ⟨?_, (semidirect_comm f _ _).1.symm⟩
          rw [(semidirect_comm f _ _).2]
          simp [A, actMat_one]
        rw [heq]
        exact Subgroup.subset_closure ⟨⟨1, e0⟩, Subgroup.mem_top _, ⟨Multiplicative.ofAdd w₁, 1⟩, rfl⟩
      have hB_mem : (⟨Multiplicative.ofAdd (B.mulVec w₂), 1⟩ : V p ⋊[f.val] H p) ∈
          lcs (V p ⋊[f.val] H p) 1 := by
        have heq : (⟨Multiplicative.ofAdd (B.mulVec w₂), 1⟩ : V p ⋊[f.val] H p) =
            comm ⟨1, e1⟩ ⟨Multiplicative.ofAdd w₂, 1⟩ := by
          rw [semidirect_ext_iff]
          refine ⟨?_, (semidirect_comm f _ _).1.symm⟩
          rw [(semidirect_comm f _ _).2]
          simp [B, actMat_one]
        rw [heq]
        exact Subgroup.subset_closure ⟨⟨1, e1⟩, Subgroup.mem_top _, ⟨Multiplicative.ofAdd w₂, 1⟩, rfl⟩
      have hprod : (⟨v, 1⟩ : V p ⋊[f.val] H p) =
          ⟨Multiplicative.ofAdd (A.mulVec w₁), 1⟩ * ⟨Multiplicative.ofAdd (B.mulVec w₂), 1⟩ := by
        rw [semidirect_ext_iff]
        refine ⟨?_, by simp⟩
        simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply, toAdd_mul, toAdd_ofAdd]
        exact hsum.symm
      rw [hprod]
      exact Subgroup.mul_mem _ hA_mem hB_mem
  | k + 1 => by
    let A := actMat f e0 - 1
    let B := actMat f e1 - 1
    have ih := lcs_eq_embedSub f k
    apply le_antisymm
    · rw [lcs, Subgroup.closure_le]
      rintro z ⟨x, hx, y, rfl⟩
      rw [ih] at hx
      rcases hx with ⟨hxr, hxl⟩
      refine ⟨(semidirect_comm f x y).1, ?_⟩
      rw [(semidirect_comm f x y).2, hxr, actMat_one, sub_self, Matrix.zero_mulVec, add_zero]
      have h1 : (1 - actMat f y.right).mulVec (Multiplicative.toAdd x.left) =
          -((actMat f y.right - 1).mulVec (Multiplicative.toAdd x.left)) := by
        rw [← Matrix.neg_mulVec]; congr 1; abel
      rw [h1]
      exact Submodule.neg_mem _ (actMat_sub_one_mem_lcsSub f (k + 1) y.right hxl)
    · rintro ⟨v, h⟩ ⟨hr, hv⟩
      dsimp at hr hv
      subst hr
      rw [lcsSub, Submodule.mem_sup] at hv
      rcases hv with ⟨u₁, ⟨w₁, hw₁, rfl⟩, u₂, ⟨w₂, hw₂, rfl⟩, hsum⟩
      have hA_mem : (⟨Multiplicative.ofAdd (A.mulVec w₁), 1⟩ : V p ⋊[f.val] H p) ∈
          lcs (V p ⋊[f.val] H p) (k + 2) := by
        have hneg_mem : (⟨Multiplicative.ofAdd (-A.mulVec w₁), 1⟩ : V p ⋊[f.val] H p) ∈
            lcs (V p ⋊[f.val] H p) (k + 2) := by
          have heq : (⟨Multiplicative.ofAdd (-A.mulVec w₁), 1⟩ : V p ⋊[f.val] H p) =
              comm ⟨Multiplicative.ofAdd w₁, 1⟩ ⟨1, e0⟩ := by
            rw [semidirect_ext_iff]
            refine ⟨?_, (semidirect_comm f _ _).1.symm⟩
            rw [(semidirect_comm f _ _).2]
            simp only [actMat_one, sub_self, Matrix.zero_mulVec, add_zero, toAdd_ofAdd]
            rw [← Matrix.neg_mulVec]; congr 1; dsimp [A]; abel
          rw [heq]
          refine Subgroup.subset_closure ⟨⟨Multiplicative.ofAdd w₁, 1⟩, ?_, ⟨1, e0⟩, rfl⟩
          rw [ih]; exact ⟨rfl, by simpa using hw₁⟩
        have hinv : (⟨Multiplicative.ofAdd (A.mulVec w₁), 1⟩ : V p ⋊[f.val] H p) =
            (⟨Multiplicative.ofAdd (-A.mulVec w₁), 1⟩ : V p ⋊[f.val] H p)⁻¹ := by
          rw [semidirect_ext_iff]; simp
        rw [hinv]
        exact Subgroup.inv_mem _ hneg_mem
      have hB_mem : (⟨Multiplicative.ofAdd (B.mulVec w₂), 1⟩ : V p ⋊[f.val] H p) ∈
          lcs (V p ⋊[f.val] H p) (k + 2) := by
        have hneg_mem : (⟨Multiplicative.ofAdd (-B.mulVec w₂), 1⟩ : V p ⋊[f.val] H p) ∈
            lcs (V p ⋊[f.val] H p) (k + 2) := by
          have heq : (⟨Multiplicative.ofAdd (-B.mulVec w₂), 1⟩ : V p ⋊[f.val] H p) =
              comm ⟨Multiplicative.ofAdd w₂, 1⟩ ⟨1, e1⟩ := by
            rw [semidirect_ext_iff]
            refine ⟨?_, (semidirect_comm f _ _).1.symm⟩
            rw [(semidirect_comm f _ _).2]
            simp only [actMat_one, sub_self, Matrix.zero_mulVec, add_zero, toAdd_ofAdd]
            rw [← Matrix.neg_mulVec]; congr 1; dsimp [B]; abel
          rw [heq]
          refine Subgroup.subset_closure ⟨⟨Multiplicative.ofAdd w₂, 1⟩, ?_, ⟨1, e1⟩, rfl⟩
          rw [ih]; exact ⟨rfl, by simpa using hw₂⟩
        have hinv : (⟨Multiplicative.ofAdd (B.mulVec w₂), 1⟩ : V p ⋊[f.val] H p) =
            (⟨Multiplicative.ofAdd (-B.mulVec w₂), 1⟩ : V p ⋊[f.val] H p)⁻¹ := by
          rw [semidirect_ext_iff]; simp
        rw [hinv]
        exact Subgroup.inv_mem _ hneg_mem
      have hprod : (⟨v, 1⟩ : V p ⋊[f.val] H p) =
          ⟨Multiplicative.ofAdd (A.mulVec w₁), 1⟩ * ⟨Multiplicative.ofAdd (B.mulVec w₂), 1⟩ := by
        rw [semidirect_ext_iff]
        refine ⟨?_, by simp⟩
        simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply, toAdd_mul, toAdd_ofAdd]
        exact hsum.symm
      rw [hprod]
      exact Subgroup.mul_mem _ hA_mem hB_mem

lemma card_lcs_eq (f : Action p) (k : ℕ) :
    Nat.card (lcs (V p ⋊[f.val] H p) (k + 1)) =
      Nat.card ↥(lcsSub (actMat f e0 - 1) (actMat f e1 - 1) (k + 1)) := by
  rw [lcs_eq_embedSub]
  apply Nat.card_congr
  exact
    { toFun := fun ⟨x, hx⟩ => ⟨Multiplicative.toAdd x.left, hx.2⟩
      invFun := fun ⟨v, hv⟩ => ⟨⟨Multiplicative.ofAdd v, 1⟩, ⟨rfl, by simpa using hv⟩⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext (SemidirectProduct.ext rfl hx.1.symm)
      right_inv := fun ⟨v, _⟩ => by ext; rfl }

/-! #### Coordinate Subspaces and Exact Cardinalities -/

lemma natCard_zmod (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

def coordSub (S : Finset (Fin 4)) : Submodule (ZMod p) (Vec p) where
  carrier := {v | ∀ i : Fin 4, i ∉ S → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun c _ hx i hi => by simp [hx i hi]

lemma card_coordSub (S : Finset (Fin 4)) : Nat.card ↥(coordSub (p := p) S) = p ^ S.card := by
  let e : ↥(coordSub (p := p) S) ≃ (S → ZMod p) :=
    { toFun := fun v i => v.val i.val
      invFun := fun u => ⟨fun i => if h : i ∈ S then u ⟨i, h⟩ else 0,
        fun i hi => by simp [hi]⟩
      left_inv := fun ⟨v, hv⟩ => by
        ext i; by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, hv i hi]
      right_inv := fun u => by
        ext ⟨i, hi⟩; simp [hi] }
  rw [Nat.card_congr e, Nat.card_fun, natCard_zmod, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma card_coordSet (S : Finset (Fin 4)) :
    Nat.card {v : Vec p | ∀ i : Fin 4, i ∉ S → v i = 0} = p ^ S.card :=
  card_coordSub S

lemma lcsSub_step_eq {A B : Mat p} {S_in S_out : Submodule (ZMod p) (Vec p)}
    (hA : ∀ v ∈ S_in, A.mulVec v ∈ S_out)
    (hB : ∀ v ∈ S_in, B.mulVec v ∈ S_out)
    (hsurj : ∀ u ∈ S_out, ∃ w₁ ∈ S_in, ∃ w₂ ∈ S_in, A.mulVec w₁ + B.mulVec w₂ = u) :
    S_in.map A.mulVecLin ⊔ S_in.map B.mulVecLin = S_out := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩; exact hA v hv
    · rintro _ ⟨v, hv, rfl⟩; exact hB v hv
  · intro u hu
    rcases hsurj u hu with ⟨w₁, hw₁, w₂, hw₂, hsum⟩
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨w₁, hw₁, rfl⟩)
      (Submodule.mem_sup_right ⟨w₂, hw₂, rfl⟩)

lemma card_lt_of_ssubset {α : Type*} [Finite α] {S T : Set α}
    (hsub : S ⊆ T) {x : α} (hxT : x ∈ T) (hxS : x ∉ S) :
    Nat.card S < Nat.card T := by
  have hss : S ⊂ T := Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hxS (h ▸ hxT)⟩
  simpa [Set.ncard_def] using Set.ncard_lt_ncard hss (Set.toFinite T)

/-! #### Tie-Breaker #1: `lowCommSet G p` Separating `C3, C4, C5` (All Primes `p ≥ 2`) -/

lemma commImage_card_gt_p_of_surj {f : Action p} {x : V p ⋊[f.val] H p}
    (hsurj : ∀ u₀ u₁ : ZMod p, ∃ y : V p ⋊[f.val] H p,
      Multiplicative.toAdd (comm x y).left 0 = u₀ ∧
      Multiplicative.toAdd (comm x y).left 1 = u₁) :
    ¬ Nat.card (commImage x) ≤ p := by
  let g : commImage x → ZMod p × ZMod p :=
    fun z => (Multiplicative.toAdd z.val.left 0, Multiplicative.toAdd z.val.left 1)
  have hg : Function.Surjective g := by
    rintro ⟨u₀, u₁⟩
    rcases hsurj u₀ u₁ with ⟨y, hy0, hy1⟩
    exact ⟨⟨comm x y, ⟨y, rfl⟩⟩, Prod.ext hy0 hy1⟩
  have hle : Nat.card (ZMod p × ZMod p) ≤ Nat.card (commImage x) :=
    Nat.card_le_card_of_surjective g hg
  have hsq : Nat.card (ZMod p × ZMod p) = p * p := by simp [ZMod.card]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  nlinarith

lemma commImage_card_le_p_of_coord {f : Action p} {x : V p ⋊[f.val] H p} (k : Fin 4)
    (hzero : ∀ y : V p ⋊[f.val] H p, ∀ i : Fin 4, i ≠ k →
      Multiplicative.toAdd (comm x y).left i = 0) :
    Nat.card (commImage x) ≤ p := by
  let g : commImage x → ZMod p := fun z => Multiplicative.toAdd z.val.left k
  have hg : Function.Injective g := by
    rintro ⟨z₁, ⟨y₁, rfl⟩⟩ ⟨z₂, ⟨y₂, rfl⟩⟩ hEq
    apply Subtype.ext
    rw [semidirect_ext_iff]
    refine ⟨?_, (semidirect_comm f x y₁).1.trans (semidirect_comm f x y₂).1.symm⟩
    ext i
    by_cases hik : i = k
    · subst hik; exact hEq
    · rw [hzero y₁ i hik, hzero y₂ i hik]
  have hle := Nat.card_le_card_of_injective g hg
  simpa [ZMod.card] using hle

/-- Commutator formula for any zero-product action `actMat f h = 1 + h₀ • A + h₁ • B`. -/
lemma semidirect_comm_zero_prod {f : Action p} {A B : Mat p}
    (hact : ∀ h : H p, actMat f h = 1 + Multiplicative.toAdd h 0 • A + Multiplicative.toAdd h 1 • B)
    (x y : V p ⋊[f.val] H p) :
    Multiplicative.toAdd (comm x y).left =
      (Multiplicative.toAdd x.right 0 • A + Multiplicative.toAdd x.right 1 • B).mulVec
        (Multiplicative.toAdd y.left) -
      (Multiplicative.toAdd y.right 0 • A + Multiplicative.toAdd y.right 1 • B).mulVec
        (Multiplicative.toAdd x.left) := by
  rw [(semidirect_comm f x y).2, hact x.right, hact y.right]
  have h1 : (1 : Mat p) - (1 + Multiplicative.toAdd y.right 0 • A + Multiplicative.toAdd y.right 1 • B) =
      -(Multiplicative.toAdd y.right 0 • A + Multiplicative.toAdd y.right 1 • B) := by abel
  have h2 : (1 + Multiplicative.toAdd x.right 0 • A + Multiplicative.toAdd x.right 1 • B) - 1 =
      Multiplicative.toAdd x.right 0 • A + Multiplicative.toAdd x.right 1 • B := by abel
  rw [h1, h2, Matrix.neg_mulVec, add_comm, sub_eq_add_neg]

lemma card_lowCommSet_C3 {f : Action p}
    (hact : ∀ h : H p, actMat f h =
      1 + Multiplicative.toAdd h 0 • E 0 2 + Multiplicative.toAdd h 1 • E 1 3) :
    p ^ 4 < Nat.card (lowCommSet (V p ⋊[f.val] H p) p) := by
  let S : Set (V p ⋊[f.val] H p) :=
    {x | Multiplicative.toAdd x.right 0 = 0 ∧ Multiplicative.toAdd x.left 2 = 0}
  have hsub : S ⊆ lowCommSet (V p ⋊[f.val] H p) p := by
    intro x ⟨ha, hv2⟩
    apply commImage_card_le_p_of_coord 1
    intro y i hi
    rw [semidirect_comm_zero_prod hact]
    fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, ha, hv2] at hi ⊢
  let x₀ : V p ⋊[f.val] H p := ⟨1, e0⟩
  have hx₀_mem : x₀ ∈ lowCommSet (V p ⋊[f.val] H p) p := by
    apply commImage_card_le_p_of_coord 0
    intro y i hi
    rw [semidirect_comm_zero_prod hact]
    fin_cases i <;> simp [x₀, e0, E_apply, Matrix.mulVec, dotProduct] at hi ⊢
  have hx₀_not : x₀ ∉ S := by
    intro ⟨ha, _⟩; simp [x₀, e0] at ha
  have hcardS : Nat.card S = p ^ 4 := by
    let e : S ≃ (Fin 4 → ZMod p) :=
      { toFun := fun ⟨x, _⟩ =>
          ![Multiplicative.toAdd x.left 0, Multiplicative.toAdd x.left 1,
            Multiplicative.toAdd x.left 3, Multiplicative.toAdd x.right 1]
        invFun := fun u =>
          ⟨⟨Multiplicative.ofAdd ![u 0, u 1, 0, u 2], Multiplicative.ofAdd ![0, u 3]⟩,
           ⟨by simp, by simp⟩⟩
        left_inv := fun ⟨⟨v, h⟩, ⟨ha, hv2⟩⟩ => by
          apply Subtype.ext; rw [semidirect_ext_iff]
          refine ⟨?_, ?_⟩
          · ext i; fin_cases i <;> simp [hv2]
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha]
        right_inv := fun u => by ext i; fin_cases i <;> simp }
    rw [Nat.card_congr e, Nat.card_fun, natCard_zmod, Nat.card_fin]
  rw [← hcardS]
  exact card_lt_of_ssubset hsub hx₀_mem hx₀_not

lemma card_lowCommSet_C4 {f : Action p}
    (hact : ∀ h : H p, actMat f h =
      1 + Multiplicative.toAdd h 0 • (E 0 2 + E 1 3) + Multiplicative.toAdd h 1 • E 0 3) :
    Nat.card (lowCommSet (V p ⋊[f.val] H p) p) = p ^ 4 := by
  have hchar : lowCommSet (V p ⋊[f.val] H p) p =
      {x : V p ⋊[f.val] H p | Multiplicative.toAdd x.right 0 = 0 ∧ Multiplicative.toAdd x.left 3 = 0} := by
    ext x
    constructor
    · intro hx
      by_contra hne
      apply commImage_card_gt_p_of_surj (f := f) (x := x) _ hx
      intro u₀ u₁
      by_cases ha : Multiplicative.toAdd x.right 0 ≠ 0
      · let a := Multiplicative.toAdd x.right 0
        let b := Multiplicative.toAdd x.right 1
        refine ⟨⟨Multiplicative.ofAdd ![0, 0, a⁻¹ * (u₀ - b * (a⁻¹ * u₁)), a⁻¹ * u₁], 1⟩, ?_, ?_⟩
        · rw [semidirect_comm_zero_prod hact]
          simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          dsimp [a, b]; field_simp; ring
        · rw [semidirect_comm_zero_prod hact]
          simp [E_apply, Matrix.mulVec, dotProduct]
          dsimp [a]; field_simp
      · push Not at ha
        have hv3 : Multiplicative.toAdd x.left 3 ≠ 0 := by
          intro h3; exact hne ⟨ha, h3⟩
        let v₂ := Multiplicative.toAdd x.left 2
        let v₃ := Multiplicative.toAdd x.left 3
        refine ⟨⟨1, Multiplicative.ofAdd ![-v₃⁻¹ * u₁, v₃⁻¹ * (-u₀ - (-v₃⁻¹ * u₁) * v₂)]⟩, ?_, ?_⟩
        · rw [semidirect_comm_zero_prod hact]
          simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          dsimp [v₂, v₃]; field_simp; ring
        · rw [semidirect_comm_zero_prod hact]
          simp [E_apply, Matrix.mulVec, dotProduct]
          dsimp [v₃]; field_simp
    · rintro ⟨ha, hv3⟩
      apply commImage_card_le_p_of_coord 0
      intro y i hi
      rw [semidirect_comm_zero_prod hact]
      fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, ha, hv3] at hi ⊢
  rw [hchar]
  let e : ↥{x : V p ⋊[f.val] H p | Multiplicative.toAdd x.right 0 = 0 ∧
      Multiplicative.toAdd x.left 3 = 0} ≃ (Fin 4 → ZMod p) :=
    { toFun := fun ⟨x, _⟩ =>
        ![Multiplicative.toAdd x.left 0, Multiplicative.toAdd x.left 1,
          Multiplicative.toAdd x.left 2, Multiplicative.toAdd x.right 1]
      invFun := fun u =>
        ⟨⟨Multiplicative.ofAdd ![u 0, u 1, u 2, 0], Multiplicative.ofAdd ![0, u 3]⟩,
         ⟨by simp, by simp⟩⟩
      left_inv := fun ⟨⟨v, h⟩, ⟨ha, hv3⟩⟩ => by
        apply Subtype.ext; rw [semidirect_ext_iff]
        refine ⟨?_, ?_⟩
        · ext i; fin_cases i <;> simp [hv3]
        · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [ha]
      right_inv := fun u => by ext i; fin_cases i <;> simp }
  rw [Nat.card_congr e, Nat.card_fun, natCard_zmod, Nat.card_fin]

lemma card_lowCommSet_C5_two {f : Action 2}
    (hact : ∀ h : H 2, actMat f h =
      1 + Multiplicative.toAdd h 0 • (E 0 2 + E 1 3) +
      Multiplicative.toAdd h 1 • (E 0 3 + E 1 2 + E 1 3)) :
    Nat.card (lowCommSet (V 2 ⋊[f.val] H 2) 2) ≤ 2 ^ 2 := by
  let S : Set (V 2 ⋊[f.val] H 2) :=
    {x | Multiplicative.toAdd x.right 0 = 0 ∧ Multiplicative.toAdd x.right 1 = 0 ∧
         Multiplicative.toAdd x.left 2 = 0 ∧ Multiplicative.toAdd x.left 3 = 0}
  have hsub : lowCommSet (V 2 ⋊[f.val] H 2) 2 ⊆ S := by
    intro x hx
    by_contra hne
    apply commImage_card_gt_p_of_surj (f := f) (x := x) _ hx
    intro u₀ u₁
    let a := Multiplicative.toAdd x.right 0
    let b := Multiplicative.toAdd x.right 1
    let v₂ := Multiplicative.toAdd x.left 2
    let v₃ := Multiplicative.toAdd x.left 3
    by_cases hab : a ≠ 0 ∨ b ≠ 0
    · rcases zmod2_eq_zero_or_one a with ha | ha <;>
        rcases zmod2_eq_zero_or_one b with hb | hb
      · simp [ha, hb] at hab
      · refine ⟨⟨Multiplicative.ofAdd ![0, 0, u₀ + u₁, u₀], 1⟩, ?_, ?_⟩ <;>
          (rw [semidirect_comm_zero_prod hact];
           simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
             show Multiplicative.toAdd x.right 0 = 0 from ha,
             show Multiplicative.toAdd x.right 1 = 1 from hb];
           try (rcases zmod2_eq_zero_or_one u₀ with rfl | rfl <;>
             rcases zmod2_eq_zero_or_one u₁ with rfl | rfl <;> decide))
      · refine ⟨⟨Multiplicative.ofAdd ![0, 0, u₀, u₁], 1⟩, ?_, ?_⟩ <;>
          (rw [semidirect_comm_zero_prod hact];
           simp [E_apply, Matrix.mulVec, dotProduct,
             show Multiplicative.toAdd x.right 0 = 1 from ha,
             show Multiplicative.toAdd x.right 1 = 0 from hb])
      · refine ⟨⟨Multiplicative.ofAdd ![0, 0, u₁, u₀ + u₁], 1⟩, ?_, ?_⟩ <;>
          (rw [semidirect_comm_zero_prod hact];
           simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
             show Multiplicative.toAdd x.right 0 = 1 from ha,
             show Multiplicative.toAdd x.right 1 = 1 from hb];
           try (rcases zmod2_eq_zero_or_one u₀ with rfl | rfl <;>
             rcases zmod2_eq_zero_or_one u₁ with rfl | rfl <;> decide))
    · push Not at hab
      have hv : v₂ ≠ 0 ∨ v₃ ≠ 0 := by
        by_contra hv; push Not at hv; exact hne ⟨hab.1, hab.2, hv.1, hv.2⟩
      rcases zmod2_eq_zero_or_one v₂ with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one v₃ with h3 | h3
      · simp [h2, h3] at hv
      · refine ⟨⟨1, Multiplicative.ofAdd ![u₀ + u₁, u₀]⟩, ?_, ?_⟩ <;>
          (rw [semidirect_comm_zero_prod hact];
           simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
             show Multiplicative.toAdd x.left 2 = 0 from h2,
             show Multiplicative.toAdd x.left 3 = 1 from h3];
           try (rcases zmod2_eq_zero_or_one u₀ with rfl | rfl <;>
             rcases zmod2_eq_zero_or_one u₁ with rfl | rfl <;> decide))
      · refine ⟨⟨1, Multiplicative.ofAdd ![u₀, u₁]⟩, ?_, ?_⟩ <;>
          (rw [semidirect_comm_zero_prod hact];
           simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
             show Multiplicative.toAdd x.left 2 = 1 from h2,
             show Multiplicative.toAdd x.left 3 = 0 from h3])
      · refine ⟨⟨1, Multiplicative.ofAdd ![u₁, u₀ + u₁]⟩, ?_, ?_⟩ <;>
          (rw [semidirect_comm_zero_prod hact];
           simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
             show Multiplicative.toAdd x.left 2 = 1 from h2,
             show Multiplicative.toAdd x.left 3 = 1 from h3];
           try (rcases zmod2_eq_zero_or_one u₀ with rfl | rfl <;>
             rcases zmod2_eq_zero_or_one u₁ with rfl | rfl <;> decide))
  have hcardS : Nat.card S = 2 ^ 2 := by
    let e : S ≃ (Fin 2 → ZMod 2) :=
      { toFun := fun ⟨x, _⟩ => ![Multiplicative.toAdd x.left 0, Multiplicative.toAdd x.left 1]
        invFun := fun u => ⟨⟨Multiplicative.ofAdd ![u 0, u 1, 0, 0], 1⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨⟨v, h⟩, ⟨h0, h1, h2, h3⟩⟩ => by
          apply Subtype.ext; rw [semidirect_ext_iff]
          refine ⟨?_, ?_⟩
          · ext i; fin_cases i <;> simp [h2, h3]
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [h0, h1]
        right_inv := fun u => by ext i; fin_cases i <;> simp }
    rw [Nat.card_congr e, Nat.card_fun, natCard_zmod, Nat.card_fin]
  rw [← hcardS]
  exact Set.ncard_le_ncard hsub (Set.toFinite S)

lemma card_lowCommSet_C5_odd (hp2 : p ≠ 2) {f : Action p}
    (hact : ∀ h : H p, actMat f h =
      1 + Multiplicative.toAdd h 0 • (E 0 2 + E 1 3) +
      Multiplicative.toAdd h 1 • (nonSq p hp2 • E 0 3 + E 1 2)) :
    Nat.card (lowCommSet (V p ⋊[f.val] H p) p) ≤ p ^ 2 := by
  let d := nonSq p hp2
  let S : Set (V p ⋊[f.val] H p) :=
    {x | Multiplicative.toAdd x.right 0 = 0 ∧ Multiplicative.toAdd x.right 1 = 0 ∧
         Multiplicative.toAdd x.left 2 = 0 ∧ Multiplicative.toAdd x.left 3 = 0}
  have hdet_ne : ∀ r s : ZMod p, (r ≠ 0 ∨ s ≠ 0) → r ^ 2 - d * s ^ 2 ≠ 0 := by
    intro r s hrs h0
    by_cases hs : s = 0
    · rw [hs] at h0 hrs; simp at h0; exact hrs.resolve_right (not_not.mpr rfl) h0
    · apply nonSq_not_sq hp2 (r * s⁻¹)
      have : r ^ 2 = d * s ^ 2 := sub_eq_zero.mp h0
      calc (r * s⁻¹) ^ 2 = r ^ 2 * (s ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
        _ = d * (s ^ 2 * (s ^ 2)⁻¹) := by rw [this]; ring
        _ = d := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hs), mul_one]
  have hsub : lowCommSet (V p ⋊[f.val] H p) p ⊆ S := by
    intro x hx
    by_contra hne
    apply commImage_card_gt_p_of_surj (f := f) (x := x) _ hx
    intro u₀ u₁
    let a := Multiplicative.toAdd x.right 0
    let b := Multiplicative.toAdd x.right 1
    let v₂ := Multiplicative.toAdd x.left 2
    let v₃ := Multiplicative.toAdd x.left 3
    by_cases hab : a ≠ 0 ∨ b ≠ 0
    · have hdet : a ^ 2 - d * b ^ 2 ≠ 0 := hdet_ne a b hab
      let D := a ^ 2 - d * b ^ 2
      have hD : D * D⁻¹ = 1 := mul_inv_cancel₀ hdet
      refine ⟨⟨Multiplicative.ofAdd ![0, 0, D⁻¹ * (a * u₀ - d * b * u₁), D⁻¹ * (-b * u₀ + a * u₁)], 1⟩, ?_, ?_⟩
      · rw [semidirect_comm_zero_prod hact]
        simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        dsimp [a, b, d, D] at hD ⊢
        linear_combination u₀ * hD
      · rw [semidirect_comm_zero_prod hact]
        simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        dsimp [a, b, d, D] at hD ⊢
        linear_combination u₁ * hD
    · push Not at hab
      have hv : v₂ ≠ 0 ∨ v₃ ≠ 0 := by
        by_contra hv; push Not at hv; exact hne ⟨hab.1, hab.2, hv.1, hv.2⟩
      have hdet : v₂ ^ 2 - d * v₃ ^ 2 ≠ 0 := hdet_ne v₂ v₃ hv
      let D := v₂ ^ 2 - d * v₃ ^ 2
      have hD : D * D⁻¹ = 1 := mul_inv_cancel₀ hdet
      refine ⟨⟨1, Multiplicative.ofAdd ![D⁻¹ * (-v₂ * u₀ + d * v₃ * u₁), D⁻¹ * (v₃ * u₀ - v₂ * u₁)]⟩, ?_, ?_⟩
      · rw [semidirect_comm_zero_prod hact]
        simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        dsimp [v₂, v₃, d, D] at hD ⊢
        linear_combination u₀ * hD
      · rw [semidirect_comm_zero_prod hact]
        simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        dsimp [v₂, v₃, d, D] at hD ⊢
        linear_combination u₁ * hD
  have hcardS : Nat.card S = p ^ 2 := by
    let e : S ≃ (Fin 2 → ZMod p) :=
      { toFun := fun ⟨x, _⟩ => ![Multiplicative.toAdd x.left 0, Multiplicative.toAdd x.left 1]
        invFun := fun u => ⟨⟨Multiplicative.ofAdd ![u 0, u 1, 0, 0], 1⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨⟨v, h⟩, ⟨h0, h1, h2, h3⟩⟩ => by
          apply Subtype.ext; rw [semidirect_ext_iff]
          refine ⟨?_, ?_⟩
          · ext i; fin_cases i <;> simp [h2, h3]
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [h0, h1]
        right_inv := fun u => by ext i; fin_cases i <;> simp }
    rw [Nat.card_congr e, Nat.card_fun, natCard_zmod, Nat.card_fin]
  rw [← hcardS]
  exact Set.ncard_le_ncard hsub (Set.toFinite S)

/-! #### Tie-Breaker #2: `engel2Set` Separating `C9` vs `C10` (All Odd Primes `p ≥ 3`) -/

lemma card_engel2Set_C9 {f : Action p}
    (hact : ∀ h : H p, actMat f h =
      expOdd p (Multiplicative.toAdd h 0 • J3 + Multiplicative.toAdd h 1 • (E 0 3 - E 3 2))) :
    p ^ 4 < Nat.card (engel2Set (V p ⋊[f.val] H p)) := by
  let S : Set (V p ⋊[f.val] H p) := {x | x.right = 1}
  have hsub : S ⊆ engel2Set (V p ⋊[f.val] H p) := by
    intro x hx y
    rw [semidirect_ext_iff]
    refine ⟨?_, (semidirect_comm_comm f y x).1⟩
    rw [(semidirect_comm_comm f y x).2, hx, actMat_one, sub_self, Matrix.zero_mulVec]
    rfl
  let x₀ : V p ⋊[f.val] H p := ⟨1, e0 * e1⟩
  have hx₀_not : x₀ ∉ S := by
    intro hr
    have h0 : Multiplicative.toAdd (α := Fin 2 → ZMod p) x₀.right 0 = 0 := by rw [hr]; rfl
    simp [x₀, e0, e1] at h0
  have hx₀_mem : x₀ ∈ engel2Set (V p ⋊[f.val] H p) := by
    intro y
    rw [semidirect_ext_iff]
    refine ⟨?_, (semidirect_comm_comm f y x₀).1⟩
    rw [(semidirect_comm_comm f y x₀).2]
    have hZ : actMat f x₀.right = 1 + (J3 + (E 0 3 - E 3 2)) := by
      rw [hact]
      have h0 : Multiplicative.toAdd (α := Fin 2 → ZMod p) x₀.right 0 = 1 := by simp [x₀, e0, e1]
      have h1 : Multiplicative.toAdd (α := Fin 2 → ZMod p) x₀.right 1 = 1 := by simp [x₀, e0, e1]
      rw [h0, h1, one_smul, one_smul]
      apply expOdd_eq_of_sq_zero
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [sq, J3, E_apply, Matrix.mul_apply, Fin.sum_univ_four]
    have hsq : (1 - actMat f x₀.right) ^ 2 = 0 := by
      rw [hZ]
      have : (1 : Mat p) - (1 + (J3 + (E 0 3 - E 3 2))) = -(J3 + (E 0 3 - E 3 2)) := by abel
      rw [this, neg_sq]
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [sq, J3, E_apply, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [x₀, SemidirectProduct.one_left, toAdd_one, Matrix.mulVec_zero, add_zero,
      Matrix.mulVec_mulVec, ← sq, hsq, Matrix.zero_mulVec]
  have hcardS : Nat.card S = p ^ 4 := by
    let e : S ≃ Vec p :=
      { toFun := fun ⟨x, _⟩ => Multiplicative.toAdd x.left
        invFun := fun v => ⟨⟨Multiplicative.ofAdd v, 1⟩, rfl⟩
        left_inv := fun ⟨x, hx⟩ => by apply Subtype.ext; rw [semidirect_ext_iff]; exact ⟨rfl, hx.symm⟩
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_fun, natCard_zmod, Nat.card_fin]
  rw [← hcardS]
  exact card_lt_of_ssubset hsub hx₀_mem hx₀_not

lemma sq_sub_expOdd_cube_zero {Z : Mat p} (hZ3 : Z ^ 3 = 0) :
    (1 - (1 + Z + (2 : ZMod p)⁻¹ • Z ^ 2)) ^ 2 = Z ^ 2 := by
  have h1 : (1 : Mat p) - (1 + Z + (2 : ZMod p)⁻¹ • Z ^ 2) = -(Z + (2 : ZMod p)⁻¹ • Z ^ 2) := by abel
  have hZ4 : Z ^ 2 * Z ^ 2 = 0 := by rw [← pow_add, pow_succ Z 3, hZ3, zero_mul]
  rw [h1, neg_sq, sq, add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, ← pow_succ, ← pow_succ', hZ3, hZ4, ← sq]
  simp

lemma card_engel2Set_C10 (hp2 : p ≠ 2) {f : Action p}
    (hact : ∀ h : H p, actMat f h =
      expOdd p (Multiplicative.toAdd h 0 • J3 +
        Multiplicative.toAdd h 1 • (E 0 3 - nonSq p hp2 • E 3 2))) :
    Nat.card (engel2Set (V p ⋊[f.val] H p)) ≤ p ^ 4 := by
  let S : Set (V p ⋊[f.val] H p) := {x | x.right = 1}
  have hsub : engel2Set (V p ⋊[f.val] H p) ⊆ S := by
    intro x hx
    let a := Multiplicative.toAdd x.right 0
    let b := Multiplicative.toAdd x.right 1
    let d := nonSq p hp2
    let Z : Mat p := a • J3 + b • (E 0 3 - d • E 3 2)
    have hZ2 : Z ^ 2 = (a ^ 2 - d * b ^ 2) • E 0 2 := by
      ext r c
      (fin_cases r <;> fin_cases c <;>
        simp [Z, sq, J3, E_apply, Matrix.mul_apply, Fin.sum_univ_four])
      ring
    have hZ3 : Z ^ 3 = 0 := by
      rw [pow_succ, hZ2]
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Z, J3, E_apply, Matrix.mul_apply]
    have hM : actMat f x.right = 1 + Z + (2 : ZMod p)⁻¹ • Z ^ 2 := by
      rw [hact, expOdd_eq_of_cube_zero hZ3]
    have hsq : (1 - actMat f x.right) ^ 2 = Z ^ 2 := by
      rw [hM]; exact sq_sub_expOdd_cube_zero hZ3
    -- Apply hx to y = (ofAdd (Pi.single 2 1), 1)
    have hy := hx ⟨Multiplicative.ofAdd (Pi.single 2 1), 1⟩
    have hl := congrArg (fun z : V p ⋊[f.val] H p => Multiplicative.toAdd z.left 0) hy
    rw [(semidirect_comm_comm f _ x).2, actMat_one, sub_self, Matrix.zero_mulVec, add_zero,
      Matrix.mulVec_mulVec, ← sq, hsq, hZ2] at hl
    simp only [toAdd_ofAdd, SemidirectProduct.one_left, toAdd_one, Pi.zero_apply,
      E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul,
      Pi.single_apply] at hl
    have hab0 : a ^ 2 - d * b ^ 2 = 0 := by simpa using hl
    have hb0 : b = 0 := by
      by_contra hb
      apply nonSq_not_sq hp2 (a * b⁻¹)
      have hsqeq : a ^ 2 = d * b ^ 2 := sub_eq_zero.mp hab0
      calc (a * b⁻¹) ^ 2 = a ^ 2 * (b ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
        _ = d * (b ^ 2 * (b ^ 2)⁻¹) := by rw [hsqeq]; ring
        _ = d := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hb), mul_one]
    have ha0 : a = 0 := by rw [hb0] at hab0; simp at hab0; exact hab0
    apply Multiplicative.toAdd.injective
    ext i; fin_cases i
    · exact ha0
    · exact hb0
  have hcardS : Nat.card S = p ^ 4 := by
    let e : S ≃ Vec p :=
      { toFun := fun ⟨x, _⟩ => Multiplicative.toAdd x.left
        invFun := fun v => ⟨⟨Multiplicative.ofAdd v, 1⟩, rfl⟩
        left_inv := fun ⟨x, hx⟩ => by apply Subtype.ext; rw [semidirect_ext_iff]; exact ⟨rfl, hx.symm⟩
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_fun, natCard_zmod, Nat.card_fin]
  rw [← hcardS]
  exact Set.ncard_le_ncard hsub (Set.toFinite S)

/-! #### Tie-Breaker #3: `center2Set` Separating `C11` vs `C12` (All Primes `p ≥ 5`) -/

lemma card_center2Set_C11 (hp3 : p ≠ 3) {f : Action p}
    (hact : ∀ h : H p, actMat f h =
      expOdd p (Multiplicative.toAdd h 0 • J4 + Multiplicative.toAdd h 1 • E 0 3)) :
    p ^ 2 < Nat.card (center2Set (V p ⋊[f.val] H p)) := by
  have hMe0 : actMat f e0 - 1 = J4 + (2 : ZMod p)⁻¹ • (E 0 2 + E 1 3) + (6 : ZMod p)⁻¹ • E 0 3 := by
    rw [hact e0]
    have h0 : Multiplicative.toAdd (α := Fin 2 → ZMod p) e0 0 = 1 := by simp [e0]
    have h1 : Multiplicative.toAdd (α := Fin 2 → ZMod p) e0 1 = 0 := by simp [e0]
    rw [h0, h1, one_smul, zero_smul, add_zero, expOdd, if_neg hp3, J4_sq, J4_cube]; abel
  have hM1 : actMat f e1 = 1 + E 0 3 := by
    rw [hact e1]
    have h0 : Multiplicative.toAdd (α := Fin 2 → ZMod p) e1 0 = 0 := by simp [e1]
    have h1 : Multiplicative.toAdd (α := Fin 2 → ZMod p) e1 1 = 1 := by simp [e1]
    rw [h0, h1, zero_smul, one_smul, zero_add]
    apply expOdd_eq_of_sq_zero
    ext r c; fin_cases r <;> fin_cases c <;> simp [sq, E_apply, Matrix.mul_apply]
  have hcent_of : ∀ v : Vec p, v 1 = 0 → v 2 = 0 → v 3 = 0 →
      (⟨Multiplicative.ofAdd v, 1⟩ : V p ⋊[f.val] H p) ∈ centerSet (V p ⋊[f.val] H p) := by
    intro v hv1 hv2 hv3
    rw [mem_centerSet_iff]
    refine ⟨rfl, ?_, ?_⟩
    · rw [hMe0]
      ext i; fin_cases i <;>
        simp [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv1, hv2, hv3]
    · rw [hM1]
      ext i; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct, hv3]
  let S : Set (V p ⋊[f.val] H p) :=
    {x | x.right = 1 ∧ Multiplicative.toAdd x.left 2 = 0 ∧ Multiplicative.toAdd x.left 3 = 0}
  have hsub : S ⊆ center2Set (V p ⋊[f.val] H p) := by
    intro x ⟨hr, hv2, hv3⟩ y
    have hcomm := semidirect_comm f x y
    have heq : comm x y = ⟨Multiplicative.ofAdd (Multiplicative.toAdd (comm x y).left), 1⟩ := by
      rw [semidirect_ext_iff]; exact ⟨rfl, hcomm.1⟩
    rw [heq]
    let a := Multiplicative.toAdd y.right 0
    let b := Multiplicative.toAdd y.right 1
    let Z : Mat p := a • J4 + b • E 0 3
    have hZ2 : Z ^ 2 = a ^ 2 • (E 0 2 + E 1 3) := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Z, sq, J4, E_apply, Matrix.mul_apply, Fin.sum_univ_four]
    have hZ3 : Z ^ 3 = a ^ 3 • E 0 3 := by
      rw [pow_succ, hZ2]
      ext r c
      (fin_cases r <;> fin_cases c <;>
        simp [Z, J4, E_apply, Matrix.mul_apply])
      ring
    have hMy : actMat f y.right = 1 + Z + (2 : ZMod p)⁻¹ • (a ^ 2 • (E 0 2 + E 1 3)) +
        (6 : ZMod p)⁻¹ • (a ^ 3 • E 0 3) := by
      rw [hact y.right]; change expOdd p Z = _; rw [expOdd, if_neg hp3, hZ2, hZ3]
    apply hcent_of
    · rw [hcomm.2, hr, actMat_one, sub_self, Matrix.zero_mulVec, add_zero, hMy]
      simp [Z, J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2, hv3]
    · rw [hcomm.2, hr, actMat_one, sub_self, Matrix.zero_mulVec, add_zero, hMy]
      simp [Z, J4, E_apply, Matrix.mulVec, dotProduct, hv3]
    · rw [hcomm.2, hr, actMat_one, sub_self, Matrix.zero_mulVec, add_zero, hMy]
      simp [Z, J4, E_apply, Matrix.mulVec, dotProduct]
  let x₀ : V p ⋊[f.val] H p := ⟨1, e1⟩
  have hx₀_not : x₀ ∉ S := by
    intro ⟨hr, _, _⟩
    have h1 : Multiplicative.toAdd (α := Fin 2 → ZMod p) x₀.right 1 = 0 := by rw [hr]; rfl
    simp [x₀, e1] at h1
  have hx₀_mem : x₀ ∈ center2Set (V p ⋊[f.val] H p) := by
    intro y
    have hcomm := semidirect_comm f x₀ y
    have heq : comm x₀ y = ⟨Multiplicative.ofAdd (Multiplicative.toAdd (comm x₀ y).left), 1⟩ := by
      rw [semidirect_ext_iff]; exact ⟨rfl, hcomm.1⟩
    rw [heq]
    apply hcent_of
    · rw [hcomm.2]; simp [x₀, hM1, E_apply, Matrix.mulVec, dotProduct]
    · rw [hcomm.2]; simp [x₀, hM1, E_apply, Matrix.mulVec, dotProduct]
    · rw [hcomm.2]; simp [x₀, hM1, E_apply, Matrix.mulVec, dotProduct]
  have hcardS : Nat.card S = p ^ 2 := by
    let e : S ≃ (Fin 2 → ZMod p) :=
      { toFun := fun ⟨x, _⟩ => ![Multiplicative.toAdd x.left 0, Multiplicative.toAdd x.left 1]
        invFun := fun u => ⟨⟨Multiplicative.ofAdd ![u 0, u 1, 0, 0], 1⟩, ⟨rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨⟨v, h⟩, ⟨hr, h2, h3⟩⟩ => by
          apply Subtype.ext; rw [semidirect_ext_iff]
          refine ⟨?_, hr.symm⟩
          ext i; fin_cases i <;> simp [h2, h3]
        right_inv := fun u => by ext i; fin_cases i <;> simp }
    rw [Nat.card_congr e, Nat.card_fun, natCard_zmod, Nat.card_fin]
  rw [← hcardS]
  exact card_lt_of_ssubset hsub hx₀_mem hx₀_not

lemma card_center2Set_C12 (hp3 : p ≠ 3) {f : Action p}
    (hact : ∀ h : H p, actMat f h =
      expOdd p (Multiplicative.toAdd h 0 • J4 + Multiplicative.toAdd h 1 • (E 0 2 + E 1 3))) :
    Nat.card (center2Set (V p ⋊[f.val] H p)) ≤ p ^ 2 := by
  have hMe0 : actMat f e0 = 1 + J4 + (2 : ZMod p)⁻¹ • (E 0 2 + E 1 3) + (6 : ZMod p)⁻¹ • E 0 3 := by
    rw [hact e0]
    have h0 : Multiplicative.toAdd (α := Fin 2 → ZMod p) e0 0 = 1 := by simp [e0]
    have h1 : Multiplicative.toAdd (α := Fin 2 → ZMod p) e0 1 = 0 := by simp [e0]
    rw [h0, h1, one_smul, zero_smul, add_zero, expOdd, if_neg hp3, J4_sq, J4_cube]
  have hcent_to : ∀ z ∈ centerSet (V p ⋊[f.val] H p),
      Multiplicative.toAdd z.left 1 = 0 ∧
      Multiplicative.toAdd z.left 2 = 0 ∧
      Multiplicative.toAdd z.left 3 = 0 := by
    intro z hz
    have hA0 := ((mem_centerSet_iff f z).mp hz).2.1
    rw [hMe0] at hA0
    have hc2 := congrFun hA0 2
    have hc1 := congrFun hA0 1
    have hc0 := congrFun hA0 0
    have hv3 : Multiplicative.toAdd z.left 3 = 0 := by
      simpa [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hc2
    have hv2 : Multiplicative.toAdd z.left 2 = 0 := by
      simpa [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv3] using hc1
    have hv1 : Multiplicative.toAdd z.left 1 = 0 := by
      simpa [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2, hv3] using hc0
    exact ⟨hv1, hv2, hv3⟩
  let S : Set (V p ⋊[f.val] H p) :=
    {x | x.right = 1 ∧ Multiplicative.toAdd x.left 2 = 0 ∧ Multiplicative.toAdd x.left 3 = 0}
  have hsub : center2Set (V p ⋊[f.val] H p) ⊆ S := by
    intro x hx
    have hy1 := hcent_to _ (hx ⟨Multiplicative.ofAdd (Pi.single 3 1), 1⟩)
    have hcomm1 := (semidirect_comm f x ⟨Multiplicative.ofAdd (Pi.single 3 1), 1⟩).2
    let a := Multiplicative.toAdd x.right 0
    let b := Multiplicative.toAdd x.right 1
    let Z : Mat p := a • J4 + b • (E 0 2 + E 1 3)
    have hZ2 : Z ^ 2 = a ^ 2 • (E 0 2 + E 1 3) + (2 * a * b) • E 0 3 := by
      ext r c
      (fin_cases r <;> fin_cases c <;>
        simp [Z, sq, J4, E_apply, Matrix.mul_apply, Fin.sum_univ_four])
      ring
    have hZ3 : Z ^ 3 = a ^ 3 • E 0 3 := by
      rw [pow_succ, hZ2]
      ext r c
      (fin_cases r <;> fin_cases c <;>
        simp [Z, J4, E_apply, Matrix.mul_apply, Fin.sum_univ_four])
      ring
    have hMx : actMat f x.right = 1 + Z + (2 : ZMod p)⁻¹ • (a ^ 2 • (E 0 2 + E 1 3) + (2 * a * b) • E 0 3) +
        (6 : ZMod p)⁻¹ • (a ^ 3 • E 0 3) := by
      rw [hact x.right]; change expOdd p Z = _; rw [expOdd, if_neg hp3, hZ2, hZ3]
    have hc2 : a = 0 := by
      have h := hy1.2.1
      rw [hcomm1, hMx] at h
      simpa [actMat_one, Z, J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
    have hc1 : b = 0 := by
      have h := hy1.1
      rw [hcomm1, hMx] at h
      simpa [actMat_one, Z, hc2, J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
    have hxr : x.right = 1 := by
      apply Multiplicative.toAdd.injective; ext i; fin_cases i
      · exact hc2
      · exact hc1
    have hy2 := hcent_to _ (hx ⟨1, e0⟩)
    have hcomm2 := (semidirect_comm f x ⟨1, e0⟩).2
    have hv3 : Multiplicative.toAdd x.left 3 = 0 := by
      have h := hy2.2.1
      rw [hcomm2, hxr, actMat_one, sub_self, Matrix.zero_mulVec, add_zero, hMe0] at h
      simpa [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
    have hv2 : Multiplicative.toAdd x.left 2 = 0 := by
      have h := hy2.1
      rw [hcomm2, hxr, actMat_one, sub_self, Matrix.zero_mulVec, add_zero, hMe0] at h
      simpa [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv3] using h
    exact ⟨hxr, hv2, hv3⟩
  have hcardS : Nat.card S = p ^ 2 := by
    let e : S ≃ (Fin 2 → ZMod p) :=
      { toFun := fun ⟨x, _⟩ => ![Multiplicative.toAdd x.left 0, Multiplicative.toAdd x.left 1]
        invFun := fun u => ⟨⟨Multiplicative.ofAdd ![u 0, u 1, 0, 0], 1⟩, ⟨rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨⟨v, h⟩, ⟨hr, h2, h3⟩⟩ => by
          apply Subtype.ext; rw [semidirect_ext_iff]
          refine ⟨?_, hr.symm⟩
          ext i; fin_cases i <;> simp [h2, h3]
        right_inv := fun u => by ext i; fin_cases i <;> simp }
    rw [Nat.card_congr e, Nat.card_fun, natCard_zmod, Nat.card_fin]
  rw [← hcardS]
  exact Set.ncard_le_ncard hsub (Set.toFinite S)

/-! #### 4-Tuple Invariant `(log_p |Z|, log_p |G'|, log_p |γ₃|, log_p |γ₄|)` -/

noncomputable def inv4 (f : Action p) : ℕ × ℕ × ℕ × ℕ :=
  (Nat.card (centerSet (V p ⋊[f.val] H p)),
   Nat.card (lcs (V p ⋊[f.val] H p) 1),
   Nat.card (lcs (V p ⋊[f.val] H p) 2),
   Nat.card (lcs (V p ⋊[f.val] H p) 3))

lemma inv4_congr {f g : Action p} (e : (V p ⋊[f.val] H p) ≃* (V p ⋊[g.val] H p)) :
    inv4 f = inv4 g := by
  simp only [inv4, card_centerSet_congr e, card_lcs_congr e]

/-- Generic helper computing `inv4 f` from explicit coordinate subspaces for `ker` and `L₁, L₂, L₃`. -/
lemma inv4_eq_of_coord {f : Action p} (S₀ S₁ S₂ S₃ : Finset (Fin 4))
    (hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
      ∀ i : Fin 4, i ∉ S₀ → v i = 0)
    (hL1 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 1 = coordSub S₁)
    (hL2 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 2 = coordSub S₂)
    (hL3 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 3 = coordSub S₃) :
    inv4 f = (p ^ S₀.card, p ^ S₁.card, p ^ S₂.card, p ^ S₃.card) := by
  have hc0 : Nat.card (centerSet (V p ⋊[f.val] H p)) = p ^ S₀.card := by
    rw [card_centerSet_eq_ker]
    have hset : {v : Vec p | (actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0} =
        {v : Vec p | ∀ i : Fin 4, i ∉ S₀ → v i = 0} := by
      ext v; exact hker v
    rw [hset, card_coordSet]
  have hc1 : Nat.card (lcs (V p ⋊[f.val] H p) 1) = p ^ S₁.card := by
    rw [card_lcs_eq f 0, hL1, card_coordSub]
  have hc2 : Nat.card (lcs (V p ⋊[f.val] H p) 2) = p ^ S₂.card := by
    rw [card_lcs_eq f 1, hL2, card_coordSub]
  have hc3 : Nat.card (lcs (V p ⋊[f.val] H p) 3) = p ^ S₃.card := by
    rw [card_lcs_eq f 2, hL3, card_coordSub]
  simp [inv4, hc0, hc1, hc2, hc3]

/-- Helper for zero-product actions: `L₂ = ⊥` and `L₃ = ⊥` whenever `A, B` kill `S₁`. -/
lemma lcsSub_bot_of_zero {A B : Mat p} {S₁ : Finset (Fin 4)}
    (hL1 : lcsSub A B 1 = coordSub S₁)
    (hA0 : ∀ v ∈ coordSub S₁, A.mulVec v = 0)
    (hB0 : ∀ v ∈ coordSub S₁, B.mulVec v = 0) :
    lcsSub A B 2 = coordSub ∅ ∧ lcsSub A B 3 = coordSub ∅ := by
  have h2 : lcsSub A B 2 = coordSub ∅ := by
    rw [lcsSub, hL1]
    apply lcsSub_step_eq
    · intro v hv i _; rw [hA0 v hv]; rfl
    · intro v hv i _; rw [hB0 v hv]; rfl
    · intro u hu
      refine ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, ?_⟩
      ext i; simp [hu i (Finset.notMem_empty i)]
  have h3 : lcsSub A B 3 = coordSub ∅ := by
    rw [lcsSub, h2]
    apply lcsSub_step_eq
    · intro v hv i _
      have hv0 : v = 0 := by ext j; exact hv j (Finset.notMem_empty j)
      rw [hv0, Matrix.mulVec_zero]; rfl
    · intro v hv i _
      have hv0 : v = 0 := by ext j; exact hv j (Finset.notMem_empty j)
      rw [hv0, Matrix.mulVec_zero]; rfl
    · intro u hu
      refine ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, ?_⟩
      ext i; simp [hu i (Finset.notMem_empty i)]
  exact ⟨h2, h3⟩

/-- Unified `inv4` computation for `C1–C5` (valid for ALL primes `p ≥ 2`). -/
lemma inv4_C1 {f : Action p} (hA : actMat f e0 - 1 = E 0 2) (hB : actMat f e1 - 1 = E 0 3) :
    inv4 f = (p ^ 2, p ^ 1, p ^ 0, p ^ 0) := by
  have hL1 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 1 = coordSub {0} := by
    rw [lcsSub, hA, hB]
    apply lcsSub_step_eq
    · intro v _ i hi; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro v _ i hi; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro u hu
      refine ⟨![0, 0, u 0, 0], Submodule.mem_top, 0, Submodule.mem_top, ?_⟩
      ext i; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct,
          hu 1 (by decide), hu 2 (by decide), hu 3 (by decide)]
  obtain ⟨hL2, hL3⟩ := lcsSub_bot_of_zero hL1
    (fun v hv => by rw [hA]; ext i; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, hv 2 (by decide)])
    (fun v hv => by rw [hB]; ext i; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, hv 3 (by decide)])
  have hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
      ∀ i : Fin 4, i ∉ ({0, 1} : Finset (Fin 4)) → v i = 0 := by
    intro v; rw [hA, hB]; constructor
    · rintro ⟨h0, h1⟩ i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 0
      · simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h1 0
    · intro h; constructor
      · ext i; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, h 2 (by decide)]
      · ext i; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, h 3 (by decide)]
  simpa using inv4_eq_of_coord {0, 1} {0} ∅ ∅ hker hL1 hL2 hL3

lemma inv4_C2 {f : Action p} (hA : actMat f e0 - 1 = E 0 3) (hB : actMat f e1 - 1 = E 1 3) :
    inv4 f = (p ^ 3, p ^ 2, p ^ 0, p ^ 0) := by
  have hL1 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 1 = coordSub {0, 1} := by
    rw [lcsSub, hA, hB]
    apply lcsSub_step_eq
    · intro v _ i hi; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro v _ i hi; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro u hu
      refine ⟨![0, 0, 0, u 0], Submodule.mem_top, ![0, 0, 0, u 1], Submodule.mem_top, ?_⟩
      ext i; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct,
          hu 2 (by decide), hu 3 (by decide)]
  obtain ⟨hL2, hL3⟩ := lcsSub_bot_of_zero hL1
    (fun v hv => by rw [hA]; ext i; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, hv 3 (by decide)])
    (fun v hv => by rw [hB]; ext i; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, hv 3 (by decide)])
  have hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
      ∀ i : Fin 4, i ∉ ({0, 1, 2} : Finset (Fin 4)) → v i = 0 := by
    intro v; rw [hA, hB]; constructor
    · rintro ⟨h0, _⟩ i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · simp at hi
      · simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 0
    · intro h; constructor
      · ext i; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, h 3 (by decide)]
      · ext i; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, h 3 (by decide)]
  simpa using inv4_eq_of_coord {0, 1, 2} {0, 1} ∅ ∅ hker hL1 hL2 hL3

lemma inv4_C3 {f : Action p} (hA : actMat f e0 - 1 = E 0 2) (hB : actMat f e1 - 1 = E 1 3) :
    inv4 f = (p ^ 2, p ^ 2, p ^ 0, p ^ 0) := by
  have hL1 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 1 = coordSub {0, 1} := by
    rw [lcsSub, hA, hB]
    apply lcsSub_step_eq
    · intro v _ i hi; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro v _ i hi; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro u hu
      refine ⟨![0, 0, u 0, 0], Submodule.mem_top, ![0, 0, 0, u 1], Submodule.mem_top, ?_⟩
      ext i; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct, hu 2 (by decide), hu 3 (by decide)]
  obtain ⟨hL2, hL3⟩ := lcsSub_bot_of_zero hL1
    (fun v hv => by rw [hA]; ext i; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, hv 2 (by decide)])
    (fun v hv => by rw [hB]; ext i; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, hv 3 (by decide)])
  have hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
      ∀ i : Fin 4, i ∉ ({0, 1} : Finset (Fin 4)) → v i = 0 := by
    intro v; rw [hA, hB]; constructor
    · rintro ⟨h0, h1⟩ i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 0
      · simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h1 1
    · intro h; constructor
      · ext i; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, h 2 (by decide)]
      · ext i; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct, h 3 (by decide)]
  simpa using inv4_eq_of_coord {0, 1} {0, 1} ∅ ∅ hker hL1 hL2 hL3

lemma inv4_C4_C5 {f : Action p} {B : Mat p}
    (hA : actMat f e0 - 1 = E 0 2 + E 1 3) (hB : actMat f e1 - 1 = B)
    (hB_im : ∀ v : Vec p, B.mulVec v 2 = 0 ∧ B.mulVec v 3 = 0)
    (hB_ker : ∀ v : Vec p, v 2 = 0 → v 3 = 0 → B.mulVec v = 0) :
    inv4 f = (p ^ 2, p ^ 2, p ^ 0, p ^ 0) := by
  have hL1 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 1 = coordSub {0, 1} := by
    rw [lcsSub, hA, hB]
    apply lcsSub_step_eq
    · intro v _ i hi; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro v _ i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · exact (hB_im v).1
      · exact (hB_im v).2
    · intro u hu
      refine ⟨![0, 0, u 0, u 1], Submodule.mem_top, 0, Submodule.mem_top, ?_⟩
      ext i; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct, hu 2 (by decide), hu 3 (by decide)]
  obtain ⟨hL2, hL3⟩ := lcsSub_bot_of_zero hL1
    (fun v hv => by rw [hA]; ext i; fin_cases i <;>
      simp [E_apply, Matrix.mulVec, dotProduct, hv 2 (by decide), hv 3 (by decide)])
    (fun v hv => by rw [hB]; exact hB_ker v (hv 2 (by decide)) (hv 3 (by decide)))
  have hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
      ∀ i : Fin 4, i ∉ ({0, 1} : Finset (Fin 4)) → v i = 0 := by
    intro v; rw [hA, hB]; constructor
    · rintro ⟨h0, _⟩ i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 0
      · simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 1
    · intro h; constructor
      · ext i; fin_cases i <;>
          simp [E_apply, Matrix.mulVec, dotProduct, h 2 (by decide), h 3 (by decide)]
      · exact hB_ker v (h 2 (by decide)) (h 3 (by decide))
  simpa using inv4_eq_of_coord {0, 1} {0, 1} ∅ ∅ hker hL1 hL2 hL3

lemma inv4_C6_p2 : inv4 (canonTwo ⟨5, by decide⟩) = (2 ^ 1, 2 ^ 3, 2 ^ 1, 2 ^ 0) := by
  have hA : actMat (canonTwo ⟨5, by decide⟩) e0 - 1 = E 0 2 + E 1 3 := by
    simp [actMat, canonTwo, mkActionTwo, mkAction, mkHom_e0, unipUnitTwo]
  have hB : actMat (canonTwo ⟨5, by decide⟩) e1 - 1 = E 0 1 + E 2 3 := by
    simp [actMat, canonTwo, mkActionTwo, mkAction, mkHom_e1, unipUnitTwo]
  have hL1 : lcsSub (actMat (canonTwo ⟨5, by decide⟩) e0 - 1)
      (actMat (canonTwo ⟨5, by decide⟩) e1 - 1) 1 = coordSub {0, 1, 2} := by
    rw [lcsSub, hA, hB]
    apply lcsSub_step_eq
    · intro v _ i hi; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro v _ i hi; fin_cases i <;> simp [E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro u hu
      refine ⟨![0, 0, u 0, u 1], Submodule.mem_top, ![0, 0, 0, u 2], Submodule.mem_top, ?_⟩
      ext i; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct, hu 3 (by decide)]
  have hL2 : lcsSub (actMat (canonTwo ⟨5, by decide⟩) e0 - 1)
      (actMat (canonTwo ⟨5, by decide⟩) e1 - 1) 2 = coordSub {0} := by
    rw [lcsSub, hL1, hA, hB]
    apply lcsSub_step_eq
    · intro v hv i hi; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct, hv 3 (by decide)] at hi ⊢
    · intro v hv i hi; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct, hv 3 (by decide)] at hi ⊢
    · intro u hu
      refine ⟨![0, 0, u 0, 0], fun i hi => by fin_cases i <;> simp at hi ⊢, 0, Submodule.zero_mem _, ?_⟩
      ext i; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct,
          hu 1 (by decide), hu 2 (by decide), hu 3 (by decide)]
  have hL3 : lcsSub (actMat (canonTwo ⟨5, by decide⟩) e0 - 1)
      (actMat (canonTwo ⟨5, by decide⟩) e1 - 1) 3 = coordSub ∅ := by
    rw [lcsSub, hL2, hA, hB]
    apply lcsSub_step_eq
    · intro v hv i _; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct, hv 2 (by decide), hv 3 (by decide)]
    · intro v hv i _; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct, hv 1 (by decide), hv 3 (by decide)]
    · intro u hu
      refine ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, ?_⟩
      ext i; simp [hu i (Finset.notMem_empty i)]
  have hker : ∀ v : Vec 2,
      ((actMat (canonTwo ⟨5, by decide⟩) e0 - 1).mulVec v = 0 ∧
       (actMat (canonTwo ⟨5, by decide⟩) e1 - 1).mulVec v = 0) ↔
      ∀ i : Fin 4, i ∉ ({0} : Finset (Fin 4)) → v i = 0 := by
    intro v; rw [hA, hB]; constructor
    · rintro ⟨h0, h1⟩ i hi
      fin_cases i
      · simp at hi
      · simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h1 0
      · simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 0
      · simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 1
    · intro h; constructor
      · ext i; fin_cases i <;>
          simp [E_apply, Matrix.mulVec, dotProduct, h 2 (by decide), h 3 (by decide)]
      · ext i; fin_cases i <;>
          simp [E_apply, Matrix.mulVec, dotProduct, h 1 (by decide), h 3 (by decide)]
  simpa using inv4_eq_of_coord {0} {0, 1, 2} {0} ∅ hker hL1 hL2 hL3

def inv4Two : Fin 6 → ℕ × ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (4, 2, 1, 1)
  | ⟨1, _⟩ => (8, 4, 1, 1)
  | ⟨2, _⟩ => (4, 4, 1, 1)
  | ⟨3, _⟩ => (4, 4, 1, 1)
  | ⟨4, _⟩ => (4, 4, 1, 1)
  | ⟨5, _⟩ => (2, 8, 2, 1)

lemma inv4Two_eq_cases {i j : Fin 6} (h : inv4Two i = inv4Two j) (hij : i ≠ j) :
    (i = 2 ∨ i = 3 ∨ i = 4) ∧ (j = 2 ∨ j = 3 ∨ j = 4) := by
  decide +revert

/-- Complete pairwise non-isomorphism for `p = 2` (`Fin 6`). -/
theorem hinj_two : ∀ i j : Fin 6, i ≠ j →
    ¬ Nonempty ((V 2 ⋊[(canonTwo i).val] H 2) ≃* (V 2 ⋊[(canonTwo j).val] H 2)) := by
  have hact_zero : ∀ i : Fin 5, ∀ h : H 2,
      actMat (canonTwo ⟨i.val, by omega⟩) h =
        1 + Multiplicative.toAdd h 0 • (canonZeroPair 2 i).1 +
        Multiplicative.toAdd h 1 • (canonZeroPair 2 i).2 := by
    intro i h
    have hz : (canonZeroPair 2 i).1 * (canonZeroPair 2 i).2 = 0 := (canonZeroPair_two_props i).1
    have hm : actMat (canonTwo ⟨i.val, by omega⟩) h =
        (1 + (canonZeroPair 2 i).1) ^ (Multiplicative.toAdd h 0).val *
        (1 + (canonZeroPair 2 i).2) ^ (Multiplicative.toAdd h 1).val := by
      fin_cases i <;> simp [actMat, canonTwo, mkActionTwo_mat_apply, canonZeroPair]
    rw [hm]
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd h 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd h 1) with h1 | h1 <;>
      simp [h0, h1, ZMod.val_one, add_mul, mul_add, hz, add_assoc]
  have hA_eq : ∀ i : Fin 5, actMat (canonTwo ⟨i.val, by omega⟩) e0 - 1 = (canonZeroPair 2 i).1 := by
    intro i; rw [hact_zero i e0]; simp [e0]
  have hB_eq : ∀ i : Fin 5, actMat (canonTwo ⟨i.val, by omega⟩) e1 - 1 = (canonZeroPair 2 i).2 := by
    intro i; rw [hact_zero i e1]; simp [e1]
  have hinv : ∀ i : Fin 6, inv4 (canonTwo i) = inv4Two i := by
    intro i; fin_cases i
    · simpa [inv4Two] using inv4_C1 (hA_eq 0) (hB_eq 0)
    · simpa [inv4Two] using inv4_C2 (hA_eq 1) (hB_eq 1)
    · simpa [inv4Two] using inv4_C3 (hA_eq 2) (hB_eq 2)
    · simpa [inv4Two] using inv4_C4_C5 (hA_eq 3) (hB_eq 3)
        (fun v => ⟨by simp [canonZeroPair, E_apply, Matrix.mulVec, dotProduct],
                   by simp [canonZeroPair, E_apply, Matrix.mulVec, dotProduct]⟩)
        (fun v _ h3 => by ext r; fin_cases r <;> simp [canonZeroPair, E_apply, Matrix.mulVec, dotProduct, h3])
    · simpa [inv4Two] using inv4_C4_C5 (hA_eq 4) (hB_eq 4)
        (fun v => ⟨by simp [canonZeroPair, E_apply, Matrix.mulVec, dotProduct],
                   by simp [canonZeroPair, E_apply, Matrix.mulVec, dotProduct]⟩)
        (fun v h2 h3 => by ext r; fin_cases r <;> simp [canonZeroPair, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h2, h3])
    · simpa [inv4Two] using inv4_C6_p2
  have hlow2 : 16 < Nat.card (lowCommSet (V 2 ⋊[(canonTwo 2).val] H 2) 2) :=
    card_lowCommSet_C3 (by simpa [canonZeroPair] using hact_zero 2)
  have hlow3 : Nat.card (lowCommSet (V 2 ⋊[(canonTwo 3).val] H 2) 2) = 16 :=
    card_lowCommSet_C4 (by simpa [canonZeroPair] using hact_zero 3)
  have hlow4 : Nat.card (lowCommSet (V 2 ⋊[(canonTwo 4).val] H 2) 2) ≤ 4 :=
    card_lowCommSet_C5_two (by simpa [canonZeroPair] using hact_zero 4)
  intro i j hij ⟨e⟩
  have h4 := inv4_congr e
  have hl := card_lowCommSet_congr e 2
  rw [hinv i, hinv j] at h4
  obtain ⟨hi, hj⟩ := inv4Two_eq_cases h4 hij
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact hij rfl | omega

/-! #### Unified `inv4` Table for Odd-Prime Canonical Actions (`C1–C12`) -/

def inv4Exp : Fin 12 → ℕ × ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (2, 1, 0, 0)
  | ⟨1, _⟩ => (3, 2, 0, 0)
  | ⟨2, _⟩ => (2, 2, 0, 0)
  | ⟨3, _⟩ => (2, 2, 0, 0)
  | ⟨4, _⟩ => (2, 2, 0, 0)
  | ⟨5, _⟩ => (1, 2, 1, 0)
  | ⟨6, _⟩ => (2, 2, 1, 0)
  | ⟨7, _⟩ => (2, 3, 1, 0)
  | ⟨8, _⟩ => (1, 3, 1, 0)
  | ⟨9, _⟩ => (1, 3, 1, 0)
  | ⟨10, _⟩ => (1, 3, 2, 1)
  | ⟨11, _⟩ => (1, 3, 2, 1)

lemma inv4Exp_eq_cases {i j : Fin 12} (h : inv4Exp i = inv4Exp j) (hij : i ≠ j) :
    ((i = 2 ∨ i = 3 ∨ i = 4) ∧ (j = 2 ∨ j = 3 ∨ j = 4)) ∨
    (i = 8 ∧ j = 9) ∨ (i = 9 ∧ j = 8) ∨
    (i = 10 ∧ j = 11) ∨ (i = 11 ∧ j = 10) := by
  decide +revert

lemma inv4_C6_C7 {f : Action p} {B : Mat p}
    (hA : actMat f e0 - 1 = J3 + (2 : ZMod p)⁻¹ • E 0 2) (hB : actMat f e1 - 1 = B)
    (hB_im : ∀ v : Vec p, B.mulVec v 1 = 0 ∧ B.mulVec v 2 = 0 ∧ B.mulVec v 3 = 0)
    (hB_S1 : ∀ v ∈ coordSub ({0, 1} : Finset (Fin 4)), B.mulVec v = 0)
    (S₀ : Finset (Fin 4))
    (hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
      ∀ i : Fin 4, i ∉ S₀ → v i = 0) :
    inv4 f = (p ^ S₀.card, p ^ 2, p ^ 1, p ^ 0) := by
  have hL1 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 1 = coordSub {0, 1} := by
    rw [lcsSub, hA, hB]
    apply lcsSub_step_eq
    · intro v _ i hi; fin_cases i <;>
        simp [J3, E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro v _ i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · exact (hB_im v).2.1
      · exact (hB_im v).2.2
    · intro u hu
      refine ⟨![0, u 0 - (2 : ZMod p)⁻¹ * u 1, u 1, 0], Submodule.mem_top, 0, Submodule.mem_top, ?_⟩
      ext i; fin_cases i
      · simp [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [J3, E_apply, Matrix.mulVec, dotProduct]
      · simp [J3, E_apply, Matrix.mulVec, dotProduct, hu 2 (by decide)]
      · simp [J3, E_apply, Matrix.mulVec, dotProduct, hu 3 (by decide)]
  have hL2 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 2 = coordSub {0} := by
    rw [lcsSub, hL1, hA, hB]
    apply lcsSub_step_eq
    · intro v hv i hi; fin_cases i <;>
        simp [J3, E_apply, Matrix.mulVec, dotProduct, hv 2 (by decide)] at hi ⊢
    · intro v hv i _; rw [hB_S1 v hv]; rfl
    · intro u hu
      refine ⟨![0, u 0, 0, 0], fun i hi => by fin_cases i <;> simp at hi ⊢, 0, Submodule.zero_mem _, ?_⟩
      ext i; fin_cases i <;>
        simp [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          hu 1 (by decide), hu 2 (by decide), hu 3 (by decide)]
  have hL3 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 3 = coordSub ∅ := by
    rw [lcsSub, hL2, hA, hB]
    apply lcsSub_step_eq
    · intro v hv i _; fin_cases i <;>
        simp [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          hv 1 (by decide), hv 2 (by decide)]
    · intro v hv i _
      have hvS1 : v ∈ coordSub ({0, 1} : Finset (Fin 4)) := fun j hj =>
        hv j (by fin_cases j <;> simp at hj ⊢)
      rw [hB_S1 v hvS1]; rfl
    · intro u hu
      refine ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, ?_⟩
      ext i; simp [hu i (Finset.notMem_empty i)]
  simpa using inv4_eq_of_coord S₀ {0, 1} {0} ∅ hker hL1 hL2 hL3

lemma inv4_C8_C9_C10 {f : Action p} {c₀ c₂ c₃ : ZMod p} (hc3 : c₃ ≠ 0)
    (hA : actMat f e0 - 1 = J3 + (2 : ZMod p)⁻¹ • E 0 2)
    (hB : actMat f e1 - 1 = c₀ • E 0 3 + c₃ • E 3 2 + c₂ • E 0 2)
    (S₀ : Finset (Fin 4))
    (hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
      ∀ i : Fin 4, i ∉ S₀ → v i = 0) :
    inv4 f = (p ^ S₀.card, p ^ 3, p ^ 1, p ^ 0) := by
  have hL1 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 1 = coordSub {0, 1, 3} := by
    rw [lcsSub, hA, hB]
    apply lcsSub_step_eq
    · intro v _ i hi; fin_cases i <;>
        simp [J3, E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro v _ i hi; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro u hu
      refine ⟨![0, u 0 - (2 : ZMod p)⁻¹ * u 1 - c₂ * (c₃⁻¹ * u 3), u 1, 0], Submodule.mem_top,
              ![0, 0, c₃⁻¹ * u 3, 0], Submodule.mem_top, ?_⟩
      ext i; fin_cases i
      · simp [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      · simp [J3, E_apply, Matrix.mulVec, dotProduct]
      · simp [J3, E_apply, Matrix.mulVec, dotProduct, hu 2 (by decide)]
      · simp [J3, E_apply, Matrix.mulVec, dotProduct]
        rw [← mul_assoc, mul_inv_cancel₀ hc3, one_mul]
  have hL2 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 2 = coordSub {0} := by
    rw [lcsSub, hL1, hA, hB]
    apply lcsSub_step_eq
    · intro v hv i hi; fin_cases i <;>
        simp [J3, E_apply, Matrix.mulVec, dotProduct, hv 2 (by decide)] at hi ⊢
    · intro v hv i hi; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct, hv 2 (by decide)] at hi ⊢
    · intro u hu
      refine ⟨![0, u 0, 0, 0], fun i hi => by fin_cases i <;> simp at hi ⊢, 0, Submodule.zero_mem _, ?_⟩
      ext i; fin_cases i <;>
        simp [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          hu 1 (by decide), hu 2 (by decide), hu 3 (by decide)]
  have hL3 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 3 = coordSub ∅ := by
    rw [lcsSub, hL2, hA, hB]
    apply lcsSub_step_eq
    · intro v hv i _; fin_cases i <;>
        simp [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          hv 1 (by decide), hv 2 (by decide)]
    · intro v hv i _; fin_cases i <;>
        simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          hv 2 (by decide), hv 3 (by decide)]
    · intro u hu
      refine ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, ?_⟩
      ext i; simp [hu i (Finset.notMem_empty i)]
  simpa using inv4_eq_of_coord S₀ {0, 1, 3} {0} ∅ hker hL1 hL2 hL3

lemma inv4_C11_C12 {f : Action p} {B : Mat p}
    (hA : actMat f e0 - 1 = J4 + (2 : ZMod p)⁻¹ • (E 0 2 + E 1 3) + (6 : ZMod p)⁻¹ • E 0 3)
    (hB : actMat f e1 - 1 = B)
    (hB_L1 : ∀ v : Vec p, B.mulVec v 3 = 0)
    (hB_L2 : ∀ v ∈ coordSub ({0, 1, 2} : Finset (Fin 4)), B.mulVec v 2 = 0 ∧ B.mulVec v 3 = 0)
    (hB_L3 : ∀ v ∈ coordSub ({0, 1} : Finset (Fin 4)), B.mulVec v = 0) :
    inv4 f = (p ^ 1, p ^ 3, p ^ 2, p ^ 1) := by
  have hL1 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 1 = coordSub {0, 1, 2} := by
    rw [lcsSub, hA, hB]
    apply lcsSub_step_eq
    · intro v _ i hi; fin_cases i <;>
        simp [J4, E_apply, Matrix.mulVec, dotProduct] at hi ⊢
    · intro v _ i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · simp at hi
      · exact hB_L1 v
    · intro u hu
      refine ⟨![0, u 0 - (2 : ZMod p)⁻¹ * u 1 + ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹ - (6 : ZMod p)⁻¹) * u 2,
                u 1 - (2 : ZMod p)⁻¹ * u 2, u 2], Submodule.mem_top, 0, Submodule.mem_top, ?_⟩
      ext i; fin_cases i
      · simp [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      · simp [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [J4, E_apply, Matrix.mulVec, dotProduct]
      · simp [J4, E_apply, Matrix.mulVec, dotProduct, hu 3 (by decide)]
  have hL2 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 2 = coordSub {0, 1} := by
    rw [lcsSub, hL1, hA, hB]
    apply lcsSub_step_eq
    · intro v hv i hi; fin_cases i <;>
        simp [J4, E_apply, Matrix.mulVec, dotProduct, hv 3 (by decide)] at hi ⊢
    · intro v hv i hi
      fin_cases i
      · simp at hi
      · simp at hi
      · exact (hB_L2 v hv).1
      · exact (hB_L2 v hv).2
    · intro u hu
      refine ⟨![0, u 0 - (2 : ZMod p)⁻¹ * u 1, u 1, 0],
        fun i hi => by fin_cases i <;> simp at hi ⊢, 0, Submodule.zero_mem _, ?_⟩
      ext i; fin_cases i
      · simp [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [J4, E_apply, Matrix.mulVec, dotProduct, hu 2 (by decide)]
      · simp [J4, E_apply, Matrix.mulVec, dotProduct, hu 3 (by decide)]
  have hL3 : lcsSub (actMat f e0 - 1) (actMat f e1 - 1) 3 = coordSub {0} := by
    rw [lcsSub, hL2, hA, hB]
    apply lcsSub_step_eq
    · intro v hv i hi; fin_cases i <;>
        simp [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          hv 2 (by decide), hv 3 (by decide)] at hi ⊢
    · intro v hv i _; rw [hB_L3 v hv]; rfl
    · intro u hu
      refine ⟨![0, u 0, 0, 0], fun i hi => by fin_cases i <;> simp at hi ⊢, 0, Submodule.zero_mem _, ?_⟩
      ext i; fin_cases i <;>
        simp [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          hu 1 (by decide), hu 2 (by decide), hu 3 (by decide)]
  have hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
      ∀ i : Fin 4, i ∉ ({0} : Finset (Fin 4)) → v i = 0 := by
    intro v; rw [hA, hB]; constructor
    · rintro ⟨h0, _⟩ i hi
      have hc2 := congrFun h0 2
      have hc1 := congrFun h0 1
      have hc0 := congrFun h0 0
      simp only [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Pi.zero_apply] at hc0 hc1 hc2
      have hv3 : v 3 = 0 := by simpa using hc2
      have hv2 : v 2 = 0 := by simpa [hv3] using hc1
      have hv1 : v 1 = 0 := by simpa [hv2, hv3] using hc0
      fin_cases i
      · simp at hi
      · exact hv1
      · exact hv2
      · exact hv3
    · intro h
      have hvS : v ∈ coordSub ({0, 1} : Finset (Fin 4)) := fun j hj =>
        h j (by fin_cases j <;> simp at hj ⊢)
      constructor
      · ext i; fin_cases i <;>
          simp [J4, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            h 1 (by decide), h 2 (by decide), h 3 (by decide)]
      · exact hB_L3 v hvS
  simpa using inv4_eq_of_coord {0} {0, 1, 2} {0, 1} {0} hker hL1 hL2 hL3

/-- Helper: extract the `inv4` tuple and tie-breaker inequalities for `mkActionOdd` on any
canonical odd-prime index `i : Fin 12`. -/
lemma canonOdd_inv4 (hp2 : p ≠ 2) (i : Fin 12) (hi : i.val < 10 ∨ p ≠ 3) :
    let h := canonOddPair_props (p := p) hp2 i hi
    let f : Action p := mkActionOdd hp2 _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
    inv4 f = (p ^ (inv4Exp i).1, p ^ (inv4Exp i).2.1, p ^ (inv4Exp i).2.2.1, p ^ (inv4Exp i).2.2.2) := by
  intro h f
  have hA0 : actMat f e0 = expOdd p (canonOddPair p hp2 i).1 := by
    simp [actMat, f, mkActionOdd_mat_apply, e0]
  have hB0 : actMat f e1 = expOdd p (canonOddPair p hp2 i).2 := by
    simp [actMat, f, mkActionOdd_mat_apply, e1]
  have hJ3_sub : expOdd p (J3 (p := p)) - 1 = J3 + (2 : ZMod p)⁻¹ • E 0 2 := by
    rw [expOdd_eq_of_cube_zero J3_cube, J3_sq]; abel
  fin_cases i
  · -- 0: C1
    have hA : actMat f e0 - 1 = E 0 2 := by
      rw [hA0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    have hB : actMat f e1 - 1 = E 0 3 := by
      rw [hB0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    exact inv4_C1 hA hB
  · -- 1: C2
    have hA : actMat f e0 - 1 = E 0 3 := by
      rw [hA0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    have hB : actMat f e1 - 1 = E 1 3 := by
      rw [hB0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    exact inv4_C2 hA hB
  · -- 2: C3
    have hA : actMat f e0 - 1 = E 0 2 := by
      rw [hA0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    have hB : actMat f e1 - 1 = E 1 3 := by
      rw [hB0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    exact inv4_C3 hA hB
  · -- 3: C4
    have hA : actMat f e0 - 1 = E 0 2 + E 1 3 := by
      rw [hA0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    have hB : actMat f e1 - 1 = E 0 3 := by
      rw [hB0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    exact inv4_C4_C5 hA hB
      (fun v => ⟨by simp [E_apply, Matrix.mulVec, dotProduct],
                 by simp [E_apply, Matrix.mulVec, dotProduct]⟩)
      (fun v _ h3 => by ext r; fin_cases r <;> simp [E_apply, Matrix.mulVec, dotProduct, h3])
  · -- 4: C5
    have hA : actMat f e0 - 1 = E 0 2 + E 1 3 := by
      rw [hA0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    have hB : actMat f e1 - 1 = nonSq p hp2 • E 0 3 + E 1 2 := by
      rw [hB0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    exact inv4_C4_C5 hA hB
      (fun v => ⟨by simp [E_apply, Matrix.mulVec, dotProduct],
                 by simp [E_apply, Matrix.mulVec, dotProduct]⟩)
      (fun v h2 h3 => by ext r; fin_cases r <;> simp [E_apply, Matrix.mulVec, dotProduct, h2, h3])
  · -- 5: C6 = (J3, E 0 3), ker = {0}
    have hA : actMat f e0 - 1 = J3 + (2 : ZMod p)⁻¹ • E 0 2 := by rw [hA0]; exact hJ3_sub
    have hB : actMat f e1 - 1 = E 0 3 := by
      rw [hB0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    have hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
        ∀ k : Fin 4, k ∉ ({0} : Finset (Fin 4)) → v k = 0 := by
      intro v; rw [hA, hB]; constructor
      · rintro ⟨h0, h1⟩ k hk
        have hv2 : v 2 = 0 := by simpa [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 1
        have hv1 : v 1 = 0 := by simpa [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2] using congrFun h0 0
        have hv3 : v 3 = 0 := by simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h1 0
        fin_cases k
        · simp at hk
        · exact hv1
        · exact hv2
        · exact hv3
      · intro hv; constructor
        · ext k; fin_cases k <;> simp [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv 1 (by decide), hv 2 (by decide)]
        · ext k; fin_cases k <;> simp [E_apply, Matrix.mulVec, dotProduct, hv 3 (by decide)]
    simpa [inv4Exp] using inv4_C6_C7 hA hB
      (fun v => ⟨by simp [E_apply, Matrix.mulVec, dotProduct],
                 by simp [E_apply, Matrix.mulVec, dotProduct],
                 by simp [E_apply, Matrix.mulVec, dotProduct]⟩)
      (fun v hv => by ext r; fin_cases r <;> simp [E_apply, Matrix.mulVec, dotProduct, hv 3 (by decide)])
      {0} hker
  · -- 6: C7 = (J3, E 0 2), ker = {0, 3}
    have hA : actMat f e0 - 1 = J3 + (2 : ZMod p)⁻¹ • E 0 2 := by rw [hA0]; exact hJ3_sub
    have hB : actMat f e1 - 1 = E 0 2 := by
      rw [hB0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    have hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
        ∀ k : Fin 4, k ∉ ({0, 3} : Finset (Fin 4)) → v k = 0 := by
      intro v; rw [hA, hB]; constructor
      · rintro ⟨h0, _⟩ k hk
        have hv2 : v 2 = 0 := by simpa [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 1
        have hv1 : v 1 = 0 := by simpa [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2] using congrFun h0 0
        fin_cases k
        · simp at hk
        · exact hv1
        · exact hv2
        · simp at hk
      · intro hv; constructor
        · ext k; fin_cases k <;> simp [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv 1 (by decide), hv 2 (by decide)]
        · ext k; fin_cases k <;> simp [E_apply, Matrix.mulVec, dotProduct, hv 2 (by decide)]
    simpa [inv4Exp] using inv4_C6_C7 hA hB
      (fun v => ⟨by simp [E_apply, Matrix.mulVec, dotProduct],
                 by simp [E_apply, Matrix.mulVec, dotProduct],
                 by simp [E_apply, Matrix.mulVec, dotProduct]⟩)
      (fun v hv => by ext r; fin_cases r <;> simp [E_apply, Matrix.mulVec, dotProduct, hv 2 (by decide)])
      {0, 3} hker
  · -- 7: C8 = (J3, E 3 2), ker = {0, 3}
    have hA : actMat f e0 - 1 = J3 + (2 : ZMod p)⁻¹ • E 0 2 := by rw [hA0]; exact hJ3_sub
    have hB : actMat f e1 - 1 = (0 : ZMod p) • E 0 3 + (1 : ZMod p) • E 3 2 + (0 : ZMod p) • E 0 2 := by
      rw [hB0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    have hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
        ∀ k : Fin 4, k ∉ ({0, 3} : Finset (Fin 4)) → v k = 0 := by
      intro v; rw [hA, hB]; constructor
      · rintro ⟨h0, _⟩ k hk
        have hv2 : v 2 = 0 := by simpa [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 1
        have hv1 : v 1 = 0 := by simpa [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2] using congrFun h0 0
        fin_cases k
        · simp at hk
        · exact hv1
        · exact hv2
        · simp at hk
      · intro hv; constructor
        · ext k; fin_cases k <;> simp [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv 1 (by decide), hv 2 (by decide)]
        · ext k; fin_cases k <;> simp [E_apply, Matrix.mulVec, dotProduct, hv 2 (by decide)]
    simpa [inv4Exp] using inv4_C8_C9_C10 one_ne_zero hA hB {0, 3} hker
  · -- 8: C9 = (J3, E 0 3 - E 3 2), ker = {0}
    have hA : actMat f e0 - 1 = J3 + (2 : ZMod p)⁻¹ • E 0 2 := by rw [hA0]; exact hJ3_sub
    have hB : actMat f e1 - 1 = (1 : ZMod p) • E 0 3 + (-1 : ZMod p) • E 3 2 + (-(2 : ZMod p)⁻¹) • E 0 2 := by
      have hsq : (E (p := p) 0 3 - E 3 2) ^ 2 = -(E 0 2) := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [sq, E_apply, Matrix.mul_apply]
      have hcb : (E (p := p) 0 3 - E 3 2) ^ 3 = 0 := by
        rw [pow_succ, hsq]; ext r c; fin_cases r <;> fin_cases c <;> simp [E_apply, Matrix.mul_apply]
      rw [hB0]; change expOdd p (E 0 3 - E 3 2) - 1 = _
      rw [expOdd_eq_of_cube_zero hcb, hsq]
      ext r c; fin_cases r <;> fin_cases c <;> simp [E_apply]
    have hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
        ∀ k : Fin 4, k ∉ ({0} : Finset (Fin 4)) → v k = 0 := by
      intro v; rw [hA, hB]; constructor
      · rintro ⟨h0, h1⟩ k hk
        have hv2 : v 2 = 0 := by simpa [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 1
        have hv1 : v 1 = 0 := by simpa [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2] using congrFun h0 0
        have hv3 : v 3 = 0 := by simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2] using congrFun h1 0
        fin_cases k
        · simp at hk
        · exact hv1
        · exact hv2
        · exact hv3
      · intro hv; constructor
        · ext k; fin_cases k <;> simp [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv 1 (by decide), hv 2 (by decide)]
        · ext k; fin_cases k <;> simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv 2 (by decide), hv 3 (by decide)]
    simpa [inv4Exp] using inv4_C8_C9_C10 (neg_ne_zero.mpr one_ne_zero) hA hB {0} hker
  · -- 9: C10 = (J3, E 0 3 - d • E 3 2), ker = {0}
    have hA : actMat f e0 - 1 = J3 + (2 : ZMod p)⁻¹ • E 0 2 := by rw [hA0]; exact hJ3_sub
    have hB : actMat f e1 - 1 =
        (1 : ZMod p) • E 0 3 + (-nonSq p hp2) • E 3 2 + (-((2 : ZMod p)⁻¹ * nonSq p hp2)) • E 0 2 := by
      have hsq : (E (p := p) 0 3 - nonSq p hp2 • E 3 2) ^ 2 = -(nonSq p hp2 • E 0 2) := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [sq, E_apply, Matrix.mul_apply]
      have hcb : (E (p := p) 0 3 - nonSq p hp2 • E 3 2) ^ 3 = 0 := by
        rw [pow_succ, hsq]; ext r c; fin_cases r <;> fin_cases c <;> simp [E_apply, Matrix.mul_apply]
      rw [hB0]; change expOdd p (E 0 3 - nonSq p hp2 • E 3 2) - 1 = _
      rw [expOdd_eq_of_cube_zero hcb, hsq]
      ext r c; fin_cases r <;> fin_cases c <;> simp [E_apply]
    have hker : ∀ v : Vec p, ((actMat f e0 - 1).mulVec v = 0 ∧ (actMat f e1 - 1).mulVec v = 0) ↔
        ∀ k : Fin 4, k ∉ ({0} : Finset (Fin 4)) → v k = 0 := by
      intro v; rw [hA, hB]; constructor
      · rintro ⟨h0, h1⟩ k hk
        have hv2 : v 2 = 0 := by simpa [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 1
        have hv1 : v 1 = 0 := by simpa [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2] using congrFun h0 0
        have hv3 : v 3 = 0 := by simpa [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2] using congrFun h1 0
        fin_cases k
        · simp at hk
        · exact hv1
        · exact hv2
        · exact hv3
      · intro hv; constructor
        · ext k; fin_cases k <;> simp [J3, E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv 1 (by decide), hv 2 (by decide)]
        · ext k; fin_cases k <;> simp [E_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv 2 (by decide), hv 3 (by decide)]
    simpa [inv4Exp] using inv4_C8_C9_C10 (neg_ne_zero.mpr (nonSq_ne_zero hp2)) hA hB {0} hker
  · -- 10: C11 = (J4, E 0 3), p ≠ 3
    have hp3 : p ≠ 3 := hi.resolve_left (by decide)
    have hA : actMat f e0 - 1 = J4 + (2 : ZMod p)⁻¹ • (E 0 2 + E 1 3) + (6 : ZMod p)⁻¹ • E 0 3 := by
      rw [hA0]; change expOdd p J4 - 1 = _; rw [expOdd, if_neg hp3, J4_sq, J4_cube]; abel
    have hB : actMat f e1 - 1 = E 0 3 := by
      rw [hB0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    exact inv4_C11_C12 hA hB
      (fun v => by simp [E_apply, Matrix.mulVec, dotProduct])
      (fun v _ => ⟨by simp [E_apply, Matrix.mulVec, dotProduct],
                   by simp [E_apply, Matrix.mulVec, dotProduct]⟩)
      (fun v hv => by ext r; fin_cases r <;> simp [E_apply, Matrix.mulVec, dotProduct, hv 3 (by decide)])
  · -- 11: C12 = (J4, E 0 2 + E 1 3), p ≠ 3
    have hp3 : p ≠ 3 := hi.resolve_left (by decide)
    have hA : actMat f e0 - 1 = J4 + (2 : ZMod p)⁻¹ • (E 0 2 + E 1 3) + (6 : ZMod p)⁻¹ • E 0 3 := by
      rw [hA0]; change expOdd p J4 - 1 = _; rw [expOdd, if_neg hp3, J4_sq, J4_cube]; abel
    have hB : actMat f e1 - 1 = E 0 2 + E 1 3 := by
      rw [hB0, expOdd_eq_of_sq_zero (by ext r c; fin_cases r <;> fin_cases c <;> simp [canonOddPair, sq, E_apply, Matrix.mul_apply])]
      simp [canonOddPair]
    exact inv4_C11_C12 hA hB
      (fun v => by simp [E_apply, Matrix.mulVec, dotProduct])
      (fun v _ => ⟨by simp [E_apply, Matrix.mulVec, dotProduct],
                   by simp [E_apply, Matrix.mulVec, dotProduct]⟩)
      (fun v hv => by ext r; fin_cases r <;>
        simp [E_apply, Matrix.mulVec, dotProduct, hv 2 (by decide), hv 3 (by decide)])

lemma odd_zero_prod_actMat (hp2 : p ≠ 2) (i : Fin 5) (h : H p) :
    let hp := canonOddPair_props (p := p) hp2 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
      (Or.inl (Nat.lt_trans i.isLt (by decide)))
    let f : Action p := mkActionOdd hp2 _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    actMat f h = 1 + Multiplicative.toAdd h 0 • (canonOddPair p hp2 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩).1 +
      Multiplicative.toAdd h 1 • (canonOddPair p hp2 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩).2 := by
  intro hp f
  have h1 : actMat f h = expOdd p (Multiplicative.toAdd h 0 • (canonOddPair p hp2 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩).1 +
      Multiplicative.toAdd h 1 • (canonOddPair p hp2 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩).2) := by
    simp [actMat, f, mkActionOdd_mat_apply]
  rw [h1]
  have hsq : (Multiplicative.toAdd h 0 • (canonOddPair p hp2 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩).1 +
      Multiplicative.toAdd h 1 • (canonOddPair p hp2 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩).2) ^ 2 = 0 := by
    fin_cases i <;>
      (ext r c; fin_cases r <;> fin_cases c <;>
        simp [canonOddPair, sq, E_apply, Matrix.mul_apply, Fin.sum_univ_four])
  rw [expOdd_eq_of_sq_zero hsq, add_assoc]

def inv4Three (i : Fin 10) : ℕ × ℕ × ℕ × ℕ := inv4Exp ⟨i.val, by omega⟩

lemma inv4Three_eq_cases {i j : Fin 10} (h : inv4Three i = inv4Three j) (hij : i ≠ j) :
    ((i = 2 ∨ i = 3 ∨ i = 4) ∧ (j = 2 ∨ j = 3 ∨ j = 4)) ∨
    (i = 8 ∧ j = 9) ∨ (i = 9 ∧ j = 8) := by
  decide +revert

/-- Pairwise non-isomorphism for `p = 3` (`Fin 10`). -/
theorem hinj_three : ∀ i j : Fin 10, i ≠ j →
    ¬ Nonempty ((V 3 ⋊[(canonThree i).val] H 3) ≃* (V 3 ⋊[(canonThree j).val] H 3)) := by
  have hinv : ∀ i : Fin 10,
      inv4 (canonThree i) =
        (3 ^ (inv4Three i).1, 3 ^ (inv4Three i).2.1,
         3 ^ (inv4Three i).2.2.1, 3 ^ (inv4Three i).2.2.2) :=
    fun i => canonOdd_inv4 (p := 3) (by decide) ⟨i.val, by omega⟩ (Or.inl i.isLt)
  have hlow2 : 3 ^ 4 < Nat.card (lowCommSet (V 3 ⋊[(canonThree 2).val] H 3) 3) :=
    card_lowCommSet_C3 (fun h => by simpa [canonThree, canonOddPair] using odd_zero_prod_actMat (p := 3) (by decide) 2 h)
  have hlow3 : Nat.card (lowCommSet (V 3 ⋊[(canonThree 3).val] H 3) 3) = 3 ^ 4 :=
    card_lowCommSet_C4 (fun h => by simpa [canonThree, canonOddPair] using odd_zero_prod_actMat (p := 3) (by decide) 3 h)
  have hlow4 : Nat.card (lowCommSet (V 3 ⋊[(canonThree 4).val] H 3) 3) ≤ 3 ^ 2 :=
    card_lowCommSet_C5_odd (p := 3) (by decide) (fun h => by simpa [canonThree, canonOddPair] using odd_zero_prod_actMat (p := 3) (by decide) 4 h)
  have heng8 : 3 ^ 4 < Nat.card (engel2Set (V 3 ⋊[(canonThree 8).val] H 3)) :=
    card_engel2Set_C9 (p := 3) (fun h => by simp [actMat, canonThree, mkActionOdd_mat_apply, canonOddPair])
  have heng9 : Nat.card (engel2Set (V 3 ⋊[(canonThree 9).val] H 3)) ≤ 3 ^ 4 :=
    card_engel2Set_C10 (p := 3) (by decide) (fun h => by simp [actMat, canonThree, mkActionOdd_mat_apply, canonOddPair])
  intro i j hij ⟨e⟩
  have h4 := inv4_congr e
  have hl := card_lowCommSet_congr e 3
  have he := card_engel2Set_congr e
  rw [hinv i, hinv j] at h4
  simp only [Prod.mk.injEq] at h4
  have hexp : inv4Three i = inv4Three j := by
    have hinj := Nat.pow_right_injective (by decide : 2 ≤ 3)
    exact Prod.ext (hinj h4.1) (Prod.ext (hinj h4.2.1) (Prod.ext (hinj h4.2.2.1) (hinj h4.2.2.2)))
  rcases inv4Three_eq_cases hexp hij with ⟨hi, hj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact hij rfl | omega
  · omega
  · omega

/-- Pairwise non-isomorphism for all primes `p ≥ 5` (`Fin 12`). -/
theorem hinj_ge5 (hp2 : p ≠ 2) (hp3 : p ≠ 3) : ∀ i j : Fin 12, i ≠ j →
    ¬ Nonempty ((V p ⋊[(canonGe5 hp2 hp3 i).val] H p) ≃* (V p ⋊[(canonGe5 hp2 hp3 j).val] H p)) := by
  have hp2_le : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_sq_lt_four : p ^ 2 < p ^ 4 := Nat.pow_lt_pow_right (by omega) (by decide)
  have hinv : ∀ i : Fin 12,
      inv4 (canonGe5 hp2 hp3 i) =
        (p ^ (inv4Exp i).1, p ^ (inv4Exp i).2.1, p ^ (inv4Exp i).2.2.1, p ^ (inv4Exp i).2.2.2) :=
    fun i => canonOdd_inv4 hp2 i (Or.inr hp3)
  have hlow2 : p ^ 4 < Nat.card (lowCommSet (V p ⋊[(canonGe5 hp2 hp3 2).val] H p) p) :=
    card_lowCommSet_C3 (fun h => by simpa [canonGe5, canonOddPair] using odd_zero_prod_actMat hp2 2 h)
  have hlow3 : Nat.card (lowCommSet (V p ⋊[(canonGe5 hp2 hp3 3).val] H p) p) = p ^ 4 :=
    card_lowCommSet_C4 (fun h => by simpa [canonGe5, canonOddPair] using odd_zero_prod_actMat hp2 3 h)
  have hlow4 : Nat.card (lowCommSet (V p ⋊[(canonGe5 hp2 hp3 4).val] H p) p) ≤ p ^ 2 :=
    card_lowCommSet_C5_odd hp2 (fun h => by simpa [canonGe5, canonOddPair] using odd_zero_prod_actMat hp2 4 h)
  have heng8 : p ^ 4 < Nat.card (engel2Set (V p ⋊[(canonGe5 hp2 hp3 8).val] H p)) :=
    card_engel2Set_C9 (fun h => by simp [actMat, canonGe5, mkActionOdd_mat_apply, canonOddPair])
  have heng9 : Nat.card (engel2Set (V p ⋊[(canonGe5 hp2 hp3 9).val] H p)) ≤ p ^ 4 :=
    card_engel2Set_C10 hp2 (fun h => by simp [actMat, canonGe5, mkActionOdd_mat_apply, canonOddPair])
  have hcz10 : p ^ 2 < Nat.card (center2Set (V p ⋊[(canonGe5 hp2 hp3 10).val] H p)) :=
    card_center2Set_C11 hp3 (fun h => by simp [actMat, canonGe5, mkActionOdd_mat_apply, canonOddPair])
  have hcz11 : Nat.card (center2Set (V p ⋊[(canonGe5 hp2 hp3 11).val] H p)) ≤ p ^ 2 :=
    card_center2Set_C12 hp3 (fun h => by simp [actMat, canonGe5, mkActionOdd_mat_apply, canonOddPair])
  intro i j hij ⟨e⟩
  have h4 := inv4_congr e
  have hl := card_lowCommSet_congr e p
  have he := card_engel2Set_congr e
  have hz := card_center2Set_congr e
  rw [hinv i, hinv j] at h4
  simp only [Prod.mk.injEq] at h4
  have hexp : inv4Exp i = inv4Exp j := by
    have hinj := Nat.pow_right_injective hp2_le
    exact Prod.ext (hinj h4.1) (Prod.ext (hinj h4.2.1) (Prod.ext (hinj h4.2.2.1) (hinj h4.2.2.2)))
  rcases inv4Exp_eq_cases hexp hij with ⟨hi, hj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact hij rfl | omega
  · omega
  · omega
  · omega
  · omega

end Separation

end OMA_mo_375835

theorem OMA.solution : type_of% @OMA.S_mo_375835.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    simpa using OMA_mo_375835.sandwich_card OMA_mo_375835.canonTwo
      OMA_mo_375835.surj_two OMA_mo_375835.hinj_two
  · by_cases hp3 : p = 3
    · subst hp3
      simpa using OMA_mo_375835.sandwich_card OMA_mo_375835.canonThree
        OMA_mo_375835.surj_three OMA_mo_375835.hinj_three
    · simpa [hp2, hp3] using OMA_mo_375835.sandwich_card (OMA_mo_375835.canonGe5 hp2 hp3)
        (OMA_mo_375835.surj_ge5 hp2 hp3) (OMA_mo_375835.hinj_ge5 hp2 hp3)

