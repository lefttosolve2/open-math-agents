import OMAStatements.S_mo_324538

-- Problem mo-324538: every group embeds in a centerless group without new prime orders.
-- Construction: the restricted wreath product `G ≀ ℤ`, i.e. finitely supported functions
-- `ℤ → G` extended by the shift action of `ℤ`. Its center is trivial when `G` is nontrivial,
-- and an element of prime order `p` lies in the base, so some coordinate has order `p`.
-- For trivial `G` take `H = G`.

namespace OMA.P_mo_324538

open Function

variable (G : Type*) [Group G]

/-- Finitely supported functions `ℤ → G`. -/
def FS : Subgroup (ℤ → G) where
  carrier := {f | (mulSupport f).Finite}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => (ha.union hb).subset (mulSupport_mul a b)
  inv_mem' := fun {a} ha => by simpa [mulSupport_inv] using ha

variable {G}

lemma shift_mem (n : ℤ) (f : FS G) : (fun i => f.1 (i - n)) ∈ FS G := by
  have hf : (mulSupport f.1).Finite := f.2
  show (mulSupport (f.1 ∘ fun i => i - n)).Finite
  rw [mulSupport_comp_eq_preimage]
  exact hf.preimage (fun a _ b _ h => by simpa using h)

/-- Shift by `n`. -/
def sh (n : ℤ) : MulAut (FS G) where
  toFun f := ⟨fun i => f.1 (i - n), shift_mem n f⟩
  invFun f := ⟨fun i => f.1 (i - -n), shift_mem (-n) f⟩
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
  map_mul' f g := by ext i; simp

@[simp] lemma sh_apply (n : ℤ) (f : FS G) (i : ℤ) : ((sh n f : FS G) : ℤ → G) i = f.1 (i - n) :=
  rfl

/-- The shift action of `ℤ`. -/
def φ : Multiplicative ℤ →* MulAut (FS G) where
  toFun n := sh n.toAdd
  map_one' := by ext f i; simp
  map_mul' a b := by
    ext f i
    simp only [toAdd_mul, sh_apply, MulAut.mul_apply]
    congr 1; ring

@[simp] lemma φ_apply (n : Multiplicative ℤ) (f : FS G) (i : ℤ) :
    ((φ n f : FS G) : ℤ → G) i = f.1 (i - n.toAdd) := rfl

abbrev W (G : Type*) [Group G] := SemidirectProduct (FS G) (Multiplicative ℤ) φ

/-- `g ↦ δ₀(g)`. -/
def single : G →* FS G :=
  (MonoidHom.mulSingle (fun _ : ℤ => G) 0).codRestrict (FS G) (fun g => by
    show (mulSupport (Pi.mulSingle 0 g : ℤ → G)).Finite
    exact (Set.finite_singleton 0).subset (Pi.mulSupport_mulSingle_subset))

lemma single_apply (g : G) (i : ℤ) : ((single g : FS G) : ℤ → G) i = (Pi.mulSingle 0 g : ℤ → G) i := rfl

lemma single_injective : Injective (single : G →* FS G) := by
  intro a b h
  have := congrArg (fun f : FS G => f.1 0) h
  simpa [single_apply] using this

lemma center_trivial [Nontrivial G] : Subgroup.center (W G) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_center_iff] at hx
  rw [Subgroup.mem_bot]
  -- commuting with the shift generator: the base part is shift invariant
  have h1 := hx (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
  have hl := congrArg SemidirectProduct.left h1
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    one_mul, map_one, MulAut.one_apply, mul_one] at hl
  have hinv : ∀ i, x.left.1 (i - 1) = x.left.1 i := by
    intro i
    have := congrArg (fun f : FS G => f.1 i) hl
    simpa using this
  have hconst : ∀ i : ℤ, x.left.1 i = x.left.1 0 := by
    intro i
    induction i using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [← ih, ← hinv (k + 1)]; simp
    | pred k ih => rw [← ih, ← hinv (-k)]
  have hleft : x.left = 1 := by
    by_contra hne
    have h0 : x.left.1 0 ≠ 1 := by
      intro h0
      apply hne
      ext i
      simp [hconst i, h0]
    have : mulSupport x.left.1 = Set.univ := by
      ext i; simp [hconst i, h0]
    have hfin : (mulSupport x.left.1).Finite := x.left.2
    rw [this] at hfin
    exact Set.infinite_univ hfin
  -- commuting with a base element supported at 0: the shift part is trivial
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h2 := hx (SemidirectProduct.inl (single g))
  have hl2 := congrArg SemidirectProduct.left h2
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    map_one, MulAut.one_apply, hleft, one_mul, mul_one] at hl2
  have hright : x.right = 1 := by
    by_contra hne
    have hne' : x.right.toAdd ≠ 0 := by
      intro h; apply hne; simpa using congrArg Multiplicative.ofAdd h
    have := congrArg (fun f : FS G => f.1 x.right.toAdd) hl2
    simp [single_apply, Pi.mulSingle_apply, hne'] at this
    exact hg this.symm
  ext
  · rw [hleft]; rfl
  · rw [hright]; rfl

lemma prime_order [Nontrivial G] (h : W G) (p : ℕ) (hp : p.Prime) (ho : orderOf h = p) :
    ∃ g : G, orderOf g = p := by
  have hpow : h ^ p = 1 := ho ▸ pow_orderOf_eq_one h
  have hr : h.right ^ p = 1 := by
    have := congrArg SemidirectProduct.rightHom hpow
    rwa [map_pow, map_one, SemidirectProduct.rightHom_eq_right] at this
  have hr1 : h.right = 1 := by
    have h' := congrArg Multiplicative.toAdd hr
    rw [toAdd_pow, toAdd_one] at h'
    have : h.right.toAdd = 0 := by
      rcases smul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hp.ne_zero
      · exact h''
    simpa using congrArg Multiplicative.ofAdd this
  have hh : h = SemidirectProduct.inl h.left := by
    ext
    · rfl
    · simp [hr1]
  have ho' : orderOf h.left = p := by
    rw [← ho]
    conv_rhs => rw [hh]
    exact (orderOf_injective _ SemidirectProduct.inl_injective _).symm
  have ho'' : orderOf (h.left : ℤ → G) = p := by
    rw [← ho', Subgroup.orderOf_coe]
  have hfp : (h.left : ℤ → G) ^ p = 1 := ho'' ▸ pow_orderOf_eq_one _
  by_contra hno
  push Not at hno
  have hall : ∀ i, orderOf ((h.left : ℤ → G) i) = 1 := by
    intro i
    have hd : orderOf ((h.left : ℤ → G) i) ∣ p := by
      apply orderOf_dvd_of_pow_eq_one
      have := congrFun hfp i
      simpa using this
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
    · exact h1
    · exact absurd h1 (hno _)
  have : (h.left : ℤ → G) = 1 := by
    funext i; exact orderOf_eq_one_iff.mp (hall i)
  rw [this, orderOf_one] at ho''
  exact hp.one_lt.ne ho''

end OMA.P_mo_324538

open OMA.P_mo_324538 in
theorem OMA.solution : type_of% @OMA.S_mo_324538.main := by
  intro G _
  rcases subsingleton_or_nontrivial G with hG | hG
  · refine ⟨G, inferInstance, MonoidHom.id G, fun a b h => h, ?_, ?_⟩
    · rw [eq_bot_iff]; intro x _; rw [Subgroup.mem_bot]; exact Subsingleton.elim _ _
    · intro h p hp ho
      exact ⟨h, ho⟩
  · refine ⟨W G, inferInstance, SemidirectProduct.inl.comp single, ?_, center_trivial, ?_⟩
    · exact SemidirectProduct.inl_injective.comp single_injective
    · exact prime_order
