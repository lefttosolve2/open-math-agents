import OMAStatements.S_mo_94683

theorem OMA_aux_eq_one_of_pow (G : Type) [Group G] (a b : ℕ) (hco : a.Coprime b) (x : G)
    (ha : x ^ a = 1) (hb : x ^ b = 1) : x = 1 := by
  have h1 : orderOf x ∣ a := orderOf_dvd_of_pow_eq_one ha
  have h2 : orderOf x ∣ b := orderOf_dvd_of_pow_eq_one hb
  have h3 : orderOf x ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
  rw [hco.gcd_eq_one] at h3
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)

theorem OMA.solution : type_of% @OMA.S_mo_94683.main := by
  intro H K _ _ _ _ hco
  let f : MulAut H × MulAut K →* MulAut (H × K) :=
    { toFun := fun ab => MulEquiv.prodCongr ab.1 ab.2
      map_one' := by
        apply MulEquiv.ext
        intro x
        rfl
      map_mul' := by
        intro a b
        apply MulEquiv.ext
        intro x
        rfl }
  have hf : ∀ (a : MulAut H) (b : MulAut K) (x : H × K), f (a, b) x = (a x.1, b x.2) :=
    fun a b x => rfl
  have hinj : Function.Injective f := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
    have key : ∀ x : H × K, (a1 x.1, a2 x.2) = (b1 x.1, b2 x.2) := by
      intro x
      rw [← hf, ← hf, hab]
    apply Prod.ext
    · apply MulEquiv.ext
      intro h
      exact congrArg Prod.fst (key (h, 1))
    · apply MulEquiv.ext
      intro k
      exact congrArg Prod.snd (key (1, k))
  have hsurj : Function.Surjective f := by
    intro φ
    have h1 : ∀ h : H, (φ (h, 1)).2 = 1 := by
      intro h
      have e : (φ (h, 1)) ^ Nat.card H = 1 := by
        rw [← map_pow, Prod.pow_mk, pow_card_eq_one', one_pow]
        exact map_one φ
      have e1 : (φ (h, 1)).2 ^ Nat.card H = 1 := congrArg Prod.snd e
      exact OMA_aux_eq_one_of_pow K _ _ hco _ e1 pow_card_eq_one'
    have h2 : ∀ k : K, (φ (1, k)).1 = 1 := by
      intro k
      have e : (φ (1, k)) ^ Nat.card K = 1 := by
        rw [← map_pow, Prod.pow_mk, pow_card_eq_one', one_pow]
        exact map_one φ
      have e1 : (φ (1, k)).1 ^ Nat.card K = 1 := congrArg Prod.fst e
      exact OMA_aux_eq_one_of_pow H _ _ hco _ pow_card_eq_one' e1
    let α : H →* H :=
      { toFun := fun h => (φ (h, 1)).1
        map_one' := by
          have : φ ((1 : H), (1 : K)) = 1 := map_one φ
          rw [this]
          rfl
        map_mul' := by
          intro x y
          have : ((x * y, 1) : H × K) = (x, 1) * (y, 1) := by
            rw [Prod.mk_mul_mk, mul_one]
          rw [this, map_mul]
          rfl }
    let β : K →* K :=
      { toFun := fun k => (φ (1, k)).2
        map_one' := by
          have : φ ((1 : H), (1 : K)) = 1 := map_one φ
          rw [this]
          rfl
        map_mul' := by
          intro x y
          have : ((1, x * y) : H × K) = (1, x) * (1, y) := by
            rw [Prod.mk_mul_mk, mul_one]
          rw [this, map_mul]
          rfl }
    have hα : ∀ h : H, φ (h, 1) = (α h, 1) := fun h => Prod.ext rfl (h1 h)
    have hβ : ∀ k : K, φ (1, k) = (1, β k) := fun k => Prod.ext (h2 k) rfl
    have hαinj : Function.Injective α := by
      intro x y hxy
      have : φ (x, 1) = φ (y, 1) := by rw [hα, hα, hxy]
      exact congrArg Prod.fst (φ.injective this)
    have hβinj : Function.Injective β := by
      intro x y hxy
      have : φ (1, x) = φ (1, y) := by rw [hβ, hβ, hxy]
      exact congrArg Prod.snd (φ.injective this)
    refine ⟨(MulEquiv.ofBijective α (Finite.injective_iff_bijective.1 hαinj),
      MulEquiv.ofBijective β (Finite.injective_iff_bijective.1 hβinj)), ?_⟩
    apply MulEquiv.ext
    rintro ⟨h, k⟩
    have e : ((h, k) : H × K) = (h, 1) * (1, k) := by
      rw [Prod.mk_mul_mk, mul_one, one_mul]
    have e2 : φ (h, k) = (α h, β k) := by
      rw [e, map_mul, hα, hβ, Prod.mk_mul_mk, mul_one, one_mul]
    rw [hf, e2]
    rfl
  exact ⟨(MulEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩
