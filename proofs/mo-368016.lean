import OMAStatements.S_mo_368016

open OMA.S_mo_368016

private def homotopyOp {E V : Type*} [Ring E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) : ℕ → (V →ₗ[E] V)
  | 0 => 0
  | n + 1 => homotopyOp s n + normOp s n

private lemma sub_one_mul_normOp {E V : Type*} [Ring E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) : ∀ n : ℕ, (s - 1) * normOp s n = s ^ n - 1
  | 0 => by simp [normOp]
  | n + 1 => by
      have ih := sub_one_mul_normOp s n
      simp only [normOp, mul_add, ih]
      have hmul : (s - 1) * s ^ n = s ^ (n + 1) - s ^ n := by
        rw [sub_mul, one_mul, pow_succ']
      rw [hmul, sub_add_sub_cancel']

private lemma normOp_mul_sub_one {E V : Type*} [Ring E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) : ∀ n : ℕ, normOp s n * (s - 1) = s ^ n - 1
  | 0 => by simp [normOp]
  | n + 1 => by
      have ih := normOp_mul_sub_one s n
      simp only [normOp, add_mul, ih]
      have hmul : s ^ n * (s - 1) = s ^ (n + 1) - s ^ n := by
        rw [mul_sub, mul_one, pow_succ]
      rw [hmul, sub_add_sub_cancel']

private lemma sub_one_mul_homotopyOp {E V : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) : ∀ n : ℕ, (s - 1) * homotopyOp s n = normOp s n - (n : E) • (1 : V →ₗ[E] V)
  | 0 => by simp [homotopyOp, normOp]
  | n + 1 => by
      have ih := sub_one_mul_homotopyOp s n
      simp only [homotopyOp, normOp, mul_add, ih, sub_one_mul_normOp]
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [sub_add_sub_comm]

private lemma pow_apply_of_ker {E V : Type*} [Ring E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) {v : V} (hv : v ∈ LinearMap.ker (s - 1)) :
    ∀ n : ℕ, (s ^ n) v = v
  | 0 => rfl
  | n + 1 => by
      have hs : s v = v := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv
        exact hv
      rw [pow_succ', Module.End.mul_apply, pow_apply_of_ker s hv n, hs]

private lemma normOp_apply_of_ker {E V : Type*} [Ring E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) {v : V} (hv : v ∈ LinearMap.ker (s - 1)) :
    ∀ n : ℕ, normOp s n v = (n : E) • v
  | 0 => by simp [normOp]
  | n + 1 => by
      simp only [normOp, LinearMap.add_apply, normOp_apply_of_ker s hv n,
        pow_apply_of_ker s hv n]
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]

private lemma normOp_one {E V : Type*} [CommRing E] [AddCommGroup V] [Module E V] :
    ∀ n : ℕ, normOp (1 : V →ₗ[E] V) n = (n : E) • (1 : V →ₗ[E] V)
  | 0 => by simp [normOp]
  | n + 1 => by
      simp only [normOp, normOp_one n, one_pow]
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]

private lemma ker_sub_one_eq_range_normOp {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) (m : ℕ) (hsm : s ^ m = 1) (hm : (m : E) ≠ 0) :
    LinearMap.ker (s - 1) = LinearMap.range (normOp s m) := by
  ext v
  constructor
  · intro hv
    refine ⟨(m : E)⁻¹ • v, ?_⟩
    rw [map_smul, normOp_apply_of_ker s hv m, smul_smul, inv_mul_cancel₀ hm, one_smul]
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, sub_one_mul_normOp, hsm, sub_self,
      LinearMap.zero_apply]

private lemma ker_normOp_eq_range_sub_one {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) (m : ℕ) (hsm : s ^ m = 1) (hm : (m : E) ≠ 0) :
    LinearMap.ker (normOp s m) = LinearMap.range (s - 1) := by
  ext v
  constructor
  · intro hv
    rw [LinearMap.mem_ker] at hv
    refine ⟨-(m : E)⁻¹ • homotopyOp s m v, ?_⟩
    rw [map_smul, ← Module.End.mul_apply, sub_one_mul_homotopyOp, LinearMap.sub_apply, hv,
      LinearMap.smul_apply, Module.End.one_apply, zero_sub, smul_neg, neg_smul, neg_neg,
      smul_smul, inv_mul_cancel₀ hm, one_smul]
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, normOp_mul_sub_one, hsm, sub_self,
      LinearMap.zero_apply]

private lemma isCompl_ker_range_sub_one {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) (m : ℕ) (hsm : s ^ m = 1) (hm : (m : E) ≠ 0) :
    IsCompl (LinearMap.ker (s - 1)) (LinearMap.range (s - 1)) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro v ⟨hker, hrange⟩
    rw [Submodule.mem_bot]
    have hker' : v ∈ LinearMap.ker (s - 1) := hker
    have hrange' : v ∈ LinearMap.ker (normOp s m) := by
      rw [ker_normOp_eq_range_sub_one s m hsm hm]
      exact hrange
    rw [LinearMap.mem_ker, normOp_apply_of_ker s hker' m] at hrange'
    exact (smul_eq_zero.mp hrange').resolve_left hm
  · rw [eq_top_iff]
    intro v _
    have h1 : (m : E)⁻¹ • normOp s m v ∈ LinearMap.ker (s - 1) := by
      rw [LinearMap.mem_ker, map_smul, ← Module.End.mul_apply, sub_one_mul_normOp, hsm,
        sub_self, LinearMap.zero_apply, smul_zero]
    have h2 : (s - 1) (-(m : E)⁻¹ • homotopyOp s m v) ∈ LinearMap.range (s - 1) :=
      ⟨-(m : E)⁻¹ • homotopyOp s m v, rfl⟩
    have hdecomp : (m : E)⁻¹ • normOp s m v + (s - 1) (-(m : E)⁻¹ • homotopyOp s m v) = v := by
      rw [map_smul, ← Module.End.mul_apply, sub_one_mul_homotopyOp, LinearMap.sub_apply,
        LinearMap.smul_apply, Module.End.one_apply, neg_smul, smul_sub, smul_smul,
        inv_mul_cancel₀ hm, one_smul, neg_sub, add_sub_cancel]
    rw [← hdecomp]
    exact Submodule.add_mem_sup h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_368016.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Pro-cyclic tame inertia 2-term complex splitting, H^0 ≅ H^1, and Tate twist
    intro E V _ _ _ s m hsm hm
    have hcompl := isCompl_ker_range_sub_one s m hsm hm
    refine ⟨hcompl, ?_, ?_⟩
    · -- Bijectivity of tameH0ToH1 s
      constructor
      · intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
        apply Subtype.ext
        have hsub : v₁ - v₂ ∈ LinearMap.range (s - 1) := by
          have h0 : tameH0ToH1 s ⟨v₁ - v₂, Submodule.sub_mem _ hv₁ hv₂⟩ = 0 := by
            change Submodule.mkQ (LinearMap.range (s - 1)) (v₁ - v₂) = 0
            rw [map_sub]
            exact sub_eq_zero.mpr h
          exact (Submodule.Quotient.mk_eq_zero _).mp h0
        have hker : v₁ - v₂ ∈ LinearMap.ker (s - 1) := Submodule.sub_mem _ hv₁ hv₂
        have hbot : v₁ - v₂ ∈ (⊥ : Submodule E V) := by
          rw [← hcompl.inf_eq_bot]
          exact ⟨hker, hsub⟩
        exact sub_eq_zero.mp ((Submodule.mem_bot E).mp hbot)
      · intro q
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hmem : v ∈ LinearMap.ker (s - 1) ⊔ LinearMap.range (s - 1) := by
          rw [hcompl.sup_eq_top]
          trivial
        obtain ⟨u, hu, w, hw, huv⟩ := Submodule.mem_sup.mp hmem
        refine ⟨⟨u, hu⟩, ?_⟩
        change Submodule.mkQ (LinearMap.range (s - 1)) u = Submodule.mkQ (LinearMap.range (s - 1)) v
        rw [← huv, map_add]
        simp only [Submodule.mkQ_apply]
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hw, add_zero]
    · -- Frobenius equivariance and cyclotomic Tate twist on H^1
      intro F q hF
      refine ⟨?_, ?_⟩
      · ext v
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply]
        have h1 : (F.comp (normOp s q)).comp (s - 1) = F.comp (s ^ q - 1) := by
          rw [LinearMap.comp_assoc]
          congr 1
          exact normOp_mul_sub_one s q
        have h2 : (F.comp (normOp s q)) ((s - 1) v) = F ((s ^ q - 1) v) :=
          LinearMap.congr_fun h1 v
        change s (F v) - F v = (F.comp (normOp s q)) ((s - 1) v)
        rw [h2, LinearMap.sub_apply, Module.End.one_apply, map_sub]
        have hFv : s (F v) = F ((s ^ q) v) := LinearMap.congr_fun hF v
        rw [hFv]
      · intro v hv
        constructor
        · rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
          have hFv : s (F v) = F ((s ^ q) v) := LinearMap.congr_fun hF v
          rw [hFv, pow_apply_of_ker s hv q]
        · rw [LinearMap.comp_apply, normOp_apply_of_ker s hv q, map_smul]
  · -- Part 2: Finite cyclic periodic cochain complex and exactness when (m : E) ≠ 0
    intro E V _ _ _ s m hsm
    refine ⟨?_, ?_⟩
    · intro k
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [cyclicDiff, hk, hk1, ↓reduceIte]
        change normOp s m * (s - 1) = 0
        rw [normOp_mul_sub_one, hsm, sub_self]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [cyclicDiff, hk, hk1, ↓reduceIte]
        change (s - 1) * normOp s m = 0
        rw [sub_one_mul_normOp, hsm, sub_self]
    · intro hm k hk
      by_cases heven : k % 2 = 0
      · have hprev : (k - 1) % 2 ≠ 0 := by omega
        simp only [cyclicDiff, heven, hprev, ↓reduceIte]
        exact ker_sub_one_eq_range_normOp s m hsm hm
      · have hprev : (k - 1) % 2 = 0 := by omega
        simp only [cyclicDiff, heven, hprev, ↓reduceIte]
        exact ker_normOp_eq_range_sub_one s m hsm hm
  · -- Part 3: Unbounded periodic cohomology in modular characteristic (m : E) = 0
    intro E V _ _ _ _ m hm
    have hzero : ∀ k : ℕ, cyclicDiff (1 : V →ₗ[E] V) m k = 0 := by
      intro k
      by_cases hk : k % 2 = 0
      · simp [cyclicDiff, hk]
      · rw [cyclicDiff, if_neg hk, normOp_one, hm, zero_smul]
    refine ⟨hzero, ?_⟩
    intro k _
    rw [hzero k, hzero (k - 1), LinearMap.range_zero, LinearMap.ker_zero]
    exact bot_lt_top
