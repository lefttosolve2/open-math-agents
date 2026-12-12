import OMAStatements.S_mo_294743
/-- The kernel of the presentation map is cut out by natural K-valued families, and composing a commuting R-valued family with linear functionals R → K shows it vanishes there, so it factors uniquely through the surjection; multiplicativity follows from the coproduct on the spanning family. -/
theorem OMA.solution : type_of% @OMA.S_mo_294743.main := by
  intro K _ D P _ _ c hc R _ _
  open OMA.S_mo_294743 OMA.S_mo_294743.Fibres in
  -- linear combination of `rel` against any family
  have relEq : ∀ {S : Type _} [CommRing S] [Algebra K S] (T : D.Entry → S)
      {X Y : D.Obj} (f : D.Arrow X Y) (i : Fin (D.dim Y)) (j : Fin (D.dim X)),
      Finsupp.linearCombination K T (D.rel f i j) =
        (∑ k, algebraMap K S (D.x f i k) * T ⟨X, k, j⟩) -
          ∑ k, T ⟨Y, i, k⟩ * algebraMap K S (D.b f k j) := by
    intro S _ _ T X Y f i j
    simp only [Fibres.rel, map_sub, map_sum, Finsupp.linearCombination_single]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, mul_comm]
  have commIff : ∀ {S : Type _} [CommRing S] [Algebra K S] (T : D.Entry → S),
      D.Commutes T ↔ D.NaturalFamily T := by
    intro S _ _ T
    constructor
    · intro h X Y f i j
      rw [relEq, h f i j, sub_self]
    · intro h X Y f i j
      have := h f i j
      rw [relEq, sub_eq_zero] at this
      exact this
  set L := Finsupp.linearCombination K c with hL
  have cNat : ∀ {X Y : D.Obj} (f : D.Arrow X Y) i j, L (D.rel f i j) = 0 := by
    intro X Y f i j
    exact (hc.equalOnFamilies _).2 fun T hT => hT f i j
  -- any linear map out of P turns c into a commuting family
  have viaL : ∀ (l : P →ₗ[K] R) (v : D.Entry →₀ K),
      l (L v) = Finsupp.linearCombination K (fun e => l (c e)) v := by
    intro l v
    rw [hL, Finsupp.apply_linearCombination]
    rfl
  have fromL : ∀ (l : P →ₗ[K] R), D.Commutes (fun e => l (c e)) := by
    intro l
    rw [commIff]
    intro X Y f i j
    rw [← viaL, cNat, map_zero]
  have uniq : ∀ (T : D.Entry → R) (l l' : P →ₗ[K] R), (∀ i, l (c i) = T i) →
      (∀ i, l' (c i) = T i) → l = l' := by
    intro T l l' h h'
    ext p
    obtain ⟨v, rfl⟩ := hc.finiteExpansion p
    rw [viaL, viaL]
    simp only [h, h']
  have exist : ∀ (T : D.Entry → R), D.Commutes T →
      ∃ l : P →ₗ[K] R, ∀ i, l (c i) = T i := by
    intro T hT
    have hnat : D.NaturalFamily T := (commIff T).1 @hT
    have hker : LinearMap.ker L ≤ LinearMap.ker (Finsupp.linearCombination K T) := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← Module.forall_dual_apply_eq_zero_iff K]
      intro φ
      have h1 : φ (Finsupp.linearCombination K T v) =
          Finsupp.linearCombination K (fun e => φ (T e)) v := by
        rw [Finsupp.apply_linearCombination]; rfl
      rw [h1]
      refine ((hc.equalOnFamilies v).1 hv) _ ?_
      intro X Y f i j
      have h2 : Finsupp.linearCombination K (fun e => φ (T e)) (D.rel f i j) =
          φ (Finsupp.linearCombination K T (D.rel f i j)) := by
        rw [Finsupp.apply_linearCombination]; rfl
      rw [h2, hnat f i j, map_zero]
    let l : P →ₗ[K] R := ((LinearMap.ker L).liftQ _ hker).comp
      (L.quotKerEquivOfSurjective hc.finiteExpansion).symm.toLinearMap
    refine ⟨l, fun i => ?_⟩
    have hci : c i = L (Finsupp.single i 1) := by
      rw [hL, Finsupp.linearCombination_single, one_smul]
    simp only [l, LinearMap.comp_apply, LinearEquiv.coe_coe, hci,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply,
      Finsupp.linearCombination_single, one_smul]
  have spanTop : Submodule.span K (Set.range c) = ⊤ := by
    rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top]
    exact hc.finiteExpansion
  refine ⟨fun T => ⟨fun hT => ?_, fun ⟨l, hl, _⟩ => ?_⟩, fun T => ⟨fun ⟨hT, hT1, hT2⟩ => ?_, ?_⟩⟩
  · obtain ⟨l, hl⟩ := exist T hT
    exact ⟨l, hl, fun l' hl' => uniq T l' l hl' hl⟩
  · have : T = fun e => l (c e) := funext fun e => (hl e).symm
    rw [this]; exact fromL l
  · obtain ⟨l, hl⟩ := exist T hT
    have hmul : ∀ x y, l (x * y) = l x * l y := by
      have hB : (LinearMap.mul K P).compr₂ l = (LinearMap.mul K R).compl₁₂ l l := by
        refine LinearMap.ext_on_range spanTop fun i => ?_
        refine LinearMap.ext_on_range spanTop fun j => ?_
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
        rw [← hc.coproduct, hl, hl, hl, hT2]
      intro x y
      have := congrArg (fun B => B x y) hB
      simpa using this
    have hone : l 1 = 1 := by rw [← hc.counit, hl, hT1]
    refine ⟨AlgHom.ofLinearMap l hone hmul, hl, fun χ hχ => ?_⟩
    apply AlgHom.toLinearMap_injective
    exact uniq T χ.toLinearMap _ hχ hl
  · rintro ⟨χ, hχ, _⟩
    have : T = fun e => χ.toLinearMap (c e) := funext fun e => (hχ e).symm
    subst this
    refine ⟨fromL _, ?_, ?_⟩
    · simp [hc.counit]
    · intro i j
      simp [hc.coproduct]
