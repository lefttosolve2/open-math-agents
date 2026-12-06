import OMAStatements.S_mo_486674

open OMA.S_mo_486674 DoubleCoset

private lemma intoFiber_bijective {G : Type*} [Group G] (I K : Subgroup G) (hIK : I ≤ K) (t : G) :
    Function.Bijective (intoFiber I K hIK t) := by
  constructor
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y h => ?_) hq
    have heq_mk : mk I I (t * (x : G)) = mk I I (t * (y : G)) := congrArg Subtype.val h
    obtain ⟨a, ha, b, hb, heq⟩ := (DoubleCoset.eq _ _ _ _).mp heq_mk
    refine (DoubleCoset.eq _ _ _ _).mpr ?_
    have hk1 : (y : G) * b⁻¹ * (x : G)⁻¹ ∈ K :=
      K.mul_mem (K.mul_mem y.property (K.inv_mem (hIK hb))) (K.inv_mem x.property)
    let k₁ : K := ⟨(y : G) * b⁻¹ * (x : G)⁻¹, hk1⟩
    have hk1_mem : k₁ ∈ stabilizer I K t := by
      change t * ((y : G) * b⁻¹ * (x : G)⁻¹) * t⁻¹ ∈ I
      have hty : t * (y : G) = a * (t * (x : G)) * b := heq
      have hcalc : t * ((y : G) * b⁻¹ * (x : G)⁻¹) * t⁻¹ = a := by
        calc t * ((y : G) * b⁻¹ * (x : G)⁻¹) * t⁻¹
            = (t * (y : G)) * b⁻¹ * (x : G)⁻¹ * t⁻¹ := by group
          _ = (a * (t * (x : G)) * b) * b⁻¹ * (x : G)⁻¹ * t⁻¹ := by rw [hty]
          _ = a := by group
      rw [hcalc]
      exact ha
    refine ⟨k₁, hk1_mem, ⟨b, hIK hb⟩, hb, ?_⟩
    apply Subtype.ext
    change (y : G) = ((y : G) * b⁻¹ * (x : G)⁻¹) * (x : G) * b
    group
  · rintro ⟨q, hq⟩
    refine Quotient.inductionOn q (fun g hg => ?_) hq
    have heq_mk : mk I K g = mk I K t := hg
    obtain ⟨a, ha, b, hb, heq⟩ := (DoubleCoset.eq _ _ _ _).mp heq_mk
    have hbg : b⁻¹ * (a⁻¹ * t) = b⁻¹ * (a⁻¹ * t) := rfl
    have hg_eq : g = a⁻¹ * (t * b⁻¹) := by
      have : t = a * g * b := heq
      calc g = a⁻¹ * (a * g * b) * b⁻¹ := by group
        _ = a⁻¹ * t * b⁻¹ := by rw [← this]
        _ = a⁻¹ * (t * b⁻¹) := by group
    refine ⟨mk _ _ ⟨b⁻¹, K.inv_mem hb⟩, ?_⟩
    apply Subtype.ext
    change mk I I (t * b⁻¹) = mk I I g
    exact (DoubleCoset.eq _ _ _ _).mpr ⟨a⁻¹, I.inv_mem ha, 1, I.one_mem, by rw [hg_eq]; group⟩

private lemma reduction_bijective {G S : Type*} [Group G] [Group S]
    (red : G →* S) (hr : Function.Surjective red)
    (H J : Subgroup G) (B : Subgroup S) (hJ : J = B.comap red) :
    Function.Bijective (reduction red H J B hJ) := by
  constructor
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y h => ?_) hq
    have heq_mk : mk (H.map red) B (red x) = mk (H.map red) B (red y) := h
    obtain ⟨s₁, hs₁, s₂, hs₂, heq⟩ := (DoubleCoset.eq _ _ _ _).mp heq_mk
    obtain ⟨a, ha, rfl⟩ := hs₁
    have hb_mem : (a * x)⁻¹ * y ∈ J := by
      rw [hJ]
      change red ((a * x)⁻¹ * y) ∈ B
      rw [map_mul, map_inv, map_mul, heq]
      have hcalc : (red a * red x)⁻¹ * (red a * red x * s₂) = s₂ := by group
      rw [hcalc]
      exact hs₂
    refine (DoubleCoset.eq _ _ _ _).mpr ⟨a, ha, (a * x)⁻¹ * y, hb_mem, ?_⟩
    group
  · intro q
    refine Quotient.inductionOn q (fun s => ?_)
    obtain ⟨g, rfl⟩ := hr s
    exact ⟨mk H J g, rfl⟩

private lemma residue_doubleCoset_iff {S : Type*} [Group S]
    (H B : Subgroup S) (c : S) (hc : ∀ z : S, z ∈ H ↔ c⁻¹ * z * c ∈ B) (x y : S) :
    mk H B x = mk H B y ↔ mk B B (c⁻¹ * x) = mk B B (c⁻¹ * y) := by
  rw [DoubleCoset.eq, DoubleCoset.eq]
  constructor
  · rintro ⟨h, hh, b, hb, heq⟩
    refine ⟨c⁻¹ * h * c, (hc h).mp hh, b, hb, ?_⟩
    rw [heq]
    group
  · rintro ⟨b₁, hb₁, b₂, hb₂, heq⟩
    have hmem : c * b₁ * c⁻¹ ∈ H := by
      rw [hc]
      have : c⁻¹ * (c * b₁ * c⁻¹) * c = b₁ := by group
      rw [this]
      exact hb₁
    refine ⟨c * b₁ * c⁻¹, hmem, b₂, hb₂, ?_⟩
    have hy : y = c * (c⁻¹ * y) := by group
    rw [hy, heq]
    group

private lemma weyl_bijective {S W : Type*} [Group S] [Group W]
    (H B N : Subgroup S) (label : N →* W) (n : W → N) (hn : ∀ w, label (n w) = w)
    (cover : Function.Surjective (fun a : N => mk B B (a : S)))
    (separate : ∀ a b : N, mk B B (a : S) = mk B B (b : S) ↔ label a = label b)
    (c : N) (hc : ∀ z : S, z ∈ H ↔ (c : S)⁻¹ * z * (c : S) ∈ B) :
    Function.Bijective (fun w : W => mk H B (n w : S)) := by
  constructor
  · intro w₁ w₂ h
    rw [residue_doubleCoset_iff H B (c : S) hc] at h
    have h' : mk B B ((c⁻¹ * n w₁ : N) : S) = mk B B ((c⁻¹ * n w₂ : N) : S) := by
      simpa using h
    rw [separate] at h'
    simp only [map_mul, map_inv, hn] at h'
    exact mul_left_cancel h'
  · intro q
    refine Quotient.inductionOn q (fun s => ?_)
    obtain ⟨a, ha⟩ := cover (mk B B ((c : S)⁻¹ * s))
    refine ⟨label (c * a), ?_⟩
    change mk H B (n (label (c * a)) : S) = mk H B s
    rw [residue_doubleCoset_iff H B (c : S) hc]
    have hlab : label (c⁻¹ * n (label (c * a))) = label a := by
      simp [map_mul, map_inv, hn]
    have heq1 : mk B B ((c⁻¹ * n (label (c * a)) : N) : S) = mk B B (a : S) :=
      (separate _ _).mpr hlab
    simpa [ha] using heq1

theorem OMA.solution : type_of% @OMA.S_mo_486674.main := by
  intro G S W L _ _ _ I K hIK red hr B N hI t base label _ n hn r hrep cover separate
    residueBorel
  have h1 : ∀ μ : L, Function.Bijective (intoFiber I K hIK (t μ)) := fun μ =>
    intoFiber_bijective I K hIK (t μ)
  have h2 : ∀ μ : L, Function.Bijective
      (reduction red (stabilizer I K (t μ)) (I.comap K.subtype) B hI) := fun μ =>
    reduction_bijective red hr (stabilizer I K (t μ)) (I.comap K.subtype) B hI
  have h3 : ∀ μ : L, Function.Bijective
      (fun w : W => mk ((stabilizer I K (t μ)).map red) B (n w : S)) := by
    intro μ
    obtain ⟨c, hc⟩ := residueBorel μ
    exact weyl_bijective ((stabilizer I K (t μ)).map red) B N label n hn cover separate c hc
  have hfib : ∀ μ : L, Function.Bijective
      (fun w : W => (⟨mk I I (t μ * (r w : G)), ((DoubleCoset.eq _ _ _ _).mpr
        ⟨1, I.one_mem, r w, (r w).property, by simp⟩).symm⟩ : Fiber I K hIK (t μ))) := by
    intro μ
    have hcomp : (fun w : W => (⟨mk I I (t μ * (r w : G)), ((DoubleCoset.eq _ _ _ _).mpr
        ⟨1, I.one_mem, r w, (r w).property, by simp⟩).symm⟩ : Fiber I K hIK (t μ))) =
        (intoFiber I K hIK (t μ)) ∘
        ((Equiv.ofBijective _ (h2 μ)).symm) ∘
        (fun w : W => mk ((stabilizer I K (t μ)).map red) B (n w : S)) := by
      ext1 w
      have hred_eq : reduction red (stabilizer I K (t μ)) (I.comap K.subtype) B hI
          (mk _ _ (r w)) = mk ((stabilizer I K (t μ)).map red) B (n w : S) := by
        change mk ((stabilizer I K (t μ)).map red) B (red (r w)) = _
        rw [hrep w]
      have hsymm : (Equiv.ofBijective _ (h2 μ)).symm
          (mk ((stabilizer I K (t μ)).map red) B (n w : S)) =
          mk (stabilizer I K (t μ)) (I.comap K.subtype) (r w) := by
        rw [← hred_eq]
        exact (Equiv.ofBijective _ (h2 μ)).symm_apply_apply
          (mk (stabilizer I K (t μ)) (I.comap K.subtype) (r w))
      dsimp only [Function.comp_def]
      rw [hsymm]
      rfl
    rw [hcomp]
    exact (h1 μ).comp ((Equiv.ofBijective _ (h2 μ)).symm.bijective.comp (h3 μ))
  have hproj : ∀ (μ : L) (w : W),
      projection I K hIK (mk I I (t μ * (r w : G))) = mk I K (t μ) := by
    intro μ w
    exact ((DoubleCoset.eq _ _ _ _).mpr ⟨1, I.one_mem, r w, (r w).property, by simp⟩).symm
  have hbij : Function.Bijective (fun p : L × W => mk I I (t p.1 * (r p.2 : G))) := by
    constructor
    · rintro ⟨μ₁, w₁⟩ ⟨μ₂, w₂⟩ h
      have hp : projection I K hIK (mk I I (t μ₁ * (r w₁ : G))) =
          projection I K hIK (mk I I (t μ₂ * (r w₂ : G))) := congrArg (projection I K hIK) h
      rw [hproj μ₁ w₁, hproj μ₂ w₂] at hp
      obtain rfl := base.injective hp
      have hfib_eq : (⟨mk I I (t μ₁ * (r w₁ : G)), hproj μ₁ w₁⟩ : Fiber I K hIK (t μ₁)) =
          ⟨mk I I (t μ₁ * (r w₂ : G)), hproj μ₁ w₂⟩ := Subtype.ext h
      have hw := (hfib μ₁).injective hfib_eq
      exact Prod.ext rfl hw
    · intro q
      obtain ⟨μ, hμ⟩ := base.surjective (projection I K hIK q)
      obtain ⟨w, hw⟩ := (hfib μ).surjective ⟨q, hμ.symm⟩
      exact ⟨(μ, w), congrArg Subtype.val hw⟩
  refine ⟨fun μ => ⟨h1 μ, h2 μ, h3 μ⟩, hbij, fun p => hproj p.1 p.2, ?_⟩
  let e : L × W ≃ DC I I := Equiv.ofBijective _ hbij
  let act : DC I I → W → DC I I := fun x w => e ((e.symm x).1, (e.symm x).2 * w)
  have hpres : ∀ x w, projection I K hIK (act x w) = projection I K hIK x := by
    intro x w
    have h1x : e ((e.symm x).1, (e.symm x).2 * w) =
        mk I I (t (e.symm x).1 * (r ((e.symm x).2 * w) : G)) := rfl
    have h2x : x = e (e.symm x) := (e.apply_symm_apply x).symm
    have h3x : e (e.symm x) = mk I I (t (e.symm x).1 * (r (e.symm x).2 : G)) := rfl
    change projection I K hIK (e ((e.symm x).1, (e.symm x).2 * w)) = _
    rw [h1x, hproj]
    conv_rhs => rw [h2x, h3x, hproj]
  refine ⟨act, hpres, ?_, ?_, ?_⟩
  · intro x
    simp [act, e.apply_symm_apply]
  · intro x u v
    simp [act, mul_assoc]
  · intro x
    constructor
    · intro w₁ w₂ hw
      have hw' : act x w₁ = act x w₂ := congrArg Subtype.val hw
      have hw'' := e.injective hw'
      have h2 := congrArg Prod.snd hw''
      exact mul_left_cancel h2
    · rintro ⟨y, hy⟩
      have hxy : projection I K hIK y = projection I K hIK x := hy
      have hx_eq : x = e (e.symm x) := (e.apply_symm_apply x).symm
      have hy_eq : y = e (e.symm y) := (e.apply_symm_apply y).symm
      have hproj_x : projection I K hIK x = mk I K (t (e.symm x).1) := by
        conv_lhs => rw [hx_eq]
        exact hproj _ _
      have hproj_y : projection I K hIK y = mk I K (t (e.symm y).1) := by
        conv_lhs => rw [hy_eq]
        exact hproj _ _
      rw [hproj_y, hproj_x] at hxy
      have hμ_eq : (e.symm y).1 = (e.symm x).1 := base.injective hxy
      refine ⟨(e.symm x).2⁻¹ * (e.symm y).2, ?_⟩
      apply Subtype.ext
      change act x ((e.symm x).2⁻¹ * (e.symm y).2) = y
      dsimp only [act]
      rw [← mul_assoc, mul_inv_cancel, one_mul, ← hμ_eq, Prod.mk.eta, e.apply_symm_apply]
