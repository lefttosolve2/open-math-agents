import OMAStatements.S_mo_338374

private lemma splitSeries_semidirect (H K : GrpCat.{0})
    (hH : OMA.S_mo_338374.HasSplitSeries H) (hK : OMA.S_mo_338374.HasSplitSeries K) :
    ∀ φ : K →* MulAut H, OMA.S_mo_338374.HasSplitSeries (GrpCat.of (H ⋊[φ] K)) := by
  induction hK with
  | @simple K hKfin hKsimp =>
    intro φ
    let p : H ⋊[φ] K →* K := SemidirectProduct.rightHom
    let s : K →* H ⋊[φ] K := SemidirectProduct.inr
    have hsec : Function.RightInverse s p := fun k => by simp [p, s]
    let eKer : H ≃* p.ker :=
      { toFun := fun h => ⟨SemidirectProduct.inl h, by simp [p]⟩
        invFun := fun x => x.1.left
        left_inv := fun h => by simp
        right_inv := fun ⟨⟨h, k⟩, hk⟩ => by
          apply Subtype.ext
          have hk1 : k = 1 := hk
          subst hk1
          rfl
        map_mul' := fun h₁ h₂ => by
          apply Subtype.ext
          simp }
    have hKer : OMA.S_mo_338374.HasSplitSeries (GrpCat.of p.ker) :=
      OMA.S_mo_338374.HasSplitSeries.iso eKer hH
    exact OMA.S_mo_338374.HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] K)) (S := K)
      p s hsec hKfin hKsimp hKer
  | @iso K₁ K₂ e _ ih =>
    intro φ
    let φ' : K₁ →* MulAut H := φ.comp e.toMonoidHom
    let eSD : (H ⋊[φ'] K₁) ≃* (H ⋊[φ] K₂) :=
      { toFun := fun x => ⟨x.left, e x.right⟩
        invFun := fun y => ⟨y.left, e.symm y.right⟩
        left_inv := fun ⟨h, k⟩ => by simp
        right_inv := fun ⟨h, k⟩ => by simp
        map_mul' := fun ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ => by
          apply SemidirectProduct.ext
          · change h₁ * (φ' k₁) h₂ = h₁ * (φ (e k₁)) h₂
            rfl
          · simp }
    exact OMA.S_mo_338374.HasSplitSeries.iso eSD (ih φ')
  | @peel K S p s hsec hSfin hSsimp _ ih =>
    intro φ
    let p' : (H ⋊[φ] K) →* S := p.comp SemidirectProduct.rightHom
    let s' : S →* (H ⋊[φ] K) := SemidirectProduct.inr.comp s
    have hsec' : Function.RightInverse s' p' := fun x => by
      simp [p', s', hsec x]
    let φ' : p.ker →* MulAut H := φ.comp p.ker.subtype
    let eKer : (H ⋊[φ'] p.ker) ≃* p'.ker :=
      { toFun := fun x => ⟨⟨x.left, x.right.1⟩, x.right.2⟩
        invFun := fun y => ⟨y.1.left, ⟨y.1.right, y.2⟩⟩
        left_inv := fun ⟨h, ⟨k, hk⟩⟩ => rfl
        right_inv := fun ⟨⟨h, k⟩, hk⟩ => rfl
        map_mul' := fun ⟨h₁, ⟨k₁, hk₁⟩⟩ ⟨h₂, ⟨k₂, hk₂⟩⟩ => by
          apply Subtype.ext
          ext
          · simp [φ']
          · simp }
    have hKer : OMA.S_mo_338374.HasSplitSeries (GrpCat.of p'.ker) :=
      OMA.S_mo_338374.HasSplitSeries.iso eKer (ih φ')
    exact OMA.S_mo_338374.HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] K)) (S := S)
      p' s' hsec' hSfin hSsimp hKer

theorem OMA.solution : type_of% @OMA.S_mo_338374.main := by
  intro G
  constructor
  · -- Generated G → HasSplitSeries G
    intro hgen
    induction hgen with
    | simple G hfin hsimp => exact OMA.S_mo_338374.HasSplitSeries.simple G hfin hsimp
    | iso e _ ih => exact OMA.S_mo_338374.HasSplitSeries.iso e ih
    | semidirect φ _ _ ihH ihK => exact splitSeries_semidirect _ _ ihH ihK φ
  · -- HasSplitSeries G → Generated G
    intro hss
    induction hss with
    | simple G hfin hsimp => exact OMA.S_mo_338374.Generated.simple G hfin hsimp
    | iso e _ ih => exact OMA.S_mo_338374.Generated.iso e ih
    | @peel G S p s hsec hSfin hSsimp _ ih =>
      -- Conjugation action φ : S →* MulAut p.ker via x ↦ (g ↦ s x * g * (s x)⁻¹)
      have hconj_mem : ∀ (x : S) (g : p.ker), s x * g.1 * (s x)⁻¹ ∈ p.ker := by
        intro x g
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, g.2, mul_one, mul_inv_cancel]
      let φ : S →* MulAut p.ker :=
        { toFun := fun x =>
            { toFun := fun g => ⟨s x * g.1 * (s x)⁻¹, hconj_mem x g⟩
              invFun := fun g => ⟨(s x)⁻¹ * g.1 * s x, by
                rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, g.2, mul_one, inv_mul_cancel]⟩
              left_inv := fun g => by apply Subtype.ext; group
              right_inv := fun g => by apply Subtype.ext; group
              map_mul' := fun g₁ g₂ => by
                apply Subtype.ext
                change s x * (g₁.1 * g₂.1) * (s x)⁻¹ = (s x * g₁.1 * (s x)⁻¹) * (s x * g₂.1 * (s x)⁻¹)
                group }
          map_one' := by
            ext g
            simp
          map_mul' := fun x₁ x₂ => by
            ext g
            simp [map_mul, mul_assoc] }
      let e : (p.ker ⋊[φ] S) ≃* G :=
        { toFun := fun x => x.left.1 * s x.right
          invFun := fun a => ⟨⟨a * (s (p a))⁻¹, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hsec (p a), mul_inv_cancel]⟩, p a⟩
          left_inv := fun ⟨⟨g, hg⟩, x⟩ => by
            have hp : p (g * s x) = x := by
              rw [map_mul, hg, one_mul, hsec x]
            apply SemidirectProduct.ext
            · apply Subtype.ext; simp [hp]
            · exact hp
          right_inv := fun a => by simp
          map_mul' := fun ⟨⟨g₁, hg₁⟩, x₁⟩ ⟨⟨g₂, hg₂⟩, x₂⟩ => by
            change (g₁ * (s x₁ * g₂ * (s x₁)⁻¹)) * s (x₁ * x₂) = (g₁ * s x₁) * (g₂ * s x₂)
            rw [map_mul]
            group }
      exact OMA.S_mo_338374.Generated.iso e
        (OMA.S_mo_338374.Generated.semidirect φ ih
          (OMA.S_mo_338374.Generated.simple S hSfin hSsimp))
