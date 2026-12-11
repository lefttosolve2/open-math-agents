import OMAStatements.S_mo_359256
import Mathlib

-- Problem: mo-359256
-- Upstream: https://mathoverflow.net/questions/359256
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H_mo_359256

open OMA.S_mo_359256

def psi.{u, v} {Γ : Type u} {G : Type v} [Group Γ] [Group G] (f : Γ →* G) :
    FlatPrincipalBundle Γ G where
  carrier := G
  nonempty := ⟨1⟩
  rsmul p g := p * g
  rsmul_one p := mul_one p
  rsmul_mul p g h := mul_assoc p g h
  rsmul_free_trans p q := ⟨p⁻¹ * q, by simp, fun g hg => by rw [← hg]; simp⟩
  lsmul γ p := f γ * p
  lsmul_one p := by simp
  lsmul_mul a b p := by simp [mul_assoc]
  comm γ p g := (mul_assoc _ _ _).symm

theorem psi_resp.{u, v} {Γ : Type u} {G : Type v} [Group Γ] [Group G] (f₁ f₂ : Γ →* G) :
    (conjSetoid Γ G).r f₁ f₂ → (flatBundleSetoid Γ G).r (psi f₁) (psi f₂) := by
  rintro ⟨g, hg⟩
  refine ⟨(Equiv.mulLeft g⁻¹ : G ≃ G), fun (p : G) (h : G) => ?_, fun γ (p : G) => ?_⟩
  · change g⁻¹ * (p * h) = g⁻¹ * p * h
    rw [mul_assoc]
  · change g⁻¹ * (f₁ γ * p) = f₂ γ * (g⁻¹ * p)
    rw [hg γ]; simp [mul_assoc]

theorem psi_inj.{u, v} {Γ : Type u} {G : Type v} [Group Γ] [Group G] (f₁ f₂ : Γ →* G) :
    (flatBundleSetoid Γ G).r (psi f₁) (psi f₂) → (conjSetoid Γ G).r f₁ f₂ := by
  rintro ⟨e0, hr0, hl0⟩
  let e : G ≃ G := e0
  have hr : ∀ p h : G, e (p * h) = e p * h := hr0
  have hl : ∀ γ (p : G), e (f₁ γ * p) = f₂ γ * e p := hl0
  have he : ∀ h : G, e h = e 1 * h := fun h => by
    have := hr 1 h
    rwa [one_mul] at this
  refine ⟨(e 1)⁻¹, fun γ => ?_⟩
  have h1 := hl γ 1
  rw [mul_one, he] at h1
  calc f₁ γ = (e 1)⁻¹ * (e 1 * f₁ γ) := by simp
    _ = (e 1)⁻¹ * f₂ γ * (e 1)⁻¹⁻¹ := by rw [h1]; simp [mul_assoc]

theorem psi_surj.{u, v} {Γ : Type u} {G : Type v} [Group Γ] [Group G]
    (P : FlatPrincipalBundle Γ G) : ∃ f : Γ →* G, (flatBundleSetoid Γ G).r (psi f) P := by
  obtain ⟨p⟩ := P.nonempty
  have uniq : ∀ g h : G, P.rsmul p g = P.rsmul p h → g = h := fun g h hgh => by
    obtain ⟨k, _, hk⟩ := P.rsmul_free_trans p (P.rsmul p h)
    exact (hk g hgh).trans (hk h rfl).symm
  let f0 : Γ → G := fun γ => Classical.choose (P.rsmul_free_trans p (P.lsmul γ p)).exists
  have hf0 : ∀ γ, P.rsmul p (f0 γ) = P.lsmul γ p := fun γ =>
    Classical.choose_spec (P.rsmul_free_trans p (P.lsmul γ p)).exists
  let f : Γ →* G :=
    { toFun := f0
      map_one' := uniq _ _ (by rw [hf0, P.lsmul_one, P.rsmul_one])
      map_mul' := fun a b => uniq _ _ (by
        rw [hf0, ← P.rsmul_mul, hf0, P.lsmul_mul, ← hf0 b, P.comm]) }
  have bij : Function.Bijective (fun h : G => P.rsmul p h) :=
    ⟨fun g h hgh => uniq g h hgh, fun q => (P.rsmul_free_trans p q).exists⟩
  refine ⟨f, Equiv.ofBijective _ bij, fun (a : G) (h : G) => ?_, fun γ (a : G) => ?_⟩
  · change P.rsmul p (a * h) = P.rsmul (P.rsmul p a) h
    rw [P.rsmul_mul]
  · change P.rsmul p (f0 γ * a) = P.lsmul γ (P.rsmul p a)
    rw [← P.rsmul_mul, hf0, P.comm]

end OMA.H_mo_359256

theorem OMA.solution : type_of% @OMA.S_mo_359256.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R T A V _ _ _ _ _ _ _ S s₀
    constructor
    · intro P Q h
      have h' := congrArg Subtype.val h
      ext x
      apply S.ι_injective
      have := LinearMap.congr_fun h' x
      change s₀.1 x + S.ι (P x) = s₀.1 x + S.ι (Q x) at this
      exact add_left_cancel this
    · intro s
      have hk : ∀ x, ∃ v, S.ι v = s.1 x - s₀.1 x := fun x =>
        (S.exact _).mp (by rw [map_sub, s.2 x, s₀.2 x, sub_self])
      let p0 : T → V := fun x => Classical.choose (hk x)
      have hp0 : ∀ x, S.ι (p0 x) = s.1 x - s₀.1 x := fun x => Classical.choose_spec (hk x)
      let P : T →ₗ[R] V :=
        { toFun := p0
          map_add' := fun x y => S.ι_injective (by
            rw [map_add, hp0, hp0, hp0, map_add, map_add]; abel)
          map_smul' := fun r x => S.ι_injective (by
            rw [map_smul, hp0, hp0, map_smul, map_smul, RingHom.id_apply, smul_sub]) }
      refine ⟨P, Subtype.ext (LinearMap.ext fun x => ?_)⟩
      change s₀.1 x + S.ι (p0 x) = s.1 x
      rw [hp0]; abel
  · intro R T A V _ _ _ _ _ _ _ S
    have hcurv : ∀ (s : OMA.S_mo_359256.Connection S) x y,
        S.ι (OMA.S_mo_359256.curvature S s x y) = ⁅s.1 x, s.1 y⁆ - s.1 ⁅x, y⁆ :=
      fun s x y => Classical.choose_spec ((S.exact (⁅s.1 x, s.1 y⁆ - s.1 ⁅x, y⁆)).mp (by
        rw [map_sub, S.π.map_lie, s.2 x, s.2 y, s.2 ⁅x, y⁆, sub_self]))
    have hcov : ∀ (s : OMA.S_mo_359256.Connection S) x v,
        S.ι (OMA.S_mo_359256.covariantDeriv S s x v) = ⁅s.1 x, S.ι v⁆ :=
      fun s x v => Classical.choose_spec ((S.exact ⁅s.1 x, S.ι v⁆).mp (by
        have h0 : S.π (S.ι v) = 0 := (S.exact (S.ι v)).mpr ⟨v, rfl⟩
        rw [S.π.map_lie, h0, lie_zero]))
    have hint : ∀ s : OMA.S_mo_359256.Connection S,
        OMA.S_mo_359256.IsIntegrable S s ↔ ∀ x y, OMA.S_mo_359256.curvature S s x y = 0 := by
      intro s
      constructor
      · intro h x y
        apply S.ι_injective
        rw [hcurv, h x y, sub_self, map_zero]
      · intro h x y
        have := hcurv s x y
        rw [h x y, map_zero] at this
        exact (sub_eq_zero.mp this.symm)
    refine ⟨hint, ?_, ?_⟩
    · intro s₀ hs₀ P
      have hF : ∀ x y, OMA.S_mo_359256.curvature S (OMA.S_mo_359256.addForm S s₀ P) x y =
          OMA.S_mo_359256.covariantDeriv S s₀ x (P y) -
            OMA.S_mo_359256.covariantDeriv S s₀ y (P x) - P ⁅x, y⁆ + ⁅P x, P y⁆ := by
        intro x y
        apply S.ι_injective
        rw [hcurv]
        change ⁅s₀.1 x + S.ι (P x), s₀.1 y + S.ι (P y)⁆ - (s₀.1 ⁅x, y⁆ + S.ι (P ⁅x, y⁆)) = _
        rw [map_add, map_sub, map_sub, hcov, hcov, LieHom.map_lie, ← hs₀ x y]
        rw [add_lie, lie_add, lie_add, ← lie_skew (S.ι (P x)) (s₀.1 y)]
        abel
      refine ⟨hF, ?_⟩
      rw [hint]
      simp only [hF]
    · intro φ s
      constructor
      · intro h x y
        have := h x y
        change ⁅φ.toEquiv.symm (s.1 x), φ.toEquiv.symm (s.1 y)⁆ =
          φ.toEquiv.symm (s.1 ⁅x, y⁆) at this
        rw [← LieEquiv.map_lie] at this
        exact φ.toEquiv.symm.injective this
      · intro h x y
        change ⁅φ.toEquiv.symm (s.1 x), φ.toEquiv.symm (s.1 y)⁆ = φ.toEquiv.symm (s.1 ⁅x, y⁆)
        rw [← LieEquiv.map_lie, h x y]
  · intro R T V _ _ _ _ _ D
    let toC : (T →ₗ[R] V) →
        OMA.S_mo_359256.Connection (OMA.S_mo_359256.trivialAtiyahSequence D) :=
      fun P => ⟨({ toFun := fun x => (x, P x)
                   map_add' := fun x y => Prod.ext rfl (map_add P x y)
                   map_smul' := fun r x => Prod.ext rfl (map_smul P r x) } :
                 T →ₗ[R] T × V), fun x => rfl⟩
    let ofC : OMA.S_mo_359256.Connection (OMA.S_mo_359256.trivialAtiyahSequence D) →
        (T →ₗ[R] V) :=
      fun s =>
        { toFun := fun x => ((s.1 : T →ₗ[R] T × V) x).2
          map_add' := fun x y => by rw [map_add]; rfl
          map_smul' := fun r x => by rw [map_smul]; rfl }
    let e : (T →ₗ[R] V) ≃
        OMA.S_mo_359256.Connection (OMA.S_mo_359256.trivialAtiyahSequence D) :=
      { toFun := toC
        invFun := ofC
        left_inv := fun P => rfl
        right_inv := fun s => by
          apply Subtype.ext
          apply LinearMap.ext
          intro x
          have h := s.2 x
          change ((x, (s.1 x).2) : T × V) = (s.1 x : T × V)
          exact Prod.ext h.symm rfl }
    refine ⟨e, fun P => ⟨fun x => rfl, ?_⟩⟩
    constructor
    · intro h x y
      have := congrArg Prod.snd (h x y)
      change D.act x (P y) - D.act y (P x) + ⁅P x, P y⁆ = P ⁅x, y⁆ at this
      rw [← this]; abel
    · intro h x y
      apply Prod.ext
      · rfl
      · change D.act x (P y) - D.act y (P x) + ⁅P x, P y⁆ = P ⁅x, y⁆
        have := h x y
        rw [← sub_eq_zero, ← this]; abel
  · intro Γ G _ _
    refine ⟨(Equiv.ofBijective
      (Quotient.map (OMA.H_mo_359256.psi (Γ := Γ) (G := G))
        (fun a b h => OMA.H_mo_359256.psi_resp a b h)) ⟨?_, ?_⟩).symm⟩
    · intro a b h
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound (OMA.H_mo_359256.psi_inj _ _ (Quotient.exact h))
    · intro q
      induction q using Quotient.inductionOn with
      | h P =>
        obtain ⟨f, hf⟩ := OMA.H_mo_359256.psi_surj P
        exact ⟨Quotient.mk _ f, Quotient.sound hf⟩
