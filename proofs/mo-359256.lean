import OMAStatements.S_mo_359256
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_359256

section Infinitesimal

variable {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]

theorem curv_spec (S : AtiyahSequence R T A V) (s : Connection S) (x y : T) :
    S.ι (curvature S s x y) = ⁅s.1 x, s.1 y⁆ - s.1 ⁅x, y⁆ := by
  unfold curvature
  generalize_proofs h
  exact Classical.choose_spec h

theorem cov_spec (S : AtiyahSequence R T A V) (s : Connection S) (x : T) (v : V) :
    S.ι (covariantDeriv S s x v) = ⁅s.1 x, S.ι v⁆ := by
  unfold covariantDeriv
  generalize_proofs h
  exact Classical.choose_spec h

theorem addForm_apply (S : AtiyahSequence R T A V) (s₀ : Connection S) (P : T →ₗ[R] V)
    (x : T) : (addForm S s₀ P).1 x = s₀.1 x + S.ι (P x) := rfl

theorem diff_ex (S : AtiyahSequence R T A V) (s₀ s : Connection S) (x : T) :
    ∃ v : V, S.ι v = s.1 x - s₀.1 x :=
  (S.exact (s.1 x - s₀.1 x)).mp (by rw [map_sub, s.2 x, s₀.2 x, sub_self])

/-- The difference form of two connections. -/
noncomputable def diffForm (S : AtiyahSequence R T A V) (s₀ s : Connection S) :
    T →ₗ[R] V where
  toFun x := Classical.choose (diff_ex S s₀ s x)
  map_add' x y := by
    apply S.ι_injective
    have hx := Classical.choose_spec (diff_ex S s₀ s x)
    have hy := Classical.choose_spec (diff_ex S s₀ s y)
    have hxy := Classical.choose_spec (diff_ex S s₀ s (x + y))
    rw [hxy, map_add S.ι, hx, hy, map_add s.1, map_add s₀.1]
    abel
  map_smul' r x := by
    apply S.ι_injective
    have hx := Classical.choose_spec (diff_ex S s₀ s x)
    have hrx := Classical.choose_spec (diff_ex S s₀ s (r • x))
    rw [hrx, RingHom.id_apply, map_smul S.ι, hx, map_smul s.1, map_smul s₀.1, smul_sub]

theorem diffForm_spec (S : AtiyahSequence R T A V) (s₀ s : Connection S) (x : T) :
    S.ι (diffForm S s₀ s x) = s.1 x - s₀.1 x :=
  Classical.choose_spec (diff_ex S s₀ s x)

theorem part1 (S : AtiyahSequence R T A V) (s₀ : Connection S) :
    Function.Bijective (addForm S s₀) := by
  constructor
  · intro P Q h
    ext x
    have := congrArg (fun s : Connection S => s.1 x) h
    simp only [addForm_apply, add_right_inj] at this
    exact S.ι_injective this
  · intro s
    refine ⟨diffForm S s₀ s, Subtype.ext (LinearMap.ext fun x => ?_)⟩
    rw [addForm_apply, diffForm_spec, add_sub_cancel]

theorem integ_iff (S : AtiyahSequence R T A V) (s : Connection S) :
    IsIntegrable S s ↔ ∀ x y : T, curvature S s x y = 0 := by
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [← S.ι_injective.eq_iff, curv_spec, map_zero, sub_eq_zero]

theorem curv_addForm (S : AtiyahSequence R T A V) (s₀ : Connection S)
    (hs : IsIntegrable S s₀) (P : T →ₗ[R] V) (x y : T) :
    curvature S (addForm S s₀ P) x y =
      covariantDeriv S s₀ x (P y) - covariantDeriv S s₀ y (P x) -
      P ⁅x, y⁆ + ⁅P x, P y⁆ := by
  apply S.ι_injective
  rw [curv_spec, addForm_apply, addForm_apply, addForm_apply, map_add, map_sub, map_sub,
    cov_spec, cov_spec, LieHom.map_lie, lie_add, add_lie, add_lie, hs x y,
    ← lie_skew (S.ι (P x)) (s₀.1 y)]
  abel

theorem pullback_iff (S : AtiyahSequence R T A V) (φ : GaugeAut S) (s : Connection S) :
    IsIntegrable S (pullbackConnection φ s) ↔ IsIntegrable S s := by
  refine forall_congr' fun x => forall_congr' fun y => ?_
  change ⁅φ.toEquiv.symm (s.1 x), φ.toEquiv.symm (s.1 y)⁆ = φ.toEquiv.symm (s.1 ⁅x, y⁆) ↔ _
  rw [← LieEquiv.map_lie]
  exact φ.toEquiv.symm.injective.eq_iff

end Infinitesimal

section Trivial

variable {R T V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing V] [LieAlgebra R V]

/-- The graph connection of a form. -/
def graphConn (D : LieDerivationAction R T V) (P : T →ₗ[R] V) :
    Connection (trivialAtiyahSequence D) :=
  ⟨{ toFun := fun x => ((x, P x) : TrivialAtiyah D)
     map_add' := fun x y => Prod.ext rfl (map_add P x y)
     map_smul' := fun r x => Prod.ext rfl (map_smul P r x) }, fun _ => rfl⟩

/-- The vertical part of a connection. -/
def vertPart (D : LieDerivationAction R T V) (s : Connection (trivialAtiyahSequence D)) :
    T →ₗ[R] V where
  toFun x := (s.1 x).2
  map_add' x y := by rw [map_add]; rfl
  map_smul' r x := by rw [map_smul]; rfl

/-- The graph equivalence. -/
def graphEquiv (D : LieDerivationAction R T V) :
    (T →ₗ[R] V) ≃ Connection (trivialAtiyahSequence D) where
  toFun := graphConn D
  invFun := vertPart D
  left_inv P := LinearMap.ext fun _ => rfl
  right_inv s := Subtype.ext (LinearMap.ext fun x => Prod.ext (s.2 x).symm rfl)

theorem part3 (D : LieDerivationAction R T V) :
    ∃ e : (T →ₗ[R] V) ≃ Connection (trivialAtiyahSequence D),
      ∀ (P : T →ₗ[R] V),
        (∀ x : T, (e P).1 x = (x, P x)) ∧
        (IsIntegrable (trivialAtiyahSequence D) (e P) ↔
          ∀ x y : T,
            D.act x (P y) - D.act y (P x) - P ⁅x, y⁆ + ⁅P x, P y⁆ = 0) := by
  refine ⟨graphEquiv D, fun P => ⟨fun _ => rfl, ?_⟩⟩
  refine forall_congr' fun x => forall_congr' fun y => ?_
  change ((⁅x, y⁆, D.act x (P y) - D.act y (P x) + ⁅P x, P y⁆) : T × V) =
    (⁅x, y⁆, P ⁅x, y⁆) ↔ _
  rw [Prod.mk.injEq, eq_self_iff_true, true_and,
    show D.act x (P y) - D.act y (P x) - P ⁅x, y⁆ + ⁅P x, P y⁆ =
      (D.act x (P y) - D.act y (P x) + ⁅P x, P y⁆) - P ⁅x, y⁆ by abel, sub_eq_zero]

end Trivial

section Holonomy

variable {Γ G : Type*} [Group Γ] [Group G]

/-- Model flat bundle with holonomy `ρ`. -/
def modelBundle (ρ : Γ →* G) : FlatPrincipalBundle Γ G where
  carrier := G
  nonempty := ⟨1⟩
  rsmul p g := p * g
  rsmul_one p := mul_one p
  rsmul_mul p g h := mul_assoc p g h
  rsmul_free_trans p q := ⟨p⁻¹ * q, by simp, fun g hg => by rw [← hg]; simp⟩
  lsmul γ p := ρ γ * p
  lsmul_one p := by simp
  lsmul_mul a b p := by rw [map_mul, mul_assoc]
  comm γ p g := (mul_assoc _ _ _).symm

/-- Holonomy at a base point. -/
noncomputable def holAtFun (P : FlatPrincipalBundle Γ G) (p : P.carrier) (γ : Γ) : G :=
  Classical.choose (P.rsmul_free_trans p (P.lsmul γ p)).exists

theorem holAt_spec (P : FlatPrincipalBundle Γ G) (p : P.carrier) (γ : Γ) :
    P.rsmul p (holAtFun P p γ) = P.lsmul γ p :=
  Classical.choose_spec (P.rsmul_free_trans p (P.lsmul γ p)).exists

theorem holAt_unique (P : FlatPrincipalBundle Γ G) (p : P.carrier) (γ : Γ) (g : G)
    (h : P.rsmul p g = P.lsmul γ p) : g = holAtFun P p γ :=
  (P.rsmul_free_trans p (P.lsmul γ p)).unique h (holAt_spec P p γ)

/-- Holonomy homomorphism at a base point. -/
noncomputable def holAt (P : FlatPrincipalBundle Γ G) (p : P.carrier) : Γ →* G where
  toFun := holAtFun P p
  map_one' := (holAt_unique P p 1 1 (by rw [P.rsmul_one, P.lsmul_one])).symm
  map_mul' a b := by
    refine (holAt_unique P p (a * b) _ ?_).symm
    rw [← P.rsmul_mul, holAt_spec, ← P.comm, holAt_spec, P.lsmul_mul]

theorem holAt_change (P : FlatPrincipalBundle Γ G) (p : P.carrier) (c : G) (γ : Γ) :
    holAt P p γ = c * holAt P (P.rsmul p c) γ * c⁻¹ := by
  have : holAt P (P.rsmul p c) γ = c⁻¹ * holAt P p γ * c := by
    refine (holAt_unique P _ γ _ ?_).symm
    change P.rsmul (P.rsmul p c) (c⁻¹ * holAtFun P p γ * c) = _
    rw [P.rsmul_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, ← P.rsmul_mul,
      holAt_spec, P.comm]
  rw [this]; group

theorem holAt_iso (P Q : FlatPrincipalBundle Γ G) (e : P.carrier ≃ Q.carrier)
    (hr : ∀ p g, e (P.rsmul p g) = Q.rsmul (e p) g)
    (hl : ∀ γ p, e (P.lsmul γ p) = Q.lsmul γ (e p)) (p : P.carrier) (γ : Γ) :
    holAt Q (e p) γ = holAt P p γ := by
  refine (holAt_unique Q _ γ _ ?_).symm
  change Q.rsmul (e p) (holAtFun P p γ) = _
  rw [← hr, holAt_spec, hl]

theorem holAt_conj (P Q : FlatPrincipalBundle Γ G) (hPQ : (flatBundleSetoid Γ G).r P Q)
    (p : P.carrier) (q : Q.carrier) : (conjSetoid Γ G).r (holAt P p) (holAt Q q) := by
  obtain ⟨e, hr, hl⟩ := hPQ
  obtain ⟨c, hc, -⟩ := Q.rsmul_free_trans (e p) q
  refine ⟨c, fun γ => ?_⟩
  rw [← holAt_iso P Q e hr hl p γ, holAt_change Q (e p) c γ, hc]

/-- Holonomy at the chosen base point. -/
noncomputable def hol (P : FlatPrincipalBundle Γ G) : Γ →* G :=
  holAt P (Classical.choice P.nonempty)

theorem model_rel (P : FlatPrincipalBundle Γ G) (p : P.carrier) :
    (flatBundleSetoid Γ G).r (modelBundle (holAt P p)) P := by
  have hinj : Function.Injective (fun g : G => P.rsmul p g) := fun g h hgh =>
    (P.rsmul_free_trans p (P.rsmul p g)).unique rfl hgh.symm
  have hsurj : Function.Surjective (fun g : G => P.rsmul p g) := fun q =>
    (P.rsmul_free_trans p q).exists
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun (g : G) (h : G) => ?_, fun γ (g : G) => ?_⟩
  · change P.rsmul p (g * h) = P.rsmul (P.rsmul p g) h
    rw [P.rsmul_mul]
  · change P.rsmul p (holAt P p γ * g) = P.lsmul γ (P.rsmul p g)
    rw [← P.rsmul_mul, P.comm]
    congr 1
    exact holAt_spec P p γ

theorem model_conj (ρ₁ ρ₂ : Γ →* G) (h : (conjSetoid Γ G).r ρ₁ ρ₂) :
    (flatBundleSetoid Γ G).r (modelBundle ρ₁) (modelBundle ρ₂) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(Equiv.mulLeft c⁻¹ : G ≃ G), fun (p : G) (g : G) => ?_, fun γ (p : G) => ?_⟩
  · change c⁻¹ * (p * g) = c⁻¹ * p * g
    rw [mul_assoc]
  · change c⁻¹ * (ρ₁ γ * p) = ρ₂ γ * (c⁻¹ * p)
    rw [hc]; group

theorem model_hol (ρ : Γ →* G) (b : G) : (conjSetoid Γ G).r (holAt (modelBundle ρ) b) ρ := by
  refine (conjSetoid Γ G).iseqv.trans (holAt_conj (modelBundle ρ) (modelBundle ρ)
    ((flatBundleSetoid Γ G).iseqv.refl _) b (1 : G)) ⟨1, fun γ => ?_⟩
  refine (holAt_unique (modelBundle ρ) (1 : G) γ (ρ γ) ?_).symm.trans (by group)
  change (1 : G) * ρ γ = ρ γ * 1
  group

theorem part4 (Γ G : Type*) [Group Γ] [Group G] :
    Nonempty (Quotient (flatBundleSetoid Γ G) ≃ Quotient (conjSetoid Γ G)) := by
  refine ⟨{
    toFun := Quotient.lift (fun P => Quotient.mk (conjSetoid Γ G) (hol P))
      (fun P Q h => Quotient.sound (holAt_conj P Q h _ _))
    invFun := Quotient.lift (fun ρ => Quotient.mk (flatBundleSetoid Γ G) (modelBundle ρ))
      (fun a b h => Quotient.sound (model_conj a b h))
    left_inv := fun x => ?_
    right_inv := fun x => ?_ }⟩
  · induction x using Quotient.ind with
    | _ P => exact Quotient.sound (model_rel P _)
  · induction x using Quotient.ind with
    | _ ρ => exact Quotient.sound (model_hol ρ _)

end Holonomy

end OMA.S_mo_359256

theorem OMA.solution : type_of% @OMA.S_mo_359256.main := by
  refine ⟨fun S s₀ => OMA.S_mo_359256.part1 S s₀, fun S => ⟨OMA.S_mo_359256.integ_iff S,
    fun s₀ hs P => ⟨OMA.S_mo_359256.curv_addForm S s₀ hs P, ?_⟩,
    OMA.S_mo_359256.pullback_iff S⟩, fun D => OMA.S_mo_359256.part3 D,
    fun Γ G _ _ => OMA.S_mo_359256.part4 Γ G⟩
  rw [OMA.S_mo_359256.integ_iff]
  exact forall_congr' fun x => forall_congr' fun y => by
    rw [OMA.S_mo_359256.curv_addForm S s₀ hs P]
