import Mathlib

/-!
# Fixed-vector dimensions in spherical representations of $\mathrm{SL}(2, \mathbb{Q}_p)$

Source: https://mathoverflow.net/questions/321695

Following Cartier (*Harmonic analysis on trees*, Proc. Sympos. Pure Math. 26, 1973), let $\pi$ be
an irreducible representation in the unitary spherical principal or complementary series of
$G = \mathrm{SL}(2, \mathbb{Q}_p)$ acting on a complex vector space $V$, let
$K = \mathrm{SL}(2, \mathbb{Z}_p)$ be the standard maximal compact subgroup of $G$, and let
$K_0 \le K$ be a modular (congruence) subgroup of finite index. Sphericity and irreducibility give
$\dim_{\mathbb{C}} V^K = 1$. The question asks whether $\dim_{\mathbb{C}} V^{K_0} = [K : K_0]$
holds in general.

Formalization notes:
* We realize the normalized unramified induced series
  $V_s = \mathrm{Ind}_B^G(\delta_B^{1/2}\chi_s)$ ($s \in \mathbb{C}$, with
  $\delta_B^{1/2}(\mathrm{diag}(a, a^{-1})) = |a|_p$ and
  $\chi_s(\mathrm{diag}(a, a^{-1})) = |a|_p^s$) as the space of smooth (right-uniformly locally
  constant) complex-valued functions on $\mathrm{SL}(2, \mathbb{Q}_p)$ transforming on the left by
  $\delta_B^{1/2}\chi_s$ on the upper-triangular Borel subgroup $B$, with $G$ acting by right
  translation. Because every congruence subgroup $K_0 \le K$ is compact and open, the $K_0$-fixed
  subspace of the Hilbert completion coincides with the smooth $K_0$-fixed subspace $V_s^{K_0}$
  and has the same complex dimension.
* Unitary spherical principal series parameters satisfy $\mathrm{Re}(s) = 0$; unitary spherical
  complementary series parameters are real with $0 < |s| < 1$. We also include explicit hypotheses
  of irreducibility, unitarizability ($G$-invariant positive-definite Hermitian inner product),
  admissibility, and sphericity ($\dim_{\mathbb{C}} V_s^K = 1$).
* Modular subgroups of finite index in $K = \mathrm{SL}(2, \mathbb{Z}_p)$ are congruence subgroups
  $K(p^n) \le K_0 \le K$ ($n \in \mathbb{N}$), where
  $K(p^n) = \ker(\mathrm{SL}(2, \mathbb{Z}_p) \to \mathrm{SL}(2, \mathbb{Z}/p^n\mathbb{Z}))$.
-/

namespace OMA.S_mo_321695

open scoped Padic

/-- The $p$-adic special linear group $\mathrm{SL}(2, \mathbb{Q}_p)$. -/
abbrev SL2Qp (p : ℕ) [Fact p.Prime] : Type :=
  Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]

/-- The standard maximal compact subgroup $K = \mathrm{SL}(2, \mathbb{Z}_p)$ of
$\mathrm{SL}(2, \mathbb{Q}_p)$. -/
noncomputable def maxCompact (p : ℕ) [Fact p.Prime] : Subgroup (SL2Qp p) :=
  (Matrix.SpecialLinearGroup.map (PadicInt.Coe.ringHom (p := p))).range

/-- The principal congruence subgroup
$K(p^n) = \ker(\mathrm{SL}(2, \mathbb{Z}_p) \to \mathrm{SL}(2, \mathbb{Z}/p^n\mathbb{Z}))$,
viewed as a subgroup of $\mathrm{SL}(2, \mathbb{Q}_p)$. -/
noncomputable def principalCongruenceSubgroup (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Subgroup (SL2Qp p) :=
  (Matrix.SpecialLinearGroup.map (PadicInt.toZModPow (p := p) n)).ker.map
    (Matrix.SpecialLinearGroup.map (PadicInt.Coe.ringHom (p := p)))

/-- A modular (congruence) subgroup of finite index in $K = \mathrm{SL}(2, \mathbb{Z}_p)$. -/
def IsModularSubgroup (p : ℕ) [Fact p.Prime] (K₀ : Subgroup (SL2Qp p)) : Prop :=
  K₀ ≤ maxCompact p ∧ K₀.relIndex (maxCompact p) ≠ 0 ∧
    ∃ n : ℕ, principalCongruenceSubgroup p n ≤ K₀

/-- Upper-triangular Borel element $\begin{pmatrix} a & b \\ 0 & a^{-1} \end{pmatrix}$ of
$\mathrm{SL}(2, \mathbb{Q}_p)$. -/
noncomputable def borelMatrix (p : ℕ) [Fact p.Prime] (a : ℚ_[p]ˣ) (b : ℚ_[p]) : SL2Qp p :=
  ⟨Matrix.of ![![(a : ℚ_[p]), b], ![(0 : ℚ_[p]), ((a⁻¹ : ℚ_[p]ˣ) : ℚ_[p])]],
    (Matrix.det_fin_two_of (a : ℚ_[p]) b 0 ((a⁻¹ : ℚ_[p]ˣ) : ℚ_[p])).trans
      ((sub_eq_self.mpr (mul_zero b)).trans a.val_inv)⟩

/-- Smooth vectors in the normalized unramified induced representation
$\mathrm{Ind}_B^G(\delta_B^{1/2}\chi_s)$ of $\mathrm{SL}(2, \mathbb{Q}_p)$. -/
def IsSphericalSeriesVec (p : ℕ) [Fact p.Prime] (s : ℂ) (f : SL2Qp p → ℂ) : Prop :=
  (∀ (a : ℚ_[p]ˣ) (b : ℚ_[p]) (g : SL2Qp p),
    f (borelMatrix p a b * g) = ((‖(a : ℚ_[p])‖ : ℝ) : ℂ) ^ (1 + s) * f g) ∧
  (∃ U : Set (SL2Qp p), IsOpen U ∧ (1 : SL2Qp p) ∈ U ∧
    ∀ u ∈ U, ∀ g : SL2Qp p, f (g * u) = f g)

/-- The complex vector space $V_s$ of smooth vectors in $\mathrm{Ind}_B^G(\delta_B^{1/2}\chi_s)$. -/
noncomputable def sphericalSeriesSpace (p : ℕ) [Fact p.Prime] (s : ℂ) :
    Submodule ℂ (SL2Qp p → ℂ) where
  carrier := {f | IsSphericalSeriesVec p s f}
  zero_mem' :=
    ⟨fun _ _ _ => (mul_zero _).symm, ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => rfl⟩⟩
  add_mem' {f₁ f₂} hf₁ hf₂ :=
    ⟨fun a b g =>
      (congrArg₂ (· + ·) (hf₁.1 a b g) (hf₂.1 a b g)).trans (mul_add _ (f₁ g) (f₂ g)).symm,
      Exists.elim hf₁.2 fun U₁ hU₁ => Exists.elim hf₂.2 fun U₂ hU₂ =>
        ⟨U₁ ∩ U₂, hU₁.1.inter hU₂.1, ⟨hU₁.2.1, hU₂.2.1⟩, fun u hu g =>
          congrArg₂ (· + ·) (hU₁.2.2 u hu.1 g) (hU₂.2.2 u hu.2 g)⟩⟩
  smul_mem' c {f} hf :=
    ⟨fun a b g => (congrArg (c * ·) (hf.1 a b g)).trans (mul_left_comm c _ (f g)),
      Exists.elim hf.2 fun U hU =>
        ⟨U, hU.1, hU.2.1, fun u hu g => congrArg (c * ·) (hU.2.2 u hu g)⟩⟩

/-- Right-translation representation $\pi_s$ of $\mathrm{SL}(2, \mathbb{Q}_p)$ on $V_s$. -/
noncomputable def sphericalSeriesRep (p : ℕ) [Fact p.Prime] (s : ℂ) :
    Representation ℂ (SL2Qp p) (sphericalSeriesSpace p s) where
  toFun h :=
    { toFun := fun f =>
        ⟨fun g => f.1 (g * h),
          ⟨fun a b g =>
            (congrArg f.1 (mul_assoc (borelMatrix p a b) g h)).trans (f.2.1 a b (g * h)),
            Exists.elim f.2.2 fun U hU =>
              ⟨(fun x : SL2Qp p => h⁻¹ * x * h) ⁻¹' U,
                hU.1.preimage ((continuous_const.mul continuous_id).mul continuous_const),
                show h⁻¹ * 1 * h ∈ U from
                  ((congrArg (· * h) (mul_one h⁻¹)).trans (inv_mul_cancel h)).symm ▸ hU.2.1,
                fun u hu g =>
                  have heq : g * u * h = g * h * (h⁻¹ * u * h) :=
                    calc g * u * h
                      _ = g * (1 * u) * h := congrArg (fun t => g * t * h) (one_mul u).symm
                      _ = g * ((h * h⁻¹) * u) * h :=
                        congrArg (fun t => g * (t * u) * h) (mul_inv_cancel h).symm
                      _ = g * h * (h⁻¹ * u * h) :=
                        ((mul_assoc g (h * h⁻¹ * u) h).trans
                          (congrArg (g * ·)
                            ((mul_assoc (h * h⁻¹) u h).trans
                              (mul_assoc h h⁻¹ (u * h))))).trans
                          ((mul_assoc g h (h⁻¹ * (u * h))).symm.trans
                            (congrArg (g * h * ·) (mul_assoc h⁻¹ u h).symm))
                  (congrArg f.1 heq).trans (hU.2.2 (h⁻¹ * u * h) hu (g * h))⟩⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_one g))
  map_mul' x y :=
    LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_assoc g x y).symm)

/-- Subspace $V^H$ of vectors fixed by a subgroup $H \le G$. -/
def fixedSubspace {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (H : Subgroup G) : Submodule ℂ V where
  carrier := {v | ∀ h ∈ H, π h v = v}
  zero_mem' := fun h _ => map_zero (π h)
  add_mem' {v₁ v₂} hv₁ hv₂ h hh :=
    (map_add (π h) v₁ v₂).trans (congrArg₂ (· + ·) (hv₁ h hh) (hv₂ h hh))
  smul_mem' c {v} hv h hh := (map_smul (π h) c v).trans (congrArg (c • ·) (hv h hh))

/-- Parameter range for the unitary spherical principal series ($\mathrm{Re}(s) = 0$) and unitary
spherical complementary series ($s \in \mathbb{R}$, $0 < |s| < 1$) of
$\mathrm{SL}(2, \mathbb{Q}_p)$. -/
def IsUnitarySphericalParam (s : ℂ) : Prop :=
  s.re = 0 ∨ (s.im = 0 ∧ 0 < |s.re| ∧ |s.re| < 1)

/-- Algebraic irreducibility of a complex representation. -/
def IsIrreducibleRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ g : G, ∀ v ∈ W, π g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Unitarizability: existence of a $G$-invariant positive-definite Hermitian inner product. -/
def IsUnitarizableRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) : Prop :=
  ∃ inner : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
    (∀ u v : V, starRingEnd ℂ (inner u v) = inner v u) ∧
    (∀ v : V, 0 ≤ (inner v v).re ∧ (inner v v = 0 → v = 0)) ∧
    (∀ (g : G) (u v : V), inner (π g u) (π g v) = inner u v)

/-- Admissibility on open subgroups together with sphericity $\dim_{\mathbb{C}} V^K = 1$. -/
def IsAdmissibleSpherical {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (SL2Qp p) V) : Prop :=
  (∀ H : Subgroup (SL2Qp p), IsOpen (H : Set (SL2Qp p)) → Module.Finite ℂ (fixedSubspace π H)) ∧
    Module.finrank ℂ (fixedSubspace π (maxCompact p)) = 1

/-- Question: for every irreducible admissible unitary spherical principal or complementary series
representation $(\pi, V)$ of $\mathrm{SL}(2, \mathbb{Q}_p)$ and every finite-index modular
(congruence) subgroup $K_0 \le K = \mathrm{SL}(2, \mathbb{Z}_p)$, is
$\dim_{\mathbb{C}} V^{K_0} = [K : K_0]$? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (s : ℂ),
      IsUnitarySphericalParam s →
      IsIrreducibleRep (sphericalSeriesRep p s) →
      IsUnitarizableRep (sphericalSeriesRep p s) →
      IsAdmissibleSpherical (sphericalSeriesRep p s) →
      ∀ K₀ : Subgroup (SL2Qp p),
        IsModularSubgroup p K₀ →
        Module.finrank ℂ (fixedSubspace (sphericalSeriesRep p s) K₀) =
          K₀.relIndex (maxCompact p) := by
  sorry

end OMA.S_mo_321695
