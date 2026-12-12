import OMAStatements.S_mo_480047
import Mathlib

/-!
A quotient covering map from a contractible space identifies the fundamental
group with the deck group up to opposite multiplication. A conjugacy-invariant
observable distinguishes outer classes, and cyclic centralizers exclude a
subgroup isomorphic to the integer plane.
-/

namespace OMA.R_mo_480047_R1

open OMA.S_mo_480047

private theorem infinite_outer_of_orbit {G : Type*} [Group G] (a : G) (I : G → ℕ)
    (hI : ∀ g x : G, I (g * x * g⁻¹) = I x) (σ : ℕ → MulAut G)
    (hσ : Function.Injective (fun n => I (σ n a))) : Infinite (OuterAutomorphismClasses G) := by
  let q : ℕ → OuterAutomorphismClasses G := fun n => QuotientGroup.mk (σ n)
  apply Infinite.of_injective q
  intro n m hnm
  change (σ n : OuterAutomorphismClasses G) = σ m at hnm
  obtain ⟨g, hg⟩ := (QuotientGroup.eq.mp hnm.symm)
  have hmul : σ n = σ m * MulAut.conj g := inv_mul_eq_iff_eq_mul.mp hg.symm
  have hconj : (σ m * MulAut.conj g) a = σ m g * σ m a * (σ m g)⁻¹ := by
    rw [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
  apply hσ
  calc
    I (σ n a) = I (σ m g * σ m a * (σ m g)⁻¹) := by rw [hmul, hconj]
    _ = I (σ m a) := hI (σ m g) (σ m a)

private theorem no_integer_plane {G : Type*} [Group G]
    (hC : ∀ g : G, g ≠ 1 → IsCyclic (Subgroup.centralizer ({g} : Set G))) :
    ¬ ∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f := by
  rintro ⟨f, hf⟩
  let u : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1, 0)
  have hu : u ≠ 1 := by
    intro h
    have hh := congrArg (fun x : Multiplicative (ℤ × ℤ) => (Multiplicative.toAdd x).1) h
    exact one_ne_zero hh
  have hfu : f u ≠ 1 := fun h => hu (hf (h.trans f.map_one.symm))
  have hmem (v : Multiplicative (ℤ × ℤ)) : f v ∈ Subgroup.centralizer ({f u} : Set G) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx, ← map_mul, ← map_mul, mul_comm u v]
  let f' := f.codRestrict (Subgroup.centralizer ({f u} : Set G)) hmem
  let _ := hC (f u) hfu
  have hc := isCyclic_of_injective f' (fun _ _ h => hf (congrArg Subtype.val h))
  exact not_isAddCyclic_prod_of_infinite_nontrivial ℤ ℤ (isCyclic_multiplicative_iff.mp hc)

/-- Find a closed manifold with a contractible quotient cover whose group has
cyclic centralizers of nonidentity elements and an automorphism orbit
measured injectively by a conjugacy-invariant observable. -/
def H1 : Prop :=
  ∃ (n : ℕ), 3 ≤ n ∧
    ∃ (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M) (_ : PathConnectedSpace M)
      (E : Type) (_ : TopologicalSpace E) (_ : ContractibleSpace E)
      (G : Type) (_ : Group G) (_ : MulAction G E) (p : E → M),
      IsQuotientCoveringMap p G ∧
      (∀ g : G, g ≠ 1 → IsCyclic (Subgroup.centralizer ({g} : Set G))) ∧
      ∃ (a : G) (I : G → ℕ) (σ : ℕ → MulAut G),
        (∀ g x : G, I (g * x * g⁻¹) = I x) ∧
        Function.Injective (fun n => I (σ n a))

/-- A covering with contractible total space has vanishing higher homotopy
at every point of a path-connected base. -/
def H2 : Prop :=
  ∀ (E M : Type) [TopologicalSpace E] [TopologicalSpace M]
    [ContractibleSpace E] [PathConnectedSpace M] (p : E → M), IsCoveringMap p →
    ∀ (x : M) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup.Pi k M x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_480047.main := by
  intro hmodel hπ
  obtain ⟨n, hn, M, t, _, _, _, _, _, E, _, _, G, _, _, p, hp, hC, a, I, σ, hI, hσ⟩ := hmodel
  obtain ⟨y⟩ : Nonempty E := inferInstance
  let x := p y
  let y' : p ⁻¹' {x} := ⟨y, rfl⟩
  let e : FundamentalGroup M x ≃* G := (hp.fundamentalGroupEquiv y').trans (MulEquiv.inv' G).symm
  refine ⟨n, hn, M, t, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    x, hπ E M p hp.isCoveringMap x, ?_, ?_⟩
  · let σ' : ℕ → MulAut (FundamentalGroup M x) := fun n => e.trans ((σ n).trans e.symm)
    have hI' (g z : FundamentalGroup M x) :
        (I ∘ e) (g * z * g⁻¹) = (I ∘ e) z := by
      simpa only [Function.comp_apply, map_mul, map_inv] using hI (e g) (e z)
    have hσ' : Function.Injective (fun n => (I ∘ e) (σ' n (e.symm a))) := by
      intro n m hnm
      apply hσ
      simpa [σ'] using hnm
    exact infinite_outer_of_orbit (e.symm a) (I ∘ e) hI' σ' hσ'
  · rintro ⟨f, hf⟩
    exact no_integer_plane hC ⟨e.toMonoidHom.comp f, e.injective.comp hf⟩

end OMA.R_mo_480047_R1
