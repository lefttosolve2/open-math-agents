import Mathlib

namespace OMA.S_mo_422841

/-- A block of a finite group algebra `k[G]` is a primitive central idempotent. -/
def IsBlock (k : Type) [Field k] (G : Type) [Group G] (b : MonoidAlgebra k G) : Prop :=
  b ≠ 0 ∧ b * b = b ∧ b ∈ Subalgebra.center k (MonoidAlgebra k G) ∧
    ∀ e ∈ Subalgebra.center k (MonoidAlgebra k G), e * e = e → e * b = e → e = 0 ∨ e = b

/-- The canonical algebra embedding `k[A] →ₐ[k] k[G]` for a subgroup `A ≤ G`. -/
noncomputable def iota (k : Type) [Field k] (G : Type) [Group G] (A : Subgroup G) :
    MonoidAlgebra k A →ₐ[k] MonoidAlgebra k G :=
  MonoidAlgebra.mapDomainAlgHom k k A.subtype

/-- The Brauer restriction map from `k[G]` to `k[C_G(P)]` projecting coefficients onto `C_G(P)`. -/
noncomputable def brauerHom (k : Type) [Field k] (G : Type) [Group G] (P : Subgroup G)
    (x : MonoidAlgebra k G) : MonoidAlgebra k (Subgroup.centralizer (P : Set G)) :=
  MonoidAlgebra.ofCoeff (Finsupp.comapDomain Subtype.val x.coeff Subtype.coe_injective.injOn)

/-- The Brauer restriction map from `k[C_G(A)]` to `k[C_G(B)]` when `A ≤ B`. -/
noncomputable def brauerSub (k : Type) [Field k] (G : Type) [Group G] (A B : Subgroup G) (hAB : A ≤ B)
    (x : MonoidAlgebra k (Subgroup.centralizer (A : Set G))) :
    MonoidAlgebra k (Subgroup.centralizer (B : Set G)) :=
  let inc : (Subgroup.centralizer (B : Set G)) → (Subgroup.centralizer (A : Set G)) :=
    fun y => ⟨y.1, Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hAB) y.2⟩
  have hinc : Function.Injective inc := fun _ _ h =>
    Subtype.ext (congrArg (fun (z : Subgroup.centralizer (A : Set G)) => (z : G)) h)
  MonoidAlgebra.ofCoeff (Finsupp.comapDomain inc x.coeff hinc.injOn)

/-- `(P, e)` is a `(G, b)`-Brauer pair. -/
def IsBrauerPair (p : ℕ) (k : Type) [Field k] (G : Type) [Group G]
    (b : MonoidAlgebra k G) (P : Subgroup G)
    (e : MonoidAlgebra k (Subgroup.centralizer (P : Set G))) : Prop :=
  IsPGroup p P ∧ IsBlock k (Subgroup.centralizer (P : Set G)) e ∧ brauerHom k G P b * e = e

/-- Normal inclusion of Brauer pairs `(A, e_A) ⊴ (B, e_B)`. -/
def NormalBrauerLE (k : Type) [Field k] (G : Type) [Group G] :
    Sigma (fun A : Subgroup G => MonoidAlgebra k (Subgroup.centralizer (A : Set G))) →
    Sigma (fun B : Subgroup G => MonoidAlgebra k (Subgroup.centralizer (B : Set G))) → Prop
  | ⟨A, e_A⟩, ⟨B, e_B⟩ =>
      ∃ hAB : A ≤ B,
        (∀ b ∈ B, ∀ a ∈ A, b * a * b⁻¹ ∈ A) ∧
        (∀ b ∈ B, MonoidAlgebra.single b 1 * iota k G _ e_A * MonoidAlgebra.single b⁻¹ 1 =
          iota k G _ e_A) ∧
        brauerSub k G A B hAB e_A * e_B = e_B

/-- Transitive-reflexive Brauer pair inclusion `(Q, e_Q) ≤ (P, e)`. -/
def BrauerLE (k : Type) [Field k] (G : Type) [Group G]
    (Q : Subgroup G) (e_Q : MonoidAlgebra k (Subgroup.centralizer (Q : Set G)))
    (P : Subgroup G) (e_P : MonoidAlgebra k (Subgroup.centralizer (P : Set G))) : Prop :=
  Relation.ReflTransGen (NormalBrauerLE k G) ⟨Q, e_Q⟩ ⟨P, e_P⟩

/-- `(P, e)` is maximal among `(G, b)`-Brauer pairs under Brauer inclusion. -/
def IsMaximalBrauerPair (p : ℕ) (k : Type) [Field k] (G : Type) [Group G]
    (b : MonoidAlgebra k G) (P : Subgroup G)
    (e : MonoidAlgebra k (Subgroup.centralizer (P : Set G))) : Prop :=
  IsBrauerPair p k G b P e ∧
    ∀ (P' : Subgroup G) (e' : MonoidAlgebra k (Subgroup.centralizer (P' : Set G))),
      IsBrauerPair p k G b P' e' → BrauerLE k G P e P' e' → P' = P

/-- `Q ≤ P` is fully `F`-normalized for the fusion system `F = F_{(P,e)}(G, b)`. -/
def IsFullyNormalized (p : ℕ) (k : Type) [Field k] (G : Type) [Group G]
    (b : MonoidAlgebra k G) (P : Subgroup G)
    (e : MonoidAlgebra k (Subgroup.centralizer (P : Set G)))
    (Q : Subgroup G) (e_Q : MonoidAlgebra k (Subgroup.centralizer (Q : Set G))) : Prop :=
  ∀ (Q' : Subgroup G) (_ : Q' ≤ P)
    (e' : MonoidAlgebra k (Subgroup.centralizer (Q' : Set G))),
    IsBrauerPair p k G b Q' e' →
    BrauerLE k G Q' e' P e →
    (∃ g : G,
      Subgroup.map (MulAut.conj g).toMonoidHom Q' = Q ∧
      MonoidAlgebra.single g 1 * iota k G _ e' * MonoidAlgebra.single g⁻¹ 1 =
        iota k G _ e_Q) →
    Nat.card ↥(P ⊓ Subgroup.normalizer (Q' : Set G)) ≤
      Nat.card ↥(P ⊓ Subgroup.normalizer (Q : Set G))

/-- The inertializer subgroup `H = N_G(Q, e_Q)` of elements in `N_G(Q)` stabilizing `e_Q`. -/
def inertializer (k : Type) [Field k] (G : Type) [Group G]
    (Q : Subgroup G) (e_Q : MonoidAlgebra k (Subgroup.centralizer (Q : Set G))) : Subgroup G where
  carrier := {g : G | g ∈ Subgroup.normalizer (Q : Set G) ∧
    MonoidAlgebra.single g 1 * iota k G _ e_Q * MonoidAlgebra.single g⁻¹ 1 = iota k G _ e_Q}
  one_mem' := ⟨Subgroup.one_mem _, by simp [← MonoidAlgebra.one_def]⟩
  mul_mem' := by
    rintro a b ⟨haN, haE⟩ ⟨hbN, hbE⟩
    refine ⟨Subgroup.mul_mem _ haN hbN, ?_⟩
    have h1 : MonoidAlgebra.single (a * b) (1 : k) =
        MonoidAlgebra.single a 1 * MonoidAlgebra.single b 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    have h2 : MonoidAlgebra.single (a * b)⁻¹ (1 : k) =
        MonoidAlgebra.single b⁻¹ 1 * MonoidAlgebra.single a⁻¹ 1 := by
      rw [mul_inv_rev, MonoidAlgebra.single_mul_single, one_mul]
    rw [h1, h2]
    calc
      MonoidAlgebra.single a 1 * MonoidAlgebra.single b 1 * iota k G _ e_Q *
            (MonoidAlgebra.single b⁻¹ 1 * MonoidAlgebra.single a⁻¹ 1)
          = MonoidAlgebra.single a 1 *
              (MonoidAlgebra.single b 1 * iota k G _ e_Q * MonoidAlgebra.single b⁻¹ 1) *
              MonoidAlgebra.single a⁻¹ 1 := by simp only [mul_assoc]
      _ = iota k G _ e_Q := by rw [hbE, haE]
  inv_mem' := by
    rintro a ⟨haN, haE⟩
    refine ⟨Subgroup.inv_mem _ haN, ?_⟩
    have hmul :
        MonoidAlgebra.single a⁻¹ 1 *
          (MonoidAlgebra.single a 1 * iota k G _ e_Q * MonoidAlgebra.single a⁻¹ 1) *
          MonoidAlgebra.single a 1 =
        MonoidAlgebra.single a⁻¹ 1 * iota k G _ e_Q * MonoidAlgebra.single a 1 := by rw [haE]
    have hL : MonoidAlgebra.single a⁻¹ (1 : k) * MonoidAlgebra.single a 1 = 1 := by
      rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul, MonoidAlgebra.one_def]
    have hR : MonoidAlgebra.single a⁻¹ (1 : k) * MonoidAlgebra.single a 1 = 1 := hL
    calc
      MonoidAlgebra.single a⁻¹ 1 * iota k G _ e_Q * MonoidAlgebra.single a⁻¹⁻¹ 1
          = MonoidAlgebra.single a⁻¹ 1 * iota k G _ e_Q * MonoidAlgebra.single a 1 := by
            rw [inv_inv]
      _ = MonoidAlgebra.single a⁻¹ 1 *
            (MonoidAlgebra.single a 1 * iota k G _ e_Q * MonoidAlgebra.single a⁻¹ 1) *
            MonoidAlgebra.single a 1 := hmul.symm
      _ = (MonoidAlgebra.single a⁻¹ 1 * MonoidAlgebra.single a 1) * iota k G _ e_Q *
            (MonoidAlgebra.single a⁻¹ 1 * MonoidAlgebra.single a 1) := by simp only [mul_assoc]
      _ = iota k G _ e_Q := by rw [hL, one_mul, mul_one]

/-- Canonical homomorphism embedding `C_G(Q ⊔ R)` into `C_H(R ∩ H)` when `e_Q` is central in `k[C_G(Q)]`. -/
def embedQR (k : Type) [Field k] (G : Type) [Group G]
    (Q : Subgroup G) (e_Q : MonoidAlgebra k (Subgroup.centralizer (Q : Set G)))
    (heQ_center : e_Q ∈ Subalgebra.center k (MonoidAlgebra k (Subgroup.centralizer (Q : Set G))))
    (R : Subgroup G) :
    Subgroup.centralizer ((Q ⊔ R : Subgroup G) : Set G) →*
      Subgroup.centralizer ((R.subgroupOf (inertializer k G Q e_Q) : Subgroup (inertializer k G Q e_Q)) :
        Set (inertializer k G Q e_Q)) where
  toFun x :=
    have hxQ : x.1 ∈ Subgroup.centralizer (Q : Set G) :=
      Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr le_sup_left) x.2
    have hxR : x.1 ∈ Subgroup.centralizer (R : Set G) :=
      Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr le_sup_right) x.2
    have hxH : x.1 ∈ inertializer k G Q e_Q := by
      refine ⟨Subgroup.centralizer_le_normalizer _ hxQ, ?_⟩
      have hc : Commute (MonoidAlgebra.single (⟨x.1, hxQ⟩ : Subgroup.centralizer (Q : Set G)) 1) e_Q :=
        Subalgebra.mem_center_iff.mp heQ_center _
      have hmap : Commute (iota k G _ (MonoidAlgebra.single ⟨x.1, hxQ⟩ (1 : k))) (iota k G _ e_Q) :=
        hc.map (iota k G _)
      have hsingle : iota k G _ (MonoidAlgebra.single (⟨x.1, hxQ⟩ : Subgroup.centralizer (Q : Set G)) (1 : k)) =
          MonoidAlgebra.single x.1 1 := by
        simp [iota]
      rw [hsingle] at hmap
      calc
        MonoidAlgebra.single x.1 1 * iota k G _ e_Q * MonoidAlgebra.single x.1⁻¹ 1
            = iota k G _ e_Q * MonoidAlgebra.single x.1 1 * MonoidAlgebra.single x.1⁻¹ 1 := by
              rw [hmap.eq]
        _ = iota k G _ e_Q := by
              rw [mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
                ← MonoidAlgebra.one_def, mul_one]
    ⟨⟨x.1, hxH⟩, fun r hr => by
      have hrG : r.1 ∈ R := hr
      have hcomm : r.1 * x.1 = x.1 * r.1 := Subgroup.mem_centralizer_iff.mp hxR r.1 hrG
      exact Subtype.ext hcomm⟩
  map_one' := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)

/-- For a prime `p`, an algebraically closed field `k` of characteristic `p`, a finite group `G`,
a block `b` of `k[G]`, a maximal `(G, b)`-Brauer pair `(P, e)`, a fully `F`-normalized subgroup `Q ≤ P`
with subpair `(Q, e_Q) ≤ (P, e)`, `H = N_G(Q, e_Q)`, and any `R ≤ N_P(Q)` contained in `H` with subpair
`(Q ⊔ R, e_QR) ≤ (P, e)`, is `e_QR` always central in `k[C_H(R)]`? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
      (G : Type) [Group G] [Fintype G]
      (b : MonoidAlgebra k G) (hb : IsBlock k G b)
      (P : Subgroup G) (e : MonoidAlgebra k (Subgroup.centralizer (P : Set G)))
      (hPe : IsMaximalBrauerPair p k G b P e)
      (Q : Subgroup G) (hQP : Q ≤ P)
      (e_Q : MonoidAlgebra k (Subgroup.centralizer (Q : Set G)))
      (hQ_pair : IsBrauerPair p k G b Q e_Q)
      (hQ_le : BrauerLE k G Q e_Q P e)
      (hQ_fn : IsFullyNormalized p k G b P e Q e_Q)
      (R : Subgroup G) (hRN : R ≤ P ⊓ Subgroup.normalizer (Q : Set G))
      (hRH : R ≤ inertializer k G Q e_Q)
      (e_QR : MonoidAlgebra k (Subgroup.centralizer ((Q ⊔ R : Subgroup G) : Set G)))
      (hQR_pair : IsBrauerPair p k G b (Q ⊔ R) e_QR)
      (hQR_le : BrauerLE k G (Q ⊔ R) e_QR P e),
      MonoidAlgebra.mapDomainAlgHom k k (embedQR k G Q e_Q hQ_pair.2.1.2.2.1 R) e_QR ∈
        Subalgebra.center k
          (MonoidAlgebra k
            (Subgroup.centralizer
              ((R.subgroupOf (inertializer k G Q e_Q) :
                Subgroup (inertializer k G Q e_Q)) : Set (inertializer k G Q e_Q)))) := by
  sorry

end OMA.S_mo_422841
