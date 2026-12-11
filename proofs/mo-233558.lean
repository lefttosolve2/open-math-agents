import OMAStatements.S_mo_233558
import Mathlib

namespace OMA.P_mo_233558

open OMA.S_mo_233558

/-! ### Section 1: Elementary group commutator and conjugation identities -/

lemma grpComm_one_left {G : Type*} [Group G] (b : G) : grpComm (1 : G) b = 1 := by
  simp [grpComm]

lemma grpComm_one_right {G : Type*} [Group G] (a : G) : grpComm a (1 : G) = 1 := by
  simp [grpComm]

lemma grpComm_eq_one_iff_commute {G : Type*} [Group G] {a b : G} :
    grpComm a b = 1 ↔ Commute a b := by
  constructor
  · intro h
    have h1 : a * b * a⁻¹ = b := eq_of_mul_inv_eq_one h
    have h2 : a * b = b * a := by
      calc a * b = a * b * a⁻¹ * a := by simp [mul_assoc]
        _ = b * a := by rw [h1]
    exact h2
  · intro h
    dsimp [grpComm]
    rw [h.eq]
    simp [mul_assoc]

lemma grpComm_mul_left {G : Type*} [Group G] (a₁ a₂ b : G) :
    grpComm (a₁ * a₂) b = (a₁ * grpComm a₂ b * a₁⁻¹) * grpComm a₁ b := by
  simp [grpComm, mul_assoc]

lemma grpComm_mul_right {G : Type*} [Group G] (a b₁ b₂ : G) :
    grpComm a (b₁ * b₂) = grpComm a b₁ * (b₁ * grpComm a b₂ * b₁⁻¹) := by
  simp [grpComm, mul_assoc]

lemma conj_eq_grpComm_mul {G : Type*} [Group G] (a b : G) :
    a * b * a⁻¹ = grpComm a b * b := by
  simp [grpComm, mul_assoc]

lemma mul_swap_right {G : Type*} [Group G] (x y : G) :
    x * y = y * (grpComm y⁻¹ x * x) := by
  simp [grpComm, mul_assoc]

lemma conj_list_prod {G : Type*} [Group G] (a : G) (l : List G) :
    a * l.prod * a⁻¹ = (l.map (fun b => a * b * a⁻¹)).prod := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.prod_cons, List.map_cons]
    calc a * (b * bs.prod) * a⁻¹
        = (a * b * a⁻¹) * (a * bs.prod * a⁻¹) := by simp [mul_assoc]
      _ = (a * b * a⁻¹) * (bs.map (fun c => a * c * a⁻¹)).prod := by rw [ih]

/-! ### Section 2: Basic relations in `SteinbergGroup` and `AffineSteinbergGroup` -/

lemma presentedGroup_mk_rel_eq_one {α : Type*} {rels : Set (FreeGroup α)}
    {r : FreeGroup α} (hr : r ∈ rels) :
    PresentedGroup.mk rels r = 1 :=
  (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)

section BasicRelations

variable {ι M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  (P : RootPairing ι ℚ M N) (C : ChevalleyData P)

lemma steinbergGen_add (S : Type*) [CommRing S] (α : ι) (s₁ s₂ : S) :
    steinbergGen P C S α s₁ * steinbergGen P C S α s₂ = steinbergGen P C S α (s₁ + s₂) := by
  have hrel : FreeGroup.of (α, s₁) * FreeGroup.of (α, s₂) *
      (FreeGroup.of (α, s₁ + s₂))⁻¹ ∈ SteinbergRels P C S :=
    Or.inl ⟨α, s₁, s₂, rfl⟩
  have h1 := presentedGroup_mk_rel_eq_one hrel
  simp only [map_mul, map_inv] at h1
  exact eq_of_mul_inv_eq_one h1

lemma steinbergGen_zero (S : Type*) [CommRing S] (α : ι) :
    steinbergGen P C S α 0 = 1 := by
  have h := steinbergGen_add P C S α 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

lemma steinbergGen_comm (S : Type*) [CommRing S] {α β : ι}
    (hαβ : LinearIndependent ℚ ![P.root α, P.root β]) (s t : S) :
    grpComm (steinbergGen P C S α s) (steinbergGen P C S β t) =
      ((C.terms α β).map (fun x =>
        steinbergGen P C S x.2.2
          ((C.coeff α β x.1 x.2.1 : S) * s ^ x.1 * t ^ x.2.1))).prod := by
  have hrel : grpComm (FreeGroup.of (α, s)) (FreeGroup.of (β, t)) *
      ((C.terms α β).map (fun x =>
        FreeGroup.of (x.2.2,
          (C.coeff α β x.1 x.2.1 : S) * s ^ x.1 * t ^ x.2.1))).prod⁻¹ ∈
      SteinbergRels P C S :=
    Or.inr ⟨α, β, s, t, hαβ, rfl⟩
  have h1 := presentedGroup_mk_rel_eq_one hrel
  simp only [grpComm, map_mul, map_inv, map_list_prod, List.map_map] at h1
  exact eq_of_mul_inv_eq_one h1

lemma affineGen_add (R : Type*) [CommRing R] (α : ι) (m : ℤ) (a₁ a₂ : R) :
    affineGen P C R α m a₁ * affineGen P C R α m a₂ = affineGen P C R α m (a₁ + a₂) := by
  have hrel : FreeGroup.of ((α, m), a₁) * FreeGroup.of ((α, m), a₂) *
      (FreeGroup.of ((α, m), a₁ + a₂))⁻¹ ∈ AffineSteinbergRels P C R :=
    Or.inl ⟨α, m, a₁, a₂, rfl⟩
  have h1 := presentedGroup_mk_rel_eq_one hrel
  simp only [map_mul, map_inv] at h1
  exact eq_of_mul_inv_eq_one h1

lemma affineGen_zero (R : Type*) [CommRing R] (α : ι) (m : ℤ) :
    affineGen P C R α m 0 = 1 := by
  have h := affineGen_add P C R α m 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

lemma affineGen_comm_same (R : Type*) [CommRing R] (α : ι) (m n : ℤ) (a b : R) :
    Commute (affineGen P C R α m a) (affineGen P C R α n b) := by
  have hrel : grpComm (FreeGroup.of ((α, m), a)) (FreeGroup.of ((α, n), b)) ∈
      AffineSteinbergRels P C R :=
    Or.inr (Or.inl ⟨α, m, n, a, b, rfl⟩)
  have h1 := presentedGroup_mk_rel_eq_one hrel
  simp only [grpComm, map_mul, map_inv] at h1
  exact grpComm_eq_one_iff_commute.mp h1

lemma affineGen_comm_diff (R : Type*) [CommRing R] {α β : ι}
    (hαβ : LinearIndependent ℚ ![P.root α, P.root β]) (m n : ℤ) (a b : R) :
    grpComm (affineGen P C R α m a) (affineGen P C R β n b) =
      ((C.terms α β).map (fun x =>
        affineGen P C R x.2.2 ((x.1 : ℤ) * m + (x.2.1 : ℤ) * n)
          ((C.coeff α β x.1 x.2.1 : R) * a ^ x.1 * b ^ x.2.1))).prod := by
  have hrel : grpComm (FreeGroup.of ((α, m), a)) (FreeGroup.of ((β, n), b)) *
      ((C.terms α β).map (fun x =>
        FreeGroup.of ((x.2.2, (x.1 : ℤ) * m + (x.2.1 : ℤ) * n),
          (C.coeff α β x.1 x.2.1 : R) * a ^ x.1 * b ^ x.2.1))).prod⁻¹ ∈
      AffineSteinbergRels P C R :=
    Or.inr (Or.inr ⟨α, β, m, n, a, b, hαβ, rfl⟩)
  have h1 := presentedGroup_mk_rel_eq_one hrel
  simp only [grpComm, map_mul, map_inv, map_list_prod, List.map_map] at h1
  exact eq_of_mul_inv_eq_one h1

/-! ### Section 3: The forward homomorphism `phi : St(Φ̃, R) →* St(Φ, R[T; T⁻¹])` -/

noncomputable def phi (R : Type*) [CommRing R] :
    AffineSteinbergGroup P C R →* SteinbergGroup P C (LaurentPolynomial R) :=
  PresentedGroup.toGroup
    (f := fun p => steinbergGen P C (LaurentPolynomial R) p.1.1
      (LaurentPolynomial.C p.2 * LaurentPolynomial.T p.1.2))
    (by
      intro r hr
      rcases hr with ⟨α, m, a₁, a₂, rfl⟩ | ⟨α, m, n, a, b, rfl⟩ | ⟨α, β, m, n, a, b, hαβ, rfl⟩
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        rw [steinbergGen_add, ← add_mul, ← map_add, mul_inv_cancel]
      · simp only [grpComm, map_mul, map_inv, FreeGroup.lift_apply_of]
        apply grpComm_eq_one_iff_commute.mpr
        show steinbergGen P C (LaurentPolynomial R) α _ *
            steinbergGen P C (LaurentPolynomial R) α _ =
          steinbergGen P C (LaurentPolynomial R) α _ *
            steinbergGen P C (LaurentPolynomial R) α _
        rw [steinbergGen_add, steinbergGen_add, add_comm]
      · simp only [grpComm, map_mul, map_inv, map_list_prod, List.map_map, Function.comp_def,
          FreeGroup.lift_apply_of]
        have hst := steinbergGen_comm P C (LaurentPolynomial R) hαβ
          (LaurentPolynomial.C a * LaurentPolynomial.T m)
          (LaurentPolynomial.C b * LaurentPolynomial.T n)
        dsimp [grpComm] at hst
        rw [hst]
        have hmap :
            (C.terms α β).map (fun x =>
              steinbergGen P C (LaurentPolynomial R) x.2.2
                ((C.coeff α β x.1 x.2.1 : LaurentPolynomial R) *
                  (LaurentPolynomial.C a * LaurentPolynomial.T m) ^ x.1 *
                  (LaurentPolynomial.C b * LaurentPolynomial.T n) ^ x.2.1)) =
            (C.terms α β).map (fun x =>
              steinbergGen P C (LaurentPolynomial R) x.2.2
                (LaurentPolynomial.C ((C.coeff α β x.1 x.2.1 : R) * a ^ x.1 * b ^ x.2.1) *
                  LaurentPolynomial.T ((x.1 : ℤ) * m + (x.2.1 : ℤ) * n))) := by
          refine List.map_congr_left fun x _ => ?_
          congr 1
          simp only [map_mul, map_pow, map_intCast, mul_pow,
            LaurentPolynomial.T_pow, LaurentPolynomial.T_add]
          ring
        simp only [map_mul] at hmap
        rw [hmap, mul_inv_cancel])

lemma phi_affineGen (R : Type*) [CommRing R] (α : ι) (m : ℤ) (a : R) :
    phi P C R (affineGen P C R α m a) =
      steinbergGen P C (LaurentPolynomial R) α
        (LaurentPolynomial.C a * LaurentPolynomial.T m) :=
  PresentedGroup.toGroup.of _

/-! ### Section 4: Additive root subgroups `psiRoot` in `St(Φ̃, R)` -/

lemma noncommProd_subset_eq {α β : Type*} [DecidableEq α] [Monoid β]
    {s t : Finset α} (hst : s ⊆ t) (f : α → β)
    (hcomm : (t : Set α).Pairwise (Function.onFun Commute f))
    (hzero : ∀ x ∈ t, x ∉ s → f x = 1) :
    s.noncommProd f (hcomm.mono (Finset.coe_subset.mpr hst)) = t.noncommProd f hcomm := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  have hdisj : Disjoint s (t \ s) := Finset.disjoint_sdiff
  have hcomm' : ((s ∪ (t \ s) : Finset α) : Set α).Pairwise (Function.onFun Commute f) := by
    rw [hunion]; exact hcomm
  have h1 := Finset.noncommProd_union_of_disjoint hdisj f hcomm'
  have h2 : (t \ s).noncommProd f (hcomm'.mono (Finset.coe_subset.mpr Finset.subset_union_right)) =
      1 := by
    rw [Finset.noncommProd_eq_pow_card _ _ _ 1]
    · exact one_pow _
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      exact hzero x hx.1 hx.2
  rw [h2, mul_one] at h1
  have h3 : (s ∪ (t \ s)).noncommProd f hcomm' = t.noncommProd f hcomm :=
    Finset.noncommProd_congr hunion (fun _ _ => rfl) hcomm'
  exact h1.symm.trans h3

lemma noncommProd_mul_distrib_of_comm {α β : Type*} [DecidableEq α] [Monoid β]
    (s : Finset α) (f g : α → β)
    (hfg : ∀ x ∈ s, ∀ y ∈ s, Commute (f x) (g y))
    (hf : (s : Set α).Pairwise (Function.onFun Commute f))
    (hg : (s : Set α).Pairwise (Function.onFun Commute g))
    (hprod : (s : Set α).Pairwise (Function.onFun Commute fun x => f x * g x)) :
    s.noncommProd (fun x => f x * g x) hprod =
      s.noncommProd f hf * s.noncommProd g hg := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    let hf' : (s : Set α).Pairwise (Function.onFun Commute f) :=
      hf.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    let hg' : (s : Set α).Pairwise (Function.onFun Commute g) :=
      hg.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    let hprod' : (s : Set α).Pairwise (Function.onFun Commute fun x => f x * g x) :=
      hprod.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    rw [ih (fun x hx y hy => hfg x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      hf' hg' hprod']
    have hcomm_ga : Commute (g a) (s.noncommProd f hf') :=
      Finset.noncommProd_commute _ _ _ _ fun x hx =>
        (hfg x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s)).symm
    calc f a * g a * (s.noncommProd f hf' * s.noncommProd g hg')
        = f a * (g a * s.noncommProd f hf') * s.noncommProd g hg' := by simp [mul_assoc]
      _ = f a * (s.noncommProd f hf' * g a) * s.noncommProd g hg' := by rw [hcomm_ga.eq]
      _ = f a * s.noncommProd f hf' * (g a * s.noncommProd g hg') := by simp [mul_assoc]

noncomputable def psiRoot (R : Type*) [CommRing R] (α : ι) (f : LaurentPolynomial R) :
    AffineSteinbergGroup P C R :=
  f.coeff.support.noncommProd (fun m => affineGen P C R α m (f.coeff m))
    (fun m _ n _ _ => affineGen_comm_same P C R α m n (f.coeff m) (f.coeff n))

lemma psiRoot_zero (R : Type*) [CommRing R] (α : ι) :
    psiRoot P C R α 0 = 1 := by
  simp [psiRoot]

lemma psiRoot_add (R : Type*) [CommRing R] (α : ι) (f g : LaurentPolynomial R) :
    psiRoot P C R α (f + g) = psiRoot P C R α f * psiRoot P C R α g := by
  classical
  let s := f.coeff.support ∪ g.coeff.support
  have hsub_fg : (f + g).coeff.support ⊆ s := Finsupp.support_add
  have hf_eq : psiRoot P C R α f =
      s.noncommProd (fun m => affineGen P C R α m (f.coeff m))
        (fun m _ n _ _ => affineGen_comm_same P C R α m n _ _) :=
    noncommProd_subset_eq Finset.subset_union_left _ _ fun m _ hm => by
      have h0 : f.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
      rw [h0, affineGen_zero]
  have hg_eq : psiRoot P C R α g =
      s.noncommProd (fun m => affineGen P C R α m (g.coeff m))
        (fun m _ n _ _ => affineGen_comm_same P C R α m n _ _) :=
    noncommProd_subset_eq Finset.subset_union_right _ _ fun m _ hm => by
      have h0 : g.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
      rw [h0, affineGen_zero]
  have hfg_eq : psiRoot P C R α (f + g) =
      s.noncommProd (fun m => affineGen P C R α m ((f + g).coeff m))
        (fun m _ n _ _ => affineGen_comm_same P C R α m n _ _) :=
    noncommProd_subset_eq hsub_fg _ _ fun m _ hm => by
      have h0 : (f + g).coeff m = 0 := Finsupp.notMem_support_iff.mp hm
      rw [h0, affineGen_zero]
  rw [hfg_eq, hf_eq, hg_eq]
  have hcongr :
      s.noncommProd (fun m => affineGen P C R α m ((f + g).coeff m))
        (fun m _ n _ _ => affineGen_comm_same P C R α m n _ _) =
      s.noncommProd
        (fun m => affineGen P C R α m (f.coeff m) * affineGen P C R α m (g.coeff m))
        (fun m _ n _ _ => by
          dsimp only [Function.onFun]
          rw [affineGen_add, affineGen_add]
          exact affineGen_comm_same P C R α m n _ _) :=
    Finset.noncommProd_congr rfl (fun m _ => by
      change affineGen P C R α m (f.coeff m + g.coeff m) = _
      rw [← affineGen_add]) _
  rw [hcongr]
  exact noncommProd_mul_distrib_of_comm s _ _
    (fun x _ y _ => affineGen_comm_same P C R α x y _ _) _ _ _

lemma psiRoot_C_mul_T (R : Type*) [CommRing R] (α : ι) (m : ℤ) (a : R) :
    psiRoot P C R α (LaurentPolynomial.C a * LaurentPolynomial.T m) =
      affineGen P C R α m a := by
  classical
  by_cases ha : a = 0
  · subst ha
    simp [psiRoot, affineGen_zero]
  · unfold psiRoot
    have hsupp : (LaurentPolynomial.C a * LaurentPolynomial.T m).coeff.support = {m} :=
      LaurentPolynomial.support_coeff_C_mul_T_of_ne_zero ha m
    have hcongr :
        (LaurentPolynomial.C a * LaurentPolynomial.T m).coeff.support.noncommProd
          (fun k => affineGen P C R α k
            ((LaurentPolynomial.C a * LaurentPolynomial.T m).coeff k))
          (fun k _ n _ _ => affineGen_comm_same P C R α k n _ _) =
        ({m} : Finset ℤ).noncommProd
          (fun k => affineGen P C R α k
            ((LaurentPolynomial.C a * LaurentPolynomial.T m).coeff k))
          (by norm_cast; exact Set.pairwise_singleton _ _) :=
      Finset.noncommProd_congr hsupp (fun _ _ => rfl) _
    rw [hcongr, Finset.noncommProd_singleton, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

noncomputable def psiRootHom (R : Type*) [CommRing R] (α : ι) :
    Multiplicative (LaurentPolynomial R) →* AffineSteinbergGroup P C R where
  toFun s := psiRoot P C R α (Multiplicative.toAdd s)
  map_one' := psiRoot_zero P C R α
  map_mul' s t := psiRoot_add P C R α (Multiplicative.toAdd s) (Multiplicative.toAdd t)

lemma psiRootHom_ofAdd (R : Type*) [CommRing R] (α : ι) (f : LaurentPolynomial R) :
    psiRootHom P C R α (Multiplicative.ofAdd f) = psiRoot P C R α f :=
  rfl

lemma phi_psiRoot (R : Type*) [CommRing R] (α : ι) (f : LaurentPolynomial R) :
    phi P C R (psiRoot P C R α f) = steinbergGen P C (LaurentPolynomial R) α f := by
  refine LaurentPolynomial.induction_on' f ?_ ?_
  · intro p q hp hq
    rw [psiRoot_add, map_mul, hp, hq, steinbergGen_add]
  · intro m a
    rw [psiRoot_C_mul_T, phi_affineGen]

end BasicRelations

/-! ### Section 5: Rank-2 positive root cones and height function -/

section ConeGeometry

variable {ι M N : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)

def InCone (α β γ : ι) : Prop :=
  ∃ a b : ℕ, 0 < a + b ∧ P.root γ = a • P.root α + b • P.root β

def InStrictCone (α β γ : ι) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ P.root γ = a • P.root α + b • P.root β

lemma inCone_of_inStrictCone {α β γ : ι} (h : InStrictCone P α β γ) : InCone P α β γ := by
  rcases h with ⟨a, b, ha, _, hroot⟩
  exact ⟨a, b, by omega, hroot⟩

lemma inCone_left (α β : ι) : InCone P α β α :=
  ⟨1, 0, by omega, by simp⟩

lemma inCone_right (α β : ι) : InCone P α β β :=
  ⟨0, 1, by omega, by simp⟩

lemma cone_coeffs_unique {α β : ι} (hαβ : LinearIndependent ℚ ![P.root α, P.root β])
    {a₁ b₁ a₂ b₂ : ℕ}
    (h : a₁ • P.root α + b₁ • P.root β = a₂ • P.root α + b₂ • P.root β) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsub : ((a₁ : ℚ) - (a₂ : ℚ)) • P.root α + ((b₁ : ℚ) - (b₂ : ℚ)) • P.root β = 0 := by
    have h1 : (a₁ : ℚ) • P.root α + (b₁ : ℚ) • P.root β =
        (a₂ : ℚ) • P.root α + (b₂ : ℚ) • P.root β := by
      simpa [Nat.cast_smul_eq_nsmul] using h
    rw [sub_smul, sub_smul]
    abel_nf
    have h2 : (a₁ : ℚ) • P.root α + (b₁ : ℚ) • P.root β -
        ((a₂ : ℚ) • P.root α + (b₂ : ℚ) • P.root β) = 0 := sub_eq_zero.mpr h1
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h2
  have ⟨ha, hb⟩ := LinearIndependent.pair_iff.mp hαβ ((a₁ : ℚ) - a₂) ((b₁ : ℚ) - b₂) hsub
  exact ⟨Nat.cast_injective (sub_eq_zero.mp ha), Nat.cast_injective (sub_eq_zero.mp hb)⟩

open Classical in
noncomputable def ht (α β γ : ι) : ℕ :=
  if h : InCone P α β γ then h.choose + h.choose_spec.choose else 0

lemma ht_eq {α β γ : ι} (hαβ : LinearIndependent ℚ ![P.root α, P.root β])
    {a b : ℕ} (hab : 0 < a + b) (hroot : P.root γ = a • P.root α + b • P.root β) :
    ht P α β γ = a + b := by
  have h : InCone P α β γ := ⟨a, b, hab, hroot⟩
  dsimp [ht]
  rw [dif_pos h]
  have hspec := h.choose_spec.choose_spec.2
  have ⟨ha, hb⟩ := cone_coeffs_unique P hαβ (hspec.symm.trans hroot)
  exact congrArg₂ (· + ·) ha hb

lemma ht_left {α β : ι} (hαβ : LinearIndependent ℚ ![P.root α, P.root β]) :
    ht P α β α = 1 :=
  ht_eq P hαβ (a := 1) (b := 0) (by omega) (by simp)

lemma ht_right {α β : ι} (hαβ : LinearIndependent ℚ ![P.root α, P.root β]) :
    ht P α β β = 1 :=
  ht_eq P hαβ (a := 0) (b := 1) (by omega) (by simp)

lemma ht_pos_of_inCone {α β γ : ι} (hαβ : LinearIndependent ℚ ![P.root α, P.root β])
    (h : InCone P α β γ) : 1 ≤ ht P α β γ := by
  rcases h with ⟨a, b, hab, hroot⟩
  rw [ht_eq P hαβ hab hroot]
  omega

lemma ht_ge_two_of_inStrictCone {α β γ : ι} (hαβ : LinearIndependent ℚ ![P.root α, P.root β])
    (h : InStrictCone P α β γ) : 2 ≤ ht P α β γ := by
  rcases h with ⟨a, b, ha, hb, hroot⟩
  rw [ht_eq P hαβ (by omega) hroot]
  omega

lemma inStrictCone_of_inCone_ht_ge_two [P.IsReduced] {α β γ : ι}
    (hαβ : LinearIndependent ℚ ![P.root α, P.root β])
    (hcone : InCone P α β γ) (hge : 2 ≤ ht P α β γ) :
    InStrictCone P α β γ := by
  have : IsAddTorsionFree M := IsAddTorsionFree.of_module_rat M
  rcases hcone with ⟨a, b, hab, hroot⟩
  have hht := ht_eq P hαβ hab hroot
  have ha : 0 < a := by
    by_contra ha0
    have ha_eq : a = 0 := by omega
    subst ha_eq
    have hb2 : 2 ≤ b := by omega
    have : b.AtLeastTwo := ⟨hb2⟩
    have hmem : b • P.root β ∈ Set.range P.root := ⟨γ, by simpa using hroot⟩
    exact P.nsmul_notMem_range_root hmem
  have hb : 0 < b := by
    by_contra hb0
    have hb_eq : b = 0 := by omega
    subst hb_eq
    have ha2 : 2 ≤ a := by omega
    have : a.AtLeastTwo := ⟨ha2⟩
    have hmem : a • P.root α ∈ Set.range P.root := ⟨γ, by simpa using hroot⟩
    exact P.nsmul_notMem_range_root hmem
  exact ⟨a, b, ha, hb, hroot⟩

lemma linearIndependent_of_inCone_ne [P.IsReduced] {α β γ δ : ι}
    (hαβ : LinearIndependent ℚ ![P.root α, P.root β])
    (hγ : InCone P α β γ) (hδ : InCone P α β δ) (hne : γ ≠ δ) :
    LinearIndependent ℚ ![P.root γ, P.root δ] := by
  refine RootPairing.IsReduced.linearIndependent P hne ?_
  intro hneg
  rcases hγ with ⟨a₁, b₁, h1, hr1⟩
  rcases hδ with ⟨a₂, b₂, h2, hr2⟩
  have hsum : (a₁ + a₂) • P.root α + (b₁ + b₂) • P.root β = 0 := by
    calc (a₁ + a₂) • P.root α + (b₁ + b₂) • P.root β
        = (a₁ • P.root α + b₁ • P.root β) + (a₂ • P.root α + b₂ • P.root β) := by
          rw [add_nsmul, add_nsmul]; abel
      _ = P.root γ + P.root δ := by rw [← hr1, ← hr2]
      _ = 0 := by rw [hneg, neg_add_cancel]
  have ⟨ha, hb⟩ := cone_coeffs_unique P hαβ (a₁ := a₁ + a₂) (b₁ := b₁ + b₂) (a₂ := 0) (b₂ := 0)
    (by simpa using hsum)
  omega

lemma inStrictCone_of_mem_terms [P.IsReduced] (C : ChevalleyData P) {α β γ δ : ι}
    (hαβ : LinearIndependent ℚ ![P.root α, P.root β])
    (hγ : InCone P α β γ) (hδ : InCone P α β δ) (hne : γ ≠ δ)
    {t : ℕ × ℕ × ι} (ht_mem : t ∈ C.terms γ δ) :
    InStrictCone P α β t.2.2 ∧
      ht P α β t.2.2 = t.1 * ht P α β γ + t.2.1 * ht P α β δ := by
  have hγδ := linearIndependent_of_inCone_ne P hαβ hγ hδ hne
  have ⟨hi, hj, hroot⟩ := C.mem_terms hγδ t ht_mem
  rcases hγ with ⟨a₁, b₁, h1, hr1⟩
  rcases hδ with ⟨a₂, b₂, h2, hr2⟩
  have hr_eta : P.root t.2.2 =
      (t.1 * a₁ + t.2.1 * a₂) • P.root α + (t.1 * b₁ + t.2.1 * b₂) • P.root β := by
    rw [hroot, hr1, hr2, smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
    rw [add_nsmul, add_nsmul]
    abel
  have hht_γ := ht_eq P hαβ h1 hr1
  have hht_δ := ht_eq P hαβ h2 hr2
  have hpos : 0 < (t.1 * a₁ + t.2.1 * a₂) + (t.1 * b₁ + t.2.1 * b₂) := by nlinarith
  have hht_eta : ht P α β t.2.2 = (t.1 * a₁ + t.2.1 * a₂) + (t.1 * b₁ + t.2.1 * b₂) :=
    ht_eq P hαβ hpos hr_eta
  have hht_eq : ht P α β t.2.2 = t.1 * ht P α β γ + t.2.1 * ht P α β δ := by
    rw [hht_eta, hht_γ, hht_δ]; ring
  have hge2 : 2 ≤ ht P α β t.2.2 := by
    rw [hht_eq]
    have h1' : 1 ≤ ht P α β γ := ht_pos_of_inCone P hαβ ⟨a₁, b₁, h1, hr1⟩
    have h2' : 1 ≤ ht P α β δ := ht_pos_of_inCone P hαβ ⟨a₂, b₂, h2, hr2⟩
    nlinarith
  exact ⟨inStrictCone_of_inCone_ht_ge_two P hαβ ⟨_, _, hpos, hr_eta⟩ hge2, hht_eq⟩

open Classical in
noncomputable def strictConeFinset [Finite ι] (α β : ι) : Finset ι :=
  let _ : Fintype ι := Fintype.ofFinite ι
  Finset.univ.filter (fun γ => InStrictCone P α β γ)

lemma mem_strictConeFinset [Finite ι] (α β γ : ι) :
    γ ∈ strictConeFinset P α β ↔ InStrictCone P α β γ := by
  classical
  simp [strictConeFinset]

lemma strictConeFinset_card_lt [Finite ι] [P.IsReduced] {α β γ δ : ι}
    (hαβ : LinearIndependent ℚ ![P.root α, P.root β])
    (hγ : InCone P α β γ) (hδ : InCone P α β δ)
    (h3 : 3 ≤ ht P α β γ + ht P α β δ) :
    (strictConeFinset P γ δ).card < (strictConeFinset P α β).card := by
  have hsub : strictConeFinset P γ δ ⊆ strictConeFinset P α β := by
    intro η hη
    rw [mem_strictConeFinset] at hη ⊢
    rcases hη with ⟨i, j, hi, hj, hroot⟩
    rcases hγ with ⟨a₁, b₁, h1, hr1⟩
    rcases hδ with ⟨a₂, b₂, h2, hr2⟩
    have hr_eta : P.root η =
        (i * a₁ + j * a₂) • P.root α + (i * b₁ + j * b₂) • P.root β := by
      rw [hroot, hr1, hr2, smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
      rw [add_nsmul, add_nsmul]
      abel
    have hpos : 0 < (i * a₁ + j * a₂) + (i * b₁ + j * b₂) := by nlinarith
    have hht : ht P α β η = i * ht P α β γ + j * ht P α β δ := by
      rw [ht_eq P hαβ hpos hr_eta, ht_eq P hαβ h1 hr1, ht_eq P hαβ h2 hr2]; ring
    have hge2 : 2 ≤ ht P α β η := by nlinarith
    exact inStrictCone_of_inCone_ht_ge_two P hαβ ⟨_, _, hpos, hr_eta⟩ hge2
  have hne_cone : (strictConeFinset P α β).Nonempty := by
    by_cases hγ2 : 2 ≤ ht P α β γ
    · exact ⟨γ, (mem_strictConeFinset P α β γ).mpr
        (inStrictCone_of_inCone_ht_ge_two P hαβ hγ hγ2)⟩
    · have hδ2 : 2 ≤ ht P α β δ := by omega
      exact ⟨δ, (mem_strictConeFinset P α β δ).mpr
        (inStrictCone_of_inCone_ht_ge_two P hαβ hδ hδ2)⟩
  obtain ⟨η₀, hη₀_mem, hη₀_min⟩ := Finset.exists_min_image (strictConeFinset P α β)
    (ht P α β) hne_cone
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
  intro heq
  have hη₀_in : η₀ ∈ strictConeFinset P γ δ := heq ▸ hη₀_mem
  rw [mem_strictConeFinset] at hη₀_in
  rcases hη₀_in with ⟨i, j, hi, hj, hroot⟩
  rcases hγ with ⟨a₁, b₁, h1, hr1⟩
  rcases hδ with ⟨a₂, b₂, h2, hr2⟩
  have hr_eta : P.root η₀ =
      (i * a₁ + j * a₂) • P.root α + (i * b₁ + j * b₂) • P.root β := by
    rw [hroot, hr1, hr2, smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
    rw [add_nsmul, add_nsmul]
    abel
  have hpos : 0 < (i * a₁ + j * a₂) + (i * b₁ + j * b₂) := by nlinarith
  have hht_eq : ht P α β η₀ = i * ht P α β γ + j * ht P α β δ := by
    rw [ht_eq P hαβ hpos hr_eta, ht_eq P hαβ h1 hr1, ht_eq P hαβ h2 hr2]; ring
  have hγ_pos : 1 ≤ ht P α β γ := ht_pos_of_inCone P hαβ ⟨a₁, b₁, h1, hr1⟩
  have hδ_pos : 1 ≤ ht P α β δ := ht_pos_of_inCone P hαβ ⟨a₂, b₂, h2, hr2⟩
  by_cases hγ2 : 2 ≤ ht P α β γ
  · have hγ_in : γ ∈ strictConeFinset P α β :=
      (mem_strictConeFinset P α β γ).mpr
        (inStrictCone_of_inCone_ht_ge_two P hαβ ⟨a₁, b₁, h1, hr1⟩ hγ2)
    have hle : ht P α β η₀ ≤ ht P α β γ := hη₀_min γ hγ_in
    nlinarith
  · have hδ2 : 2 ≤ ht P α β δ := by omega
    have hδ_in : δ ∈ strictConeFinset P α β :=
      (mem_strictConeFinset P α β δ).mpr
        (inStrictCone_of_inCone_ht_ge_two P hαβ ⟨a₂, b₂, h2, hr2⟩ hδ2)
    have hle : ht P α β η₀ ≤ ht P α β δ := hη₀_min δ hδ_in
    nlinarith

end ConeGeometry

/-! ### Section 6: Symbolic normal-form collection in rank-2 unipotent cones -/

section SymbolicCollection

abbrev S3 := MvPolynomial (Fin 3) ℤ
abbrev Word (ι : Type) := List (ι × S3)

noncomputable def evalWord {ι G S : Type} [Group G] [CommRing S]
    (e : ι → Multiplicative S →* G) (ev : S3 →+* S) (w : Word ι) : G :=
  (w.map (fun p => e p.1 (Multiplicative.ofAdd (ev p.2)))).prod

lemma evalWord_nil {ι G S : Type} [Group G] [CommRing S]
    (e : ι → Multiplicative S →* G) (ev : S3 →+* S) :
    evalWord e ev [] = 1 := rfl

lemma evalWord_cons {ι G S : Type} [Group G] [CommRing S]
    (e : ι → Multiplicative S →* G) (ev : S3 →+* S) (p : ι × S3) (w : Word ι) :
    evalWord e ev (p :: w) = e p.1 (Multiplicative.ofAdd (ev p.2)) * evalWord e ev w := rfl

lemma evalWord_append {ι G S : Type} [Group G] [CommRing S]
    (e : ι → Multiplicative S →* G) (ev : S3 →+* S) (w₁ w₂ : Word ι) :
    evalWord e ev (w₁ ++ w₂) = evalWord e ev w₁ * evalWord e ev w₂ := by
  simp [evalWord]

variable {ι M N : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
  (C : ChevalleyData P)

noncomputable def chevalleyWord (γ δ : ι) (p q : S3) : Word ι :=
  (C.terms γ δ).map (fun x =>
    (x.2.2, (C.coeff γ δ x.1 x.2.1 : S3) * p ^ x.1 * q ^ x.2.1))

lemma evalWord_chevalleyWord {G S : Type} [Group G] [CommRing S]
    (e : ι → Multiplicative S →* G) (ev : S3 →+* S) (γ δ : ι) (p q : S3) :
    evalWord e ev (chevalleyWord P C γ δ p q) =
      ((C.terms γ δ).map (fun x =>
        e x.2.2 (Multiplicative.ofAdd
          ((C.coeff γ δ x.1 x.2.1 : S) * (ev p) ^ x.1 * (ev q) ^ x.2.1)))).prod := by
  simp [evalWord, chevalleyWord, List.map_map, Function.comp_def, map_mul, map_pow, map_intCast]

def HigherComm (α β : ι) {G S : Type} [Group G] [CommRing S]
    (e : ι → Multiplicative S →* G) : Prop :=
  ∀ γ δ : ι, InCone P α β γ → InCone P α β δ → γ ≠ δ →
    3 ≤ ht P α β γ + ht P α β δ →
    ∀ s t : S,
      grpComm (e γ (Multiplicative.ofAdd s)) (e δ (Multiplicative.ofAdd t)) =
        ((C.terms γ δ).map (fun x =>
          e x.2.2 (Multiplicative.ofAdd
            ((C.coeff γ δ x.1 x.2.1 : S) * s ^ x.1 * t ^ x.2.1)))).prod

noncomputable def conjWord (γ₀ : ι) (p : S3) (w : Word ι) : Word ι :=
  w.flatMap (fun q => chevalleyWord P C γ₀ q.1 p q.2 ++ [q])

lemma conjWord_mem_strictCone [P.IsReduced] {α β γ₀ : ι}
    (hαβ : LinearIndependent ℚ ![P.root α, P.root β])
    (hγ₀ : InCone P α β γ₀) (hht₀ : ht P α β γ₀ = 1) (p : S3) (w : Word ι)
    (hw : ∀ q ∈ w, InStrictCone P α β q.1) :
    ∀ q ∈ conjWord P C γ₀ p w, InStrictCone P α β q.1 := by
  intro q hq
  rw [conjWord, List.mem_flatMap] at hq
  rcases hq with ⟨r, hr, hqr⟩
  rw [List.mem_append] at hqr
  rcases hqr with hqr | hqr
  · rw [chevalleyWord, List.mem_map] at hqr
    rcases hqr with ⟨x, hx, rfl⟩
    have hr_cone := inCone_of_inStrictCone P (hw r hr)
    have hne : γ₀ ≠ r.1 := by
      intro heq
      have hge := ht_ge_two_of_inStrictCone P hαβ (hw r hr)
      rw [← heq, hht₀] at hge
      omega
    exact (inStrictCone_of_mem_terms P C hαβ hγ₀ hr_cone hne hx).1
  · rw [List.mem_singleton] at hqr
    rw [hqr]
    exact hw r hr

lemma evalWord_conjWord {α β γ₀ : ι}
    (hαβ : LinearIndependent ℚ ![P.root α, P.root β])
    (hγ₀ : InCone P α β γ₀) (hht₀ : ht P α β γ₀ = 1) (p : S3) (w : Word ι)
    (hw : ∀ q ∈ w, InStrictCone P α β q.1)
    {G S : Type} [Group G] [CommRing S]
    (e : ι → Multiplicative S →* G) (ev : S3 →+* S)
    (hHC : HigherComm P C α β e) :
    evalWord e ev (conjWord P C γ₀ p w) =
      e γ₀ (Multiplicative.ofAdd (ev p)) * evalWord e ev w *
        (e γ₀ (Multiplicative.ofAdd (ev p)))⁻¹ := by
  induction w with
  | nil => simp [conjWord, evalWord]
  | cons r rs ih =>
    have hr_sc : InStrictCone P α β r.1 := hw r (List.mem_cons_self)
    have hrs_sc : ∀ q ∈ rs, InStrictCone P α β q.1 :=
      fun q hq => hw q (List.mem_cons_of_mem r hq)
    have hne : γ₀ ≠ r.1 := by
      intro heq
      have hge := ht_ge_two_of_inStrictCone P hαβ hr_sc
      rw [← heq, hht₀] at hge
      omega
    have hsum3 : 3 ≤ ht P α β γ₀ + ht P α β r.1 := by
      have hge := ht_ge_two_of_inStrictCone P hαβ hr_sc
      omega
    have hstep : conjWord P C γ₀ p (r :: rs) =
        chevalleyWord P C γ₀ r.1 p r.2 ++ [r] ++ conjWord P C γ₀ p rs := by
      simp [conjWord, List.flatMap_cons]
    rw [hstep, evalWord_append, evalWord_append, evalWord_cons, evalWord_cons, evalWord_nil,
      mul_one, evalWord_chevalleyWord,
      ← hHC γ₀ r.1 hγ₀ (inCone_of_inStrictCone P hr_sc) hne hsum3 (ev p) (ev r.2),
      ← conj_eq_grpComm_mul, ih hrs_sc]
    simp [mul_assoc]

def UpwardClosed (α β : ι) (K : Finset ι) : Prop :=
  (∀ γ ∈ K, InStrictCone P α β γ) ∧
    ∀ γ δ : ι, γ ∈ K → InStrictCone P α β δ → ht P α β γ < ht P α β δ → δ ∈ K

lemma upwardClosed_strictConeFinset [Finite ι] (α β : ι) :
    UpwardClosed P α β (strictConeFinset P α β) := by
  refine ⟨fun γ hγ => (mem_strictConeFinset P α β γ).mp hγ,
    fun _ δ _ hδ _ => (mem_strictConeFinset P α β δ).mpr hδ⟩

open Classical in
lemma upwardClosed_erase_min {α β : ι} {K : Finset ι} (hK : UpwardClosed P α β K)
    {γ₀ : ι} (hmin : ∀ δ ∈ K, ht P α β γ₀ ≤ ht P α β δ) :
    UpwardClosed P α β (K.erase γ₀) := by
  refine ⟨fun γ hγ => hK.1 γ (Finset.mem_of_mem_erase hγ), fun γ δ hγ hδ hlt => ?_⟩
  have hγK : γ ∈ K := Finset.mem_of_mem_erase hγ
  have hδK : δ ∈ K := hK.2 γ δ hγK hδ hlt
  have hne : δ ≠ γ₀ := by
    intro heq
    have := hmin γ hγK
    rw [heq] at hlt
    omega
  exact Finset.mem_erase.mpr ⟨hne, hδK⟩

lemma symmBubble [P.IsReduced] {α β : ι} (hαβ : LinearIndependent ℚ ![P.root α, P.root β])
    {K : Finset ι} (hK : UpwardClosed P α β K)
    {γ₀ : ι} (hγ₀ : γ₀ ∈ K) (w : Word ι) (hw : ∀ q ∈ w, q.1 ∈ K) :
    ∃ (c : S3) (w' : Word ι),
      (∀ q ∈ w', q.1 ∈ K ∧ q.1 ≠ γ₀) ∧
      ∀ (G S : Type) [Group G] [CommRing S]
        (e : ι → Multiplicative S →* G) (ev : S3 →+* S),
        HigherComm P C α β e →
        evalWord e ev w = e γ₀ (Multiplicative.ofAdd (ev c)) * evalWord e ev w' := by
  induction w with
  | nil =>
    refine ⟨0, [], fun _ h => absurd h (List.not_mem_nil), fun G S _ _ e ev _ => ?_⟩
    simp [evalWord]
  | cons r rs ih =>
    have hrK : r.1 ∈ K := hw r List.mem_cons_self
    obtain ⟨c₁, rs', hrs'_mem, hrs'_eq⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem r hq))
    by_cases hr_eq : r.1 = γ₀
    · refine ⟨r.2 + c₁, rs', hrs'_mem, fun G S _ _ e ev hHC => ?_⟩
      rw [evalWord_cons, hrs'_eq G S e ev hHC, hr_eq, ← mul_assoc, ← map_mul,
        ← ofAdd_add, ← map_add]
    · let w_comm := chevalleyWord P C γ₀ r.1 (-c₁) r.2
      refine ⟨c₁, w_comm ++ [r] ++ rs', ?_, fun G S _ _ e ev hHC => ?_⟩
      · intro q hq
        rw [List.mem_append, List.mem_append] at hq
        rcases hq with (hq | hq) | hq
        · dsimp only [w_comm, chevalleyWord] at hq
          rw [List.mem_map] at hq
          rcases hq with ⟨x, hx, rfl⟩
          have hγ₀_sc := hK.1 γ₀ hγ₀
          have hr_sc := hK.1 r.1 hrK
          have ⟨hη_sc, hη_ht⟩ := inStrictCone_of_mem_terms P C hαβ
            (inCone_of_inStrictCone P hγ₀_sc) (inCone_of_inStrictCone P hr_sc) (Ne.symm hr_eq) hx
          have hγ₀_δ := linearIndependent_of_inCone_ne P hαβ
            (inCone_of_inStrictCone P hγ₀_sc) (inCone_of_inStrictCone P hr_sc) (Ne.symm hr_eq)
          have ⟨hi, hj, _⟩ := C.mem_terms hγ₀_δ x hx
          have hge_γ₀ : 2 ≤ ht P α β γ₀ := ht_ge_two_of_inStrictCone P hαβ hγ₀_sc
          have hge_r : 2 ≤ ht P α β r.1 := ht_ge_two_of_inStrictCone P hαβ hr_sc
          have hlt : ht P α β γ₀ < ht P α β x.2.2 := by rw [hη_ht]; nlinarith
          exact ⟨hK.2 γ₀ x.2.2 hγ₀ hη_sc hlt, fun heq => by
            dsimp only at heq; rw [heq] at hlt; omega⟩
        · rw [List.mem_singleton] at hq
          rw [hq]
          exact ⟨hrK, hr_eq⟩
        · exact hrs'_mem q hq
      · have hγ₀_sc := hK.1 γ₀ hγ₀
        have hr_sc := hK.1 r.1 hrK
        have hsum3 : 3 ≤ ht P α β γ₀ + ht P α β r.1 := by
          have := ht_ge_two_of_inStrictCone P hαβ hγ₀_sc
          have := ht_ge_two_of_inStrictCone P hαβ hr_sc
          omega
        rw [evalWord_cons, hrs'_eq G S e ev hHC, ← mul_assoc,
          mul_swap_right (e r.1 (Multiplicative.ofAdd (ev r.2)))
            (e γ₀ (Multiplicative.ofAdd (ev c₁)))]
        have hinv : (e γ₀ (Multiplicative.ofAdd (ev c₁)))⁻¹ =
            e γ₀ (Multiplicative.ofAdd (ev (-c₁))) := by
          rw [map_neg, ofAdd_neg, map_inv]
        rw [hinv, hHC γ₀ r.1 (inCone_of_inStrictCone P hγ₀_sc)
          (inCone_of_inStrictCone P hr_sc) (Ne.symm hr_eq) hsum3 (ev (-c₁)) (ev r.2)]
        simp only [evalWord_append, evalWord_cons, evalWord_nil, mul_one,
          w_comm, evalWord_chevalleyWord, mul_assoc]

open Classical in
lemma symmCollect [P.IsReduced] {α β : ι} (hαβ : LinearIndependent ℚ ![P.root α, P.root β]) :
    ∀ (n : ℕ) (K : Finset ι), K.card = n → UpwardClosed P α β K →
      ∃ L : List ι, L.Nodup ∧ L.toFinset = K ∧
        ∀ (w : Word ι), (∀ q ∈ w, q.1 ∈ K) →
          ∃ nf : ι → S3,
            ∀ (G S : Type) [Group G] [CommRing S]
              (e : ι → Multiplicative S →* G) (ev : S3 →+* S),
              HigherComm P C α β e →
              evalWord e ev w =
                (L.map (fun γ => e γ (Multiplicative.ofAdd (ev (nf γ))))).prod := by
  intro n
  induction n with
  | zero =>
    intro K hcard _
    have hK_empty : K = ∅ := Finset.card_eq_zero.mp hcard
    subst hK_empty
    refine ⟨[], List.nodup_nil, List.toFinset_nil, fun w hw => ?_⟩
    have hw_nil : w = [] := by
      cases w with
      | nil => rfl
      | cons q _ => exact absurd (hw q List.mem_cons_self) (Finset.notMem_empty _)
    subst hw_nil
    exact ⟨fun _ => 0, fun _ _ _ _ _ _ _ => rfl⟩
  | succ m ih =>
    intro K hcard hK
    have hne : K.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨γ₀, hγ₀, hmin⟩ := Finset.exists_min_image K (ht P α β) hne
    have hcard' : (K.erase γ₀).card = m := by
      rw [Finset.card_erase_of_mem hγ₀, hcard]; simp
    have hK' := upwardClosed_erase_min P hK hmin
    obtain ⟨L', hL'_nodup, hL'_fin, hL'_col⟩ := ih (K.erase γ₀) hcard' hK'
    have hγ₀_notMem : γ₀ ∉ L' := by
      intro hmem
      have : γ₀ ∈ L'.toFinset := List.mem_toFinset.mpr hmem
      rw [hL'_fin] at this
      exact (Finset.mem_erase.mp this).1 rfl
    refine ⟨γ₀ :: L', List.nodup_cons.mpr ⟨hγ₀_notMem, hL'_nodup⟩, ?_, ?_⟩
    · rw [List.toFinset_cons, hL'_fin, Finset.insert_erase hγ₀]
    · intro w hw
      obtain ⟨c, w', hw'_mem, hw'_eq⟩ := symmBubble P C hαβ hK hγ₀ w hw
      have hw'_K' : ∀ q ∈ w', q.1 ∈ K.erase γ₀ :=
        fun q hq => Finset.mem_erase.mpr ⟨(hw'_mem q hq).2, (hw'_mem q hq).1⟩
      obtain ⟨nf', hnf'⟩ := hL'_col w' hw'_K'
      let nf : ι → S3 := Function.update nf' γ₀ c
      refine ⟨nf, fun G S _ _ e ev hHC => ?_⟩
      rw [hw'_eq G S e ev hHC, hnf' G S e ev hHC]
      simp only [List.map_cons, List.prod_cons, nf, Function.update_self]
      congr 1
      refine congrArg List.prod (List.map_congr_left fun γ hγ => ?_)
      have hne_γ : γ ≠ γ₀ := fun heq => hγ₀_notMem (heq ▸ hγ)
      rw [Function.update_of_ne hne_γ]

end SymbolicCollection

/-! ### Section 7: Chevalley commutator relations for `psiRoot` and the isomorphism -/

section MainProof

variable {ι M N : Type} [Finite ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N) [P.IsReduced]
  (C : ChevalleyData P) (R : Type) [CommRing R]

open Classical in
lemma psiRoot_comm_of_higher {α β : ι}
    (hαβ : LinearIndependent ℚ ![P.root α, P.root β])
    (hHC_psi : HigherComm P C α β (psiRootHom P C R)) :
    ∀ f g : LaurentPolynomial R,
      grpComm (psiRoot P C R α f) (psiRoot P C R β g) =
        ((C.terms α β).map (fun x =>
          psiRoot P C R x.2.2
            ((C.coeff α β x.1 x.2.1 : LaurentPolynomial R) * f ^ x.1 * g ^ x.2.1))).prod := by
  obtain ⟨U, _grpU, u, hu_comm, hu_inj⟩ := C.realizable hαβ
  have hHC_u : HigherComm P C α β u := by
    intro γ δ hγ hδ hne _ s t
    exact hu_comm γ δ hγ hδ (linearIndependent_of_inCone_ne P hαβ hγ hδ hne) s t
  obtain ⟨L, hL_nodup, hL_fin, hL_col⟩ := symmCollect P C hαβ
    (strictConeFinset P α β).card (strictConeFinset P α β) rfl
    (upwardClosed_strictConeFinset P α β)
  have hL_sc : ∀ γ ∈ L, InStrictCone P α β γ := fun γ hγ =>
    (mem_strictConeFinset P α β γ).mp (hL_fin ▸ List.mem_toFinset.mpr hγ)
  have hcw_sc : ∀ (p q : S3) (r : ι × S3),
      r ∈ chevalleyWord P C α β p q → r.1 ∈ strictConeFinset P α β := by
    intro p q r hr
    rw [chevalleyWord, List.mem_map] at hr
    rcases hr with ⟨x, hx, rfl⟩
    rw [mem_strictConeFinset]
    have ⟨hi, hj, hroot⟩ := C.mem_terms hαβ x hx
    exact ⟨x.1, x.2.1, hi, hj, hroot⟩
  -- Left-additivity: if the relation holds for (f₁, g) and (f₂, g), it holds for (f₁ + f₂, g).
  have h_add_left : ∀ f₁ f₂ g : LaurentPolynomial R,
      grpComm (psiRoot P C R α f₁) (psiRoot P C R β g) =
        ((C.terms α β).map (fun x =>
          psiRoot P C R x.2.2
            ((C.coeff α β x.1 x.2.1 : LaurentPolynomial R) * f₁ ^ x.1 * g ^ x.2.1))).prod →
      grpComm (psiRoot P C R α f₂) (psiRoot P C R β g) =
        ((C.terms α β).map (fun x =>
          psiRoot P C R x.2.2
            ((C.coeff α β x.1 x.2.1 : LaurentPolynomial R) * f₂ ^ x.1 * g ^ x.2.1))).prod →
      grpComm (psiRoot P C R α (f₁ + f₂)) (psiRoot P C R β g) =
        ((C.terms α β).map (fun x =>
          psiRoot P C R x.2.2
            ((C.coeff α β x.1 x.2.1 : LaurentPolynomial R) *
              (f₁ + f₂) ^ x.1 * g ^ x.2.1))).prod := by
    intro f₁ f₂ g hf₁ hf₂
    let X0 : S3 := MvPolynomial.X 0
    let X1 : S3 := MvPolynomial.X 1
    let X2 : S3 := MvPolynomial.X 2
    let w_lhs : Word ι :=
      conjWord P C α X0 (chevalleyWord P C α β X1 X2) ++ chevalleyWord P C α β X0 X2
    let w_rhs : Word ι := chevalleyWord P C α β (X0 + X1) X2
    have hw_lhs : ∀ r ∈ w_lhs, r.1 ∈ strictConeFinset P α β := by
      intro r hr
      rw [List.mem_append] at hr
      rcases hr with hr | hr
      · exact (mem_strictConeFinset P α β r.1).mpr
          (conjWord_mem_strictCone P C hαβ (inCone_left P α β) (ht_left P hαβ) X0 _
            (fun q hq => (mem_strictConeFinset P α β q.1).mp (hcw_sc X1 X2 q hq)) r hr)
      · exact hcw_sc X0 X2 r hr
    obtain ⟨nf_l, hnf_l⟩ := hL_col w_lhs hw_lhs
    obtain ⟨nf_r, hnf_r⟩ := hL_col w_rhs (hcw_sc (X0 + X1) X2)
    have hnf_eq : ∀ γ ∈ L, nf_l γ = nf_r γ := by
      refine hu_inj L hL_nodup hL_sc nf_l nf_r ?_
      have hl_u := hnf_l U S3 u (RingHom.id S3) hHC_u
      have hr_u := hnf_r U S3 u (RingHom.id S3) hHC_u
      simp only [RingHom.id_apply] at hl_u hr_u
      rw [← hl_u, ← hr_u]
      change evalWord u (RingHom.id S3) w_lhs = evalWord u (RingHom.id S3) w_rhs
      rw [evalWord_append,
        evalWord_conjWord P C hαβ (inCone_left P α β) (ht_left P hαβ) X0 _
          (fun q hq => (mem_strictConeFinset P α β q.1).mp (hcw_sc X1 X2 q hq)) u _ hHC_u,
        evalWord_chevalleyWord, evalWord_chevalleyWord, evalWord_chevalleyWord]
      simp only [RingHom.id_apply]
      rw [← hu_comm α β (inCone_left P α β) (inCone_right P α β) hαβ X1 X2,
        ← hu_comm α β (inCone_left P α β) (inCone_right P α β) hαβ X0 X2,
        ← hu_comm α β (inCone_left P α β) (inCone_right P α β) hαβ (X0 + X1) X2,
        ← grpComm_mul_left, ← map_mul, ← ofAdd_add]
    let ev : S3 →+* LaurentPolynomial R :=
      MvPolynomial.eval₂Hom (Int.castRingHom (LaurentPolynomial R)) ![f₁, f₂, g]
    have hev0 : ev X0 = f₁ := by simp [ev, X0]
    have hev1 : ev X1 = f₂ := by simp [ev, X1]
    have hev2 : ev X2 = g := by simp [ev, X2]
    have hl_p := hnf_l (AffineSteinbergGroup P C R) (LaurentPolynomial R)
      (psiRootHom P C R) ev hHC_psi
    have hr_p := hnf_r (AffineSteinbergGroup P C R) (LaurentPolynomial R)
      (psiRootHom P C R) ev hHC_psi
    have hprod_eq : evalWord (psiRootHom P C R) ev w_lhs =
        evalWord (psiRootHom P C R) ev w_rhs := by
      rw [hl_p, hr_p]
      refine congrArg List.prod (List.map_congr_left fun γ hγ => ?_)
      rw [hnf_eq γ hγ]
    rw [psiRoot_add, grpComm_mul_left]
    calc psiRoot P C R α f₁ * grpComm (psiRoot P C R α f₂) (psiRoot P C R β g) *
            (psiRoot P C R α f₁)⁻¹ * grpComm (psiRoot P C R α f₁) (psiRoot P C R β g)
        = evalWord (psiRootHom P C R) ev w_lhs := by
          rw [evalWord_append,
            evalWord_conjWord P C hαβ (inCone_left P α β) (ht_left P hαβ) X0 _
              (fun q hq => (mem_strictConeFinset P α β q.1).mp (hcw_sc X1 X2 q hq))
              (psiRootHom P C R) ev hHC_psi,
            evalWord_chevalleyWord, evalWord_chevalleyWord, hev0, hev1, hev2]
          simp only [psiRootHom_ofAdd]
          rw [hf₁, hf₂]
      _ = evalWord (psiRootHom P C R) ev w_rhs := hprod_eq
      _ = ((C.terms α β).map (fun x =>
            psiRoot P C R x.2.2
              ((C.coeff α β x.1 x.2.1 : LaurentPolynomial R) *
                (f₁ + f₂) ^ x.1 * g ^ x.2.1))).prod := by
          rw [evalWord_chevalleyWord, map_add, hev0, hev1, hev2]
          rfl
  -- Right-additivity: if the relation holds for (f, g₁) and (f, g₂), it holds for (f, g₁ + g₂).
  have h_add_right : ∀ f g₁ g₂ : LaurentPolynomial R,
      grpComm (psiRoot P C R α f) (psiRoot P C R β g₁) =
        ((C.terms α β).map (fun x =>
          psiRoot P C R x.2.2
            ((C.coeff α β x.1 x.2.1 : LaurentPolynomial R) * f ^ x.1 * g₁ ^ x.2.1))).prod →
      grpComm (psiRoot P C R α f) (psiRoot P C R β g₂) =
        ((C.terms α β).map (fun x =>
          psiRoot P C R x.2.2
            ((C.coeff α β x.1 x.2.1 : LaurentPolynomial R) * f ^ x.1 * g₂ ^ x.2.1))).prod →
      grpComm (psiRoot P C R α f) (psiRoot P C R β (g₁ + g₂)) =
        ((C.terms α β).map (fun x =>
          psiRoot P C R x.2.2
            ((C.coeff α β x.1 x.2.1 : LaurentPolynomial R) *
              f ^ x.1 * (g₁ + g₂) ^ x.2.1))).prod := by
    intro f g₁ g₂ hg₁ hg₂
    let X0 : S3 := MvPolynomial.X 0
    let X1 : S3 := MvPolynomial.X 1
    let X2 : S3 := MvPolynomial.X 2
    let w_lhs : Word ι :=
      chevalleyWord P C α β X0 X1 ++ conjWord P C β X1 (chevalleyWord P C α β X0 X2)
    let w_rhs : Word ι := chevalleyWord P C α β X0 (X1 + X2)
    have hw_lhs : ∀ r ∈ w_lhs, r.1 ∈ strictConeFinset P α β := by
      intro r hr
      rw [List.mem_append] at hr
      rcases hr with hr | hr
      · exact hcw_sc X0 X1 r hr
      · exact (mem_strictConeFinset P α β r.1).mpr
          (conjWord_mem_strictCone P C hαβ (inCone_right P α β) (ht_right P hαβ) X1 _
            (fun q hq => (mem_strictConeFinset P α β q.1).mp (hcw_sc X0 X2 q hq)) r hr)
    obtain ⟨nf_l, hnf_l⟩ := hL_col w_lhs hw_lhs
    obtain ⟨nf_r, hnf_r⟩ := hL_col w_rhs (hcw_sc X0 (X1 + X2))
    have hnf_eq : ∀ γ ∈ L, nf_l γ = nf_r γ := by
      refine hu_inj L hL_nodup hL_sc nf_l nf_r ?_
      have hl_u := hnf_l U S3 u (RingHom.id S3) hHC_u
      have hr_u := hnf_r U S3 u (RingHom.id S3) hHC_u
      simp only [RingHom.id_apply] at hl_u hr_u
      rw [← hl_u, ← hr_u]
      change evalWord u (RingHom.id S3) w_lhs = evalWord u (RingHom.id S3) w_rhs
      rw [evalWord_append,
        evalWord_conjWord P C hαβ (inCone_right P α β) (ht_right P hαβ) X1 _
          (fun q hq => (mem_strictConeFinset P α β q.1).mp (hcw_sc X0 X2 q hq)) u _ hHC_u,
        evalWord_chevalleyWord, evalWord_chevalleyWord, evalWord_chevalleyWord]
      simp only [RingHom.id_apply]
      rw [← hu_comm α β (inCone_left P α β) (inCone_right P α β) hαβ X0 X1,
        ← hu_comm α β (inCone_left P α β) (inCone_right P α β) hαβ X0 X2,
        ← hu_comm α β (inCone_left P α β) (inCone_right P α β) hαβ X0 (X1 + X2),
        ← grpComm_mul_right, ← map_mul, ← ofAdd_add]
    let ev : S3 →+* LaurentPolynomial R :=
      MvPolynomial.eval₂Hom (Int.castRingHom (LaurentPolynomial R)) ![f, g₁, g₂]
    have hev0 : ev X0 = f := by simp [ev, X0]
    have hev1 : ev X1 = g₁ := by simp [ev, X1]
    have hev2 : ev X2 = g₂ := by simp [ev, X2]
    have hl_p := hnf_l (AffineSteinbergGroup P C R) (LaurentPolynomial R)
      (psiRootHom P C R) ev hHC_psi
    have hr_p := hnf_r (AffineSteinbergGroup P C R) (LaurentPolynomial R)
      (psiRootHom P C R) ev hHC_psi
    have hprod_eq : evalWord (psiRootHom P C R) ev w_lhs =
        evalWord (psiRootHom P C R) ev w_rhs := by
      rw [hl_p, hr_p]
      refine congrArg List.prod (List.map_congr_left fun γ hγ => ?_)
      rw [hnf_eq γ hγ]
    rw [psiRoot_add, grpComm_mul_right]
    calc grpComm (psiRoot P C R α f) (psiRoot P C R β g₁) *
          (psiRoot P C R β g₁ * grpComm (psiRoot P C R α f) (psiRoot P C R β g₂) *
            (psiRoot P C R β g₁)⁻¹)
        = evalWord (psiRootHom P C R) ev w_lhs := by
          rw [evalWord_append,
            evalWord_conjWord P C hαβ (inCone_right P α β) (ht_right P hαβ) X1 _
              (fun q hq => (mem_strictConeFinset P α β q.1).mp (hcw_sc X0 X2 q hq))
              (psiRootHom P C R) ev hHC_psi,
            evalWord_chevalleyWord, evalWord_chevalleyWord, hev0, hev1, hev2]
          simp only [psiRootHom_ofAdd]
          rw [hg₁, hg₂]
      _ = evalWord (psiRootHom P C R) ev w_rhs := hprod_eq
      _ = ((C.terms α β).map (fun x =>
            psiRoot P C R x.2.2
              ((C.coeff α β x.1 x.2.1 : LaurentPolynomial R) *
                f ^ x.1 * (g₁ + g₂) ^ x.2.1))).prod := by
          rw [evalWord_chevalleyWord, map_add, hev0, hev1, hev2]
          rfl
  -- First prove for all f and monomial g, then for all f and all g.
  intro f g
  refine LaurentPolynomial.induction_on' g (fun g₁ g₂ => h_add_right f g₁ g₂) fun n b => ?_
  refine LaurentPolynomial.induction_on' f
    (fun f₁ f₂ => h_add_left f₁ f₂ (LaurentPolynomial.C b * LaurentPolynomial.T n))
    fun m a => ?_
  rw [psiRoot_C_mul_T, psiRoot_C_mul_T, affineGen_comm_diff P C R hαβ m n a b]
  refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
  rw [← psiRoot_C_mul_T]
  congr 1
  simp only [map_mul, map_pow, map_intCast, mul_pow,
    LaurentPolynomial.T_pow, LaurentPolynomial.T_add]
  ring

lemma psiRoot_comm :
    ∀ (k : ℕ) (α β : ι),
      LinearIndependent ℚ ![P.root α, P.root β] →
      (strictConeFinset P α β).card = k →
      ∀ f g : LaurentPolynomial R,
        grpComm (psiRoot P C R α f) (psiRoot P C R β g) =
          ((C.terms α β).map (fun x =>
            psiRoot P C R x.2.2
              ((C.coeff α β x.1 x.2.1 : LaurentPolynomial R) * f ^ x.1 * g ^ x.2.1))).prod := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro α β hαβ hcard
    refine psiRoot_comm_of_higher P C R hαβ ?_
    intro γ δ hγ hδ hne hsum3 s t
    have hlt : (strictConeFinset P γ δ).card < k := by
      rw [← hcard]
      exact strictConeFinset_card_lt P hαβ hγ hδ hsum3
    exact ih _ hlt γ δ (linearIndependent_of_inCone_ne P hαβ hγ hδ hne) rfl s t

noncomputable def psi :
    SteinbergGroup P C (LaurentPolynomial R) →* AffineSteinbergGroup P C R :=
  PresentedGroup.toGroup (f := fun p => psiRoot P C R p.1 p.2)
    (by
      intro r hr
      rcases hr with ⟨α, s₁, s₂, rfl⟩ | ⟨α, β, s, t, hαβ, rfl⟩
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        rw [← psiRoot_add, mul_inv_cancel]
      · simp only [grpComm, map_mul, map_inv, map_list_prod, List.map_map, Function.comp_def,
          FreeGroup.lift_apply_of]
        have h := psiRoot_comm P C R (strictConeFinset P α β).card α β hαβ rfl s t
        dsimp [grpComm] at h
        rw [h, mul_inv_cancel])

lemma psi_steinbergGen (α : ι) (f : LaurentPolynomial R) :
    psi P C R (steinbergGen P C (LaurentPolynomial R) α f) = psiRoot P C R α f :=
  PresentedGroup.toGroup.of _

lemma psi_comp_phi : (psi P C R).comp (phi P C R) = MonoidHom.id _ := by
  ext p
  change psi P C R (phi P C R (affineGen P C R p.1.1 p.1.2 p.2)) =
    affineGen P C R p.1.1 p.1.2 p.2
  rw [phi_affineGen, psi_steinbergGen, psiRoot_C_mul_T]

lemma phi_comp_psi : (phi P C R).comp (psi P C R) = MonoidHom.id _ := by
  ext p
  change phi P C R (psi P C R (steinbergGen P C (LaurentPolynomial R) p.1 p.2)) =
    steinbergGen P C (LaurentPolynomial R) p.1 p.2
  rw [psi_steinbergGen, phi_psiRoot]

noncomputable def affineLaurentEquiv :
    AffineSteinbergGroup P C R ≃* SteinbergGroup P C (LaurentPolynomial R) where
  toFun := phi P C R
  invFun := psi P C R
  left_inv := DFunLike.congr_fun (psi_comp_phi P C R)
  right_inv := DFunLike.congr_fun (phi_comp_psi P C R)
  map_mul' := (phi P C R).map_mul

end MainProof

end OMA.P_mo_233558

/-- Affirmative resolution of MO 233558: for every finite reduced irreducible crystallographic
root system `Φ` of rank `≥ 2` with Chevalley commutator data `C` and every commutative ring `R`,
the canonical homomorphism `St(Φ̃, R) → St(Φ, R[T; T⁻¹])` sending `x_{(α, m)}(a) ↦ x_α(a · T^m)`
is a group isomorphism. -/
theorem OMA.solution : type_of% @OMA.S_mo_233558.main := by
  intro ι M N _ _ _ _ _ P _ _ _ _ C R _ _
  exact ⟨OMA.P_mo_233558.affineLaurentEquiv P C R,
    fun α m a => OMA.P_mo_233558.phi_affineGen P C R α m a⟩
