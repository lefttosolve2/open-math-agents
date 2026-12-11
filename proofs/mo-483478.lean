import OMAStatements.S_mo_483478
import Mathlib


namespace OMA.P483478
open OMA.S_mo_483478 MonoidAlgebra

variable {R G : Type} [CommRing R] [Group G] [Fintype G]

noncomputable abbrev eps (R G : Type) [CommRing R] [Group G] : MonoidAlgebra R G →ₐ[R] R :=
  lift R R G 1

lemma eps_single (g : G) (r : R) : eps R G (single g r) = r := by
  simp [eps, lift_single]

/-- `R` with the trivial action of `G`. -/
def Triv (R G : Type) [CommRing R] [Group G] : Type := R

def Triv.of (r : R) : Triv R G := r
def Triv.val (r : Triv R G) : R := r

@[simp] lemma Triv.val_of (r : R) : (Triv.of r : Triv R G).val = r := rfl
@[simp] lemma Triv.of_val (r : Triv R G) : Triv.of r.val = r := rfl

instance : AddCommGroup (Triv R G) := inferInstanceAs (AddCommGroup R)

@[simp] lemma Triv.val_add (x y : Triv R G) : (x + y).val = x.val + y.val := rfl

noncomputable instance : Module (MonoidAlgebra R G) (Triv R G) :=
  (Module.compHom R (eps R G).toRingHom : Module (MonoidAlgebra R G) R)

lemma triv_smul (a : MonoidAlgebra R G) (r : Triv R G) :
    a • r = Triv.of (eps R G a * r.val) := rfl

lemma coeff_N (x : G) : (normElement R G).coeff x = 1 := by
  classical
  simp [normElement, coeff_sum, Finsupp.single_apply, coeff_single]

lemma single_mul_N (g : G) : single g (1 : R) * normElement R G = normElement R G := by
  ext x
  simp [coeff_single_mul_apply, coeff_N]

lemma single_one_mul_eq (c : R) (x : MonoidAlgebra R G) : single (1 : G) c * x = c • x := by
  ext m
  simp [coeff_single_one_mul, coeff_smul]

lemma inv_eq (a : MonoidAlgebra R G) (h : ∀ g : G, single g (1 : R) * a = a) :
    normElement R G * single (1 : G) (a.coeff 1) = a := by
  ext x
  have h1 : (normElement R G * single (1 : G) (a.coeff 1)).coeff x = a.coeff 1 := by
    rw [coeff_mul_single_apply, coeff_N, one_mul]
  rw [h1]
  have := congrArg (fun b : MonoidAlgebra R G => b.coeff x) (h x)
  simp only [coeff_single_mul_apply, one_mul, inv_mul_cancel] at this
  exact this

lemma smul_inv {M : Type} [AddCommGroup M] [Module (MonoidAlgebra R G) M] (m : M)
    (hm : ∀ g : G, single g (1 : R) • m = m) (a : MonoidAlgebra R G) :
    a • m = single (1 : G) (eps R G a) • m := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_smul, hx, hy, map_add, ← add_smul, single_add]
  | single g r =>
    rw [eps_single]
    have : single g r = single (1 : G) r * single g (1 : R) := by
      rw [single_mul_single, one_mul, mul_one]
    rw [this, mul_smul, hm g]

lemma sub_of (M : Type) [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    (h : ∀ m : M, (∀ g : G, single g (1 : R) • m = m) → ∃ y : M, normElement R G • y = m) :
    Subsingleton (tateZero R G M) := by
  unfold tateZero
  constructor
  intro a b
  induction a using QuotientAddGroup.induction_on with
  | H a =>
  induction b using QuotientAddGroup.induction_on with
  | H b =>
  rw [QuotientAddGroup.eq]
  exact h _ (-a + b).2

lemma proj (P : Type) [AddCommGroup P] [Module (MonoidAlgebra R G) P]
    [Module.Projective (MonoidAlgebra R G) P] : Subsingleton (tateZero R G P) := by
  apply sub_of
  intro m hm
  obtain ⟨s, hs⟩ := Module.Projective.out (R := MonoidAlgebra R G) (P := P)
  have hc : ∀ (p : P) (g : G), single g (1 : R) * s m p = s m p := by
    intro p g
    have h1 : s (single g (1 : R) • m) = single g (1 : R) • s m := map_smul s _ _
    rw [hm g] at h1
    have h2 := congrArg (fun f : P →₀ MonoidAlgebra R G => f p) h1
    simp only [Finsupp.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  refine ⟨(s m).sum (fun p a => single (1 : G) (a.coeff 1) • p), ?_⟩
  rw [Finsupp.smul_sum]
  conv_rhs => rw [← hs m]
  rw [Finsupp.linearCombination_apply]
  apply Finsupp.sum_congr
  intro p _
  rw [← mul_smul, inv_eq _ (hc p)]
  rfl

lemma hAN (a : MonoidAlgebra R G) : a * normElement R G = eps R G a • normElement R G := by
  have := smul_inv (normElement R G) (fun g => single_mul_N g) a
  rw [smul_eq_mul, smul_eq_mul, single_one_mul_eq] at this
  exact this

noncomputable def fN (R G : Type) [CommRing R] [Group G] [Fintype G] :
    Triv R G →ₗ[MonoidAlgebra R G] MonoidAlgebra R G :=
  { toFun := fun r => r.val • normElement R G
    map_add' := fun x y => by rw [Triv.val_add, add_smul]
    map_smul' := by
      intro a r
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [triv_smul, Triv.val_of, mul_smul_comm, hAN, smul_smul, mul_comm] }

lemma fN_apply (r : Triv R G) : fN R G r = r.val • normElement R G := rfl

lemma fN_inj : Function.Injective (fN R G) := by
  intro x y hxy
  have h1 := congrArg (fun b : MonoidAlgebra R G => b.coeff 1) hxy
  simp only [fN_apply, coeff_smul, Finsupp.smul_apply, coeff_N, smul_eq_mul, mul_one] at h1
  rw [← Triv.of_val x, ← Triv.of_val y, h1]

lemma inj (Q : Type) [AddCommGroup Q] [Module (MonoidAlgebra R G) Q]
    [hQ : Module.Injective (MonoidAlgebra R G) Q] : Subsingleton (tateZero R G Q) := by
  apply sub_of
  intro m hm
  let g : Triv R G →ₗ[MonoidAlgebra R G] Q :=
    { toFun := fun r => single (1 : G) r.val • m
      map_add' := fun x y => by
        rw [Triv.val_add, single_add, add_smul]
      map_smul' := by
        intro a r
        simp only [RingHom.id_apply]
        rw [triv_smul, Triv.val_of, ← mul_smul,
          (single_commute (fun _ => Commute.one_left _) (fun _ => Commute.all _ _) a).eq.symm,
          mul_smul, smul_inv m hm a, ← mul_smul, single_mul_single, one_mul,
          mul_comm (eps R G a)] }
  obtain ⟨h, hh⟩ := hQ.out (fN R G) fN_inj g
  refine ⟨h 1, ?_⟩
  rw [← map_smul, smul_eq_mul, mul_one]
  have := hh (Triv.of (1 : R))
  simp only [fN_apply, g, LinearMap.coe_mk, AddHom.coe_mk, Triv.val_of, one_smul] at this
  rw [this, ← one_def, one_smul]

noncomputable def epsL (R G : Type) [CommRing R] [Group G] [Fintype G] :
    MonoidAlgebra R G →ₗ[MonoidAlgebra R G] Triv R G :=
  { toFun := fun a => Triv.of (eps R G a)
    map_add' := fun x y => by rw [map_add]; rfl
    map_smul' := fun a b => by
      rw [RingHom.id_apply, triv_smul, smul_eq_mul, map_mul, Triv.val_of] }

lemma epsL_surj : Function.Surjective (epsL R G) := by
  intro r
  refine ⟨single (1 : G) r.val, ?_⟩
  show Triv.of (eps R G (single (1 : G) r.val)) = r
  rw [eps_single, Triv.of_val]

abbrev G2 := Multiplicative (ZMod 2)
abbrev RG := MonoidAlgebra (ZMod 2) G2

lemma eps_N : eps (ZMod 2) G2 (normElement (ZMod 2) G2) = 0 := by
  simp [normElement, map_sum, eps_single]
  rfl

lemma triv_nontrivial : Nontrivial (tateZero (ZMod 2) G2 (Triv (ZMod 2) G2)) := by
  have hinv : (Triv.of (1 : ZMod 2) : Triv (ZMod 2) G2) ∈ invariants (ZMod 2) G2 (Triv (ZMod 2) G2) := by
    intro g
    rw [triv_smul, eps_single, Triv.val_of, one_mul]
  refine ⟨⟨(QuotientAddGroup.mk ⟨_, hinv⟩ : tateZero (ZMod 2) G2 (Triv (ZMod 2) G2)), 0, ?_⟩⟩
  intro h
  have h2 : (QuotientAddGroup.mk ⟨_, hinv⟩ : invariants (ZMod 2) G2 (Triv (ZMod 2) G2) ⧸
      (normRange (ZMod 2) G2 (Triv (ZMod 2) G2)).comap (invariants (ZMod 2) G2 (Triv (ZMod 2) G2)).subtype) = 0 := h
  rw [QuotientAddGroup.eq_zero_iff] at h2
  obtain ⟨y, hy⟩ := h2
  rw [triv_smul, eps_N, zero_mul] at hy
  have h3 : (0 : ZMod 2) = 1 := congrArg Triv.val hy
  exact absurd h3 (by decide)

end OMA.P483478

open OMA.S_mo_483478 OMA.P483478 in
/-- Dual-basis argument (projective), Baer-style extension from `R·N` (injective);
`ZMod 2` with trivial `C₂`-action has `T ≠ 0`, and `0 → R → R[G] → R[G]/RN → 0`,
`0 → ker ε → R[G] → R → 0` break left/right exactness since `T(R[G]) = 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_483478.main := by
  refine ⟨fun R G P _ _ _ _ _ _ => proj P, fun R G Q _ _ _ _ _ _ => inj Q,
    ⟨ZMod 2, G2, Triv (ZMod 2) G2, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, triv_nontrivial⟩, ?_, ?_⟩
  · refine ⟨ZMod 2, G2, Triv (ZMod 2) G2, RG, RG ⧸ LinearMap.range (fN (ZMod 2) G2), inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, fN (ZMod 2) G2, (LinearMap.range (fN (ZMod 2) G2)).mkQ, fN_inj,
      Submodule.mkQ_surjective _, Submodule.ker_mkQ _, ?_⟩
    intro hinj
    haveI : Subsingleton (tateZero (ZMod 2) G2 RG) := proj RG
    haveI := hinj.subsingleton
    haveI := triv_nontrivial
    exact false_of_nontrivial_of_subsingleton (tateZero (ZMod 2) G2 (Triv (ZMod 2) G2))
  · refine ⟨ZMod 2, G2, LinearMap.ker (epsL (ZMod 2) G2), RG, Triv (ZMod 2) G2, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, (LinearMap.ker (epsL (ZMod 2) G2)).subtype, epsL (ZMod 2) G2, Subtype.val_injective,
      epsL_surj, (Submodule.range_subtype _).symm, ?_⟩
    intro hsurj
    haveI : Subsingleton (tateZero (ZMod 2) G2 RG) := proj RG
    haveI := triv_nontrivial
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (tateZero (ZMod 2) G2 (Triv (ZMod 2) G2))
    obtain ⟨x', rfl⟩ := hsurj x
    obtain ⟨y', rfl⟩ := hsurj y
    exact hxy (congrArg _ (Subsingleton.elim x' y'))
