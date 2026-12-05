import OMAStatements.S_mo_254047
import Mathlib

namespace OMA.S_mo_254047

universe v r

section Helpers

private lemma exists_diff_in_latticeDual
    {V : Type v} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (basis : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    {τ : PointedCone ℝ V}
    (hsal : τ.toConvexCone.Salient)
    (hrat : IsRationalPolyhedral basis τ)
    (b : Module.Dual ℝ V) (hb : b ∈ dualLattice basis) :
    ∃ p q : latticeDual basis τ, (p : Module.Dual ℝ V) - (q : Module.Dual ℝ V) = b := by
  rcases hrat with ⟨normals, hnorm_lat, hτ_eq⟩
  let e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := basis.equivFun
  let S : Set (Fin (Module.finrank ℝ V) → ℝ) := Metric.sphere 0 1
  let C0 : Set (Fin (Module.finrank ℝ V) → ℝ) := {x | e.symm x ∈ τ} ∩ S
  by_cases hC0 : C0.Nonempty
  · let qsum : Module.Dual ℝ V := ∑ m ∈ normals, m
    have hq_lat : qsum ∈ dualLattice basis :=
      AddSubgroup.sum_mem (dualLattice basis) (fun m hm => hnorm_lat m hm)
    have hmem_τ_iff : ∀ x : V, x ∈ τ ↔ ∀ m ∈ normals, 0 ≤ m x := by
      intro x
      rw [hτ_eq]
      rfl
    have hq_dual : qsum ∈ PointedCone.dual (Module.Dual.eval ℝ V) (τ : Set V) := by
      intro x hx
      change 0 ≤ qsum x
      rw [LinearMap.sum_apply]
      exact Finset.sum_nonneg (fun m hm => (hmem_τ_iff x).mp hx m hm)
    have hC0_closed : IsClosed {x : Fin (Module.finrank ℝ V) → ℝ | e.symm x ∈ τ} := by
      have heq : {x : Fin (Module.finrank ℝ V) → ℝ | e.symm x ∈ τ} =
          ⋂ m ∈ (normals : Set (Module.Dual ℝ V)), {x | (0 : ℝ) ≤ m (e.symm x)} := by
        ext x
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_coe]
        exact hmem_τ_iff (e.symm x)
      rw [heq]
      refine isClosed_biInter (fun m _ => ?_)
      have hcont : Continuous (fun x : Fin (Module.finrank ℝ V) → ℝ => m (e.symm x)) :=
        (m.comp e.symm.toLinearMap).continuous_of_finiteDimensional
      exact isClosed_le continuous_const hcont
    have hC0_compact : IsCompact C0 :=
      (isCompact_sphere (0 : Fin (Module.finrank ℝ V) → ℝ) 1).of_isClosed_subset
        (hC0_closed.inter Metric.isClosed_sphere) Set.inter_subset_right
    have hq_cont : Continuous (fun x : Fin (Module.finrank ℝ V) → ℝ => qsum (e.symm x)) :=
      (qsum.comp e.symm.toLinearMap).continuous_of_finiteDimensional
    have hb_cont : Continuous (fun x : Fin (Module.finrank ℝ V) → ℝ => b (e.symm x)) :=
      (b.comp e.symm.toLinearMap).continuous_of_finiteDimensional
    rcases hC0_compact.exists_isMinOn hC0 hq_cont.continuousOn with ⟨x1, hx1, hmin_q⟩
    rcases hC0_compact.exists_isMinOn hC0 hb_cont.continuousOn with ⟨x2, hx2, hmin_b⟩
    have hq_pos : 0 < qsum (e.symm x1) := by
      have hge : 0 ≤ qsum (e.symm x1) := hq_dual hx1.1
      refine lt_of_le_of_ne hge ?_
      intro hzero
      have hsum0 : ∑ m ∈ normals, m (e.symm x1) = 0 := by
        rw [← LinearMap.sum_apply]
        exact hzero.symm
      have hall0 : ∀ m ∈ normals, m (e.symm x1) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun m hm => (hmem_τ_iff _).mp hx1.1 m hm)).mp hsum0
      have hneg_mem : -(e.symm x1) ∈ τ := by
        rw [hmem_τ_iff]
        intro m hm
        rw [map_neg, hall0 m hm, neg_zero]
      have hx1_ne : e.symm x1 ≠ 0 := by
        intro h0
        have hx10 : x1 = 0 := by
          simpa using congrArg e h0
        have hnorm : ‖x1‖ = 1 := by
          simpa [S, Metric.mem_sphere] using hx1.2
        rw [hx10, norm_zero] at hnorm
        exact zero_ne_one hnorm
      exact hsal (e.symm x1) hx1.1 hx1_ne hneg_mem
    obtain ⟨N, hN⟩ := exists_nat_gt (-(b (e.symm x2)) / qsum (e.symm x1))
    have hN_ineq : 0 ≤ b (e.symm x2) + (N : ℝ) * qsum (e.symm x1) := by
      have h1 : -(b (e.symm x2)) < (N : ℝ) * qsum (e.symm x1) :=
        (div_lt_iff₀ hq_pos).mp hN
      linarith
    have hqN_mem : N • qsum ∈ latticeDual basis τ := by
      refine ⟨?_, ?_⟩
      · change N • qsum ∈ PointedCone.dual (Module.Dual.eval ℝ V) (τ : Set V)
        intro v hv
        change 0 ≤ (N • qsum) v
        rw [LinearMap.smul_apply, nsmul_eq_mul]
        exact mul_nonneg (Nat.cast_nonneg N) (hq_dual hv)
      · exact AddSubmonoid.nsmul_mem (dualLattice basis).toAddSubmonoid hq_lat N
    have hp_mem : b + N • qsum ∈ latticeDual basis τ := by
      refine ⟨?_, ?_⟩
      · change b + N • qsum ∈ PointedCone.dual (Module.Dual.eval ℝ V) (τ : Set V)
        intro v hv
        change 0 ≤ (b + N • qsum) v
        by_cases hv0 : v = 0
        · rw [hv0, map_zero]
        · have hev_ne : e v ≠ 0 := fun h0 => hv0 (e.injective (by simpa using h0))
          have hr_pos : 0 < ‖e v‖ := norm_pos_iff.mpr hev_ne
          let u : Fin (Module.finrank ℝ V) → ℝ := ‖e v‖⁻¹ • e v
          have hu_S : u ∈ S := by
            simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv, norm_norm]
            exact inv_mul_cancel₀ (ne_of_gt hr_pos)
          have hu_τ : e.symm u ∈ τ := by
            have hu_eq : e.symm u = ‖e v‖⁻¹ • v := by
              simp only [u, map_smul, LinearEquiv.symm_apply_apply]
            rw [hu_eq]
            exact τ.smul_mem (inv_nonneg.mpr (le_of_lt hr_pos)) hv
          have hu_C0 : u ∈ C0 := ⟨hu_τ, hu_S⟩
          have hbu : b (e.symm x2) ≤ b (e.symm u) := hmin_b hu_C0
          have hqu : qsum (e.symm x1) ≤ qsum (e.symm u) := hmin_q hu_C0
          have hcomb : 0 ≤ (b + N • qsum) (e.symm u) := by
            rw [LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul]
            have hmul : (N : ℝ) * qsum (e.symm x1) ≤ (N : ℝ) * qsum (e.symm u) :=
              mul_le_mul_of_nonneg_left hqu (Nat.cast_nonneg N)
            linarith
          have hv_eq : v = ‖e v‖ • e.symm u := by
            simp only [u, map_smul, LinearEquiv.symm_apply_apply, smul_smul,
              mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
          rw [hv_eq, map_smul, smul_eq_mul]
          exact mul_nonneg (le_of_lt hr_pos) hcomb
      · exact AddSubmonoid.add_mem (dualLattice basis).toAddSubmonoid hb
          (AddSubmonoid.nsmul_mem (dualLattice basis).toAddSubmonoid hq_lat N)
    refine ⟨⟨b + N • qsum, hp_mem⟩, ⟨N • qsum, hqN_mem⟩, ?_⟩
    simp only [add_sub_cancel_right]
  · have hτ_zero : ∀ v ∈ τ, v = 0 := by
      intro v hv
      by_contra hv0
      have hev_ne : e v ≠ 0 := fun h0 => hv0 (e.injective (by simpa using h0))
      have hr_pos : 0 < ‖e v‖ := norm_pos_iff.mpr hev_ne
      let u : Fin (Module.finrank ℝ V) → ℝ := ‖e v‖⁻¹ • e v
      have hu_S : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (ne_of_gt hr_pos)
      have hu_τ : e.symm u ∈ τ := by
        have hu_eq : e.symm u = ‖e v‖⁻¹ • v := by
          simp only [u, map_smul, LinearEquiv.symm_apply_apply]
        rw [hu_eq]
        exact τ.smul_mem (inv_nonneg.mpr (le_of_lt hr_pos)) hv
      exact hC0 ⟨u, hu_τ, hu_S⟩
    have hb_mem : b ∈ latticeDual basis τ := by
      refine ⟨?_, hb⟩
      intro v hv
      change 0 ≤ b v
      rw [hτ_zero v hv, map_zero]
    refine ⟨⟨b, hb_mem⟩, 0, ?_⟩
    simp only [ZeroMemClass.coe_zero, sub_zero]

private lemma exists_rel_of_flat {S T : Type*} [CommRing S] [CommRing T]
    [Algebra S T] [Module.Flat S T]
    (s₁ s₂ : S) (x₁ x₂ : T) (hrel : s₁ • x₁ + s₂ • x₂ = 0)
    (P : T → Prop) (hP0 : ¬ P 0) (hPadd : ∀ a b : T, P (a + b) → P a ∨ P b)
    (hPx2 : P x₂) :
    ∃ (c₁ c₂ : S) (t : T), s₁ * c₁ + s₂ * c₂ = 0 ∧ P (c₂ • t) := by
  let g : (S × S) →ₗ[S] S :=
    { toFun := fun p => s₁ * p.1 + s₂ * p.2
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun r p => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  let K : Submodule S (S × S) := LinearMap.ker g
  have hex : Function.Exact K.subtype g := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  have htex : Function.Exact (LinearMap.lTensor T K.subtype) (LinearMap.lTensor T g) :=
    Module.Flat.lTensor_exact T hex
  let z : TensorProduct S T (S × S) :=
    TensorProduct.tmul S x₁ (1, 0) + TensorProduct.tmul S x₂ (0, 1)
  have hgz : LinearMap.lTensor T g z = 0 := by
    simp only [z, map_add, LinearMap.lTensor_tmul, g, LinearMap.coe_mk, AddHom.coe_mk,
      mul_one, mul_zero, add_zero, zero_add]
    calc
      TensorProduct.tmul S x₁ s₁ + TensorProduct.tmul S x₂ s₂
          = TensorProduct.tmul S x₁ (s₁ • (1 : S)) + TensorProduct.tmul S x₂ (s₂ • (1 : S)) := by
            simp only [smul_eq_mul, mul_one]
      _ = TensorProduct.tmul S (s₁ • x₁) (1 : S) + TensorProduct.tmul S (s₂ • x₂) (1 : S) := by
            rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul,
              ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
      _ = TensorProduct.tmul S (s₁ • x₁ + s₂ • x₂) (1 : S) := by
            rw [TensorProduct.add_tmul]
      _ = 0 := by rw [hrel, TensorProduct.zero_tmul]
  rcases htex z |>.mp hgz with ⟨w, hw⟩
  let eval2 : TensorProduct S T (S × S) →ₗ[S] T :=
    TensorProduct.lift
      { toFun := fun t =>
          { toFun := fun p => p.2 • t
            map_add' := fun p q => by simp only [Prod.snd_add, add_smul]
            map_smul' := fun r p => by simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_smul] }
        map_add' := fun t₁ t₂ =>
          LinearMap.ext (fun p => smul_add p.2 t₁ t₂)
        map_smul' := fun r t =>
          LinearMap.ext (fun p => smul_comm p.2 r t) }
  let ψ₂ : TensorProduct S T K →ₗ[S] T := eval2.comp (LinearMap.lTensor T K.subtype)
  have hψw : ψ₂ w = x₂ := by
    change eval2 (LinearMap.lTensor T K.subtype w) = x₂
    rw [hw]
    simp only [z, map_add, eval2, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      zero_smul, one_smul, zero_add]
  have hPw : P (ψ₂ w) := by rw [hψw]; exact hPx2
  revert hPw
  refine TensorProduct.induction_on (motive := fun u => P (ψ₂ u) →
      ∃ (c₁ c₂ : S) (t : T), s₁ * c₁ + s₂ * c₂ = 0 ∧ P (c₂ • t)) w ?_ ?_ ?_
  · intro h0
    rw [map_zero] at h0
    exact (hP0 h0).elim
  · intro t k hk
    refine ⟨k.1.1, k.1.2, t, k.2, ?_⟩
    simpa [ψ₂, eval2] using hk
  · intro u₁ u₂ ih₁ ih₂ hu
    rw [map_add] at hu
    rcases hPadd _ _ hu with h1 | h2
    · exact ih₁ h1
    · exact ih₂ h2

private lemma main_proof :
    ∀ (V : Type v) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (basis : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (σ τ : PointedCone ℝ V),
      (σ.toConvexCone.Salient →
        IsRationalPolyhedral basis σ →
        τ.toConvexCone.Salient →
        IsRationalPolyhedral basis τ →
        ∀ h : σ ≤ τ,
          ((∃ (R : Type r) (_ : CommRing R) (_ : Nontrivial R),
              RingHom.Flat (AddMonoidAlgebra.mapDomainRingHom R (dualInclusion basis h))) →
            IsFlatMonoidMap (dualInclusion basis h))) := by
  intro V _ _ _ basis σ τ _ _ hτ_sal hτ_rat h hflat_ex
  rcases hflat_ex with ⟨R, _, _, hflat⟩
  classical
  let A := latticeDual basis τ
  let B := latticeDual basis σ
  let u : A →+ B := dualInclusion basis h
  let φ : AddMonoidAlgebra R A →+* AddMonoidAlgebra R B := AddMonoidAlgebra.mapDomainRingHom R u
  have hkey : ∀ b : B, ∃ (a' s : A) (d : B), u s + d = 0 ∧ u a' + d = b := by
    intro b
    rcases exists_diff_in_latticeDual basis hτ_sal hτ_rat b.1 b.2.2 with ⟨p, q, hpq⟩
    have hup : u q + b = u p := by
      apply Subtype.ext
      change (q : Module.Dual ℝ V) + (b : Module.Dual ℝ V) = (p : Module.Dual ℝ V)
      rw [← hpq, add_sub_cancel]
    let : Algebra (AddMonoidAlgebra R A) (AddMonoidAlgebra R B) := φ.toAlgebra
    have : Module.Flat (AddMonoidAlgebra R A) (AddMonoidAlgebra R B) := hflat
    let s₁ : AddMonoidAlgebra R A := AddMonoidAlgebra.single q (1 : R)
    let s₂ : AddMonoidAlgebra R A := -(AddMonoidAlgebra.single p (1 : R))
    let x₁ : AddMonoidAlgebra R B := AddMonoidAlgebra.single b (1 : R)
    let x₂ : AddMonoidAlgebra R B := AddMonoidAlgebra.single (0 : B) (1 : R)
    have hrel : s₁ • x₁ + s₂ • x₂ = 0 := by
      rw [Algebra.smul_def, Algebra.smul_def]
      change φ s₁ * x₁ + φ s₂ * x₂ = 0
      have hφs1 : φ s₁ = AddMonoidAlgebra.single (u q) (1 : R) := by
        simp only [φ, s₁, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      have hφs2 : φ s₂ = -(AddMonoidAlgebra.single (u p) (1 : R)) := by
        simp only [φ, s₂, map_neg, AddMonoidAlgebra.mapDomainRingHom_apply,
          AddMonoidAlgebra.mapDomain_single]
      rw [hφs1, hφs2, neg_mul, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, hup, add_zero, mul_one, add_neg_cancel]
    have hP0 : ¬ ((0 : AddMonoidAlgebra R B).coeff 0 ≠ 0) := by
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, ne_eq, not_true_eq_false,
        not_false_eq_true]
    have hPadd : ∀ f g : AddMonoidAlgebra R B,
        (f + g).coeff 0 ≠ 0 → f.coeff 0 ≠ 0 ∨ g.coeff 0 ≠ 0 := by
      intro f g hfg
      by_contra hboth
      push Not at hboth
      apply hfg
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hboth.1, hboth.2, add_zero]
    have hPx2 : x₂.coeff 0 ≠ 0 := by
      simp only [x₂, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true]
    rcases exists_rel_of_flat s₁ s₂ x₁ x₂ hrel (fun f => f.coeff 0 ≠ 0) hP0 hPadd hPx2 with
      ⟨c₁, c₂, t, hc_rel, hct0⟩
    rw [Algebra.smul_def] at hct0
    change (φ c₂ * t).coeff 0 ≠ 0 at hct0
    rw [AddMonoidAlgebra.coeff_mul] at hct0
    have hex_b : ∃ b₁ ∈ (φ c₂).coeff.support, ∃ b₂ ∈ t.coeff.support, b₁ + b₂ = 0 := by
      by_contra hnone
      push Not at hnone
      apply hct0
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b₁ hb₁
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b₂ hb₂
      rw [if_neg (hnone b₁ hb₁ b₂ hb₂)]
    rcases hex_b with ⟨b₁, hb₁, b₂, _, hb12⟩
    have hb1_map : b₁ ∈ (Finsupp.mapDomain u c₂.coeff).support := by
      simpa [φ, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain] using hb₁
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hb1_map) with ⟨s, hs_supp, rfl⟩
    have hs_ne : c₂.coeff s ≠ 0 := Finsupp.mem_support_iff.mp hs_supp
    have hmul_eq : AddMonoidAlgebra.single q (1 : R) * c₁ =
        AddMonoidAlgebra.single p (1 : R) * c₂ := by
      have h1 : AddMonoidAlgebra.single q (1 : R) * c₁ +
          (-(AddMonoidAlgebra.single p (1 : R))) * c₂ = 0 := hc_rel
      rw [neg_mul, add_eq_zero_iff_eq_neg, neg_neg] at h1
      exact h1
    have hcoeff_single_mul : ∀ (m : A) (c : AddMonoidAlgebra R A) (k : A),
        (AddMonoidAlgebra.single m (1 : R) * c).coeff k =
          c.coeff.sum (fun y r₂ => if m + y = k then r₂ else 0) := by
      intro m c k
      rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
      simp only [one_mul]
    have hrhs_ne : (AddMonoidAlgebra.single p (1 : R) * c₂).coeff (p + s) ≠ 0 := by
      rw [hcoeff_single_mul]
      have hsimp : c₂.coeff.sum (fun y r₂ => if p + y = p + s then r₂ else 0) = c₂.coeff s := by
        rw [Finsupp.sum]
        have hcond : ∀ y : A, (p + y = p + s) ↔ y = s := by
          intro y
          constructor
          · intro hy
            apply Subtype.ext
            have hy' := congrArg Subtype.val hy
            exact add_left_cancel hy'
          · intro hy
            rw [hy]
        simp only [hcond, Finset.sum_ite_eq', hs_supp, ite_true]
      rw [hsimp]
      exact hs_ne
    have hlhs_ne : (AddMonoidAlgebra.single q (1 : R) * c₁).coeff (p + s) ≠ 0 := by
      rw [hmul_eq]
      exact hrhs_ne
    rw [hcoeff_single_mul] at hlhs_ne
    have hex_a' : ∃ a' ∈ c₁.coeff.support, q + a' = p + s := by
      by_contra hnone
      push Not at hnone
      apply hlhs_ne
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro y hy
      rw [if_neg (hnone y hy)]
    rcases hex_a' with ⟨a', _, hqa'⟩
    refine ⟨a', s, b₂, hb12, ?_⟩
    apply Subtype.ext
    have h1 : (q : Module.Dual ℝ V) + (a' : Module.Dual ℝ V) =
        (p : Module.Dual ℝ V) + (s : Module.Dual ℝ V) := congrArg Subtype.val hqa'
    have h2 : (q : Module.Dual ℝ V) + (b : Module.Dual ℝ V) = (p : Module.Dual ℝ V) :=
      congrArg Subtype.val hup
    have h3 : (s : Module.Dual ℝ V) + (b₂ : Module.Dual ℝ V) = 0 := congrArg Subtype.val hb12
    change (a' : Module.Dual ℝ V) + (b₂ : Module.Dual ℝ V) = (b : Module.Dual ℝ V)
    have h4 : (a' : Module.Dual ℝ V) = (b : Module.Dual ℝ V) + (s : Module.Dual ℝ V) := by
      apply add_left_cancel (a := (q : Module.Dual ℝ V))
      rw [h1, ← h2, add_assoc]
    rw [h4, add_assoc, h3, add_zero]
  refine ⟨?_, ?_⟩
  · intro b b'
    rcases hkey b with ⟨a₁, s₁, d₁, hs₁, hb₁⟩
    rcases hkey b' with ⟨a₂, s₂, d₂, hs₂, hb₂⟩
    refine ⟨d₁ + d₂, a₁ + s₂, a₂ + s₁, ?_, ?_⟩
    · rw [map_add]
      calc
        u a₁ + u s₂ + (d₁ + d₂) = (u a₁ + d₁) + (u s₂ + d₂) := by abel
        _ = b + 0 := by rw [hb₁, hs₂]
        _ = b := add_zero b
    · rw [map_add]
      calc
        u a₂ + u s₁ + (d₁ + d₂) = (u a₂ + d₂) + (u s₁ + d₁) := by abel
        _ = b' + 0 := by rw [hb₂, hs₁]
        _ = b' := add_zero b'
  · intro b a a' haa'
    have ha_eq : a = a' := by
      apply Subtype.ext
      have h1 : (a : Module.Dual ℝ V) + (b : Module.Dual ℝ V) =
          (a' : Module.Dual ℝ V) + (b : Module.Dual ℝ V) := congrArg Subtype.val haa'
      exact add_right_cancel h1
    refine ⟨b, 0, ?_, ?_⟩
    · rw [map_zero, zero_add]
    · rw [ha_eq]

end Helpers

end OMA.S_mo_254047

theorem OMA.solution : type_of% @OMA.S_mo_254047.main := OMA.S_mo_254047.main_proof
