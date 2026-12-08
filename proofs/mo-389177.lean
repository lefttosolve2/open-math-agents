import OMAStatements.S_mo_389177
import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic.Abel

/-!
# Explicit Koszul homology isomorphism `F_i ⊗_R k ≃ H_i(K_• ⊗_R R/I)` and Künneth formula

For any commutative ring `R` and regular sequence `x : Fin d → R` generating a maximal ideal `𝔪`
with residue field `k = R ⧸ 𝔪`, we construct the explicit natural isomorphism
`Φ : F_i ⊗_R k ≃ H_i(K_•(x) ⊗_R R/I)` via double-complex Koszul staircase lifts through
`F_• ⊗_R K_•(x)`, verify that it sends any free `R`-basis of `F_i` to an explicit `k`-basis of
`H_i(K_•(x) ⊗_R R/I)`, prove that the total tensor product `Tot(F_• ⊗_R G_•)` is a minimal free
resolution of `R ⧸ (I + J)` whenever `Tor_{>0}^R(R/I, R/J) = 0`, establish multiplicativity of `Φ`
with respect to the exterior wedge product on Koszul homology via the graded Leibniz rule and
bidegree-signed combined staircases, and deduce the Künneth isomorphism on Koszul homology.
-/

open scoped BigOperators TensorProduct

namespace Mo389177

open OMA.S_mo_389177

universe u

/-! ### 1. Koszul differential, exterior wedge Leibniz rule, and residue annihilation -/

lemma koszulDiff_apply {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ)
    (c : KoszulChain M d (p + 1)) (T : KoszulIdx d p) :
    koszulDiff x M p c T =
      ∑ j : Fin d,
        if hj : j ∉ T.1 then
          ((-1 : ℤ) ^ signBefore T.1 j) •
            (x j • c ⟨insert j T.1,
              (Finset.card_insert_of_notMem hj).trans (congrArg (· + 1) T.2)⟩)
        else 0 := by
  simp only [koszulDiff, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    by_cases hj : j ∉ T.1
    · rw [dif_pos hj, dif_pos hj]; rfl
    · simp [dif_neg hj]

lemma koszulDiff_map {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (p : ℕ) (c : KoszulChain M d (p + 1)) :
    koszulDiff x N p (f ∘ c) = f ∘ koszulDiff x M p c := by
  ext T
  simp only [Function.comp_apply, koszulDiff_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    split_ifs <;> simp [map_zsmul, map_smul]

lemma signBefore_insert {d : ℕ} (S : Finset (Fin d)) {j k : Fin d} (hj : j ∉ S) :
    signBefore (insert j S) k = signBefore S k + if j < k then 1 else 0 := by
  unfold signBefore
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hj])]
  · simp

lemma neg_one_pow_eq {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

lemma neg_one_pow_add_eq_zero {a b : ℕ} (h : (a + b) % 2 = 1) :
    (-1 : ℤ) ^ a + (-1 : ℤ) ^ b = 0 := by
  have hb : b % 2 = (a + 1) % 2 := by omega
  rw [neg_one_pow_eq hb, pow_succ]; ring

lemma koszulDiff_comp_apply {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ) (c : KoszulChain M d (p + 2)) :
    koszulDiff x M p (koszulDiff x M (p + 1) c) = 0 := by
  ext U
  simp only [Pi.zero_apply, koszulDiff_apply]
  have hterm : ∀ j : Fin d,
      (if hj : j ∉ U.1 then
        ((-1 : ℤ) ^ signBefore U.1 j) • (x j •
          ∑ k : Fin d,
            if hk : k ∉ insert j U.1 then
              ((-1 : ℤ) ^ signBefore (insert j U.1) k) •
                (x k • c ⟨insert k (insert j U.1),
                  (Finset.card_insert_of_notMem hk).trans
                    (congrArg (· + 1) ((Finset.card_insert_of_notMem hj).trans
                      (congrArg (· + 1) U.2)))⟩)
            else 0)
      else 0) =
      ∑ k : Fin d,
        if h : j ∉ U.1 ∧ k ∉ U.1 ∧ k ≠ j then
          ((-1 : ℤ) ^ (signBefore U.1 j + signBefore (insert j U.1) k)) •
            ((x j * x k) • c ⟨insert k (insert j U.1), by
              rw [Finset.card_insert_of_notMem (by simp [h.2.1, h.2.2]),
                Finset.card_insert_of_notMem h.1, U.2]⟩)
        else 0 := fun j => by
    by_cases hj : j ∉ U.1
    · rw [dif_pos hj, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∉ insert j U.1
      · have hk' : k ∉ U.1 ∧ k ≠ j := ⟨fun m => hk (Finset.mem_insert_of_mem m),
          fun e => hk (e ▸ Finset.mem_insert_self j U.1)⟩
        rw [dif_pos hk, dif_pos ⟨hj, hk'⟩, pow_add, mul_smul, mul_smul,
          smul_comm (x j) ((-1 : ℤ) ^ _)]
      · rw [dif_neg hk, dif_neg (fun h => hk (by simp [h.2.1, h.2.2])), smul_zero, smul_zero]
    · rw [dif_neg hj, Finset.sum_eq_zero fun k _ => dif_neg fun h => hj h.1]
  simp_rw [hterm, ← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Prod.ext rfl rfl)
  · rintro ⟨j, k⟩ _
    by_cases h : j ∉ U.1 ∧ k ∉ U.1 ∧ k ≠ j
    · have h' : k ∉ U.1 ∧ j ∉ U.1 ∧ j ≠ k := ⟨h.2.1, h.1, h.2.2.symm⟩
      simp only [dif_pos h, dif_pos h']
      have hc1 : (insert j (insert k U.1)).card = p + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.2.symm]),
          Finset.card_insert_of_notMem h.2.1, U.2]
      have hc2 : (insert k (insert j U.1)).card = p + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [h.2.1, h.2.2]),
          Finset.card_insert_of_notMem h.1, U.2]
      have hc : (⟨insert j (insert k U.1), hc1⟩ : KoszulIdx d (p + 2)) =
          ⟨insert k (insert j U.1), hc2⟩ := Subtype.ext (Finset.insert_comm j k U.1)
      rw [hc, mul_comm (x k) (x j), ← add_zsmul, neg_one_pow_add_eq_zero, zero_zsmul]
      rw [signBefore_insert U.1 h.1, signBefore_insert U.1 h.2.1]
      rcases lt_or_gt_of_ne h.2.2 with hkj | hjk
      · simp [hkj, not_lt.mpr hkj.le]; omega
      · simp [hjk, not_lt.mpr hjk.le]; omega
    · simp [dif_neg h, dif_neg (fun g : k ∉ U.1 ∧ j ∉ U.1 ∧ j ≠ k => h ⟨g.2.1, g.1, g.2.2.symm⟩)]
  · rintro ⟨j, k⟩ _ hne hp
    have hkj : k = j := congrArg Prod.fst hp
    exact hne (by simp [hkj])


def singleChain {d p : ℕ} {M : Type u} [Zero M] (S : KoszulIdx d p) (m : M) :
    KoszulChain M d p :=
  fun T => if T = S then m else 0

lemma chain_eq_sum_single {d p : ℕ} {M : Type u} [AddCommGroup M] (c : KoszulChain M d p) :
    c = ∑ S : KoszulIdx d p, singleChain S (c S) := by
  ext T; simp [singleChain]

lemma koszulDiff_single {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ)
    (S : KoszulIdx d (p + 1)) (m : M) :
    koszulDiff x M p (singleChain S m) =
      ∑ j : {j : Fin d // j ∈ S.1},
        ((-1 : ℤ) ^ signBefore S.1 j.1) •
          singleChain ⟨S.1.erase j.1, by rw [Finset.card_erase_of_mem j.2, S.2]; rfl⟩
            (x j.1 • m) := by
  ext T
  simp only [koszulDiff_apply, singleChain, Finset.sum_apply, Pi.smul_apply, smul_ite, smul_zero]
  trans (∑ j ∈ Finset.univ.filter (fun j : Fin d => j ∈ S.1),
    if T.1 = S.1.erase j then ((-1 : ℤ) ^ signBefore S.1 j) • (x j • m) else 0)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ T.1
    · rw [dif_pos hj]
      by_cases heq : insert j T.1 = S.1
      · have hjS : j ∈ S.1 := heq ▸ Finset.mem_insert_self j T.1
        have hTe : T.1 = S.1.erase j := by rw [← heq, Finset.erase_insert hj]
        have hsb : signBefore S.1 j = signBefore T.1 j := by
          rw [← heq, signBefore_insert T.1 hj]; simp
        simp [hjS, hTe, hsb]
      · have hne : T.1 ≠ S.1.erase j := by
          intro hTe
          by_cases hjS : j ∈ S.1
          · exact heq (by rw [hTe, Finset.insert_erase hjS])
          · have : T.1.card = p + 1 := by rw [hTe, Finset.erase_eq_of_notMem hjS, S.2]
            exact absurd T.2 (by omega)
        simp [Subtype.ext_iff, heq, hne]
    · rw [dif_neg hj]
      have hne : T.1 ≠ S.1.erase j := fun hTe =>
        hj (hTe ▸ Finset.notMem_erase j S.1)
      simp [hne]
  · have : Finset.univ.filter (fun j : Fin d => j ∈ S.1) = S.1 := by ext j; simp
    rw [this, ← Finset.sum_attach (s := S.1)]
    refine Finset.sum_congr rfl fun j _ => by simp [Subtype.ext_iff]

def wedgeWith {R : Type u} [CommRing R] {d : ℕ}
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {p q n : ℕ} (hpq : p + q = n) :
    KoszulChain M₁ d p →ₗ[R] KoszulChain M₂ d q →ₗ[R] KoszulChain M₃ d n where
  toFun u :=
    { toFun := fun v S =>
        ∑ A : {A : Finset (Fin d) // A ∈ S.1.powersetCard p},
          ((-1 : ℤ) ^ wedgeInv A.1 (S.1 \ A.1)) •
            B (u ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩)
              (v ⟨S.1 \ A.1, by
                have hA := Finset.mem_powersetCard.mp A.2
                rw [Finset.card_sdiff_of_subset hA.1, S.2, hA.2]; omega⟩)
      map_add' := fun v₁ v₂ => by ext S; simp [Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext S; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => smul_comm _ r _ }
  map_add' u₁ u₂ := by ext v S; simp [Finset.sum_add_distrib]
  map_smul' r u := LinearMap.ext fun v => funext fun S => by
    change (∑ A : {A : Finset (Fin d) // A ∈ S.1.powersetCard p},
        ((-1 : ℤ) ^ wedgeInv A.1 (S.1 \ A.1)) •
          B (r • u ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩) (v ⟨S.1 \ A.1, _⟩)) =
      r • ∑ A : {A : Finset (Fin d) // A ∈ S.1.powersetCard p},
        ((-1 : ℤ) ^ wedgeInv A.1 (S.1 \ A.1)) •
          B (u ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩) (v ⟨S.1 \ A.1, _⟩)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    exact smul_comm ((-1 : ℤ) ^ wedgeInv A.1 (S.1 \ A.1)) r _

lemma wedgeWith_single {R : Type u} [CommRing R] {d : ℕ}
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {p q n : ℕ} (hpq : p + q = n)
    (P : KoszulIdx d p) (m₁ : M₁) (Q : KoszulIdx d q) (m₂ : M₂) :
    wedgeWith B hpq (singleChain P m₁) (singleChain Q m₂) =
      if h : Disjoint P.1 Q.1 then
        ((-1 : ℤ) ^ wedgeInv P.1 Q.1) •
          singleChain ⟨P.1 ∪ Q.1, by rw [Finset.card_union_of_disjoint h, P.2, Q.2, hpq]⟩
            (B m₁ m₂)
      else 0 := by
  ext S
  simp only [wedgeWith, LinearMap.coe_mk, AddHom.coe_mk, singleChain]
  have hcell : ∀ A : {A : Finset (Fin d) // A ∈ S.1.powersetCard p},
      B (if (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ : KoszulIdx d p) = P then m₁ else 0)
        (if (⟨S.1 \ A.1, by
          have hA := Finset.mem_powersetCard.mp A.2
          rw [Finset.card_sdiff_of_subset hA.1, S.2, hA.2]; omega⟩ : KoszulIdx d q) = Q
          then m₂ else 0) =
      if A.1 = P.1 ∧ S.1 \ A.1 = Q.1 then B m₁ m₂ else 0 := fun A => by
    by_cases h1 : A.1 = P.1 <;> by_cases h2 : S.1 \ A.1 = Q.1 <;>
      simp_all [Subtype.ext_iff, map_zero]
  simp_rw [hcell]
  by_cases h : Disjoint P.1 Q.1
  · rw [dif_pos h, Pi.smul_apply]
    simp only [singleChain, smul_ite, smul_zero]
    by_cases hS : S.1 = P.1 ∪ Q.1
    · have hmem : P.1 ∈ S.1.powersetCard p :=
        Finset.mem_powersetCard.mpr ⟨hS ▸ Finset.subset_union_left, P.2⟩
      rw [if_pos (Subtype.ext hS), Finset.sum_eq_single ⟨P.1, hmem⟩]
      · have hsd : S.1 \ P.1 = Q.1 := by rw [hS]; exact Finset.union_sdiff_cancel_left h
        simp [hsd]
      · intro A _ hne
        rw [if_neg fun g => hne (Subtype.ext g.1)]
      · intro hf; exact absurd (Finset.mem_univ _) hf
    · rw [if_neg (fun e => hS (congrArg Subtype.val e))]
      refine Finset.sum_eq_zero fun A _ => ?_
      rw [if_neg]; rintro ⟨h1, h2⟩
      exact hS (by rw [← h1, ← h2, Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1])
  · rw [dif_neg h, Pi.zero_apply]
    refine Finset.sum_eq_zero fun A _ => ?_
    rw [if_neg, smul_zero]; rintro ⟨h1, h2⟩
    exact h (by rw [← h1, ← h2]; exact disjoint_sdiff_self_right)

lemma wedgeInv_erase_left {d : ℕ} {A B : Finset (Fin d)} {j : Fin d} (hj : j ∈ A) :
    wedgeInv A B = wedgeInv (A.erase j) B + signBefore B j := by
  have hdisj : Disjoint (((A.erase j ×ˢ B).filter fun p => p.2 < p.1))
      ((({j} : Finset (Fin d)) ×ˢ B).filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a1 := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
    have a2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
    exact (Finset.mem_erase.mp a1).1 a2
  have hun : ((A ×ˢ B).filter fun p => p.2 < p.1) =
      ((A.erase j ×ˢ B).filter fun p => p.2 < p.1) ∪
        ((({j} : Finset (Fin d)) ×ˢ B).filter fun p => p.2 < p.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_erase,
      Finset.mem_singleton]
    by_cases haj : a = j
    · subst haj; simp [hj]
    · simp [haj]
  unfold wedgeInv signBefore
  rw [hun, Finset.card_union_of_disjoint hdisj]
  congr 1
  refine Finset.card_bij (fun p _ => p.2)
    (fun ⟨a, b⟩ hp => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
      exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩)
    (fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 e => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact Prod.ext (h1.1.1.trans h2.1.1.symm) e)
    (fun b hb => ⟨(j, b), by
      simp only [Finset.mem_filter] at hb; simp [hb.1, hb.2], rfl⟩)

lemma wedgeInv_erase_right {d : ℕ} {A B : Finset (Fin d)} {j : Fin d} (hj : j ∈ B) :
    wedgeInv A B = wedgeInv A (B.erase j) + (A.filter (j < ·)).card := by
  have hdisj : Disjoint (((A ×ˢ B.erase j).filter fun p => p.2 < p.1))
      ((A ×ˢ ({j} : Finset (Fin d))).filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a1 := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
    have a2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
    exact (Finset.mem_erase.mp a1).1 a2
  have hun : ((A ×ˢ B).filter fun p => p.2 < p.1) =
      ((A ×ˢ B.erase j).filter fun p => p.2 < p.1) ∪
        ((A ×ˢ ({j} : Finset (Fin d))).filter fun p => p.2 < p.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_erase,
      Finset.mem_singleton]
    by_cases hbj : b = j
    · subst hbj; simp [hj]
    · simp [hbj]
  unfold wedgeInv
  rw [hun, Finset.card_union_of_disjoint hdisj]
  congr 1
  refine Finset.card_bij (fun p _ => p.1)
    (fun ⟨a, b⟩ hp => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
      exact ⟨hp.1.1, hp.1.2 ▸ hp.2⟩)
    (fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 e => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact Prod.ext e (h1.1.2.trans h2.1.2.symm))
    (fun a ha => ⟨(a, j), by
      simp only [Finset.mem_filter] at ha; simp [ha.1, ha.2], rfl⟩)

lemma card_lt_add_card_gt {d : ℕ} (A : Finset (Fin d)) {j : Fin d} (hj : j ∉ A) :
    signBefore A j + (A.filter (j < ·)).card = A.card := by
  unfold signBefore
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun ha => ?_⟩
    rcases lt_or_gt_of_ne (fun e : a = j => hj (e ▸ ha)) with h | h
    · exact Or.inl ⟨ha, h⟩
    · exact Or.inr ⟨ha, h⟩
  · rw [Finset.disjoint_left]; intro a h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

def leibnizLeft {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) :
    ∀ {p q n : ℕ}, p + q = n + 1 →
      KoszulChain M₁ d p →ₗ[R] KoszulChain M₂ d q →ₗ[R] KoszulChain M₃ d n
  | 0, _, _, _ => 0
  | p' + 1, _, _, hpq =>
      (wedgeWith B (by omega : p' + _ = _)).comp (koszulDiff x M₁ p')

def leibnizRight {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) :
    ∀ {p q n : ℕ}, p + q = n + 1 →
      KoszulChain M₁ d p →ₗ[R] KoszulChain M₂ d q →ₗ[R] KoszulChain M₃ d n
  | _, 0, _, _ => 0
  | p, q' + 1, _, hpq =>
      ((-1 : ℤ) ^ p) • (wedgeWith B (by omega : p + q' = _)).compl₂ (koszulDiff x M₂ q')

lemma koszulDiff_wedgeWith {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {p q n : ℕ} (hpq : p + q = n + 1)
    (u : KoszulChain M₁ d p) (v : KoszulChain M₂ d q) :
    koszulDiff x M₃ n (wedgeWith B hpq u v) =
      leibnizLeft x B hpq u v + leibnizRight x B hpq u v := by
  suffices hsingle : ∀ (P : KoszulIdx d p) (m₁ : M₁) (Q : KoszulIdx d q) (m₂ : M₂),
      koszulDiff x M₃ n (wedgeWith B hpq (singleChain P m₁) (singleChain Q m₂)) =
        leibnizLeft x B hpq (singleChain P m₁) (singleChain Q m₂) +
          leibnizRight x B hpq (singleChain P m₁) (singleChain Q m₂) by
    rw [chain_eq_sum_single u, chain_eq_sum_single v]
    have hsum : ∀ (L : KoszulChain M₁ d p →ₗ[R] KoszulChain M₂ d q →ₗ[R]
        KoszulChain M₃ d n),
        L (∑ P, singleChain P (u P)) (∑ Q, singleChain Q (v Q)) =
          ∑ P, ∑ Q, L (singleChain P (u P)) (singleChain Q (v Q)) := fun L => by
      simp only [map_sum, LinearMap.sum_apply]; exact Finset.sum_comm
    have hsumL : koszulDiff x M₃ n
        (wedgeWith B hpq (∑ P, singleChain P (u P)) (∑ Q, singleChain Q (v Q))) =
        ∑ P, ∑ Q, koszulDiff x M₃ n
          (wedgeWith B hpq (singleChain P (u P)) (singleChain Q (v Q))) := by
      simp only [map_sum, LinearMap.sum_apply]; exact Finset.sum_comm
    rw [hsumL, hsum (leibnizLeft x B hpq), hsum (leibnizRight x B hpq),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Q _ => hsingle P (u P) Q (v Q)
  intro P m₁ Q m₂
  rw [wedgeWith_single]
  have hL : leibnizLeft x B hpq (singleChain P m₁) (singleChain Q m₂) =
      ∑ j : {j : Fin d // j ∈ P.1},
        if hd : Disjoint (P.1.erase j.1) Q.1 then
          ((-1 : ℤ) ^ (signBefore P.1 j.1 + wedgeInv (P.1.erase j.1) Q.1)) •
            singleChain ⟨P.1.erase j.1 ∪ Q.1, by
              have hP := P.2; have hQ := Q.2
              have hpos : 1 ≤ P.1.card := Finset.card_pos.mpr ⟨j.1, j.2⟩
              rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem j.2]; omega⟩
              (x j.1 • B m₁ m₂)
        else 0 := by
    cases p with
    | zero =>
      symm; refine Finset.sum_eq_zero fun j _ => ?_
      exact absurd (Finset.card_eq_zero.mp P.2 ▸ j.2) (Finset.notMem_empty j.1)
    | succ p' =>
      simp only [leibnizLeft, LinearMap.comp_apply, koszulDiff_single, map_sum,
        LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply, wedgeWith_single]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hd
      · simp [map_smul, LinearMap.smul_apply, pow_add, mul_smul]
      · simp
  have hR : leibnizRight x B hpq (singleChain P m₁) (singleChain Q m₂) =
      ∑ j : {j : Fin d // j ∈ Q.1},
        if hd : Disjoint P.1 (Q.1.erase j.1) then
          ((-1 : ℤ) ^ (p + signBefore Q.1 j.1 + wedgeInv P.1 (Q.1.erase j.1))) •
            singleChain ⟨P.1 ∪ Q.1.erase j.1, by
              have hP := P.2; have hQ := Q.2
              have hpos : 1 ≤ Q.1.card := Finset.card_pos.mpr ⟨j.1, j.2⟩
              rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem j.2]; omega⟩
              (x j.1 • B m₁ m₂)
        else 0 := by
    cases q with
    | zero =>
      symm; refine Finset.sum_eq_zero fun j _ => ?_
      exact absurd (Finset.card_eq_zero.mp Q.2 ▸ j.2) (Finset.notMem_empty j.1)
    | succ q' =>
      simp only [leibnizRight, LinearMap.smul_apply, LinearMap.compl₂_apply, koszulDiff_single,
        map_sum, map_zsmul, wedgeWith_single, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hd
      · simp [map_smul, pow_add, mul_smul]
      · simp
  rw [hL, hR]
  by_cases h : Disjoint P.1 Q.1
  · rw [dif_pos h, map_zsmul, koszulDiff_single, Finset.smul_sum]
    have hcardU : ∀ {j : Fin d}, j ∈ P.1 ∪ Q.1 → ((P.1 ∪ Q.1).erase j).card = n := fun hj => by
      rw [Finset.card_erase_of_mem hj, Finset.card_union_of_disjoint h, P.2, Q.2, hpq]
      exact Nat.add_sub_cancel n 1
    have hsplit : ∑ j : {j : Fin d // j ∈ P.1 ∪ Q.1},
        ((-1 : ℤ) ^ wedgeInv P.1 Q.1) • ((-1 : ℤ) ^ signBefore (P.1 ∪ Q.1) j.1) •
          singleChain ⟨(P.1 ∪ Q.1).erase j.1, hcardU j.2⟩
            (x j.1 • B m₁ m₂) =
      (∑ j ∈ P.1.attach,
        ((-1 : ℤ) ^ (wedgeInv P.1 Q.1 + signBefore (P.1 ∪ Q.1) j.1)) •
          singleChain ⟨(P.1 ∪ Q.1).erase j.1, hcardU (Finset.mem_union_left Q.1 j.2)⟩
            (x j.1 • B m₁ m₂)) +
      (∑ j ∈ Q.1.attach,
        ((-1 : ℤ) ^ (wedgeInv P.1 Q.1 + signBefore (P.1 ∪ Q.1) j.1)) •
          singleChain ⟨(P.1 ∪ Q.1).erase j.1, hcardU (Finset.mem_union_right P.1 j.2)⟩
            (x j.1 • B m₁ m₂)) := by
      let g : Fin d → KoszulChain M₃ d n := fun j =>
        if hj : j ∈ P.1 ∪ Q.1 then
          ((-1 : ℤ) ^ (wedgeInv P.1 Q.1 + signBefore (P.1 ∪ Q.1) j)) •
            singleChain ⟨(P.1 ∪ Q.1).erase j, hcardU hj⟩ (x j • B m₁ m₂)
        else 0
      have h1 : (∑ j : {j : Fin d // j ∈ P.1 ∪ Q.1},
          ((-1 : ℤ) ^ wedgeInv P.1 Q.1) • ((-1 : ℤ) ^ signBefore (P.1 ∪ Q.1) j.1) •
            singleChain ⟨(P.1 ∪ Q.1).erase j.1, hcardU j.2⟩ (x j.1 • B m₁ m₂)) =
          ∑ j ∈ P.1 ∪ Q.1, g j := by
        rw [← Finset.sum_attach (s := P.1 ∪ Q.1)]
        exact Finset.sum_congr rfl fun j _ => by
          dsimp only [g]; rw [dif_pos j.2, pow_add, mul_smul]
      rw [h1, Finset.sum_union h, ← Finset.sum_attach (s := P.1), ← Finset.sum_attach (s := Q.1)]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by
          dsimp only [g]; rw [dif_pos (Finset.mem_union_left Q.1 j.2)]
      · exact Finset.sum_congr rfl fun j _ => by
          dsimp only [g]; rw [dif_pos (Finset.mem_union_right P.1 j.2)]
    rw [hsplit]
    have hsbU : ∀ j : Fin d, signBefore (P.1 ∪ Q.1) j = signBefore P.1 j + signBefore Q.1 j := by
      intro j; unfold signBefore
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hd : Disjoint (P.1.erase j.1) Q.1 := Disjoint.mono_left (Finset.erase_subset _ _) h
      have hjQ : j.1 ∉ Q.1 := Finset.disjoint_left.mp h j.2
      have her : (P.1 ∪ Q.1).erase j.1 = P.1.erase j.1 ∪ Q.1 := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hjQ]
      have hidx : (⟨(P.1 ∪ Q.1).erase j.1, hcardU (Finset.mem_union_left Q.1 j.2)⟩ :
          KoszulIdx d n) = ⟨P.1.erase j.1 ∪ Q.1, her ▸ hcardU (Finset.mem_union_left Q.1 j.2)⟩ :=
        Subtype.ext her
      rw [dif_pos hd, hidx]
      congr 1; apply neg_one_pow_eq
      rw [hsbU, wedgeInv_erase_left j.2]; omega
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hd : Disjoint P.1 (Q.1.erase j.1) := Disjoint.mono_right (Finset.erase_subset _ _) h
      have hjP : j.1 ∉ P.1 := Finset.disjoint_right.mp h j.2
      have her : (P.1 ∪ Q.1).erase j.1 = P.1 ∪ Q.1.erase j.1 := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hjP]
      have hidx : (⟨(P.1 ∪ Q.1).erase j.1, hcardU (Finset.mem_union_right P.1 j.2)⟩ :
          KoszulIdx d n) = ⟨P.1 ∪ Q.1.erase j.1, her ▸ hcardU (Finset.mem_union_right P.1 j.2)⟩ :=
        Subtype.ext her
      rw [dif_pos hd, hidx]
      congr 1; apply neg_one_pow_eq
      have hcard := card_lt_add_card_gt P.1 hjP
      have hP2 : P.1.card = p := P.2
      rw [hsbU, wedgeInv_erase_right j.2]; omega
  · rw [dif_neg h, map_zero]
    obtain ⟨j₀, hj₀P, hj₀Q⟩ := Finset.not_disjoint_iff.mp h
    by_cases huniq : Disjoint (P.1.erase j₀) Q.1
    · have huniq' : Disjoint P.1 (Q.1.erase j₀) := by
        rw [Finset.disjoint_left]; intro a haP haQ
        have ha := Finset.mem_erase.mp haQ
        exact Finset.disjoint_left.mp huniq (Finset.mem_erase.mpr ⟨ha.1, haP⟩) ha.2
      rw [Finset.sum_eq_single ⟨j₀, hj₀P⟩, Finset.sum_eq_single ⟨j₀, hj₀Q⟩,
        dif_pos huniq, dif_pos huniq']
      · have hun : P.1.erase j₀ ∪ Q.1 = P.1 ∪ Q.1.erase j₀ := by
          ext a; by_cases ha : a = j₀ <;> simp [ha, hj₀P, hj₀Q]
        have hcL : (P.1.erase j₀ ∪ Q.1).card = n := by
          have hP := P.2; have hQ := Q.2
          have hpos : 1 ≤ P.1.card := Finset.card_pos.mpr ⟨j₀, hj₀P⟩
          rw [Finset.card_union_of_disjoint huniq, Finset.card_erase_of_mem hj₀P]; omega
        have hidx : (⟨P.1.erase j₀ ∪ Q.1, hcL⟩ : KoszulIdx d n) =
            ⟨P.1 ∪ Q.1.erase j₀, hun ▸ hcL⟩ := Subtype.ext hun
        rw [hidx, ← add_zsmul, neg_one_pow_add_eq_zero, zero_zsmul]
        have h1 : wedgeInv (P.1.erase j₀) Q.1 =
            wedgeInv (P.1.erase j₀) (Q.1.erase j₀) + ((P.1.erase j₀).filter (j₀ < ·)).card :=
          wedgeInv_erase_right hj₀Q
        have h2 : wedgeInv P.1 (Q.1.erase j₀) =
            wedgeInv (P.1.erase j₀) (Q.1.erase j₀) + signBefore (Q.1.erase j₀) j₀ :=
          wedgeInv_erase_left hj₀P
        have hsbP : signBefore P.1 j₀ = signBefore (P.1.erase j₀) j₀ := by
          unfold signBefore; congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun g => ⟨⟨ne_of_lt g.2, g.1⟩, g.2⟩, fun g => ⟨g.1.2, g.2⟩⟩
        have hsbQ : signBefore Q.1 j₀ = signBefore (Q.1.erase j₀) j₀ := by
          unfold signBefore; congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun g => ⟨⟨ne_of_lt g.2, g.1⟩, g.2⟩, fun g => ⟨g.1.2, g.2⟩⟩
        have hcard := card_lt_add_card_gt (P.1.erase j₀) (Finset.notMem_erase j₀ P.1)
        have hPc : (P.1.erase j₀).card + 1 = p := by
          have hP2 : P.1.card = p := P.2
          have hpos : 1 ≤ P.1.card := Finset.card_pos.mpr ⟨j₀, hj₀P⟩
          rw [Finset.card_erase_of_mem hj₀P]; omega
        rw [h1, h2, hsbP, hsbQ]; omega
      · intro j _ hne
        refine dif_neg (Finset.not_disjoint_iff.mpr ⟨j₀, hj₀P,
          Finset.mem_erase.mpr ⟨fun e => hne (Subtype.ext e.symm), hj₀Q⟩⟩)
      · intro hf; exact absurd (Finset.mem_univ _) hf
      · intro j _ hne
        refine dif_neg (Finset.not_disjoint_iff.mpr ⟨j₀,
          Finset.mem_erase.mpr ⟨fun e => hne (Subtype.ext e.symm), hj₀P⟩, hj₀Q⟩)
      · intro hf; exact absurd (Finset.mem_univ _) hf
    · obtain ⟨j₁, hj₁P, hj₁Q⟩ := Finset.not_disjoint_iff.mp huniq
      have hne01 : j₁ ≠ j₀ := (Finset.mem_erase.mp hj₁P).1
      have hj₁P' : j₁ ∈ P.1 := (Finset.mem_erase.mp hj₁P).2
      symm; rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro j _
        refine dif_neg ?_
        by_cases hj : j.1 = j₀
        · exact Finset.not_disjoint_iff.mpr ⟨j₁, hj₁P', Finset.mem_erase.mpr ⟨hj ▸ hne01, hj₁Q⟩⟩
        · exact Finset.not_disjoint_iff.mpr ⟨j₀, hj₀P, Finset.mem_erase.mpr ⟨Ne.symm hj, hj₀Q⟩⟩
      · intro j _
        refine dif_neg ?_
        by_cases hj : j.1 = j₀
        · exact Finset.not_disjoint_iff.mpr ⟨j₁, Finset.mem_erase.mpr ⟨hj ▸ hne01, hj₁P'⟩, hj₁Q⟩
        · exact Finset.not_disjoint_iff.mpr ⟨j₀, Finset.mem_erase.mpr ⟨Ne.symm hj, hj₀P⟩, hj₀Q⟩

lemma param_smul_cycle_mem_range {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (M : Type u) [AddCommGroup M] [Module R M] (i : ℕ)
    {c : KoszulChain M d i} (hc : c ∈ koszulCycles x M i)
    {r : R} (hr : r ∈ paramIdeal x) :
    r • c ∈ LinearMap.range (koszulDiff x M i) := by
  refine Submodule.span_induction ?_ ⟨0, by simp⟩
    (fun a b _ _ ha hb => by rw [add_smul]; exact Submodule.add_mem _ ha hb)
    (fun a b _ hb => by rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ a hb) hr
  rintro _ ⟨j, rfl⟩
  let ej : KoszulChain R d 1 := singleChain ⟨{j}, Finset.card_singleton j⟩ 1
  have hdej : koszulDiff x R 0 ej = singleChain ⟨∅, Finset.card_empty⟩ (x j) := by
    rw [koszulDiff_single]
    have hsb0 : signBefore ({j} : Finset (Fin d)) j = 0 := by
      unfold signBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha; simp [Finset.mem_singleton.mp ha]
    ext T; simp [Finset.univ_unique, hsb0, singleChain]
  have hw0 : wedgeWith (LinearMap.lsmul R M) (Nat.zero_add i)
      (singleChain ⟨∅, Finset.card_empty⟩ (x j)) c = x j • c := by
    ext S
    simp only [wedgeWith, LinearMap.coe_mk, AddHom.coe_mk, singleChain, Pi.smul_apply]
    have hmem : (∅ : Finset (Fin d)) ∈ S.1.powersetCard 0 := by simp
    rw [Finset.sum_eq_single ⟨∅, hmem⟩]
    · simp [wedgeInv]
    · intro A _ hne
      have : A.1 = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp A.2).2
      exact absurd (Subtype.ext this) hne
    · intro hf; exact absurd (Finset.mem_univ _) hf
  refine ⟨wedgeWith (LinearMap.lsmul R M) (Nat.add_comm 1 i) ej c, ?_⟩
  rw [koszulDiff_wedgeWith]
  have hL : leibnizLeft x (LinearMap.lsmul R M) (Nat.add_comm 1 i) ej c = x j • c := by
    simpa [leibnizLeft, hdej] using hw0
  have hR : leibnizRight x (LinearMap.lsmul R M) (Nat.add_comm 1 i) ej c = 0 := by
    cases i with
    | zero => rfl
    | succ i' =>
      have hc' : koszulDiff x M i' c = 0 := hc
      simp [leibnizRight, hc']
  rw [hL, hR, add_zero]

lemma param_annihilates_homology {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (I : Ideal R) (i : ℕ) {r : R} (hr : r ∈ paramIdeal x) (α : KoszulHomology x I i) :
    r • α = 0 := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact param_smul_cycle_mem_range x (R ⧸ I) i u.2 hr

def factorMulPairing {R : Type u} [CommRing R] {I J : Ideal R} :
    (R ⧸ I) →ₗ[R] (R ⧸ J) →ₗ[R] (R ⧸ (I ⊔ J)) :=
  ((LinearMap.mul R (R ⧸ (I ⊔ J))).comp
    (Ideal.Quotient.factorₐ R le_sup_left).toLinearMap).compl₂
    (Ideal.Quotient.factorₐ R le_sup_right).toLinearMap


lemma koszulWedge_mem_cycles {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    {I J : Ideal R} {p q n : ℕ} (hpq : p + q = n)
    (u : koszulCycles x (R ⧸ I) p) (v : koszulCycles x (R ⧸ J) q) :
    koszulWedgeChain hpq u.1 v.1 ∈ koszulCycles x (R ⧸ (I ⊔ J)) n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n' =>
    change koszulDiff x (R ⧸ (I ⊔ J)) n' (wedgeWith factorMulPairing hpq u.1 v.1) = 0
    rw [koszulDiff_wedgeWith]
    have hL : leibnizLeft x factorMulPairing hpq u.1 v.1 = 0 := by
      cases p with
      | zero => rfl
      | succ p' => have hu : koszulDiff x (R ⧸ I) p' u.1 = 0 := u.2; simp [leibnizLeft, hu]
    have hR : leibnizRight x factorMulPairing hpq u.1 v.1 = 0 := by
      cases q with
      | zero => rfl
      | succ q' => have hv : koszulDiff x (R ⧸ J) q' v.1 = 0 := v.2; simp [leibnizRight, hv]
    rw [hL, hR, add_zero]

def koszulHomologyWedgeRight {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    {I J : Ideal R} {p q n : ℕ} (hpq : p + q = n) (u : koszulCycles x (R ⧸ I) p) :
    KoszulHomology x J q →ₗ[R] KoszulHomology x (I ⊔ J) n :=
  Submodule.liftQ (koszulBoundaries x (R ⧸ J) q)
    { toFun := fun v => Submodule.Quotient.mk
        ⟨koszulWedgeChain hpq u.1 v.1, koszulWedge_mem_cycles x hpq u v⟩
      map_add' := fun v₁ v₂ => by
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
        exact map_add (wedgeWith factorMulPairing hpq u.1) v₁.1 v₂.1
      map_smul' := fun r v => by
        simp only [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1
        apply Subtype.ext
        exact map_smul (wedgeWith factorMulPairing hpq u.1) r v.1 }
    (by
      rintro v ⟨b, hb⟩
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Submodule.Quotient.mk_eq_zero]
      refine ⟨((-1 : ℤ) ^ p) • wedgeWith factorMulPairing (by omega : p + (q + 1) = n + 1)
        u.1 b, ?_⟩
      change koszulDiff x _ n _ = wedgeWith factorMulPairing hpq u.1 v.1
      rw [map_zsmul, koszulDiff_wedgeWith]
      have hL : leibnizLeft x factorMulPairing (by omega : p + (q + 1) = n + 1) u.1 b = 0 := by
        cases p with
        | zero => rfl
        | succ p' =>
          have hu : koszulDiff x (R ⧸ I) p' u.1 = 0 := u.2; simp [leibnizLeft, hu]
      rw [hL, zero_add]
      simp only [leibnizRight, LinearMap.smul_apply, LinearMap.compl₂_apply]
      rw [show koszulDiff x (R ⧸ J) q b = v.1 from hb, smul_smul, ← pow_add,
        show p + p = 2 * p by omega, pow_mul]
      simp)

def koszulHomologyWedge {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    {I J : Ideal R} {p q n : ℕ} (hpq : p + q = n) :
    KoszulHomology x I p →ₗ[R] KoszulHomology x J q →ₗ[R] KoszulHomology x (I ⊔ J) n :=
  Submodule.liftQ (koszulBoundaries x (R ⧸ I) p)
    { toFun := koszulHomologyWedgeRight x hpq
      map_add' := fun u₁ u₂ => LinearMap.ext fun vq => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ vq
        let B := koszulBoundaries x (R ⧸ (I ⊔ J)) n
        change Submodule.Quotient.mk (p := B)
            ⟨koszulWedgeChain hpq (u₁ + u₂).1 v.1, koszulWedge_mem_cycles x hpq (u₁ + u₂) v⟩ =
          Submodule.Quotient.mk (p := B)
            ⟨koszulWedgeChain hpq u₁.1 v.1, koszulWedge_mem_cycles x hpq u₁ v⟩ +
          Submodule.Quotient.mk (p := B)
            ⟨koszulWedgeChain hpq u₂.1 v.1, koszulWedge_mem_cycles x hpq u₂ v⟩
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
        exact LinearMap.congr_fun (map_add (wedgeWith factorMulPairing hpq) u₁.1 u₂.1) v.1
      map_smul' := fun r u => LinearMap.ext fun vq => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ vq
        let B := koszulBoundaries x (R ⧸ (I ⊔ J)) n
        simp only [LinearMap.smul_apply, RingHom.id_apply]
        change Submodule.Quotient.mk (p := B)
            ⟨koszulWedgeChain hpq (r • u).1 v.1, koszulWedge_mem_cycles x hpq (r • u) v⟩ =
          r • Submodule.Quotient.mk (p := B)
            ⟨koszulWedgeChain hpq u.1 v.1, koszulWedge_mem_cycles x hpq u v⟩
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
        exact LinearMap.congr_fun (map_smul (wedgeWith factorMulPairing hpq) r u.1) v.1 }
    (by
      rintro u ⟨b, hb⟩
      rw [LinearMap.mem_ker]; apply LinearMap.ext; intro vq
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ vq
      change Submodule.Quotient.mk (p := koszulBoundaries x (R ⧸ (I ⊔ J)) n)
        ⟨koszulWedgeChain hpq u.1 v.1, _⟩ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨wedgeWith factorMulPairing (by omega : (p + 1) + q = n + 1) b v.1, ?_⟩
      change koszulDiff x _ n _ = wedgeWith factorMulPairing hpq u.1 v.1
      rw [koszulDiff_wedgeWith]
      have hR : leibnizRight x factorMulPairing (by omega : (p + 1) + q = n + 1) b v.1 = 0 := by
        cases q with
        | zero => rfl
        | succ q' => have hv : koszulDiff x (R ⧸ J) q' v.1 = 0 := v.2; simp [leibnizRight, hv]
      rw [hR, add_zero]
      simp only [leibnizLeft, LinearMap.comp_apply]
      rw [show koszulDiff x (R ⧸ I) p b = u.1 from hb])

lemma isKoszulWedgeClass_homologyWedge {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    {I J : Ideal R} {p q n : ℕ} (hpq : p + q = n)
    (α : KoszulHomology x I p) (β : KoszulHomology x J q) :
    IsKoszulWedgeClass x hpq α β (koszulHomologyWedge x hpq α β) := by
  intro u v hu hv; subst hu; subst hv
  exact ⟨⟨koszulWedgeChain hpq u.1 v.1, koszulWedge_mem_cycles x hpq u v⟩, rfl, rfl⟩

/-! ### 2. Acyclicity of the Koszul complex of a regular sequence on free modules -/

def emptyIdx (d : ℕ) : KoszulIdx d 0 := ⟨∅, Finset.card_empty⟩

lemma koszulIdx_zero_eq {d : ℕ} (T : KoszulIdx d 0) : T = emptyIdx d :=
  Subtype.ext (Finset.card_eq_zero.mp T.2)

lemma range_koszulDiff_zero {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (M : Type u) [AddCommGroup M] [Module R M] (c : KoszulChain M d 0) :
    c ∈ LinearMap.range (koszulDiff x M 0) ↔
      c (emptyIdx d) ∈ paramIdeal x • (⊤ : Submodule R M) := by
  constructor
  · rintro ⟨b, rfl⟩
    simp only [koszulDiff_apply, emptyIdx, Finset.notMem_empty, not_false_eq_true, dif_pos]
    exact Submodule.sum_mem _ fun j _ =>
      zsmul_mem (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self j))
        Submodule.mem_top) _
  · intro hm
    suffices h : ∀ m ∈ paramIdeal x • (⊤ : Submodule R M),
        ∃ b : KoszulChain M d 1, koszulDiff x M 0 b (emptyIdx d) = m by
      obtain ⟨b, hb⟩ := h (c (emptyIdx d)) hm
      refine ⟨b, funext fun T => by rw [koszulIdx_zero_eq T, hb]⟩
    intro m hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro r hr y _
      refine Submodule.span_induction ?_ ⟨0, by simp⟩
        (fun a₁ a₂ _ _ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ =>
          ⟨b₁ + b₂, by rw [map_add, Pi.add_apply, hb₁, hb₂, add_smul]⟩)
        (fun a r' _ ⟨b, hb⟩ =>
          ⟨a • b, by rw [map_smul, Pi.smul_apply, hb, smul_eq_mul, mul_smul]⟩) hr
      rintro _ ⟨j, rfl⟩
      refine ⟨singleChain ⟨{j}, Finset.card_singleton j⟩ y, ?_⟩
      rw [koszulDiff_single]
      have hsb0 : signBefore ({j} : Finset (Fin d)) j = 0 := by
        unfold signBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a ha; simp [Finset.mem_singleton.mp ha]
      simp [Finset.univ_unique, hsb0, singleChain, emptyIdx]
    · rintro m₁ m₂ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
      exact ⟨b₁ + b₂, by rw [map_add, Pi.add_apply, hb₁, hb₂]⟩

lemma ideal_ofList_ofFn {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R) :
    Ideal.ofList (List.ofFn x) = paramIdeal x := by
  unfold Ideal.ofList paramIdeal; congr 1; ext r; simp

def restrictChain {M : Type u} {d p : ℕ} (c : KoszulChain M (d + 1) p) :
    KoszulChain M d p :=
  fun S => c ⟨S.1.map Fin.castSuccEmb, (Finset.card_map _).trans S.2⟩

def sliceChain {M : Type u} {d p : ℕ} (c : KoszulChain M (d + 1) (p + 1)) :
    KoszulChain M d p :=
  fun S => c ⟨insert (Fin.last d) (S.1.map Fin.castSuccEmb), by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, S.2]⟩

noncomputable def combineChain {M : Type u} {d p : ℕ}
    (c₀ : KoszulChain M d (p + 1)) (c₁ : KoszulChain M d p) :
    KoszulChain M (d + 1) (p + 1) :=
  fun S =>
    if h : Fin.last d ∈ S.1 then
      c₁ ⟨S.1.preimage Fin.castSucc (Fin.castSucc_injective d).injOn, by
        have hmap : (S.1.preimage Fin.castSucc (Fin.castSucc_injective d).injOn).map
            Fin.castSuccEmb = S.1.erase (Fin.last d) := by
          ext j; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply,
            Finset.mem_erase]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨Fin.castSucc_ne_last a, ha⟩
          · rintro ⟨hne, hj⟩; exact ⟨j.castPred hne, by simpa using hj, Fin.castSucc_castPred j hne⟩
        have := congrArg Finset.card hmap
        rw [Finset.card_map, Finset.card_erase_of_mem h, S.2] at this; exact this⟩
    else
      c₀ ⟨S.1.preimage Fin.castSucc (Fin.castSucc_injective d).injOn, by
        have hmap : (S.1.preimage Fin.castSucc (Fin.castSucc_injective d).injOn).map
            Fin.castSuccEmb = S.1 := by
          ext j; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
          refine ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hj => ?_⟩
          have hne : j ≠ Fin.last d := fun e => h (e ▸ hj)
          exact ⟨j.castPred hne, by simpa using hj, Fin.castSucc_castPred j hne⟩
        have := congrArg Finset.card hmap
        rw [Finset.card_map, S.2] at this; exact this⟩

lemma restrict_combine {M : Type u} {d p : ℕ}
    (c₀ : KoszulChain M d (p + 1)) (c₁ : KoszulChain M d p) :
    restrictChain (combineChain c₀ c₁) = c₀ := by
  ext S; simp only [restrictChain, combineChain]
  have hnot : Fin.last d ∉ S.1.map Fin.castSuccEmb := by simp
  rw [dif_neg hnot]; congr 1; ext a; simp

lemma slice_combine {M : Type u} {d p : ℕ}
    (c₀ : KoszulChain M d (p + 1)) (c₁ : KoszulChain M d p) :
    sliceChain (combineChain c₀ c₁) = c₁ := by
  ext S; simp only [sliceChain, combineChain, Finset.mem_insert_self, dif_pos]
  congr 1; ext a; simp [Fin.castSucc_ne_last]

lemma combine_restrict_slice {M : Type u} {d p : ℕ} (c : KoszulChain M (d + 1) (p + 1)) :
    combineChain (restrictChain c) (sliceChain c) = c := by
  ext S; simp only [combineChain, restrictChain, sliceChain]
  by_cases h : Fin.last d ∈ S.1
  · rw [dif_pos h]; congr 1; apply Subtype.ext; ext j
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
    constructor
    · rintro (rfl | ⟨a, ha, rfl⟩); exacts [h, ha]
    · intro hj
      by_cases hjl : j = Fin.last d
      · exact Or.inl hjl
      · exact Or.inr ⟨j.castPred hjl, by simpa using hj, Fin.castSucc_castPred j hjl⟩
  · rw [dif_neg h]; congr 1; apply Subtype.ext; ext j
    simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
    refine ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hj => ?_⟩
    have hjl : j ≠ Fin.last d := fun e => h (e ▸ hj)
    exact ⟨j.castPred hjl, by simpa using hj, Fin.castSucc_castPred j hjl⟩

lemma restrict_koszulDiff {R : Type u} [CommRing R] {d : ℕ} (x : Fin (d + 1) → R)
    (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ)
    (c : KoszulChain M (d + 1) (p + 1)) :
    restrictChain (koszulDiff x M p c) =
      koszulDiff (x ∘ Fin.castSucc) M p (restrictChain c) +
        ((-1 : ℤ) ^ p) • (x (Fin.last d) • sliceChain c) := by
  ext T
  simp only [restrictChain, sliceChain, koszulDiff_apply, Pi.add_apply, Pi.smul_apply,
    Function.comp_apply]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ T.1
    · have hj' : j.castSucc ∉ T.1.map Fin.castSuccEmb := by simp [hj]
      rw [dif_pos hj', dif_pos hj]
      have hsb : signBefore (T.1.map Fin.castSuccEmb) j.castSucc = signBefore T.1 j := by
        unfold signBefore
        rw [Finset.filter_map]
        exact Finset.card_map _
      rw [hsb]; congr 3; apply Subtype.ext; simp [Finset.map_insert]
    · have hj' : ¬ j.castSucc ∉ T.1.map Fin.castSuccEmb := by simp [hj]
      rw [dif_neg hj', dif_neg hj]
  · have hlast : Fin.last d ∉ T.1.map Fin.castSuccEmb := by simp
    rw [dif_pos hlast]
    have hsb : signBefore (T.1.map Fin.castSuccEmb) (Fin.last d) = p := by
      unfold signBefore
      have : (T.1.map Fin.castSuccEmb).filter (· < Fin.last d) = T.1.map Fin.castSuccEmb := by
        rw [Finset.filter_eq_self]; intro a ha
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha; exact Fin.castSucc_lt_last b
      rw [this, Finset.card_map, T.2]
    rw [hsb]

lemma slice_koszulDiff {R : Type u} [CommRing R] {d : ℕ} (x : Fin (d + 1) → R)
    (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ)
    (c : KoszulChain M (d + 1) (p + 2)) :
    sliceChain (koszulDiff x M (p + 1) c) =
      koszulDiff (x ∘ Fin.castSucc) M p (sliceChain c) := by
  ext T
  simp only [sliceChain, koszulDiff_apply, Function.comp_apply]
  rw [Fin.sum_univ_castSucc, dif_neg (not_not.mpr (Finset.mem_insert_self _ _)), add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∉ T.1
  · have hj' : j.castSucc ∉ insert (Fin.last d) (T.1.map Fin.castSuccEmb) := by
      simp [hj, Fin.castSucc_ne_last]
    rw [dif_pos hj', dif_pos hj]
    have hsb : signBefore (insert (Fin.last d) (T.1.map Fin.castSuccEmb)) j.castSucc =
        signBefore T.1 j := by
      rw [signBefore_insert _ (by simp), if_neg (not_lt.mpr (Fin.le_last _)), add_zero]
      unfold signBefore; rw [Finset.filter_map]; exact Finset.card_map _
    rw [hsb]; congr 3; apply Subtype.ext
    change insert j.castSucc (insert (Fin.last d) (T.1.map Fin.castSuccEmb)) =
      insert (Fin.last d) ((insert j T.1).map Fin.castSuccEmb)
    rw [Finset.map_insert]; exact Finset.insert_comm _ _ _
  · have hj' : ¬ j.castSucc ∉ insert (Fin.last d) (T.1.map Fin.castSuccEmb) := by simp [hj]
    rw [dif_neg hj', dif_neg hj]

lemma koszul_exact_of_weaklyRegular {R : Type u} [CommRing R] :
    ∀ (d : ℕ) (x : Fin d → R) (M : Type u) [AddCommGroup M] [Module R M],
      RingTheory.Sequence.IsWeaklyRegular M (List.ofFn x) →
      ∀ (p : ℕ) (c : KoszulChain M d (p + 1)),
        koszulDiff x M p c = 0 → ∃ b : KoszulChain M d (p + 2), koszulDiff x M (p + 1) b = c
  | 0, x, M, _, _, _, p, c, _ =>
    ⟨0, funext fun S => by
      have h1 : S.1.card ≤ 0 := by simpa using Finset.card_le_univ S.1
      exact absurd S.2 (by omega)⟩
  | d + 1, x, M, _, _, hreg, p, c, hc => by
    let x' : Fin d → R := x ∘ Fin.castSucc
    have hx' : RingTheory.Sequence.IsWeaklyRegular M (List.ofFn x') := by
      refine ⟨fun i hi => ?_⟩
      have hid : i < d := by simpa using hi
      have hi' : i < (List.ofFn x).length := by simp; omega
      have htake : (List.ofFn x').take i = (List.ofFn x).take i := by
        apply List.ext_getElem (by simp; omega)
        intro k hk1 hk2; simp only [List.getElem_take, List.getElem_ofFn]; rfl
      have hget : (List.ofFn x')[i] = (List.ofFn x)[i] := by
        simp only [List.getElem_ofFn]; rfl
      rw [htake, hget]; exact hreg.regular_mod_prev i hi'
    have hlast : IsSMulRegular (M ⧸ (paramIdeal x' • (⊤ : Submodule R M))) (x (Fin.last d)) := by
      have hd : d < (List.ofFn x).length := by simp
      have h0 := hreg.regular_mod_prev d hd
      have htake : (List.ofFn x).take d = List.ofFn x' := by
        apply List.ext_getElem (by simp)
        intro k hk1 hk2; simp only [List.getElem_take, List.getElem_ofFn]; rfl
      have hget : (List.ofFn x)[d] = x (Fin.last d) := by
        simp only [List.getElem_ofFn]; rfl
      rw [htake, ideal_ofList_ofFn, hget] at h0; exact h0
    have hrest : koszulDiff x' M p (restrictChain c) +
        ((-1 : ℤ) ^ p) • (x (Fin.last d) • sliceChain c) = 0 := by
      rw [← restrict_koszulDiff, hc]; rfl
    cases p with
    | zero =>
      simp only [pow_zero, one_zsmul] at hrest
      have hmem : (x (Fin.last d) • sliceChain c) (emptyIdx d) ∈
          paramIdeal x' • (⊤ : Submodule R M) := by
        rw [← range_koszulDiff_zero]
        refine ⟨-restrictChain c, ?_⟩
        ext T; rw [koszulIdx_zero_eq T, map_neg, Pi.neg_apply]
        have := congrFun hrest (emptyIdx d)
        simp only [Pi.add_apply, Pi.zero_apply] at this
        exact neg_eq_of_add_eq_zero_right this
      have hq : x (Fin.last d) •
          Submodule.Quotient.mk (p := paramIdeal x' • ⊤) (sliceChain c (emptyIdx d)) =
          x (Fin.last d) • (0 : M ⧸ (paramIdeal x' • (⊤ : Submodule R M))) := by
        rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hmem
      have hmem' : sliceChain c (emptyIdx d) ∈ paramIdeal x' • (⊤ : Submodule R M) :=
        (Submodule.Quotient.mk_eq_zero _).mp (hlast hq)
      obtain ⟨b₁, hb₁⟩ := (range_koszulDiff_zero x' M (sliceChain c)).mpr hmem'
      have hker : koszulDiff x' M 0 (restrictChain c + x (Fin.last d) • b₁) = 0 := by
        rw [map_add, map_smul, hb₁]; exact hrest
      obtain ⟨b₀, hb₀⟩ := koszul_exact_of_weaklyRegular d x' M hx' 0 _ hker
      refine ⟨combineChain b₀ b₁, ?_⟩
      rw [← combine_restrict_slice (koszulDiff x M 1 (combineChain b₀ b₁)),
        ← combine_restrict_slice c]
      congr 1
      · rw [restrict_koszulDiff, restrict_combine, slice_combine, hb₀]; simp
      · rw [slice_koszulDiff, slice_combine, hb₁]
    | succ p' =>
      have hsl : koszulDiff x' M p' (sliceChain c) = 0 := by
        rw [← slice_koszulDiff, hc]; rfl
      obtain ⟨b₁, hb₁⟩ := koszul_exact_of_weaklyRegular d x' M hx' p' (sliceChain c) hsl
      have hker : koszulDiff x' M (p' + 1)
          (restrictChain c + ((-1 : ℤ) ^ (p' + 1)) • (x (Fin.last d) • b₁)) = 0 := by
        rw [map_add, map_zsmul, map_smul, hb₁]; exact hrest
      obtain ⟨b₀, hb₀⟩ := koszul_exact_of_weaklyRegular d x' M hx' (p' + 1) _ hker
      refine ⟨combineChain b₀ b₁, ?_⟩
      rw [← combine_restrict_slice (koszulDiff x M (p' + 2) (combineChain b₀ b₁)),
        ← combine_restrict_slice c]
      congr 1
      · have hcancel : ((-1 : ℤ) ^ (p' + 1)) • (x (Fin.last d) • b₁) +
            ((-1 : ℤ) ^ (p' + 1 + 1)) • (x (Fin.last d) • b₁) = 0 := by
          rw [← add_zsmul, neg_one_pow_add_eq_zero (by omega), zero_zsmul]
        rw [restrict_koszulDiff, restrict_combine, slice_combine, hb₀]
        exact (add_assoc _ _ _).trans ((congrArg (restrictChain c + ·) hcancel).trans (add_zero _))
      · rw [slice_koszulDiff, slice_combine, hb₁]

lemma koszul_exact_free {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x))
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Free R M]
    (p : ℕ) (c : KoszulChain M d (p + 1)) (hc : koszulDiff x M p c = 0) :
    ∃ b : KoszulChain M d (p + 2), koszulDiff x M (p + 1) b = c := by
  let B := Module.Free.chooseBasis R M
  let ι := Module.Free.ChooseBasisIndex R M
  have hcoord : ∀ a : ι,
      koszulDiff x R p (fun S => (B.repr (c S)) a) = 0 := fun a => by
    let proj : M →ₗ[R] R := (Finsupp.lapply a).comp B.repr.toLinearMap
    change koszulDiff x R p (proj ∘ c) = 0
    rw [koszulDiff_map, hc]; ext; simp
  choose bCoord hbCoord using fun a : ι =>
    koszul_exact_of_weaklyRegular d x R hx.toIsWeaklyRegular p _ (hcoord a)
  let supp : Finset ι := Finset.univ.biUnion fun S => (B.repr (c S)).support
  let b : KoszulChain M d (p + 2) := fun Q =>
    B.repr.symm (Finsupp.onFinset supp (fun a => if a ∈ supp then bCoord a Q else 0)
      (fun a ha => by by_contra h; simp [h] at ha))
  refine ⟨b, ?_⟩
  ext S; apply B.repr.injective; ext a
  let proj : M →ₗ[R] R := (Finsupp.lapply a).comp B.repr.toLinearMap
  change proj (koszulDiff x M (p + 1) b S) = (B.repr (c S)) a
  have : proj (koszulDiff x M (p + 1) b S) = koszulDiff x R (p + 1) (proj ∘ b) S := by
    rw [koszulDiff_map]; rfl
  rw [this]
  by_cases ha : a ∈ supp
  · have hpb : proj ∘ b = bCoord a := by ext Q; simp [proj, b, ha]
    rw [hpb, hbCoord]
  · have hpb : proj ∘ b = 0 := by ext Q; simp [proj, b, ha]
    have hca : (B.repr (c S)) a = 0 := by
      by_contra hne
      exact ha (Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩)
    rw [hpb, map_zero, Pi.zero_apply, hca]

/-! ### 3. Canonical double-complex staircase isomorphism `F_i ⊗_R k ≃ H_i(K_• ⊗_R R/I)` -/

lemma objCast_self {R : Type u} [CommRing R] {I : Ideal R}
    (F : AugmentedFreeComplex R I) {a : ℕ} (h : a = a) (v : F.obj a) :
    objCast F h v = v := rfl

lemma objCast_comp {R : Type u} [CommRing R] {I : Ideal R}
    (F : AugmentedFreeComplex R I) {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (v : F.obj a) :
    objCast F h₂ (objCast F h₁ v) = objCast F (h₁.trans h₂) v := by
  subst h₁; subst h₂; rfl

lemma objCast_comp_map {R : Type u} [CommRing R] {I : Ideal R}
    (F : AugmentedFreeComplex R I) {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) :
    (objCast F h₂).comp (objCast F h₁) = objCast F (h₁.trans h₂) := by
  subst h₁; subst h₂; rfl

lemma aug_comp_diff_cast {R : Type u} [CommRing R] {I : Ideal R}
    (F : AugmentedFreeComplex R I) {a b : ℕ} (h₁ : a = 0) (h₂ : b = a + 1) (v : F.obj b) :
    F.aug (objCast F h₁ (F.diff a (objCast F h₂ v))) = 0 := by
  subst h₁; subst h₂
  simpa [objCast] using LinearMap.congr_fun F.aug_comp_diff v

abbrev Staircase {R : Type u} [CommRing R] {I : Ideal R}
    (F : AugmentedFreeComplex R I) (d i : ℕ) : Type u :=
  ∀ (p q : ℕ), p + q = i → KoszulChain (F.obj p) d q

lemma staircase_cast {R : Type u} [CommRing R] {I : Ideal R} {d i : ℕ}
    {F : AugmentedFreeComplex R I} (c : Staircase F d i)
    {p p' q : ℕ} (hp : p = p') (h : p + q = i) (h' : p' + q = i) (S : KoszulIdx d q) :
    objCast F hp (c p q h S) = c p' q h' S := by
  subst hp; rfl

def IsStaircase {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (i : ℕ) (u : F.obj i) (c : Staircase F d i) : Prop :=
  c i 0 (Nat.add_zero i) (emptyIdx d) = u ∧
    ∀ (p q : ℕ) (h : p + 1 + q = i),
      koszulDiff x (F.obj p) q (c p (q + 1) (by omega)) =
        ((-1 : ℤ) ^ (p + 1)) • (F.diff p ∘ c (p + 1) q h)

lemma isStaircase_iff {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (i : ℕ) (u : F.obj i) (c : Staircase F d i) :
    IsStaircase x F i u c ↔ IsKoszulStaircase x F i u c :=
  ⟨fun ⟨h0, hs⟩ => ⟨funext fun T => (koszulIdx_zero_eq T).symm ▸ h0, hs⟩,
   fun ⟨h0, hs⟩ => ⟨congrFun h0 (emptyIdx d), hs⟩⟩

lemma exists_staircase {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F)
    (i : ℕ) (u : F.obj i) :
    ∃ c : Staircase F d i, IsStaircase x F i u c := by
  suffices hstep : ∀ m : ℕ, m ≤ i →
      ∃ c : ∀ (p q : ℕ), q ≤ m → p + q = i → KoszulChain (F.obj p) d q,
        c i 0 (Nat.zero_le m) (Nat.add_zero i) (emptyIdx d) = u ∧
        ∀ (p q : ℕ) (hq : q + 1 ≤ m) (h : p + 1 + q = i),
          koszulDiff x (F.obj p) q (c p (q + 1) hq (by omega)) =
            ((-1 : ℤ) ^ (p + 1)) • (F.diff p ∘ c (p + 1) q (by omega) h) by
    obtain ⟨c, h0, hs⟩ := hstep i le_rfl
    exact ⟨fun p q h => c p q (by omega) h, h0, fun p q h => hs p q (by omega) h⟩
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun p q hq h => (by omega : p = i) ▸ fun _ => u, rfl,
      fun _ _ hq _ => absurd hq (by omega)⟩
  | succ m ih =>
    intro hm
    obtain ⟨c, hc0, hcs⟩ := ih (by omega)
    set p₀ := i - (m + 1)
    have hp₀ : p₀ + 1 + m = i := by omega
    let rhs : KoszulChain (F.obj p₀) d m :=
      ((-1 : ℤ) ^ (p₀ + 1)) • (F.diff p₀ ∘ c (p₀ + 1) m le_rfl hp₀)
    have hex : ∃ nxt : KoszulChain (F.obj p₀) d (m + 1),
        koszulDiff x (F.obj p₀) m nxt = rhs := by
      cases m with
      | zero =>
        rw [← LinearMap.mem_range, range_koszulDiff_zero]
        exact zsmul_mem (hF.2.2.2 p₀ ⟨_, rfl⟩) _
      | succ m' =>
        refine koszul_exact_free x hx (F.obj p₀) m' rhs ?_
        simp only [rhs, map_zsmul, koszulDiff_map, hcs (p₀ + 1) m' le_rfl (by omega)]
        ext T
        have hdd := LinearMap.congr_fun (F.diff_comp_diff p₀)
          (c (p₀ + 2) m' (by omega) (by omega) T)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
        simp [Function.comp_apply, Pi.smul_apply, hdd]
    obtain ⟨nxt, hnxt⟩ := hex
    refine ⟨fun p q hq h =>
      if hqm : q ≤ m then c p q hqm h
      else by
        have hqe : q = m + 1 := by omega
        have hpe : p = p₀ := by omega
        subst hqe; subst hpe; exact nxt,
      by simp [hc0], fun p q hq h => ?_⟩
    by_cases hqm : q + 1 ≤ m
    · simp only [dif_pos hqm, dif_pos (by omega : q ≤ m)]
      exact hcs p q hqm h
    · have hqe : q = m := by omega
      have hpe : p = p₀ := by omega
      subst hqe; subst hpe
      simp only [dif_neg (by omega : ¬ q + 1 ≤ q), dif_pos (le_rfl : q ≤ q)]
      exact hnxt

def staircaseTop {R : Type u} [CommRing R] {d : ℕ} {I : Ideal R}
    (F : AugmentedFreeComplex R I) (i : ℕ) (c : Staircase F d i) :
    KoszulChain (R ⧸ I) d i :=
  F.aug ∘ c 0 i (Nat.zero_add i)

lemma staircaseTop_mem_cycles {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (i : ℕ) {u : F.obj i} {c : Staircase F d i}
    (hc : IsStaircase x F i u c) :
    staircaseTop F i c ∈ koszulCycles x (R ⧸ I) i := by
  cases i with
  | zero => exact Submodule.mem_top
  | succ q =>
    change koszulDiff x (R ⧸ I) q (F.aug ∘ c 0 (q + 1) (Nat.zero_add _)) = 0
    rw [koszulDiff_map, hc.2 0 q (by omega)]
    ext T
    have had := LinearMap.congr_fun F.aug_comp_diff (c 1 q (by omega) T)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at had
    simp [Function.comp_apply, had]

lemma staircaseTop_mem_range_of_mem_param {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (i : ℕ) {u : F.obj i}
    (hu : u ∈ paramIdeal x • (⊤ : Submodule R (F.obj i)))
    {c : Staircase F d i} (hc : IsStaircase x F i u c) :
    staircaseTop F i c ∈ LinearMap.range (koszulDiff x (R ⧸ I) i) := by
  have hrec : ∀ (q p : ℕ) (h : p + q = i),
      ∃ w : KoszulChain (F.obj p) d (q + 1),
        match q, h, w with
        | 0, h, w => koszulDiff x (F.obj p) 0 w = c p 0 h
        | q' + 1, h, w =>
          ∃ wprev : KoszulChain (F.obj (p + 1)) d (q' + 1),
            koszulDiff x (F.obj p) (q' + 1) w =
              c p (q' + 1) h + ((-1 : ℤ) ^ p) • (F.diff p ∘ wprev) := by
    intro q
    induction q with
    | zero =>
      intro p h
      have hpi : p = i := by omega
      subst hpi
      obtain ⟨w₀, hw₀⟩ := (range_koszulDiff_zero x (F.obj p) (c p 0 h)).mpr (hc.1.symm ▸ hu)
      exact ⟨w₀, hw₀⟩
    | succ q' ih =>
      intro p h
      obtain ⟨wprev, hwprev⟩ := ih (p + 1) (by omega)
      let target : KoszulChain (F.obj p) d (q' + 1) :=
        c p (q' + 1) h + ((-1 : ℤ) ^ p) • (F.diff p ∘ wprev)
      have hker : koszulDiff x (F.obj p) q' target = 0 := by
        simp only [target, map_add, map_zsmul, koszulDiff_map, hc.2 p q' (by omega)]
        cases q' with
        | zero =>
          rw [hwprev, ← add_zsmul, neg_one_pow_add_eq_zero (by omega), zero_zsmul]
        | succ q'' =>
          obtain ⟨wp2, hwp2⟩ := hwprev
          rw [hwp2]
          ext T
          have hdd := LinearMap.congr_fun (F.diff_comp_diff p) (wp2 T)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
          simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, map_add, map_zsmul, hdd,
            smul_zero, add_zero, Pi.zero_apply]
          rw [← add_zsmul, neg_one_pow_add_eq_zero (by omega), zero_zsmul]
      obtain ⟨w, hw⟩ := koszul_exact_free x hx (F.obj p) q' target hker
      exact ⟨w, wprev, hw⟩
  obtain ⟨wi, hwi⟩ := hrec i 0 (Nat.zero_add i)
  refine ⟨F.aug ∘ wi, ?_⟩
  rw [koszulDiff_map]
  cases i with
  | zero => rw [hwi]; rfl
  | succ q' =>
    obtain ⟨wprev, hwprev⟩ := hwi
    rw [hwprev]; ext S
    have had := LinearMap.congr_fun F.aug_comp_diff (wprev S)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at had
    simp [staircaseTop, Function.comp_apply, had]

lemma staircase_sub {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (i : ℕ) {u₁ u₂ : F.obj i} {c₁ c₂ : Staircase F d i}
    (h₁ : IsStaircase x F i u₁ c₁) (h₂ : IsStaircase x F i u₂ c₂) :
    IsStaircase x F i (u₁ - u₂) (fun p q h => c₁ p q h - c₂ p q h) :=
  ⟨by simp [Pi.sub_apply, h₁.1, h₂.1], fun p q h => by
    rw [map_sub, h₁.2 p q h, h₂.2 p q h]; ext T; simp [smul_sub]⟩

lemma staircase_add {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (i : ℕ) {u₁ u₂ : F.obj i} {c₁ c₂ : Staircase F d i}
    (h₁ : IsStaircase x F i u₁ c₁) (h₂ : IsStaircase x F i u₂ c₂) :
    IsStaircase x F i (u₁ + u₂) (fun p q h => c₁ p q h + c₂ p q h) :=
  ⟨by simp [Pi.add_apply, h₁.1, h₂.1], fun p q h => by
    rw [map_add, h₁.2 p q h, h₂.2 p q h]; ext T; simp [smul_add]⟩

lemma staircase_smul {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (i : ℕ) (r : R) {u : F.obj i} {c : Staircase F d i}
    (hc : IsStaircase x F i u c) :
    IsStaircase x F i (r • u) (fun p q h => r • c p q h) :=
  ⟨by simp [Pi.smul_apply, hc.1], fun p q h => by
    rw [map_smul, hc.2 p q h]; ext T; simp [smul_comm r ((-1 : ℤ) ^ _)]⟩

noncomputable def phiRaw {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F) (i : ℕ) :
    F.obj i →ₗ[R] KoszulHomology x I i where
  toFun u :=
    Submodule.Quotient.mk ⟨staircaseTop F i (exists_staircase x hx F hF i u).choose,
      staircaseTop_mem_cycles x F i (exists_staircase x hx F hF i u).choose_spec⟩
  map_add' u₁ u₂ := by
    have h1 := (exists_staircase x hx F hF i u₁).choose_spec
    have h2 := (exists_staircase x hx F hF i u₂).choose_spec
    have h12 := (exists_staircase x hx F hF i (u₁ + u₂)).choose_spec
    have hsub := staircase_sub x F i h12 (staircase_add x F i h1 h2)
    rw [sub_self] at hsub
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    obtain ⟨b, hb⟩ := staircaseTop_mem_range_of_mem_param x hx F i (Submodule.zero_mem _) hsub
    exact ⟨b, by rw [hb]; ext S; simp [staircaseTop]⟩
  map_smul' r u := by
    have h1 := (exists_staircase x hx F hF i u).choose_spec
    have hr := (exists_staircase x hx F hF i (r • u)).choose_spec
    have hsub := staircase_sub x F i hr (staircase_smul x F i r h1)
    rw [sub_self] at hsub
    simp only [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    obtain ⟨b, hb⟩ := staircaseTop_mem_range_of_mem_param x hx F i (Submodule.zero_mem _) hsub
    exact ⟨b, by rw [hb]; ext S; simp [staircaseTop]⟩

lemma phiRaw_eq_of_staircase {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F) (i : ℕ)
    (u : F.obj i) {c : Staircase F d i} (hc : IsStaircase x F i u c) :
    phiRaw x hx F hF i u =
      Submodule.Quotient.mk ⟨staircaseTop F i c, staircaseTop_mem_cycles x F i hc⟩ := by
  have h0 := (exists_staircase x hx F hF i u).choose_spec
  have hsub := staircase_sub x F i h0 hc
  rw [sub_self] at hsub
  rw [phiRaw, LinearMap.coe_mk, AddHom.coe_mk, Submodule.Quotient.eq]
  obtain ⟨b, hb⟩ := staircaseTop_mem_range_of_mem_param x hx F i (Submodule.zero_mem _) hsub
  exact ⟨b, by rw [hb]; ext S; simp [staircaseTop]⟩

lemma phiRaw_surjective {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F) (i : ℕ) :
    Function.Surjective (phiRaw x hx F hF i) := by
  intro α
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  choose ci hci using fun S => hF.1 (z.1 S)
  have hclimb : ∀ m : ℕ, m ≤ i →
      ∃ c : ∀ (p q : ℕ), p ≤ m → p + q = i → KoszulChain (F.obj p) d q,
        c 0 i (Nat.zero_le m) (Nat.zero_add i) = ci ∧
        ∀ (p q : ℕ) (hp : p + 1 ≤ m) (h : p + 1 + q = i),
          koszulDiff x (F.obj p) q (c p (q + 1) (by omega) (by omega)) =
            ((-1 : ℤ) ^ (p + 1)) • (F.diff p ∘ c (p + 1) q hp h) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun p q hp h => (by omega : q = i) ▸ ((by omega : p = 0) ▸ ci), rfl,
        fun _ _ hp _ => absurd hp (by omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hci', hcs⟩ := ih (by omega)
      set q₀ := i - (m + 1)
      have hmq : m + 1 + q₀ = i := by omega
      have hrange : ∀ T : KoszulIdx d q₀,
          ((-1 : ℤ) ^ (m + 1)) •
              koszulDiff x (F.obj m) q₀ (c m (q₀ + 1) le_rfl (by omega)) T ∈
            LinearMap.range (F.diff m) := fun T => by
        cases m with
        | zero =>
          rw [← hF.2.1, LinearMap.mem_ker, map_zsmul]
          have h1 : F.aug (koszulDiff x (F.obj 0) q₀ (c 0 (q₀ + 1) le_rfl (by omega)) T) =
              koszulDiff x (R ⧸ I) q₀ (F.aug ∘ c 0 (q₀ + 1) le_rfl (by omega)) T := by
            rw [koszulDiff_map]; rfl
          rw [h1]
          cases i with
          | zero => omega
          | succ i' =>
            change ((-1 : ℤ) ^ 1) •
              koszulDiff x (R ⧸ I) i' (F.aug ∘ c 0 (i' + 1) le_rfl (Nat.zero_add _)) T = 0
            rw [hci', show F.aug ∘ ci = z.1 from funext hci,
              show koszulDiff x (R ⧸ I) i' z.1 = 0 from z.2, Pi.zero_apply, smul_zero]
        | succ m' =>
          rw [← hF.2.2.1 m', LinearMap.mem_ker, map_zsmul]
          have h1 : F.diff m'
              (koszulDiff x (F.obj (m' + 1)) q₀ (c (m' + 1) (q₀ + 1) le_rfl (by omega)) T) =
              koszulDiff x (F.obj m') q₀
                (F.diff m' ∘ c (m' + 1) (q₀ + 1) le_rfl (by omega)) T := by
            rw [koszulDiff_map]; rfl
          have hstep := hcs m' (q₀ + 1) le_rfl (by omega)
          have h2 : F.diff m' ∘ c (m' + 1) (q₀ + 1) le_rfl (by omega) =
              ((-1 : ℤ) ^ (m' + 1)) •
                koszulDiff x (F.obj m') (q₀ + 1) (c m' (q₀ + 2) (by omega) (by omega)) := by
            rw [hstep, smul_smul, ← pow_add,
              show (m' + 1) + (m' + 1) = 2 * (m' + 1) by omega, pow_mul]; simp
          rw [h1, h2, map_zsmul, koszulDiff_comp_apply, smul_zero, Pi.zero_apply, smul_zero]
      choose nxt hnxt using hrange
      refine ⟨fun p q hp h =>
        if hpm : p ≤ m then c p q hpm h
        else by
          have hpe : p = m + 1 := by omega
          have hqe : q = q₀ := by omega
          subst hpe; subst hqe; exact nxt,
        by simp [hci'], fun p q hp h => ?_⟩
      by_cases hpm : p + 1 ≤ m
      · simp only [dif_pos (by omega : p ≤ m), dif_pos hpm]; exact hcs p q hpm h
      · have hpe : p = m := by omega
        have hqe : q = q₀ := by omega
        subst hpe; subst hqe
        simp only [dif_pos (le_rfl : p ≤ p), dif_neg (by omega : ¬ p + 1 ≤ p)]
        ext T
        simp only [Pi.smul_apply, Function.comp_apply, hnxt T, smul_smul, ← pow_add,
          show (p + 1) + (p + 1) = 2 * (p + 1) by omega, pow_mul, even_two, Even.neg_one_pow,
          one_pow, one_zsmul]
  obtain ⟨c, hci', hcs⟩ := hclimb i le_rfl
  let cf : Staircase F d i := fun p q h => c p q (by omega) h
  have hst : IsStaircase x F i (cf i 0 (Nat.add_zero i) (emptyIdx d)) cf :=
    ⟨rfl, fun p q h => hcs p q (by omega) h⟩
  refine ⟨cf i 0 (Nat.add_zero i) (emptyIdx d), ?_⟩
  rw [phiRaw_eq_of_staircase x hx F hF i _ hst]
  congr 1; apply Subtype.ext
  change F.aug ∘ c 0 i (Nat.zero_le i) (Nat.zero_add i) = z.1
  rw [hci']; exact funext hci

lemma phiRaw_ker {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F) (i : ℕ) (u : F.obj i) :
    phiRaw x hx F hF i u = 0 ↔ u ∈ paramIdeal x • (⊤ : Submodule R (F.obj i)) := by
  obtain ⟨c, hc⟩ := exists_staircase x hx F hF i u
  rw [phiRaw_eq_of_staircase x hx F hF i u hc, Submodule.Quotient.mk_eq_zero]
  change staircaseTop F i c ∈ LinearMap.range (koszulDiff x (R ⧸ I) i) ↔ _
  refine ⟨?_, fun hu => staircaseTop_mem_range_of_mem_param x hx F i hu hc⟩
  rintro ⟨b, hb⟩
  choose bi hbi using fun S => hF.1 (b S)
  have hclimb : ∀ (p q : ℕ) (h : p + q = i),
      ∃ (bp : KoszulChain (F.obj p) d (q + 1)) (dp : KoszulChain (F.obj (p + 1)) d q),
        c p q h - koszulDiff x (F.obj p) q bp = F.diff p ∘ dp := by
    intro p
    induction p with
    | zero =>
      intro q h
      have hqi : q = i := by omega
      subst hqi
      have hker : ∀ S : KoszulIdx d q,
          c 0 q h S - koszulDiff x (F.obj 0) q bi S ∈ LinearMap.ker F.aug := fun S => by
        rw [LinearMap.mem_ker, map_sub]
        have h1 : F.aug (koszulDiff x (F.obj 0) q bi S) =
            koszulDiff x (R ⧸ I) q (F.aug ∘ bi) S := by rw [koszulDiff_map]; rfl
        rw [h1, show F.aug ∘ bi = b from funext hbi, hb]; exact sub_self _
      choose d0 hd0 using fun S => (hF.2.1 ▸ hker S : _ ∈ LinearMap.range (F.diff 0))
      exact ⟨bi, d0, funext fun S => (hd0 S).symm⟩
    | succ p ih =>
      intro q h
      obtain ⟨bprev, dprev, hprev⟩ := ih (q + 1) (by omega)
      let bp : KoszulChain (F.obj (p + 1)) d (q + 1) := ((-1 : ℤ) ^ (p + 1)) • dprev
      have hker : ∀ T : KoszulIdx d q,
          c (p + 1) q h T - koszulDiff x (F.obj (p + 1)) q bp T ∈
            LinearMap.ker (F.diff p) := fun T => by
        rw [LinearMap.mem_ker, map_sub]
        have h1 := congrFun (congrArg (koszulDiff x (F.obj p) q) hprev) T
        rw [map_sub, koszulDiff_comp_apply, sub_zero, hc.2 p q h] at h1
        rw [koszulDiff_map x (F.diff p) q dprev] at h1
        simp only [Pi.smul_apply, Function.comp_apply] at h1
        have h2 := congrArg (((-1 : ℤ) ^ (p + 1)) • ·) h1
        simp only [smul_smul, ← pow_add, show (p + 1) + (p + 1) = 2 * (p + 1) by omega,
          pow_mul, even_two, Even.neg_one_pow, one_pow, one_zsmul] at h2
        rw [h2]; simp [bp, map_zsmul]
      choose dp hdp using fun T => (hF.2.2.1 p ▸ hker T : _ ∈ LinearMap.range (F.diff (p + 1)))
      exact ⟨bp, dp, funext fun T => (hdp T).symm⟩
  obtain ⟨bi0, di0, hi0⟩ := hclimb i 0 (Nat.add_zero i)
  have hu : u = koszulDiff x (F.obj i) 0 bi0 (emptyIdx d) + F.diff i (di0 (emptyIdx d)) := by
    have := sub_eq_iff_eq_add'.mp (congrFun hi0 (emptyIdx d))
    rwa [hc.1] at this
  rw [hu]
  exact Submodule.add_mem _ ((range_koszulDiff_zero x (F.obj i) _).mp ⟨bi0, rfl⟩)
    (hF.2.2.2 i ⟨di0 (emptyIdx d), rfl⟩)

noncomputable def tensorResidueEquiv {R : Type u} [CommRing R] (J : Ideal R)
    (M : Type u) [AddCommGroup M] [Module R M] :
    (M ⊗[R] (R ⧸ J)) ≃ₗ[R] (M ⧸ (J • (⊤ : Submodule R M))) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun m =>
          Submodule.liftQ J (LinearMap.toSpanSingleton R _ (Submodule.Quotient.mk m))
            (fun r hr => by
              simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
                ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
              exact Submodule.smul_mem_smul hr Submodule.mem_top)
        map_add' := fun m₁ m₂ => LinearMap.ext fun rq => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rq
          exact smul_add r (Submodule.Quotient.mk (p := J • (⊤ : Submodule R M)) m₁)
            (Submodule.Quotient.mk (p := J • (⊤ : Submodule R M)) m₂)
        map_smul' := fun r m => LinearMap.ext fun sq => by
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective sq
          simp only [LinearMap.smul_apply, RingHom.id_apply]
          change s • Submodule.Quotient.mk (p := J • (⊤ : Submodule R M)) (r • m) =
            r • (s • Submodule.Quotient.mk (p := J • (⊤ : Submodule R M)) m)
          rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
            ← Submodule.Quotient.mk_smul, smul_comm s r m] })
    (Submodule.liftQ (J • ⊤)
      { toFun := fun m => m ⊗ₜ[R] (1 : R ⧸ J)
        map_add' := fun m₁ m₂ => TensorProduct.add_tmul m₁ m₂ 1
        map_smul' := fun r m => TensorProduct.smul_tmul' r m 1 }
      (fun m hm => Submodule.smul_induction_on hm
        (fun r hr y _ => by
          rw [LinearMap.mem_ker]
          change (r • y) ⊗ₜ[R] (1 : R ⧸ J) = 0
          rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
            Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr,
            TensorProduct.tmul_zero])
        (fun _ _ ha hb => Submodule.add_mem _ ha hb)))
    (LinearMap.ext fun mq => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ mq
      change (1 : R) • Submodule.Quotient.mk (p := J • (⊤ : Submodule R M)) m = _
      exact one_smul R _)
    (by
      apply TensorProduct.ext'; intro m s
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
      change (r • m) ⊗ₜ[R] (1 : R ⧸ J) = m ⊗ₜ[R] Ideal.Quotient.mk J r
      rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; rfl)

noncomputable def buildPhi {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F) (i : ℕ) :
    (F.obj i ⊗[R] ResidueRing x) ≃ₗ[R] KoszulHomology x I i :=
  (tensorResidueEquiv (paramIdeal x) (F.obj i)).trans
    ((Submodule.quotEquivOfEq (paramIdeal x • (⊤ : Submodule R (F.obj i)))
        (LinearMap.ker (phiRaw x hx F hF i))
        (Submodule.ext fun u => (phiRaw_ker x hx F hF i u).symm)).trans
      ((phiRaw x hx F hF i).quotKerEquivOfSurjective (phiRaw_surjective x hx F hF i)))

lemma buildPhi_tmul_one {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F) (i : ℕ) (u : F.obj i) :
    buildPhi x hx F hF i (u ⊗ₜ[R] 1) = phiRaw x hx F hF i u := by
  change phiRaw x hx F hF i ((1 : R) • u) = phiRaw x hx F hF i u
  rw [one_smul]

lemma buildPhi_natural {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I I' : Ideal R} (h : I ≤ I')
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F)
    (F' : AugmentedFreeComplex R I') (hF' : IsMinimalFreeResolution x F')
    (φ : ComplexHom h F F') (i : ℕ) (u : F.obj i) :
    IsKoszulMappedClass x h
      (buildPhi x hx F hF i (u ⊗ₜ[R] 1)) (buildPhi x hx F' hF' i (φ.app i u ⊗ₜ[R] 1)) := by
  rw [buildPhi_tmul_one, buildPhi_tmul_one]
  obtain ⟨c, hc⟩ := exists_staircase x hx F hF i u
  let c' : Staircase F' d i := fun p q hpq => φ.app p ∘ c p q hpq
  have hc' : IsStaircase x F' i (φ.app i u) c' :=
    ⟨by simp [c', hc.1], fun p q hpq => by
      change koszulDiff x _ q (φ.app p ∘ c p (q + 1) _) = _
      rw [koszulDiff_map, hc.2 p q hpq]; ext T
      simp [c', Function.comp_apply, map_zsmul, φ.comm_diff]⟩
  rw [phiRaw_eq_of_staircase x hx F hF i u hc, phiRaw_eq_of_staircase x hx F' hF' i _ hc']
  intro v hv
  have hmem : v - ⟨staircaseTop F i c, staircaseTop_mem_cycles x F i hc⟩ ∈
      koszulBoundaries x (R ⧸ I) i := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]; exact hv
  obtain ⟨b, hb⟩ := hmem
  let fac : (R ⧸ I) →ₗ[R] (R ⧸ I') := (Ideal.Quotient.factorₐ R h).toLinearMap
  have hfv : fac ∘ v.1 ∈ koszulCycles x (R ⧸ I') i := by
    cases i with
    | zero => exact Submodule.mem_top
    | succ p => change koszulDiff x _ p (fac ∘ v.1) = 0; rw [koszulDiff_map, v.2]; ext; simp
  refine ⟨⟨fac ∘ v.1, hfv⟩, rfl, ?_⟩
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  refine ⟨fac ∘ b, ?_⟩
  rw [koszulDiff_map]
  ext S
  change fac (koszulDiff x (R ⧸ I) i b S) =
    fac (v.1 S) - F'.aug (φ.app 0 (c 0 i (Nat.zero_add i) S))
  have hcomm : F'.aug (φ.app 0 (c 0 i (Nat.zero_add i) S)) =
      fac (F.aug (c 0 i (Nat.zero_add i) S)) := φ.comm_aug (c 0 i (Nat.zero_add i) S)
  rw [hcomm, ← map_sub, congrFun hb S]; rfl

lemma buildPhi_basis {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I : Ideal R}
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F) (i : ℕ)
    {ι : Type u} (b : Module.Basis ι R (F.obj i)) :
    Submodule.span R (Set.range fun a : ι => buildPhi x hx F hF i (b a ⊗ₜ[R] 1)) = ⊤ ∧
      ∀ s : ι →₀ ResidueRing x,
        (∑ a ∈ s.support, buildPhi x hx F hF i (b a ⊗ₜ[R] s a)) = 0 → s = 0 := by
  let Φ := buildPhi x hx F hF i
  constructor
  · rw [eq_top_iff]; intro α _
    obtain ⟨t, rfl⟩ := Φ.surjective α
    refine TensorProduct.induction_on t (by rw [map_zero]; exact Submodule.zero_mem _) ?_
      (fun _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    intro u κ; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective κ
    have hru : Φ (u ⊗ₜ[R] Ideal.Quotient.mk (paramIdeal x) r) = r • Φ (u ⊗ₜ[R] 1) := by
      rw [← map_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul, Algebra.smul_def,
        mul_one, Ideal.Quotient.algebraMap_eq]
    rw [hru]; refine Submodule.smul_mem _ r ?_
    rw [← b.linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [TensorProduct.sum_tmul, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← TensorProduct.smul_tmul', map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro s hs
    classical
    have h0 : ∑ a ∈ s.support, b a ⊗ₜ[R] s a = 0 :=
      Φ.injective (by simpa [map_sum] using hs)
    ext a
    let coord : (F.obj i ⊗[R] ResidueRing x) →ₗ[R] ResidueRing x :=
      TensorProduct.lift
        { toFun := fun u => ((b.repr u) a) • LinearMap.id
          map_add' := fun u₁ u₂ => by ext; simp [add_smul]
          map_smul' := fun r u => by ext; simp [mul_smul] }
    have := congrArg coord h0
    have hcoord_app : ∀ a' ∈ s.support, coord (b a' ⊗ₜ[R] s a') = if a' = a then s a' else 0 :=
      fun a' _ => by
        change ((b.repr (b a')) a) • s a' = _
        rw [Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
    rw [map_sum, map_zero, Finset.sum_congr rfl hcoord_app] at this
    by_cases ha : a ∈ s.support
    · simpa [Finset.sum_ite_eq', ha] using this
    · exact Finsupp.notMem_support_iff.mp ha

/-! ### 4. Total tensor product resolution, multiplicativity, and Künneth isomorphism -/

lemma lTensor_objCast_inv {R : Type u} [CommRing R] {I : Ideal R} (M : Type u)
    [AddCommGroup M] [Module R M] (G : AugmentedFreeComplex R I) {a b : ℕ} (h : a = b) :
    Function.Injective (LinearMap.lTensor M (objCast G h)) := by
  intro x y e
  have := congrArg (LinearMap.lTensor M (objCast G h.symm)) e
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    objCast_comp_map] at this
  have hid : objCast G (h.trans h.symm) = LinearMap.id := rfl
  simpa [hid] using this

noncomputable def inclCast {R : Type u} [CommRing R] {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (G : AugmentedFreeComplex R J)
    {p q m : ℕ} (h : p + q = m) : ((F.obj p) ⊗[R] (G.obj q)) →ₗ[R] TensorObj F G m :=
  (LinearMap.single R (fun a : Fin (m + 1) => (F.obj a.1) ⊗[R] (G.obj (m - a.1)))
      ⟨p, Nat.lt_succ_of_le (by omega)⟩).comp
    (LinearMap.lTensor (F.obj p) (objCast G (by omega : q = m - p)))

lemma inclCast_rfl {R : Type u} [CommRing R] {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (G : AugmentedFreeComplex R J) (p q : ℕ) :
    inclCast F G (rfl : p + q = p + q) = tensorIncl F G p q := rfl

lemma inclCast_apply_same {R : Type u} [CommRing R] {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (G : AugmentedFreeComplex R J)
    {p q m : ℕ} (h : p + q = m) (hp : p < m + 1) (t : F.obj p ⊗[R] G.obj q) :
    inclCast F G h t ⟨p, hp⟩ =
      LinearMap.lTensor (F.obj p) (objCast G (by omega : q = m - p)) t := by
  simp only [inclCast, LinearMap.comp_apply, LinearMap.single_apply]
  exact Pi.single_eq_same (⟨p, hp⟩ : Fin (m + 1)) _

lemma inclCast_apply_ne {R : Type u} [CommRing R] {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (G : AugmentedFreeComplex R J)
    {p q m : ℕ} (h : p + q = m) (k : Fin (m + 1)) (hne : k.1 ≠ p) (t : F.obj p ⊗[R] G.obj q) :
    inclCast F G h t k = 0 := by
  simp only [inclCast, LinearMap.comp_apply, LinearMap.single_apply]
  exact Pi.single_eq_of_ne (fun e => hne (congrArg Fin.val e)) _

lemma tensorObj_eq_sum {R : Type u} [CommRing R] {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (G : AugmentedFreeComplex R J) (n : ℕ)
    (w : TensorObj F G n) :
    w = ∑ p : Fin (n + 1),
      inclCast F G (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) (w p) := by
  ext ⟨a, ha⟩
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · rw [inclCast_apply_same]
    have hid : objCast G (rfl : n - a = n - a) = LinearMap.id := rfl
    simp [hid]
  · rintro ⟨b, hb⟩ _ hne
    exact inclCast_apply_ne F G _ ⟨a, ha⟩ (fun e => hne (Fin.ext e.symm)) _
  · intro hf; exact absurd (Finset.mem_univ _) hf

noncomputable abbrev tdLeft {R : Type u} [CommRing R] {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (G : AugmentedFreeComplex R J)
    {a b m : ℕ} (h : a + b = m + 1) (t : F.obj a ⊗[R] G.obj b) : TensorObj F G m :=
  match a, h, t with
  | 0, _, _ => 0
  | a' + 1, _, t =>
    inclCast F G (by omega : a' + b = m) (LinearMap.rTensor (G.obj b) (F.diff a') t)

noncomputable abbrev tdRight {R : Type u} [CommRing R] {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (G : AugmentedFreeComplex R J)
    {a b m : ℕ} (h : a + b = m + 1) (t : F.obj a ⊗[R] G.obj b) : TensorObj F G m :=
  match b, h, t with
  | 0, _, _ => 0
  | b' + 1, _, t =>
    ((-1 : ℤ) ^ a) •
      inclCast F G (by omega : a + b' = m) (LinearMap.lTensor (F.obj a) (G.diff b') t)

lemma tensorDiff_inclCast {R : Type u} [CommRing R] {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (G : AugmentedFreeComplex R J)
    {a b m : ℕ} (h : a + b = m + 1) (t : F.obj a ⊗[R] G.obj b) :
    tensorDiff F G m (inclCast F G h t) = tdLeft F G h t + tdRight F G h t := by
  ext ⟨k, hk⟩
  simp only [tensorDiff, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.smul_apply, Pi.add_apply]
  congr 1
  · cases a with
    | zero =>
      rw [inclCast_apply_ne F G h ⟨k + 1, Nat.succ_lt_succ hk⟩ (Nat.succ_ne_zero k),
        map_zero, map_zero]
      rfl
    | succ a' =>
      have hsub : a' + b = m := by omega
      change _ = inclCast F G hsub (LinearMap.rTensor (G.obj b) (F.diff a') t) ⟨k, hk⟩
      by_cases hka : k = a'
      · subst hka
        rw [inclCast_apply_same F G h, inclCast_apply_same F G hsub]
        exact TensorProduct.induction_on t (by simp)
          (fun u v => by simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, objCast_comp])
          (by intros; simp_all)
      · have hne1 : (⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (m + 2)).1 ≠ a' + 1 :=
          fun e => hka (Nat.succ.inj e)
        rw [inclCast_apply_ne F G h ⟨k + 1, Nat.succ_lt_succ hk⟩ hne1,
          inclCast_apply_ne F G hsub ⟨k, hk⟩ hka, map_zero, map_zero]
  · cases b with
    | zero =>
      have hne : (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (m + 2)).1 ≠ a := by dsimp; omega
      rw [inclCast_apply_ne F G h ⟨k, Nat.lt_succ_of_lt hk⟩ hne, map_zero, map_zero,
        smul_zero]; rfl
    | succ b' =>
      have hsub : a + b' = m := by omega
      by_cases hka : k = a
      · subst hka
        change ((-1 : ℤ) ^ k) • _ =
          ((-1 : ℤ) ^ k) •
            (inclCast F G hsub (LinearMap.lTensor (F.obj k) (G.diff b') t) ⟨k, hk⟩)
        rw [inclCast_apply_same F G h, inclCast_apply_same F G hsub]
        congr 1
        refine TensorProduct.induction_on t (by simp) (fun u v => ?_) (by intros; simp_all)
        simp only [LinearMap.lTensor_tmul, objCast_comp]
        congr 1
        have heq : b' = m - k := by omega
        subst heq
        simp only [objCast_self]
      · change ((-1 : ℤ) ^ k) • _ =
          ((-1 : ℤ) ^ a) •
            (inclCast F G hsub (LinearMap.lTensor (F.obj a) (G.diff b') t) ⟨k, hk⟩)
        rw [inclCast_apply_ne F G h ⟨k, Nat.lt_succ_of_lt hk⟩ hka,
          inclCast_apply_ne F G hsub ⟨k, hk⟩ hka,
          map_zero, map_zero, smul_zero, smul_zero]

lemma tensorDiff_comp_tensorDiff {R : Type u} [CommRing R] {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (G : AugmentedFreeComplex R J) (n : ℕ) :
    (tensorDiff F G n).comp (tensorDiff F G (n + 1)) = 0 := by
  apply LinearMap.ext; intro w
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [tensorObj_eq_sum F G (n + 2) w, map_sum, map_sum]
  refine Finset.sum_eq_zero fun ⟨p, hp⟩ _ => ?_
  suffices h : ∀ (q : ℕ) (hpq : p + q = n + 2) (t : F.obj p ⊗[R] G.obj q),
      tensorDiff F G n (tensorDiff F G (n + 1) (inclCast F G hpq t)) = 0 from
    h (n + 2 - p) (by omega) (w ⟨p, hp⟩)
  intro q hpq t
  rw [tensorDiff_inclCast F G hpq t, map_add]
  have hrcomp : ∀ (p2 : ℕ) (z : F.obj (p2 + 2) ⊗[R] G.obj q),
      LinearMap.rTensor (G.obj q) (F.diff p2)
        (LinearMap.rTensor (G.obj q) (F.diff (p2 + 1)) z) = 0 := fun p2 z => by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, F.diff_comp_diff p2,
      LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hlcomp : ∀ (q2 : ℕ) (z : F.obj p ⊗[R] G.obj (q2 + 2)),
      LinearMap.lTensor (F.obj p) (G.diff q2)
        (LinearMap.lTensor (F.obj p) (G.diff (q2 + 1)) z) = 0 := fun q2 z => by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, G.diff_comp_diff q2,
      LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hrl : ∀ (p1 q1 : ℕ) (z : F.obj (p1 + 1) ⊗[R] G.obj (q1 + 1)),
      LinearMap.lTensor (F.obj p1) (G.diff q1) (LinearMap.rTensor (G.obj (q1 + 1)) (F.diff p1) z) =
        LinearMap.rTensor (G.obj q1) (F.diff p1)
          (LinearMap.lTensor (F.obj (p1 + 1)) (G.diff q1) z) :=
    fun p1 q1 z => TensorProduct.induction_on z (by simp) (fun _ _ => rfl) (by intros; simp_all)
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q1 =>
      cases q1 with
      | zero => omega
      | succ q2 =>
        simp only [tdLeft, tdRight, map_zero, zero_add, map_zsmul,
          tensorDiff_inclCast F G (by omega : 0 + (q2 + 1) = n + 1), hlcomp q2 t, smul_zero]
  | succ p1 =>
    cases q with
    | zero =>
      cases p1 with
      | zero => omega
      | succ p2 =>
        simp only [tdLeft, tdRight, map_zero, add_zero,
          tensorDiff_inclCast F G (by omega : (p2 + 1) + 0 = n + 1), hrcomp p2 t]
    | succ q1 =>
      have hcancel : ∀ (k : ℕ) (y : TensorObj F G n),
          ((-1 : ℤ) ^ k) • y + ((-1 : ℤ) ^ (k + 1)) • y = 0 := fun k y => by
        rw [← add_zsmul, neg_one_pow_add_eq_zero (by omega), zero_zsmul]
      simp only [map_zsmul, tensorDiff_inclCast F G (by omega : p1 + (q1 + 1) = n + 1),
        tensorDiff_inclCast F G (by omega : (p1 + 1) + q1 = n + 1), smul_add]
      cases p1 with
      | zero =>
        cases q1 with
        | zero =>
          dsimp only [tdLeft, tdRight]
          have heq : inclCast F G (by omega : 0 + 0 = n)
              (LinearMap.lTensor (F.obj 0) (G.diff 0)
                (LinearMap.rTensor (G.obj 1) (F.diff 0) t)) =
            inclCast F G (by omega : 0 + 0 = n)
              (LinearMap.rTensor (G.obj 0) (F.diff 0)
                (LinearMap.lTensor (F.obj 1) (G.diff 0) t)) :=
            congrArg (inclCast F G (by omega : 0 + 0 = n)) (hrl 0 0 t)
          rw [zero_add, smul_zero]
          exact (congrArg₂ (· + ·) (congrArg (((-1 : ℤ) ^ 0) • ·) heq) (add_zero _)).trans
            (hcancel 0 _)
        | succ q2 =>
          dsimp only [tdLeft, tdRight]
          simp only [hlcomp q2 t, map_zero, smul_zero, zero_add, add_zero, hrl 0 (q2 + 1) t]
          exact hcancel 0 _
      | succ p2 =>
        cases q1 with
        | zero =>
          dsimp only [tdLeft, tdRight]
          simp only [hrcomp p2 t, map_zero, smul_zero, zero_add, add_zero, hrl (p2 + 1) 0 t]
          exact hcancel (p2 + 1) _
        | succ q2 =>
          dsimp only [tdLeft, tdRight]
          simp only [hrcomp p2 t, hlcomp q2 t, map_zero, smul_zero, zero_add, add_zero,
            hrl (p2 + 1) (q2 + 1) t]
          exact hcancel (p2 + 1) _

lemma tensorAug_comp_tensorDiff {R : Type u} [CommRing R] {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (G : AugmentedFreeComplex R J) :
    (tensorAug F G).comp (tensorDiff F G 0) = 0 := by
  apply LinearMap.ext; intro w
  let L : (F.obj 0 ⊗[R] G.obj 0) →ₗ[R] (R ⧸ (I ⊔ J)) :=
    TensorProduct.lift (((LinearMap.mul R (R ⧸ (I ⊔ J))).comp
      ((Ideal.Quotient.factorₐ R le_sup_left).toLinearMap.comp F.aug)).compl₂
      ((Ideal.Quotient.factorₐ R le_sup_right).toLinearMap.comp G.aug))
  change L (LinearMap.rTensor (G.obj 0) (F.diff 0)
      (LinearMap.lTensor (F.obj 1) (objCast G rfl) (w 1)) +
    ((-1 : ℤ) ^ 0) • LinearMap.lTensor (F.obj 0) (G.diff 0)
      (LinearMap.lTensor (F.obj 0) (objCast G rfl) (w 0))) = 0
  rw [map_add, pow_zero, one_zsmul]
  have h1 : ∀ t : F.obj 1 ⊗[R] G.obj 0, L (LinearMap.rTensor (G.obj 0) (F.diff 0) t) = 0 :=
    fun t => TensorProduct.induction_on t (by simp) (fun u v => by
      have hu : F.aug (F.diff 0 u) = 0 := LinearMap.congr_fun F.aug_comp_diff u
      simp [L, hu]) (by intros; simp_all)
  have h2 : ∀ t : F.obj 0 ⊗[R] G.obj 1, L (LinearMap.lTensor (F.obj 0) (G.diff 0) t) = 0 :=
    fun t => TensorProduct.induction_on t (by simp) (fun u v => by
      have hv : G.aug (G.diff 0 v) = 0 := LinearMap.congr_fun G.aug_comp_diff v
      simp [L, hv]) (by intros; simp_all)
  rw [h1, h2, add_zero]

abbrev tensorComplex {R : Type u} [CommRing R] {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (G : AugmentedFreeComplex R J) :
    AugmentedFreeComplex R (I ⊔ J) :=
  ⟨TensorObj F G, inferInstance, inferInstance, inferInstance,
    tensorDiff F G, tensorAug F G,
    tensorDiff_comp_tensorDiff F G, tensorAug_comp_tensorDiff F G⟩

lemma free_lTensor_exact {R : Type u} [CommRing R]
    (P : Type u) [AddCommGroup P] [Module R P] [Module.Free R P]
    {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hex : LinearMap.ker g = LinearMap.range f) :
    LinearMap.ker (LinearMap.lTensor P g) = LinearMap.range (LinearMap.lTensor P f) := by
  apply le_antisymm
  · let ι := Module.Free.ChooseBasisIndex R P
    let b : Module.Basis ι R P := Module.Free.chooseBasis R P
    have hdecomp : ∀ t : P ⊗[R] B, ∃ (S : Finset ι) (y : ι → B),
        t = ∑ i ∈ S, b i ⊗ₜ[R] y i := fun t => by
      refine TensorProduct.induction_on t ⟨∅, 0, by simp⟩ (fun p y₀ => ?_) ?_
      · refine ⟨(b.repr p).support, fun i => (b.repr p i) • y₀, ?_⟩
        conv_lhs => rw [← b.linearCombination_repr p, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun i _ => TensorProduct.smul_tmul (b.repr p i) (b i) y₀
      · rintro _ _ ⟨S₁, y₁, rfl⟩ ⟨S₂, y₂, rfl⟩
        classical
        refine ⟨S₁ ∪ S₂, fun i => (if i ∈ S₁ then y₁ i else 0) + (if i ∈ S₂ then y₂ i else 0), ?_⟩
        simp only [TensorProduct.tmul_add, Finset.sum_add_distrib, TensorProduct.tmul_ite,
          Finset.sum_ite_mem, Finset.union_inter_cancel_left,
          Finset.union_inter_cancel_right]
    intro t ht
    rw [LinearMap.mem_ker] at ht
    obtain ⟨S, y, rfl⟩ := hdecomp t
    have hker : ∀ i ∈ S, y i ∈ LinearMap.range f := fun i hi => by
      rw [← hex, LinearMap.mem_ker]
      let coord : (P ⊗[R] C) →ₗ[R] C :=
        TensorProduct.lift
          { toFun := fun p => (b.repr p i) • LinearMap.id
            map_add' := fun p₁ p₂ => by ext; simp [add_smul]
            map_smul' := fun r p => by ext; simp [mul_smul] }
      have h0 := congrArg coord ht
      have happ : ∀ j ∈ S, coord (b j ⊗ₜ[R] g (y j)) = if j = i then g (y j) else 0 :=
        fun j _ => by
          change (b.repr (b j) i) • g (y j) = _
          rw [Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
      simp only [map_sum, LinearMap.lTensor_tmul, map_zero] at h0
      rw [Finset.sum_congr rfl happ, Finset.sum_ite_eq', if_pos hi] at h0
      exact h0
    choose pre hpre using fun i : {i // i ∈ S} => hker i.1 i.2
    refine ⟨∑ i ∈ S.attach, b i.1 ⊗ₜ[R] pre i, ?_⟩
    rw [map_sum, ← Finset.sum_attach S]
    exact Finset.sum_congr rfl fun i _ => by
      change b i.1 ⊗ₜ[R] f (pre i) = b i.1 ⊗ₜ[R] y i.1
      rw [hpre i]
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have hgf : g.comp f = 0 := LinearMap.ext fun a => by
      have : f a ∈ LinearMap.ker g := hex.symm ▸ ⟨a, rfl⟩
      exact this
    rw [hgf, LinearMap.lTensor_zero, LinearMap.zero_apply]

lemma tensor_isMinimalFreeResolution {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F)
    (G : AugmentedFreeComplex R J) (hG : IsMinimalFreeResolution x G)
    (hTor : TorPosVanishes F J) :
    IsMinimalFreeResolution x (tensorComplex F G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Surjectivity of tensorAug
    intro z; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨u, hu⟩ := hF.1 (Ideal.Quotient.mk I r)
    obtain ⟨v, hv⟩ := hG.1 (1 : R ⧸ J)
    let w : TensorObj F G 0 := inclCast F G (rfl : 0 + 0 = 0) (u ⊗ₜ[R] v)
    refine ⟨w, ?_⟩
    change (Ideal.Quotient.factor le_sup_left (F.aug u)) *
      (Ideal.Quotient.factor le_sup_right (G.aug v)) = Ideal.Quotient.mk (I ⊔ J) r
    rw [hu, hv, map_one, mul_one, Ideal.Quotient.factor_mk]
  · -- 2. Exactness at 0
    apply le_antisymm
    · intro w hw
      have hw' : tensorAug F G w = 0 := hw
      clear hw; rename' hw' => hw
      obtain ⟨u₁, hu₁⟩ := hF.1 1
      obtain ⟨v₁, hv₁⟩ := hG.1 1
      let liftI : (R ⧸ I) → R := fun a => (Ideal.Quotient.mk_surjective a).choose
      let liftJ : (R ⧸ J) → R := fun b => (Ideal.Quotient.mk_surjective b).choose
      have hliftI : ∀ a, Ideal.Quotient.mk I (liftI a) = a :=
        fun a => (Ideal.Quotient.mk_surjective a).choose_spec
      have hliftJ : ∀ b, Ideal.Quotient.mk J (liftJ b) = b :=
        fun b => (Ideal.Quotient.mk_surjective b).choose_spec
      let mk0 : (F.obj 0 ⊗[R] G.obj 0) →ₗ[R] TensorObj F G 0 := inclCast F G rfl
      have hmod : ∀ t : F.obj 0 ⊗[R] G.obj 0, ∃ r : R,
          Ideal.Quotient.mk (I ⊔ J) r = tensorAug F G (mk0 t) ∧
          mk0 (t - r • (u₁ ⊗ₜ[R] v₁)) ∈ LinearMap.range (tensorDiff F G 0) := fun t => by
        refine TensorProduct.induction_on t
          ⟨0, by simp [map_zero], ⟨0, by simp [map_zero]⟩⟩ ?_ ?_
        · intro u v
          let a := liftI (F.aug u)
          let b := liftJ (G.aug v)
          have hu_ker : u - a • u₁ ∈ LinearMap.range (F.diff 0) := by
            rw [← hF.2.1, LinearMap.mem_ker, map_sub, map_smul, hu₁, Algebra.smul_def, mul_one,
              Ideal.Quotient.algebraMap_eq, hliftI, sub_self]
          have hv_ker : v - b • v₁ ∈ LinearMap.range (G.diff 0) := by
            rw [← hG.2.1, LinearMap.mem_ker, map_sub, map_smul, hv₁, Algebra.smul_def, mul_one,
              Ideal.Quotient.algebraMap_eq, hliftJ, sub_self]
          obtain ⟨du, hdu⟩ := hu_ker
          obtain ⟨dv, hdv⟩ := hv_ker
          refine ⟨a * b, ?_, ?_⟩
          · change Ideal.Quotient.mk (I ⊔ J) (a * b) =
              (Ideal.Quotient.factorₐ R le_sup_left (F.aug u)) *
                (Ideal.Quotient.factorₐ R le_sup_right (G.aug v))
            rw [← hliftI (F.aug u), ← hliftJ (G.aug v), map_mul]; rfl
          · refine ⟨inclCast F G rfl (du ⊗ₜ[R] v) +
              inclCast F G rfl ((a • u₁) ⊗ₜ[R] dv), ?_⟩
            rw [map_add, tensorDiff_inclCast F G (rfl : 1 + 0 = 0 + 1),
              tensorDiff_inclCast F G (rfl : 0 + 1 = 0 + 1)]
            simp only [tdLeft, tdRight, add_zero, zero_add, pow_zero, one_zsmul,
              LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hdu, hdv, mk0, ← map_add]
            congr 1
            have hba : (a • u₁) ⊗ₜ[R] (b • v₁) = ((a * b) • u₁) ⊗ₜ[R] v₁ := by
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm b a]
            rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, hba, sub_add_sub_cancel,
              TensorProduct.smul_tmul']
        · rintro t₁ t₂ ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩
          refine ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂, ← map_add, ← map_add], ?_⟩
          convert Submodule.add_mem _ h₁ h₂ using 1
          rw [← map_add]; congr 1; rw [add_smul]; abel
      obtain ⟨r, hr, hsub⟩ := hmod (w 0)
      have hws : mk0 (w 0) = w := by
        ext ⟨k, hk⟩; cases (show k = 0 by omega)
        change LinearMap.lTensor (F.obj 0) (objCast G (rfl : 0 = 0)) (w 0) = w 0
        have hid : objCast G (rfl : 0 = 0) = LinearMap.id := rfl
        rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]
      rw [hws] at hr
      have hr0 : Ideal.Quotient.mk (I ⊔ J) r = 0 := hr.trans hw
      obtain ⟨ri, hri, rj, hrj, rfl⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp hr0)
      have hri_ker : ri • u₁ ∈ LinearMap.range (F.diff 0) := by
        rw [← hF.2.1, LinearMap.mem_ker, map_smul, hu₁, Algebra.smul_def, mul_one,
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hri]
      have hrj_ker : rj • v₁ ∈ LinearMap.range (G.diff 0) := by
        rw [← hG.2.1, LinearMap.mem_ker, map_smul, hv₁, Algebra.smul_def, mul_one,
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hrj]
      obtain ⟨dui, hdui⟩ := hri_ker
      obtain ⟨dvj, hdvj⟩ := hrj_ker
      have hrem : mk0 ((ri + rj) • (u₁ ⊗ₜ[R] v₁)) ∈ LinearMap.range (tensorDiff F G 0) := by
        refine ⟨inclCast F G rfl (dui ⊗ₜ[R] v₁) + inclCast F G rfl (u₁ ⊗ₜ[R] dvj), ?_⟩
        rw [map_add, tensorDiff_inclCast F G (rfl : 1 + 0 = 0 + 1),
          tensorDiff_inclCast F G (rfl : 0 + 1 = 0 + 1)]
        simp only [tdLeft, tdRight, add_zero, zero_add, pow_zero, one_zsmul,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hdui, hdvj, mk0, ← map_add]
        congr 1
        rw [add_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      convert Submodule.add_mem _ hsub hrem using 1
      rw [← map_add, sub_add_cancel, hws]
    · rintro _ ⟨z, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (tensorAug_comp_tensorDiff F G) z)
  · -- 3. Exactness at n + 1 via top-down elimination of p = n + 1, n, ..., 0
    intro n
    apply le_antisymm
    · intro w hw
      have hw' : tensorDiff F G n w = 0 := hw
      clear hw; rename' hw' => hw
      have hcoord : ∀ (w₀ : TensorObj F G (n + 1)), tensorDiff F G n w₀ = 0 →
          ∀ (p : ℕ) (hp : p ≤ n),
            LinearMap.rTensor (G.obj (n - p)) (F.diff p)
              (LinearMap.lTensor (F.obj (p + 1))
                (objCast G (by omega : n + 1 - (p + 1) = n - p))
                (w₀ ⟨p + 1, by omega⟩)) +
            ((-1 : ℤ) ^ p) • LinearMap.lTensor (F.obj p) (G.diff (n - p))
              (LinearMap.lTensor (F.obj p)
                (objCast G (by omega : n + 1 - p = n - p + 1))
                (w₀ ⟨p, by omega⟩)) = 0 := fun w₀ hw₀ p hp => by
        simpa [tensorDiff] using congrFun hw₀ ⟨p, by omega⟩
      have hrTor : LinearMap.ker (LinearMap.rTensor (R ⧸ J) (F.diff n)) =
          LinearMap.range (LinearMap.rTensor (R ⧸ J) (F.diff (n + 1))) := by
        apply le_antisymm
        · intro t ht
          have h1 : (TensorProduct.comm R (F.obj (n + 1)) (R ⧸ J)) t ∈
              LinearMap.ker (LinearMap.lTensor (R ⧸ J) (F.diff n)) := by
            rw [LinearMap.mem_ker]
            have : LinearMap.lTensor (R ⧸ J) (F.diff n)
                ((TensorProduct.comm R _ _) t) =
              (TensorProduct.comm R _ _) (LinearMap.rTensor (R ⧸ J) (F.diff n) t) :=
              TensorProduct.induction_on t (by simp) (fun _ _ => rfl) (by intros; simp_all)
            rw [this, LinearMap.mem_ker.mp ht, map_zero]
          rw [hTor n] at h1; obtain ⟨s, hs⟩ := h1
          refine ⟨(TensorProduct.comm R (R ⧸ J) (F.obj (n + 2))) s, ?_⟩
          apply (TensorProduct.comm R (F.obj (n + 1)) (R ⧸ J)).injective
          rw [← hs]
          exact TensorProduct.induction_on s (by simp) (fun _ _ => rfl) (by intros; simp_all)
        · rintro _ ⟨s, rfl⟩
          rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
            F.diff_comp_diff n, LinearMap.rTensor_zero, LinearMap.zero_apply]
      have htop : ∃ z₀ : TensorObj F G (n + 2),
          (w - tensorDiff F G (n + 1) z₀) ⟨n + 1, Nat.lt_succ_self _⟩ = 0 := by
        let wn1 : F.obj (n + 1) ⊗[R] G.obj 0 :=
          LinearMap.lTensor (F.obj (n + 1)) (objCast G (Nat.sub_self (n + 1)))
            (w ⟨n + 1, Nat.lt_succ_self _⟩)
        have hker : LinearMap.lTensor (F.obj (n + 1)) G.aug wn1 ∈
            LinearMap.ker (LinearMap.rTensor (R ⧸ J) (F.diff n)) := by
          rw [LinearMap.mem_ker]
          have hc := congrArg
            (LinearMap.lTensor (F.obj n) (G.aug.comp (objCast G (Nat.sub_self n))))
            (hcoord w hw n le_rfl)
          have hkill : ∀ t : F.obj n ⊗[R] G.obj (n - n + 1),
              LinearMap.lTensor (F.obj n) (G.aug.comp (objCast G (Nat.sub_self n)))
                (LinearMap.lTensor (F.obj n) (G.diff (n - n)) t) = 0 := fun t => by
            rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
            have hz : (G.aug.comp (objCast G (Nat.sub_self n))).comp (G.diff (n - n)) = 0 :=
              LinearMap.ext fun v => aug_comp_diff_cast G (Nat.sub_self n) rfl v
            rw [hz, LinearMap.lTensor_zero, LinearMap.zero_apply]
          rw [map_add, map_zsmul, hkill, smul_zero, add_zero, map_zero] at hc
          rw [← hc]
          have hseq : ∀ (t : F.obj (n + 1) ⊗[R] G.obj (n + 1 - (n + 1))),
              LinearMap.rTensor (R ⧸ J) (F.diff n)
                (LinearMap.lTensor (F.obj (n + 1)) G.aug
                  (LinearMap.lTensor (F.obj (n + 1)) (objCast G (Nat.sub_self (n + 1))) t)) =
              LinearMap.lTensor (F.obj n) (G.aug.comp (objCast G (Nat.sub_self n)))
                (LinearMap.rTensor (G.obj (n - n)) (F.diff n)
                  (LinearMap.lTensor (F.obj (n + 1))
                    (objCast G (by omega : n + 1 - (n + 1) = n - n)) t)) := fun t =>
            TensorProduct.induction_on t (by simp) (fun u v => by
              simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
                objCast_comp]) (by intros; simp_all)
          exact hseq (w ⟨n + 1, Nat.lt_succ_self _⟩)
        rw [hrTor] at hker; obtain ⟨s, hs⟩ := hker
        obtain ⟨za, hza⟩ := LinearMap.lTensor_surjective (F.obj (n + 2)) hG.1 s
        let zA : TensorObj F G (n + 2) := inclCast F G (rfl : (n + 2) + 0 = n + 2) za
        have hdA : LinearMap.lTensor (F.obj (n + 1)) (objCast G (Nat.sub_self (n + 1)))
            (tensorDiff F G (n + 1) zA ⟨n + 1, Nat.lt_succ_self _⟩) =
          LinearMap.rTensor (G.obj 0) (F.diff (n + 1)) za := by
          have h1 : tensorDiff F G (n + 1) zA =
              inclCast F G (by omega : (n + 1) + 0 = n + 1)
                (LinearMap.rTensor (G.obj 0) (F.diff (n + 1)) za) := by
            simpa only [zA, add_zero] using
              tensorDiff_inclCast F G (rfl : (n + 2) + 0 = (n + 1) + 1) za
          rw [h1, inclCast_apply_same, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
            objCast_comp_map]
          have hid : objCast G (rfl : 0 = 0) = LinearMap.id := rfl
          rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]
        have hrem_ker : LinearMap.lTensor (F.obj (n + 1)) (objCast G (Nat.sub_self (n + 1)))
            ((w - tensorDiff F G (n + 1) zA) ⟨n + 1, Nat.lt_succ_self _⟩) ∈
            LinearMap.range (LinearMap.lTensor (F.obj (n + 1)) (G.diff 0)) := by
          rw [← free_lTensor_exact (F.obj (n + 1)) (G.diff 0) G.aug hG.2.1, LinearMap.mem_ker,
            Pi.sub_apply, map_sub, map_sub, hdA, ← hs, ← hza, sub_eq_zero]
          exact TensorProduct.induction_on za (by simp) (fun _ _ => rfl) (by intros; simp_all)
        obtain ⟨zb, hzb⟩ := hrem_ker
        let zB : TensorObj F G (n + 2) :=
          ((-1 : ℤ) ^ (n + 1)) • inclCast F G (rfl : (n + 1) + 1 = n + 2) zb
        have hdB : LinearMap.lTensor (F.obj (n + 1)) (objCast G (Nat.sub_self (n + 1)))
            (tensorDiff F G (n + 1) zB ⟨n + 1, Nat.lt_succ_self _⟩) =
          LinearMap.lTensor (F.obj (n + 1)) (G.diff 0) zb := by
          have h1 := tensorDiff_inclCast F G (rfl : (n + 1) + 1 = (n + 1) + 1) zb
          dsimp only [tdLeft, tdRight] at h1
          have hne : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)).1 ≠ n := by dsimp; omega
          simp only [zB, map_zsmul, h1, Pi.smul_apply, Pi.add_apply,
            inclCast_apply_ne F G _ ⟨n + 1, Nat.lt_succ_self _⟩ hne, zero_add, smul_smul,
            ← pow_add, show (n + 1) + (n + 1) = 2 * (n + 1) by omega, pow_mul, even_two,
            Even.neg_one_pow, one_pow, one_zsmul]
          rw [inclCast_apply_same, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
            objCast_comp_map]
          have hid : objCast G (rfl : 0 = 0) = LinearMap.id := rfl
          rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]
        refine ⟨zA + zB, lTensor_objCast_inv (F.obj (n + 1)) G (Nat.sub_self (n + 1)) ?_⟩
        rw [map_add, sub_add_eq_sub_sub, Pi.sub_apply, map_sub, hdB, hzb, map_zero, sub_self]
      have hdown : ∀ (m : ℕ),
          ∃ z : TensorObj F G (n + 2),
            ∀ (p : ℕ) (hp1 : n + 1 - m ≤ p) (hp2 : p ≤ n + 1),
              (w - tensorDiff F G (n + 1) z) ⟨p, Nat.lt_succ_of_le hp2⟩ = 0 := by
        intro m
        induction m with
        | zero =>
          obtain ⟨z₀, hz₀⟩ := htop
          refine ⟨z₀, fun p hp1 hp2 => ?_⟩
          have hpe : p = n + 1 := by omega
          subst hpe; exact hz₀
        | succ m ih =>
          obtain ⟨z, hz⟩ := ih
          by_cases hle : m ≤ n
          · set p₀ := n - m
            set w' : TensorObj F G (n + 1) := w - tensorDiff F G (n + 1) z
            have hw' : tensorDiff F G n w' = 0 := by
              simp only [w', map_sub, hw, zero_sub, neg_eq_zero]
              exact LinearMap.congr_fun (tensorDiff_comp_tensorDiff F G n) z
            have hnext : w' ⟨p₀ + 1, by omega⟩ = 0 := hz (p₀ + 1) (by omega) (by omega)
            let wp : F.obj p₀ ⊗[R] G.obj (n - p₀ + 1) :=
              LinearMap.lTensor (F.obj p₀)
                (objCast G (by omega : n + 1 - p₀ = n - p₀ + 1)) (w' ⟨p₀, by omega⟩)
            have hwp : wp ∈
                LinearMap.range (LinearMap.lTensor (F.obj p₀) (G.diff (n - p₀ + 1))) := by
              rw [← free_lTensor_exact (F.obj p₀) (G.diff (n - p₀ + 1)) (G.diff (n - p₀))
                (hG.2.2.1 (n - p₀)), LinearMap.mem_ker]
              have hc := hcoord w' hw' p₀ (by omega)
              rw [hnext, map_zero, map_zero, zero_add] at hc
              have := congrArg (((-1 : ℤ) ^ p₀) • ·) hc
              simpa [wp, smul_smul, ← pow_add, show p₀ + p₀ = 2 * p₀ by omega, pow_mul] using this
            obtain ⟨zp, hzp⟩ := hwp
            have hsum : p₀ + ((n - p₀ + 1) + 1) = (n + 1) + 1 := by omega
            let zP : TensorObj F G (n + 2) :=
              ((-1 : ℤ) ^ p₀) • inclCast F G hsum zp
            have hdiff_zP : ∀ (k : Fin (n + 2)), p₀ ≤ k.1 →
                tensorDiff F G (n + 1) zP k =
                  inclCast F G (by omega : p₀ + (n - p₀ + 1) = n + 1)
                    (LinearMap.lTensor (F.obj p₀) (G.diff (n - p₀ + 1)) zp) k :=
              fun k hk => by
                have hfst : ∀ (a b : ℕ) (hs : a + (b + 1) = (n + 1) + 1)
                    (t : F.obj a ⊗[R] G.obj (b + 1)),
                    a ≤ k.1 → tdLeft F G hs t k = 0 := by
                  intro a b hs t hak
                  cases a with
                  | zero => rfl
                  | succ p' =>
                    have hk' : k.1 ≠ p' := by omega
                    exact inclCast_apply_ne F G _ k hk' _
                have htd := tensorDiff_inclCast F G hsum zp
                have hf0 := hfst p₀ (n - p₀ + 1) hsum zp hk
                rw [show zP = ((-1 : ℤ) ^ p₀) • inclCast F G hsum zp from rfl, map_zsmul, htd,
                  Pi.smul_apply, Pi.add_apply, hf0, zero_add]
                dsimp only [tdRight]
                rw [Pi.smul_apply, smul_smul, ← pow_add, show p₀ + p₀ = 2 * p₀ by omega,
                  pow_mul, even_two.neg_one_pow, one_pow, one_zsmul]
            have hdzP_gt : ∀ (p : ℕ) (h1 : p₀ < p) (h2 : p ≤ n + 1),
                tensorDiff F G (n + 1) zP ⟨p, Nat.lt_succ_of_le h2⟩ = 0 := fun p h1 h2 => by
              have hle' : p₀ ≤ p := Nat.le_of_lt h1
              rw [hdiff_zP ⟨p, Nat.lt_succ_of_le h2⟩ hle']
              exact inclCast_apply_ne F G _ ⟨p, Nat.lt_succ_of_le h2⟩ (ne_of_gt h1) _
            have hdzP_eq : LinearMap.lTensor (F.obj p₀)
                (objCast G (by omega : n + 1 - p₀ = n - p₀ + 1))
                (tensorDiff F G (n + 1) zP ⟨p₀, by omega⟩) = wp := by
              rw [hdiff_zP ⟨p₀, by omega⟩ le_rfl, inclCast_apply_same, ← LinearMap.comp_apply,
                ← LinearMap.lTensor_comp, objCast_comp_map]
              have hid : objCast G (rfl : n - p₀ + 1 = n - p₀ + 1) = LinearMap.id := rfl
              rw [hid, LinearMap.lTensor_id, LinearMap.id_apply, hzp]
            refine ⟨z + zP, fun p hp1 hp2 => ?_⟩
            rw [map_add, sub_add_eq_sub_sub, Pi.sub_apply]
            change w' ⟨p, _⟩ - tensorDiff F G (n + 1) zP ⟨p, _⟩ = 0
            by_cases hgt : p₀ < p
            · rw [hz p (by omega) hp2, hdzP_gt p hgt hp2, sub_zero]
            · have hpe : p = p₀ := by omega
              subst hpe
              refine lTensor_objCast_inv (F.obj p₀) G (by omega : n + 1 - p₀ = n - p₀ + 1) ?_
              rw [map_sub, map_zero, hdzP_eq]; exact sub_self wp
          · refine ⟨z, fun p hp1 hp2 => hz p (by omega) hp2⟩
      obtain ⟨z, hz⟩ := hdown (n + 1)
      refine ⟨z, funext fun ⟨p, hp⟩ => ?_⟩
      exact (sub_eq_zero.mp (hz p (by omega) (Nat.le_of_lt_succ hp))).symm
    · rintro _ ⟨z, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (tensorDiff_comp_tensorDiff F G n) z)
  · -- 4. Minimality
    intro n y hy
    obtain ⟨w, rfl⟩ := hy
    change tensorDiff F G n w ∈ paramIdeal x • (⊤ : Submodule R (TensorObj F G n))
    rw [tensorObj_eq_sum F G (n + 1) w, map_sum]
    refine Submodule.sum_mem _ fun ⟨p, hp⟩ _ => ?_
    have hsmul_incl : ∀ (a b : ℕ) (hab : a + b = n),
        (∀ u ∈ paramIdeal x • (⊤ : Submodule R (F.obj a)), ∀ v : G.obj b,
          inclCast F G hab (u ⊗ₜ[R] v) ∈
            paramIdeal x • (⊤ : Submodule R (TensorObj F G n))) ∧
        (∀ u : F.obj a, ∀ v ∈ paramIdeal x • (⊤ : Submodule R (G.obj b)),
          inclCast F G hab (u ⊗ₜ[R] v) ∈
            paramIdeal x • (⊤ : Submodule R (TensorObj F G n))) := fun a b hab =>
      ⟨fun u hu v => Submodule.smul_induction_on hu
        (fun r hr y _ => by
          rw [← TensorProduct.smul_tmul', map_smul]
          exact Submodule.smul_mem_smul hr Submodule.mem_top)
        (fun _ _ h₁ h₂ => by rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ h₁ h₂),
       fun u v hv => Submodule.smul_induction_on hv
        (fun r hr y _ => by
          rw [TensorProduct.tmul_smul, map_smul]
          exact Submodule.smul_mem_smul hr Submodule.mem_top)
        (fun _ _ h₁ h₂ => by rw [TensorProduct.tmul_add, map_add]; exact Submodule.add_mem _ h₁ h₂)⟩
    suffices h : ∀ (q : ℕ) (hpq : p + q = n + 1) (t : F.obj p ⊗[R] G.obj q),
        tensorDiff F G n (inclCast F G hpq t) ∈
          paramIdeal x • (⊤ : Submodule R (TensorObj F G n)) from
      h (n + 1 - p) (by omega) (w ⟨p, hp⟩)
    intro q hpq t
    refine TensorProduct.induction_on t
      (by simp only [map_zero]; exact Submodule.zero_mem _)
      (fun u v => ?_)
      (fun _ _ ha hb => by simp only [map_add]; exact Submodule.add_mem _ ha hb)
    rw [tensorDiff_inclCast F G hpq (u ⊗ₜ[R] v)]
    refine Submodule.add_mem _ ?_ ?_
    · cases p with
      | zero => exact Submodule.zero_mem _
      | succ p' => exact (hsmul_incl p' q (by omega)).1 _ (hF.2.2.2 p' ⟨u, rfl⟩) v
    · cases q with
      | zero => exact Submodule.zero_mem _
      | succ q' =>
        exact zsmul_mem
          ((hsmul_incl p q' (by omega)).2 u _ (hG.2.2.2 q' ⟨v, rfl⟩)) _

lemma buildPhi_multiplicative {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F)
    (G : AugmentedFreeComplex R J) (hG : IsMinimalFreeResolution x G)
    (hFG : IsMinimalFreeResolution x (tensorComplex F G))
    (p q : ℕ) (u : F.obj p) (v : G.obj q) :
    buildPhi x hx (tensorComplex F G) hFG (p + q) (tensorIncl F G p q (u ⊗ₜ[R] v) ⊗ₜ[R] 1) =
      koszulHomologyWedge x rfl
        (buildPhi x hx F hF p (u ⊗ₜ[R] 1)) (buildPhi x hx G hG q (v ⊗ₜ[R] 1)) := by
  rw [buildPhi_tmul_one x hx (tensorComplex F G) hFG (p + q),
    buildPhi_tmul_one x hx F hF p, buildPhi_tmul_one x hx G hG q]
  obtain ⟨cF, hcF⟩ := exists_staircase x hx F hF p u
  obtain ⟨cG, hcG⟩ := exists_staircase x hx G hG q v
  let term : ∀ (m r a b : ℕ), m + r = p + q → a ≤ p → b ≤ q → a + b = r →
      KoszulChain ((tensorComplex F G).obj m) d r :=
    fun m r a b hmr ha hb hab =>
      ((-1 : ℤ) ^ (a * (q - b))) •
        (inclCast F G (by omega : (p - a) + (q - b) = m) ∘
          wedgeWith (TensorProduct.mk R (F.obj (p - a)) (G.obj (q - b))) hab
            (cF (p - a) a (by omega)) (cG (q - b) b (by omega)))
  let C : Staircase (tensorComplex F G) d (p + q) := fun m r hmr =>
    ∑ ab : Fin (p + 1) × Fin (q + 1),
      if hab : ab.1.1 + ab.2.1 = r then
        term m r ab.1.1 ab.2.1 hmr (Nat.le_of_lt_succ ab.1.2) (Nat.le_of_lt_succ ab.2.2) hab
      else 0
  have hC : IsStaircase x (tensorComplex F G) (p + q) (tensorIncl F G p q (u ⊗ₜ[R] v)) C := by
    refine ⟨?_, ?_⟩
    · simp only [C, Finset.sum_apply]
      rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ p⟩, ⟨0, Nat.zero_lt_succ q⟩)]
      · simp only [Nat.add_zero, ↓reduceDIte, term, zero_mul, pow_zero, one_zsmul,
          Function.comp_apply, wedgeWith, LinearMap.coe_mk, AddHom.coe_mk, emptyIdx, Nat.sub_zero]
        have hmem : (∅ : Finset (Fin d)) ∈ (∅ : Finset (Fin d)).powersetCard 0 := by simp
        rw [Finset.sum_eq_single ⟨∅, hmem⟩]
        · have hcu : cF p 0 (Nat.add_zero p) (emptyIdx d) = u := hcF.1
          have hcv : cG q 0 (Nat.add_zero q) (emptyIdx d) = v := hcG.1
          have h1 : (⟨∅, (Finset.mem_powersetCard.mp hmem).2⟩ : KoszulIdx d 0) = emptyIdx d := rfl
          have h2 : (⟨∅ \ ∅, by simp⟩ : KoszulIdx d 0) = emptyIdx d := rfl
          have hw0 : wedgeInv (∅ : Finset (Fin d)) (∅ \ ∅) = 0 := by simp [wedgeInv]
          simp only [hw0, pow_zero, one_zsmul, TensorProduct.mk_apply, h1, h2, hcu, hcv,
            inclCast_rfl]
        · intro A _ hne
          exact absurd (Subtype.ext (Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp A.2).2)) hne
        · intro hf; exact absurd (Finset.mem_univ _) hf
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ _ hne
        have hne0 : a + b ≠ 0 := fun e => hne (by ext <;> (dsimp; omega))
        rw [dif_neg hne0]; rfl
      · intro hf; exact absurd (Finset.mem_univ _) hf
    · intro m r hmr
      simp only [C, map_sum]
      let fL : ∀ (a b : ℕ), a < p → b ≤ q → a + b = r → KoszulChain (TensorObj F G m) d r :=
        fun a b ha hb hab T =>
          ((-1 : ℤ) ^ (m + 1)) • ((-1 : ℤ) ^ (a * (q - b))) •
            inclCast F G (by omega : (p - (a + 1)) + (q - b) = m)
              (wedgeWith (TensorProduct.mk R (F.obj (p - (a + 1))) (G.obj (q - b))) hab
                (F.diff (p - (a + 1)) ∘
                  cF (p - (a + 1) + 1) a (by omega))
                (cG (q - b) b (by omega)) T)
      let fR : ∀ (a b : ℕ), a ≤ p → b < q → a + b = r → KoszulChain (TensorObj F G m) d r :=
        fun a b ha hb hab T =>
          ((-1 : ℤ) ^ (m + 1)) • ((-1 : ℤ) ^ (a * (q - b) + (p - a))) •
            inclCast F G (by omega : (p - a) + (q - (b + 1)) = m)
              (wedgeWith (TensorProduct.mk R (F.obj (p - a)) (G.obj (q - (b + 1)))) hab
                (cF (p - a) a (by omega))
                (G.diff (q - (b + 1)) ∘
                  cG (q - (b + 1) + 1) b (by omega)) T)
      have hLHS : ∀ ab : Fin (p + 1) × Fin (q + 1),
          koszulDiff x (TensorObj F G m) r
            (if hab : ab.1.1 + ab.2.1 = r + 1 then
              term m (r + 1) ab.1.1 ab.2.1 (by omega) (Nat.le_of_lt_succ ab.1.2)
                (Nat.le_of_lt_succ ab.2.2) hab
            else 0) =
          (match ab.1 with
            | ⟨0, _⟩ => 0
            | ⟨a' + 1, ha'⟩ =>
              if hab : a' + ab.2.1 = r then
                fL a' ab.2.1 (Nat.lt_of_succ_lt_succ ha') (Nat.le_of_lt_succ ab.2.2) hab
              else 0) +
          (match ab.2 with
            | ⟨0, _⟩ => 0
            | ⟨b' + 1, hb'⟩ =>
              if hab : ab.1.1 + b' = r then
                fR ab.1.1 b' (Nat.le_of_lt_succ ab.1.2) (Nat.lt_of_succ_lt_succ hb') hab
              else 0) := by
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        by_cases hab : a + b = r + 1
        · rw [dif_pos hab]
          simp only [term, map_zsmul, koszulDiff_map, koszulDiff_wedgeWith]
          funext T
          simp only [Pi.smul_apply, Function.comp_apply, Pi.add_apply, map_add, smul_add]
          congr 1
          · cases a with
            | zero => simp [leibnizLeft]
            | succ a' =>
              dsimp only
              have hab' : a' + b = r := by omega
              rw [dif_pos hab']
              simp only [leibnizLeft, LinearMap.comp_apply, hcF.2 (p - (a' + 1)) a' (by omega),
                map_zsmul, LinearMap.smul_apply, Pi.smul_apply, fL, smul_smul, ← pow_add]
              congr 1; apply neg_one_pow_eq
              rw [Nat.add_mul, one_mul]; omega
          · cases b with
            | zero => simp [leibnizRight]
            | succ b' =>
              dsimp only
              have hab' : a + b' = r := by omega
              rw [dif_pos hab']
              simp only [leibnizRight, LinearMap.smul_apply, LinearMap.compl₂_apply,
                hcG.2 (q - (b' + 1)) b' (by omega), map_zsmul, Pi.smul_apply, fR, smul_smul,
                ← pow_add]
              congr 1; apply neg_one_pow_eq
              have hmul : a * (q - b') = a * (q - (b' + 1)) + a := by
                rw [show q - b' = (q - (b' + 1)) + 1 by omega, Nat.mul_add, mul_one]
              omega
        · rw [dif_neg hab, map_zero]; symm
          cases a with
          | zero =>
            cases b with
            | zero => rfl
            | succ b' =>
              change (0 : KoszulChain (TensorObj F G m) d r) + (if h : 0 + b' = r then _ else 0) = 0
              rw [dif_neg (by omega), add_zero]
          | succ a' =>
            cases b with
            | zero =>
              change (if h : a' + 0 = r then _ else 0) + (0 : KoszulChain (TensorObj F G m) d r) = 0
              rw [dif_neg (by omega), add_zero]
            | succ b' =>
              change (if h : a' + (b' + 1) = r then _ else 0) +
                (if h : (a' + 1) + b' = r then _ else 0) = 0
              rw [dif_neg (by omega), dif_neg (by omega), add_zero]
      simp_rw [hLHS, Finset.sum_add_distrib]
      have hRHS : ∀ ab : Fin (p + 1) × Fin (q + 1),
          (((-1 : ℤ) ^ (m + 1)) •
            ((tensorComplex F G).diff m ∘
              (if hab : ab.1.1 + ab.2.1 = r then
                term (m + 1) r ab.1.1 ab.2.1 hmr (Nat.le_of_lt_succ ab.1.2)
                  (Nat.le_of_lt_succ ab.2.2) hab
              else 0))) =
          (if h : ab.1.1 < p ∧ ab.1.1 + ab.2.1 = r then
            fL ab.1.1 ab.2.1 h.1 (Nat.le_of_lt_succ ab.2.2) h.2 else 0) +
          (if h : ab.2.1 < q ∧ ab.1.1 + ab.2.1 = r then
            fR ab.1.1 ab.2.1 (Nat.le_of_lt_succ ab.1.2) h.1 h.2 else 0) := by
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        funext T
        by_cases hab : a + b = r
        · simp only [dif_pos hab, term, Pi.smul_apply, Function.comp_apply, map_zsmul, Pi.add_apply]
          change ((-1 : ℤ) ^ (m + 1)) • ((-1 : ℤ) ^ (a * (q - b))) •
            tensorDiff F G m (inclCast F G _ _) = _
          rw [tensorDiff_inclCast, smul_add, smul_add]
          congr 1
          · by_cases hpa : a < p
            · rw [dif_pos ⟨hpa, hab⟩]; dsimp only [fL]
              congr 2
              suffices haux : ∀ (k l : ℕ) (hkl : k = l + 1) (hk : k + (q - b) = m + 1)
                  (hl : l + (q - b) = m) (c1 : KoszulChain (F.obj k) d a)
                  (c1' : KoszulChain (F.obj (l + 1)) d a),
                  (∀ S, objCast F hkl (c1 S) = c1' S) →
                  tdLeft F G hk
                    (wedgeWith (TensorProduct.mk R (F.obj k) (G.obj (q - b))) hab
                      c1 (cG (q - b) b (by omega)) T) =
                  inclCast F G hl
                    (wedgeWith (TensorProduct.mk R (F.obj l) (G.obj (q - b))) hab
                      (F.diff l ∘ c1') (cG (q - b) b (by omega)) T) from
                haux (p - a) (p - (a + 1)) (by omega) _ _ _ _
                  (staircase_cast cF (by omega) (by omega) (by omega))
              intro k l hkl hk hl c1 c1' hc1; subst hkl
              have hce : c1 = c1' := funext hc1; subst hce
              dsimp only [tdLeft]; congr 1
              simp [wedgeWith, map_sum, map_zsmul]
            · rw [dif_neg (fun g => hpa g.1), Pi.zero_apply]
              suffices haux : ∀ (k : ℕ), k = 0 → ∀ (hk : k + (q - b) = m + 1)
                  (t : F.obj k ⊗[R] G.obj (q - b)), tdLeft F G hk t = 0 by
                rw [haux (p - a) (by omega) _ _, smul_zero, smul_zero]
              intro k hk0; subst hk0; intros; rfl
          · by_cases hqb : b < q
            · rw [dif_pos ⟨hqb, hab⟩]; dsimp only [fR]
              congr 1
              suffices haux : ∀ (k l : ℕ) (hkl : k = l + 1) (hk : (p - a) + k = m + 1)
                  (hl : (p - a) + l = m) (c2 : KoszulChain (G.obj k) d b)
                  (c2' : KoszulChain (G.obj (l + 1)) d b),
                  (∀ S, objCast G hkl (c2 S) = c2' S) →
                  ((-1 : ℤ) ^ (a * (q - b))) •
                    tdRight F G hk
                      (wedgeWith (TensorProduct.mk R (F.obj (p - a)) (G.obj k)) hab
                        (cF (p - a) a (by omega)) c2 T) =
                  ((-1 : ℤ) ^ (a * (q - b) + (p - a))) •
                    inclCast F G hl
                      (wedgeWith (TensorProduct.mk R (F.obj (p - a)) (G.obj l)) hab
                        (cF (p - a) a (by omega)) (G.diff l ∘ c2') T) from
                haux (q - b) (q - (b + 1)) (by omega) _ _ _ _
                  (staircase_cast cG (by omega) (by omega) (by omega))
              intro k l hkl hk hl c2 c2' hc2; subst hkl
              have hce : c2 = c2' := funext hc2; subst hce
              dsimp only [tdRight]; rw [smul_smul, ← pow_add]
              congr 2
              simp [wedgeWith, map_sum, map_zsmul]
            · rw [dif_neg (fun g => hqb g.1), Pi.zero_apply]
              suffices haux : ∀ (k : ℕ), k = 0 → ∀ (hk : (p - a) + k = m + 1)
                  (t : F.obj (p - a) ⊗[R] G.obj k), tdRight F G hk t = 0 by
                rw [haux (q - b) (by omega) _ _, smul_zero, smul_zero]
              intro k hk0; subst hk0; intros; rfl
        · simp [dif_neg hab, dif_neg (fun g : a < p ∧ a + b = r => hab g.2),
            dif_neg (fun g : b < q ∧ a + b = r => hab g.2)]
      have hRHS_sum : ((-1 : ℤ) ^ (m + 1)) •
          ((tensorComplex F G).diff m ∘ ∑ ab : Fin (p + 1) × Fin (q + 1),
            if hab : ab.1.1 + ab.2.1 = r then
              term (m + 1) r ab.1.1 ab.2.1 hmr (Nat.le_of_lt_succ ab.1.2)
                (Nat.le_of_lt_succ ab.2.2) hab
            else 0) =
          ∑ ab : Fin (p + 1) × Fin (q + 1),
            ((-1 : ℤ) ^ (m + 1)) • ((tensorComplex F G).diff m ∘
              if hab : ab.1.1 + ab.2.1 = r then
                term (m + 1) r ab.1.1 ab.2.1 hmr (Nat.le_of_lt_succ ab.1.2)
                  (Nat.le_of_lt_succ ab.2.2) hab
              else 0) := by
        ext T; simp [Finset.sum_apply, map_sum, Finset.smul_sum]
      rw [hRHS_sum]; simp_rw [hRHS, Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
          Fin.sum_univ_succ (n := p), Fin.sum_univ_castSucc (n := p)]
        have hzL : (∑ b : Fin (q + 1),
            match (0 : Fin (p + 1)) with
            | ⟨0, _⟩ => (0 : KoszulChain (TensorObj F G m) d r)
            | ⟨a' + 1, ha'⟩ =>
              if hab : a' + b.1 = r then
                fL a' b.1 (Nat.lt_of_succ_lt_succ ha') (Nat.le_of_lt_succ b.2) hab
              else 0) = 0 := Finset.sum_eq_zero fun _ _ => rfl
        rw [hzL, zero_add]
        dsimp only [Fin.succ, Fin.val_last, Fin.val_castSucc]
        simp only [lt_self_iff_false, false_and, ↓reduceDIte, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : a'.1 + b.1 = r
        · rw [dif_pos hab, dif_pos ⟨a'.2, hab⟩]
        · rw [dif_neg hab, dif_neg (fun g => hab g.2)]
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fin.sum_univ_succ (n := q), Fin.sum_univ_castSucc (n := q)]
        have hzR : (match (0 : Fin (q + 1)) with
            | ⟨0, _⟩ => (0 : KoszulChain (TensorObj F G m) d r)
            | ⟨b' + 1, hb'⟩ =>
              if hab : a.1 + b' = r then
                fR a.1 b' (Nat.le_of_lt_succ a.2) (Nat.lt_of_succ_lt_succ hb') hab
              else 0) = 0 := rfl
        rw [hzR, zero_add]
        dsimp only [Fin.succ, Fin.val_last, Fin.val_castSucc]
        simp only [lt_self_iff_false, false_and, ↓reduceDIte, add_zero]
        refine Finset.sum_congr rfl fun b' _ => ?_
        by_cases hab : a.1 + b'.1 = r
        · rw [dif_pos hab, dif_pos ⟨b'.2, hab⟩]
        · rw [dif_neg hab, dif_neg (fun g => hab g.2)]
  rw [phiRaw_eq_of_staircase x hx (tensorComplex F G) hFG (p + q) _ hC,
    phiRaw_eq_of_staircase x hx F hF p u hcF,
    phiRaw_eq_of_staircase x hx G hG q v hcG]
  change Submodule.Quotient.mk (p := koszulBoundaries x (R ⧸ (I ⊔ J)) (p + q))
      ⟨staircaseTop (tensorComplex F G) (p + q) C,
        staircaseTop_mem_cycles x (tensorComplex F G) (p + q) hC⟩ =
    Submodule.Quotient.mk (p := koszulBoundaries x (R ⧸ (I ⊔ J)) (p + q))
      ⟨koszulWedgeChain rfl (staircaseTop F p cF) (staircaseTop G q cG), _⟩
  congr 1; apply Subtype.ext; ext S
  change (tensorComplex F G).aug (C 0 (p + q) (Nat.zero_add _) S) =
    koszulWedgeChain rfl (staircaseTop F p cF) (staircaseTop G q cG) S
  simp only [C, Finset.sum_apply]
  rw [Finset.sum_eq_single (⟨p, Nat.lt_succ_self p⟩, ⟨q, Nat.lt_succ_self q⟩)]
  · simp only [↓reduceDIte, term, Nat.sub_self, mul_zero, pow_zero, one_zsmul,
      Function.comp_apply, wedgeWith, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul,
      koszulWedgeChain, staircaseTop]
    refine Finset.sum_congr rfl fun A _ => ?_
    congr 1
    have hpp : p - p = 0 := Nat.sub_self p
    have hqq : q - q = 0 := Nat.sub_self q
    suffices haux : ∀ (a b : ℕ) (ha : a = 0) (hb : b = 0) (hab : a + b = 0)
        (u1 : F.obj a) (u0 : F.obj 0) (v1 : G.obj b) (v0 : G.obj 0),
        objCast F ha u1 = u0 → objCast G hb v1 = v0 →
        tensorAug F G (inclCast F G hab (u1 ⊗ₜ[R] v1)) =
          factorMulPairing (F.aug u0) (G.aug v0) from
      haux (p - p) (q - q) hpp hqq (by omega) _ _ _ _
        (staircase_cast cF hpp (by omega) (by omega) _)
        (staircase_cast cG hqq (by omega) (by omega) _)
    intro a b ha hb hab u1 u0 v1 v0 hu hv; subst ha; subst hb; cases hu; cases hv; rfl
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ _ hne
    have : a + b ≠ p + q := fun e => hne (by ext <;> (dsimp; omega))
    simp [dif_neg this]
  · intro hf; exact absurd (Finset.mem_univ _) hf

noncomputable def residueMulEquiv {R : Type u} [CommRing R] (J : Ideal R) :
    ((R ⧸ J) ⊗[R] (R ⧸ J)) ≃ₗ[R] (R ⧸ J) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mul R (R ⧸ J)))
    { toFun := fun a => a ⊗ₜ[R] (1 : R ⧸ J)
      map_add' := fun a b => TensorProduct.add_tmul a b 1
      map_smul' := fun r a => TensorProduct.smul_tmul' r a 1 }
    (LinearMap.ext fun a => mul_one a)
    (by
      apply TensorProduct.ext'; intro a b
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
      change (a * Ideal.Quotient.mk J s) ⊗ₜ[R] (1 : R ⧸ J) = a ⊗ₜ[R] Ideal.Quotient.mk J s
      have hs : (Ideal.Quotient.mk J s : R ⧸ J) = s • (1 : R ⧸ J) := by
        rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
      rw [hs, mul_smul_comm, mul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul])

noncomputable def tensorOverResidueEquiv {R : Type u} [CommRing R] (J : Ideal R)
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    ((M ⊗[R] (R ⧸ J)) ⊗[R] (N ⊗[R] (R ⧸ J))) ≃ₗ[R] ((M ⊗[R] N) ⊗[R] (R ⧸ J)) :=
  (TensorProduct.tensorTensorTensorComm R M (R ⧸ J) N (R ⧸ J)).trans
    (LinearEquiv.lTensor (M ⊗[R] N) (residueMulEquiv J))

noncomputable def piTensorRightEquiv {R : Type u} [CommRing R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (K : Type u) [AddCommGroup K] [Module R K] :
    (∀ i : ι, M i ⊗[R] K) ≃ₗ[R] ((∀ i : ι, M i) ⊗[R] K) :=
  LinearEquiv.ofLinearMap
    (∑ i : ι, LinearMap.rTensor K (LinearMap.single R M i) ∘ₗ LinearMap.proj i)
    (LinearMap.pi fun i => LinearMap.rTensor K (LinearMap.proj i))
    (by
      apply TensorProduct.ext'; intro f k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply,
        LinearMap.pi_apply, LinearMap.proj_apply, LinearMap.rTensor_tmul,
        ← TensorProduct.sum_tmul]
      congr 1; ext j; simp [Finset.sum_apply])
    (LinearMap.ext fun x => funext fun j => by
      simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.id_apply, map_sum, LinearMap.proj_apply]
      rw [Finset.sum_eq_single j]
      · have : (LinearMap.proj j).comp (LinearMap.single R M j) = LinearMap.id :=
          LinearMap.ext fun m => by simp
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, this, LinearMap.rTensor_id,
          LinearMap.id_apply]
      · intro i _ hne
        have : (LinearMap.proj j).comp (LinearMap.single R M i) = 0 :=
          LinearMap.ext fun m => by simp [Pi.single_eq_of_ne (Ne.symm hne)]
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, this, LinearMap.rTensor_zero,
          LinearMap.zero_apply]
      · intro hf; exact absurd (Finset.mem_univ _) hf)

noncomputable def buildKunneth {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F)
    (G : AugmentedFreeComplex R J) (hG : IsMinimalFreeResolution x G)
    (hFG : IsMinimalFreeResolution x (tensorComplex F G)) (n : ℕ) :
    (∀ p : Fin (n + 1), KoszulHomology x I p.1 ⊗[R] KoszulHomology x J (n - p.1)) ≃ₗ[R]
      KoszulHomology x (I ⊔ J) n :=
  ((LinearEquiv.piCongrRight fun p : Fin (n + 1) =>
      (TensorProduct.congr (buildPhi x hx F hF p.1).symm
        (buildPhi x hx G hG (n - p.1)).symm).trans
        (tensorOverResidueEquiv (paramIdeal x) (F.obj p.1) (G.obj (n - p.1)))).trans
    (piTensorRightEquiv (fun p : Fin (n + 1) => F.obj p.1 ⊗[R] G.obj (n - p.1))
      (ResidueRing x))).trans
    (buildPhi x hx (tensorComplex F G) hFG n)

lemma buildKunneth_single {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R)
    (hx : RingTheory.Sequence.IsRegular R (List.ofFn x)) {I J : Ideal R}
    (F : AugmentedFreeComplex R I) (hF : IsMinimalFreeResolution x F)
    (G : AugmentedFreeComplex R J) (hG : IsMinimalFreeResolution x G)
    (hFG : IsMinimalFreeResolution x (tensorComplex F G)) (n : ℕ)
    (p : Fin (n + 1)) (α : KoszulHomology x I p.1) (β : KoszulHomology x J (n - p.1)) :
    buildKunneth x hx F hF G hG hFG n
      (LinearMap.single R
        (fun a : Fin (n + 1) => KoszulHomology x I a.1 ⊗[R] KoszulHomology x J (n - a.1))
        p (α ⊗ₜ[R] β)) =
      koszulHomologyWedge x (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) α β := by
  obtain ⟨u, hu⟩ := phiRaw_surjective x hx F hF p.1 α
  obtain ⟨v, hv⟩ := phiRaw_surjective x hx G hG (n - p.1) β
  rw [← buildPhi_tmul_one x hx F hF p.1 u] at hu
  rw [← buildPhi_tmul_one x hx G hG (n - p.1) v] at hv
  rw [← hu, ← hv]; clear hu hv
  have h1 : buildKunneth x hx F hF G hG hFG n
      (LinearMap.single R
        (fun a : Fin (n + 1) => KoszulHomology x I a.1 ⊗[R] KoszulHomology x J (n - a.1)) p
        (buildPhi x hx F hF p.1 (u ⊗ₜ[R] 1) ⊗ₜ[R]
          buildPhi x hx G hG (n - p.1) (v ⊗ₜ[R] 1))) =
    buildPhi x hx (tensorComplex F G) hFG n
      ((LinearMap.single R (fun a : Fin (n + 1) => F.obj a.1 ⊗[R] G.obj (n - a.1)) p
        (u ⊗ₜ[R] v)) ⊗ₜ[R] 1) := by
    let g : ∀ a : Fin (n + 1), (F.obj a.1 ⊗[R] G.obj (n - a.1)) ⊗[R] ResidueRing x := fun a =>
      tensorOverResidueEquiv (paramIdeal x) (F.obj a.1) (G.obj (n - a.1))
        ((TensorProduct.congr (buildPhi x hx F hF a.1).symm
          (buildPhi x hx G hG (n - a.1)).symm)
          (LinearMap.single R
            (fun a : Fin (n + 1) => KoszulHomology x I a.1 ⊗[R] KoszulHomology x J (n - a.1)) p
            (buildPhi x hx F hF p.1 (u ⊗ₜ[R] 1) ⊗ₜ[R]
              buildPhi x hx G hG (n - p.1) (v ⊗ₜ[R] 1)) a))
    unfold buildKunneth
    simp only [LinearEquiv.trans_apply]
    congr 1
    change (∑ a : Fin (n + 1),
        LinearMap.rTensor (ResidueRing x)
          (LinearMap.single R (fun b : Fin (n + 1) => F.obj b.1 ⊗[R] G.obj (n - b.1)) a)
          ∘ₗ LinearMap.proj a) g = _
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single p]
    · simp only [g, LinearMap.single_apply, Pi.single_eq_same, TensorProduct.congr_tmul,
        LinearEquiv.symm_apply_apply]
      have htor : tensorOverResidueEquiv (paramIdeal x) (F.obj p.1) (G.obj (n - p.1))
          ((u ⊗ₜ[R] 1) ⊗ₜ[R] (v ⊗ₜ[R] 1)) = (u ⊗ₜ[R] v) ⊗ₜ[R] 1 := by
        change (u ⊗ₜ[R] v) ⊗ₜ[R] ((1 : ResidueRing x) * 1) = _
        rw [mul_one]
      rw [htor]; rfl
    · intro a _ hne
      simp [g, LinearMap.single_apply, Pi.single_eq_of_ne hne]
    · intro hf; exact absurd (Finset.mem_univ _) hf
  rw [h1]
  rcases p with ⟨pval, hplt⟩
  dsimp only at u v ⊢
  suffices hgen : ∀ (qval : ℕ) (hpq : pval + qval = n) (hplt' : pval < n + 1)
      (v' : G.obj (n - pval)),
      buildPhi x hx (tensorComplex F G) hFG n
        ((LinearMap.single R (fun a : Fin (n + 1) => F.obj a.1 ⊗[R] G.obj (n - a.1))
          ⟨pval, hplt'⟩ (u ⊗ₜ[R] v')) ⊗ₜ[R] 1) =
      koszulHomologyWedge x (Nat.add_sub_of_le (Nat.le_of_lt_succ hplt'))
        (buildPhi x hx F hF pval (u ⊗ₜ[R] 1))
        (buildPhi x hx G hG (n - pval) (v' ⊗ₜ[R] 1)) from
    hgen (n - pval) (Nat.add_sub_of_le (Nat.le_of_lt_succ hplt)) hplt v
  intro qval hpq; subst hpq; intro hplt' v'
  have hsub : pval + qval - pval = qval := Nat.add_sub_cancel_left pval qval
  have heq : LinearMap.single R
      (fun a : Fin (pval + qval + 1) => F.obj a.1 ⊗[R] G.obj (pval + qval - a.1))
      ⟨pval, hplt'⟩ (u ⊗ₜ[R] v') =
    tensorIncl F G pval qval (u ⊗ₜ[R] objCast G hsub v') := by
    simp only [tensorIncl, LinearMap.comp_apply, LinearMap.lTensor_tmul, objCast_comp, objCast_self]
  rw [heq, buildPhi_multiplicative x hx F hF G hG hFG pval qval u (objCast G hsub v')]
  suffices hcast : ∀ (r : ℕ) (hr : r = qval) (w : G.obj r),
      koszulHomologyWedge x (rfl : pval + qval = pval + qval)
        (buildPhi x hx F hF pval (u ⊗ₜ[R] 1))
        (buildPhi x hx G hG qval (objCast G hr w ⊗ₜ[R] 1)) =
      koszulHomologyWedge x (by subst hr; rfl : pval + r = pval + qval)
        (buildPhi x hx F hF pval (u ⊗ₜ[R] 1))
        (buildPhi x hx G hG r (w ⊗ₜ[R] 1)) from
    hcast (pval + qval - pval) hsub v'
  intro r hr w; subst hr; rfl

end Mo389177

theorem OMA.solution : type_of% @OMA.S_mo_389177.main := by
  intro R _ d x hx _hmax
  refine ⟨fun F hF i => Mo389177.buildPhi x hx F hF i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I i r hr α
    exact Mo389177.param_annihilates_homology x I i hr α
  · intro I F hF i u
    obtain ⟨c₀, hc₀⟩ := Mo389177.exists_staircase x hx F hF i u
    refine ⟨⟨c₀, (Mo389177.isStaircase_iff x F i u c₀).mp hc₀⟩, fun c hc => ?_⟩
    have hc' := (Mo389177.isStaircase_iff x F i u c).mpr hc
    refine ⟨⟨Mo389177.staircaseTop F i c, Mo389177.staircaseTop_mem_cycles x F i hc'⟩, rfl, ?_⟩
    rw [Mo389177.buildPhi_tmul_one, Mo389177.phiRaw_eq_of_staircase x hx F hF i u hc']
  · intro I F hF u
    rw [Mo389177.buildPhi_tmul_one]
    have hst : Mo389177.IsStaircase x F 0 u
        (fun p _ hp => (Nat.eq_zero_of_add_eq_zero_right hp).symm ▸ fun _ => u) :=
      ⟨rfl, fun _ _ h => absurd h (by omega)⟩
    rw [Mo389177.phiRaw_eq_of_staircase x hx F hF 0 u hst]; rfl
  · intro I I' h F hF F' hF' φ i u
    exact Mo389177.buildPhi_natural x hx h F hF F' hF' φ i u
  · intro I F hF i ι b
    exact Mo389177.buildPhi_basis x hx F hF i b
  · intro I J F hF G hG hTor
    have hFG := Mo389177.tensor_isMinimalFreeResolution x F hF G hG hTor
    refine ⟨Mo389177.tensorDiff_comp_tensorDiff F G, Mo389177.tensorAug_comp_tensorDiff F G,
      hFG, ?_, ?_⟩
    · intro p q u v
      have hmul := Mo389177.buildPhi_multiplicative x hx F hF G hG hFG p q u v
      change OMA.S_mo_389177.IsKoszulWedgeClass x rfl
        (Mo389177.buildPhi x hx F hF p (u ⊗ₜ[R] 1))
        (Mo389177.buildPhi x hx G hG q (v ⊗ₜ[R] 1))
        (Mo389177.buildPhi x hx (Mo389177.tensorComplex F G) hFG (p + q)
          (OMA.S_mo_389177.tensorIncl F G p q (u ⊗ₜ[R] v) ⊗ₜ[R] 1))
      rw [hmul]
      exact Mo389177.isKoszulWedgeClass_homologyWedge x rfl _ _
    · intro n
      refine ⟨Mo389177.buildKunneth x hx F hF G hG hFG n, fun p α β => ?_⟩
      rw [Mo389177.buildKunneth_single x hx F hF G hG hFG n p α β]
      exact Mo389177.isKoszulWedgeClass_homologyWedge x _ α β
