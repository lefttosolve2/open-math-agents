import OMAStatements.S_mo_427232

open scoped BigOperators
open Polynomial Matrix

namespace MO427232

/-! ### Section 1: Core Matrix Definitions and Basic Invariance -/

noncomputable def matM {n : ℕ} (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => if j = k then 1 else (x j + x k) / (x j - x k)

noncomputable def matD {n : ℕ} (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => if j = k then 0 else (1 : ℂ) / (x j - x k)

noncomputable def diffF (m : ℕ) (x : Fin (2 * m) → ℂ) : ℂ :=
  (matM x).permanent - ((-4 : ℂ) ^ m) * (∏ j, x j) * (matD x).det

lemma permanent_mul_row_scale {n : ℕ} {R : Type*} [CommSemiring R]
    (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    (Matrix.of fun i j => v i * A i j).permanent = (∏ i, v i) * A.permanent := by
  simp only [Matrix.permanent, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  exact Equiv.prod_comp σ v

lemma permanent_map {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    (A.map f).permanent = f A.permanent := by
  simp only [Matrix.permanent, Matrix.map_apply, map_sum, map_prod]

lemma permanent_comp_perm {n : ℕ} {R : Type*} [CommSemiring R]
    (e : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) R) :
    (Matrix.of fun j k => A (e j) (e k)).permanent = A.permanent := by
  simp only [Matrix.permanent, Matrix.of_apply]
  let conjE : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun σ => e * σ * e⁻¹
      invFun := fun σ => e⁻¹ * σ * e
      left_inv := fun σ => by group
      right_inv := fun σ => by group }
  refine Fintype.sum_equiv conjE _ _ fun σ => ?_
  have h1 : ∀ i : Fin n, A (e (σ i)) (e i) = A ((conjE σ) (e i)) (e i) := by
    intro i
    simp [conjE]
  simp_rw [h1]
  exact Equiv.prod_comp e (fun j => A ((conjE σ) j) j)

lemma det_comp_perm {n : ℕ} {R : Type*} [CommRing R]
    (e : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) R) :
    (Matrix.of fun j k => A (e j) (e k)).det = A.det := by
  have h : (Matrix.of fun j k => A (e j) (e k)) = Matrix.reindex e.symm e.symm A := by
    ext j k
    simp [Matrix.reindex_apply]
  rw [h, Matrix.det_reindex_self]

lemma diffF_comp_perm (m : ℕ) (e : Equiv.Perm (Fin (2 * m))) (x : Fin (2 * m) → ℂ) :
    diffF m (x ∘ e) = diffF m x := by
  unfold diffF
  have hM : matM (x ∘ e) = Matrix.of fun j k => matM x (e j) (e k) := by
    ext j k
    simp [matM, e.injective.eq_iff]
  have hD : matD (x ∘ e) = Matrix.of fun j k => matD x (e j) (e k) := by
    ext j k
    simp [matD, e.injective.eq_iff]
  rw [hM, hD, permanent_comp_perm, det_comp_perm]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp e x]

/-! ### Section 2: Ryser Formula and Vanishing of per(T_{2m+2}) -/

def matT (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => if j ≤ k then 1 else -1

lemma sum_subset_neg_one_pow {n : ℕ} (I : Finset (Fin n)) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => I ⊆ S), (-1 : ℂ) ^ (n - S.card) =
      if I = Finset.univ then 1 else 0 := by
  have hbij :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => I ⊆ S), (-1 : ℂ) ^ (n - S.card) =
        ∑ T ∈ Iᶜ.powerset, (-1 : ℂ) ^ (Iᶜ.card - T.card) := by
    refine Finset.sum_nbij (fun S => S \ I) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_compl.mpr hx.2
    · intro S₁ hS₁ S₂ hS₂ heq
      have hS₁' : I ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
      have hS₂' : I ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
      have h1 : S₁ = I ∪ (S₁ \ I) := (Finset.union_sdiff_of_subset hS₁').symm
      have h2 : S₂ = I ∪ (S₂ \ I) := (Finset.union_sdiff_of_subset hS₂').symm
      dsimp only at heq
      rw [h1, h2, heq]
    · intro T hT
      have hT' : T ⊆ Iᶜ := Finset.mem_powerset.mp (Finset.mem_coe.mp hT)
      refine ⟨I ∪ T, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
      · have hdisj : Disjoint I T :=
          Finset.disjoint_left.mpr fun x hxI hxT => Finset.mem_compl.mp (hT' hxT) hxI
        exact Finset.union_sdiff_cancel_left hdisj
    · intro S hS
      have hS' : I ⊆ S := (Finset.mem_filter.mp hS).2
      have hcard : I.card + Iᶜ.card = n := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      have hsdiff : (S \ I).card = S.card - I.card := Finset.card_sdiff_of_subset hS'
      have hle1 : I.card ≤ S.card := Finset.card_le_card hS'
      have hle2 : S.card ≤ n := by
        have := Finset.card_le_univ S
        rwa [Fintype.card_fin] at this
      have heq : n - S.card = Iᶜ.card - (S \ I).card := by omega
      rw [heq]
  rw [hbij]
  have hpow : ∀ (U : Finset (Fin n)),
      ∑ T ∈ U.powerset, (-1 : ℂ) ^ (U.card - T.card) = if U = ∅ then 1 else 0 := by
    intro U
    induction U using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
        have h1 : ∑ T ∈ s.powerset, (-1 : ℂ) ^ ((insert a s).card - T.card) =
            (-1 : ℂ) * ∑ T ∈ s.powerset, (-1 : ℂ) ^ (s.card - T.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hle : T.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
          rw [hcard, show s.card + 1 - T.card = (s.card - T.card) + 1 by omega, pow_succ']
        have h2 : ∑ T ∈ s.powerset.image (insert a), (-1 : ℂ) ^ ((insert a s).card - T.card) =
            ∑ T ∈ s.powerset, (-1 : ℂ) ^ (s.card - T.card) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun T hT => ?_
            have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
            rw [hcard, Finset.card_insert_of_notMem haT, Nat.add_sub_add_right]
          · intro T₁ hT₁ T₂ hT₂ heq
            have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
            have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
            have := congrArg (fun X => X.erase a) heq
            simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
        rw [h1, h2, if_neg (Finset.insert_ne_empty a s)]
        ring
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
        exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a T'))
  rw [hpow Iᶜ]
  simp only [Finset.compl_eq_empty_iff]

lemma ryser_permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.permanent = ∑ S : Finset (Fin n), (-1 : ℂ) ^ (n - S.card) * ∏ j : Fin n, ∑ k ∈ S, A j k := by
  have h1 : ∀ S : Finset (Fin n),
      ∏ j : Fin n, ∑ k ∈ S, A j k =
        ∑ f : Fin n → Fin n, if Finset.univ.image f ⊆ S then ∏ j, A j (f j) else 0 := by
    intro S
    have hinner : ∀ j : Fin n, ∑ k ∈ S, A j k = ∑ k : Fin n, if k ∈ S then A j k else 0 := by
      intro j
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hinner]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : Finset.univ.image f ⊆ S
    · rw [if_pos hf]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [if_pos (hf (Finset.mem_image_of_mem f (Finset.mem_univ j)))]
    · rw [if_neg hf]
      have hex : ∃ j : Fin n, f j ∉ S := by
        by_contra hall
        push Not at hall
        apply hf
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact hall j
      rcases hex with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 :
      ∑ f : Fin n → Fin n, ∑ S : Finset (Fin n),
        (-1 : ℂ) ^ (n - S.card) * (if Finset.univ.image f ⊆ S then ∏ j, A j (f j) else 0) =
      ∑ f : Fin n → Fin n, if Function.Bijective f then ∏ j, A j (f j) else 0 := by
    refine Finset.sum_congr rfl fun f _ => ?_
    have hrew :
        ∑ S : Finset (Fin n),
          (-1 : ℂ) ^ (n - S.card) * (if Finset.univ.image f ⊆ S then ∏ j, A j (f j) else 0) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => Finset.univ.image f ⊆ S),
          (-1 : ℂ) ^ (n - S.card)) * ∏ j, A j (f j) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    rw [hrew, sum_subset_neg_one_pow]
    have hiff : Finset.univ.image f = Finset.univ ↔ Function.Bijective f := by
      rw [Finset.eq_univ_iff_forall]
      have hsurj : (∀ y : Fin n, y ∈ Finset.univ.image f) ↔ Function.Surjective f := by
        simp [Function.Surjective]
      rw [hsurj, Finite.injective_iff_surjective.symm]
      constructor
      · intro hinj
        exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
      · exact fun h => h.1
    by_cases hb : Function.Bijective f
    · rw [if_pos (hiff.mpr hb), if_pos hb, one_mul]
    · rw [if_neg (mt hiff.mp hb), if_neg hb, zero_mul]
  rw [h2, ← Matrix.permanent_transpose]
  simp only [Matrix.permanent, Matrix.transpose_apply]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
  · intro σ₁ _ σ₂ _ heq
    exact DFunLike.coe_injective heq
  · intro f hf
    have hf' : Function.Bijective f := (Finset.mem_filter.mp hf).2
    exact ⟨Equiv.ofBijective f hf', Finset.mem_univ _, rfl⟩
  · intro σ _
    rfl

def rowSumT {n : ℕ} (S : Finset (Fin n)) (i : ℕ) : ℂ :=
  ∑ k ∈ S, if i ≤ (k : ℕ) then (1 : ℂ) else -1

lemma rowSumT_zero {n : ℕ} (S : Finset (Fin n)) : rowSumT S 0 = (S.card : ℂ) := by
  simp [rowSumT]

lemma rowSumT_self {n : ℕ} (S : Finset (Fin n)) : rowSumT S n = -(S.card : ℂ) := by
  unfold rowSumT
  have h : ∀ k ∈ S, (if n ≤ (k : ℕ) then (1 : ℂ) else -1) = -1 := by
    intro k _
    rw [if_neg (not_le.mpr k.isLt)]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

lemma rowSumT_rev {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    rowSumT S (n - 1 - (j : ℕ)) = -rowSumT (S.map Fin.revPerm.toEmbedding) ((j : ℕ) + 1) := by
  unfold rowSumT
  rw [Finset.sum_map, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hj : (j : ℕ) < n := j.isLt
  have hk : (k : ℕ) < n := k.isLt
  have hval : ((Fin.revPerm.toEmbedding k : Fin n) : ℕ) = n - ((k : ℕ) + 1) := Fin.val_rev k
  rw [hval]
  have hiff : (j : ℕ) + 1 ≤ n - ((k : ℕ) + 1) ↔ ¬ (n - 1 - (j : ℕ) ≤ (k : ℕ)) := by omega
  by_cases h : n - 1 - (j : ℕ) ≤ (k : ℕ)
  · rw [if_pos h, if_neg (mt hiff.mp (not_not.mpr h))]
    ring
  · rw [if_neg h, if_pos (hiff.mpr h)]

lemma prod_rowSumT_rev {k : ℕ} (S : Finset (Fin (k + 1))) :
    ∏ j : Fin (k + 1), rowSumT S (j : ℕ) =
      (-1 : ℂ) ^ (k + 2) * ∏ j : Fin (k + 1), rowSumT (S.map Fin.revPerm.toEmbedding) (j : ℕ) := by
  let S' := S.map Fin.revPerm.toEmbedding
  have h1 : ∏ j : Fin (k + 1), rowSumT S (j : ℕ) =
      ∏ j : Fin (k + 1), rowSumT S ((k + 1) - 1 - (j : ℕ)) := by
    rw [← Equiv.prod_comp Fin.revPerm (fun j : Fin (k + 1) => rowSumT S (j : ℕ))]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    have := Fin.val_rev j
    have hj := j.isLt
    change ((Fin.rev j : Fin (k + 1)) : ℕ) = k + 1 - 1 - (j : ℕ)
    omega
  rw [h1]
  have h2 : ∏ j : Fin (k + 1), rowSumT S ((k + 1) - 1 - (j : ℕ)) =
      (-1 : ℂ) ^ (k + 1) * ∏ j : Fin (k + 1), rowSumT S' ((j : ℕ) + 1) := by
    have hstep : ∀ j : Fin (k + 1),
        rowSumT S ((k + 1) - 1 - (j : ℕ)) = (-1 : ℂ) * rowSumT S' ((j : ℕ) + 1) := by
      intro j
      rw [rowSumT_rev S j]
      ring
    simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h2]
  have h3 : ∏ j : Fin (k + 1), rowSumT S' ((j : ℕ) + 1) =
      - ∏ j : Fin (k + 1), rowSumT S' (j : ℕ) := by
    rw [Fin.prod_univ_castSucc (fun j : Fin (k + 1) => rowSumT S' ((j : ℕ) + 1))]
    rw [Fin.prod_univ_succ (fun j : Fin (k + 1) => rowSumT S' (j : ℕ))]
    have hlast : rowSumT S' ((Fin.last k : ℕ) + 1) = -rowSumT S' 0 := by
      simp [Fin.val_last, rowSumT_self, rowSumT_zero]
    rw [hlast]
    have hmid : (∏ i : Fin k, rowSumT S' ((i.castSucc : ℕ) + 1)) =
        ∏ i : Fin k, rowSumT S' (i.succ : ℕ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Fin.val_castSucc, Fin.val_succ]
    rw [hmid]
    simp only [Fin.val_zero]
    ring
  rw [h3]
  rw [pow_succ]
  ring

lemma permanent_matT_even (m : ℕ) : (matT (2 * m + 2)).permanent = 0 := by
  rw [ryser_permanent]
  have hterm : ∀ S : Finset (Fin (2 * m + 2)),
      ∏ j : Fin (2 * m + 2), ∑ k ∈ S, matT (2 * m + 2) j k =
        ∏ j : Fin (2 * m + 2), rowSumT S (j : ℕ) := by
    intro S
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold rowSumT
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [matT, Matrix.of_apply, Fin.le_def]
  simp_rw [hterm]
  have hrev_inv : ∀ S : Finset (Fin (2 * m + 2)),
      (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := by
    intro S
    refine Finset.ext fun x => ?_
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨Fin.revPerm x, ⟨x, hx, rfl⟩, by simp⟩
  let revSet : Finset (Fin (2 * m + 2)) ≃ Finset (Fin (2 * m + 2)) :=
    { toFun := fun S => S.map Fin.revPerm.toEmbedding
      invFun := fun S => S.map Fin.revPerm.toEmbedding
      left_inv := hrev_inv
      right_inv := hrev_inv }
  have hneg :
      (∑ S : Finset (Fin (2 * m + 2)),
        (-1 : ℂ) ^ (2 * m + 2 - S.card) * ∏ j : Fin (2 * m + 2), rowSumT S (j : ℕ)) =
      -(∑ S : Finset (Fin (2 * m + 2)),
        (-1 : ℂ) ^ (2 * m + 2 - S.card) * ∏ j : Fin (2 * m + 2), rowSumT S (j : ℕ)) := by
    conv_rhs => rw [← Equiv.sum_comp revSet]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hprod := prod_rowSumT_rev (k := 2 * m + 1) S
    have hpow : (-1 : ℂ) ^ (2 * m + 1 + 2) = -1 := by
      rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [hpow] at hprod
    have hcard : (revSet S).card = S.card := Finset.card_map _
    have hrevS : revSet S = S.map Fin.revPerm.toEmbedding := rfl
    change (-1 : ℂ) ^ (2 * m + 2 - S.card) * ∏ j : Fin (2 * m + 2), rowSumT S (j : ℕ) =
      -((-1 : ℂ) ^ (2 * m + 2 - (revSet S).card) *
        ∏ j : Fin (2 * m + 2), rowSumT (revSet S) (j : ℕ))
    rw [hcard, hrevS, hprod]
    ring
  have h2 : (2 : ℂ) * (∑ S : Finset (Fin (2 * m + 2)),
      (-1 : ℂ) ^ (2 * m + 2 - S.card) * ∏ j : Fin (2 * m + 2), rowSumT S (j : ℕ)) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Section 3: Evaluation at Roots of Unity via DFT Diagonalization -/

lemma pow_mod_eq {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (a b : ℕ) (h : a % n = b % n) :
    ζ ^ a = ζ ^ b := by
  have h1 : ζ ^ a = ζ ^ (a % n) := by
    conv_lhs => rw [← Nat.div_add_mod a n]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have h2 : ζ ^ b = ζ ^ (b % n) := by
    conv_lhs => rw [← Nat.div_add_mod b n]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [h1, h2, h]

lemma sum_inv_zeta_sub_one {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∑ r ∈ Finset.univ.erase (0 : Fin n), (1 : ℂ) / (ζ ^ (r : ℕ) - 1) =
      -((n : ℂ) - 1) / 2 := by
  have hn : 0 < n := NeZero.pos n
  have hne : ∀ r : Fin n, r ≠ 0 → ζ ^ (r : ℕ) - 1 ≠ 0 := by
    intro r hr
    have hr0 : (r : ℕ) ≠ 0 := fun h => hr (Fin.ext h)
    exact sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hr0 r.isLt)
  let negFin : Fin n → Fin n := fun r =>
    if h : (r : ℕ) = 0 then 0 else ⟨n - (r : ℕ), by omega⟩
  have hneg_mem : ∀ r ∈ Finset.univ.erase (0 : Fin n), negFin r ∈ Finset.univ.erase (0 : Fin n) := by
    intro r hr
    have hr0 : (r : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hval : (negFin r : ℕ) = 0 := congrArg Fin.val heq
    simp only [negFin, dif_neg hr0] at hval
    omega
  have hneg_inv : ∀ r ∈ Finset.univ.erase (0 : Fin n), negFin (negFin r) = r := by
    intro r hr
    have hr0 : (r : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
    have hr1 : n - (r : ℕ) ≠ 0 := by omega
    ext
    simp only [negFin, dif_neg hr0, dif_neg hr1]
    omega
  have hsum_eq :
      ∑ r ∈ Finset.univ.erase (0 : Fin n), (1 : ℂ) / (ζ ^ (r : ℕ) - 1) =
      ∑ r ∈ Finset.univ.erase (0 : Fin n), (1 : ℂ) / (ζ ^ ((negFin r : Fin n) : ℕ) - 1) := by
    refine Finset.sum_nbij negFin hneg_mem ?_ ?_ ?_
    · intro a ha b hb hab
      have := congrArg negFin hab
      rwa [hneg_inv a ha, hneg_inv b hb] at this
    · intro b hb
      exact ⟨negFin b, hneg_mem b hb, hneg_inv b hb⟩
    · intro r hr
      rw [hneg_inv r hr]
  have hpair :
      (∑ r ∈ Finset.univ.erase (0 : Fin n), (1 : ℂ) / (ζ ^ (r : ℕ) - 1)) +
      (∑ r ∈ Finset.univ.erase (0 : Fin n), (1 : ℂ) / (ζ ^ (r : ℕ) - 1)) =
      -((n : ℂ) - 1) := by
    calc
      (∑ r ∈ Finset.univ.erase (0 : Fin n), (1 : ℂ) / (ζ ^ (r : ℕ) - 1)) +
        (∑ r ∈ Finset.univ.erase (0 : Fin n), (1 : ℂ) / (ζ ^ (r : ℕ) - 1))
          = (∑ r ∈ Finset.univ.erase (0 : Fin n), (1 : ℂ) / (ζ ^ (r : ℕ) - 1)) +
            (∑ r ∈ Finset.univ.erase (0 : Fin n), (1 : ℂ) / (ζ ^ ((negFin r : Fin n) : ℕ) - 1)) := by
              rw [← hsum_eq]
      _ = ∑ r ∈ Finset.univ.erase (0 : Fin n),
            ((1 : ℂ) / (ζ ^ (r : ℕ) - 1) + (1 : ℂ) / (ζ ^ ((negFin r : Fin n) : ℕ) - 1)) := by
              rw [← Finset.sum_add_distrib]
      _ = ∑ r ∈ Finset.univ.erase (0 : Fin n), (-1 : ℂ) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrne : r ≠ 0 := (Finset.mem_erase.mp hr).1
          have hr0 : (r : ℕ) ≠ 0 := fun h => hrne (Fin.ext h)
          have hval : ((negFin r : Fin n) : ℕ) = n - (r : ℕ) := by
            simp only [negFin, hr0, ↓reduceDIte]
          rw [hval]
          have hprod : ζ ^ (r : ℕ) * ζ ^ (n - (r : ℕ)) = 1 := by
            rw [← pow_add, show (r : ℕ) + (n - (r : ℕ)) = n by omega, hζ.pow_eq_one]
          have h1 : ζ ^ (r : ℕ) - 1 ≠ 0 := hne r hrne
          have h2 : ζ ^ (n - (r : ℕ)) - 1 ≠ 0 := by
            have := hne (negFin r) (Finset.mem_erase.mp (hneg_mem r hr)).1
            simpa [hval] using this
          field_simp [h1, h2]
          linear_combination hprod
      _ = -((n : ℂ) - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn]
          simp
  linear_combination hpair / 2

lemma sum_dft_eigenvalue {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (s : Fin n) :
    ∑ r ∈ Finset.univ.erase (0 : Fin n),
        ζ ^ ((n - (r : ℕ)) * (s : ℕ)) / (ζ ^ (r : ℕ) - 1) =
      (2 * ((s : ℕ) : ℂ) - ((n : ℂ) - 1)) / 2 := by
  have hn : 0 < n := NeZero.pos n
  by_cases hs : (s : ℕ) = 0
  · simp only [hs, mul_zero, pow_zero, Nat.cast_zero, zero_sub]
    rw [sum_inv_zeta_sub_one hζ]
  · let t : ℕ := n - (s : ℕ)
    have ht_pos : 0 < t := by omega
    have ht_lt : t < n := by omega
    have hdiff :
        (∑ r ∈ Finset.univ.erase (0 : Fin n),
          ζ ^ ((n - (r : ℕ)) * (s : ℕ)) / (ζ ^ (r : ℕ) - 1)) -
        (∑ r ∈ Finset.univ.erase (0 : Fin n), (1 : ℂ) / (ζ ^ (r : ℕ) - 1)) =
        ((s : ℕ) : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ r ∈ Finset.univ.erase (0 : Fin n),
          ζ ^ ((n - (r : ℕ)) * (s : ℕ)) / (ζ ^ (r : ℕ) - 1) - (1 : ℂ) / (ζ ^ (r : ℕ) - 1) =
            ∑ a ∈ Finset.range t, (ζ ^ a) ^ (r : ℕ) := by
        intro r hr
        have hrne : r ≠ 0 := (Finset.mem_erase.mp hr).1
        have hr0 : (r : ℕ) ≠ 0 := fun h => hrne (Fin.ext h)
        have hden : ζ ^ (r : ℕ) - 1 ≠ 0 :=
          sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hr0 r.isLt)
        have hpow_eq : ζ ^ ((n - (r : ℕ)) * (s : ℕ)) = (ζ ^ (r : ℕ)) ^ t := by
          rw [← pow_mul]
          have hne0 : ζ ^ ((r : ℕ) * (s : ℕ)) ≠ 0 :=
            pow_ne_zero _ (hζ.ne_zero (Nat.ne_of_gt hn))
          apply mul_right_cancel₀ hne0
          rw [← pow_add, ← pow_add]
          have h1 : (n - (r : ℕ)) * (s : ℕ) + (r : ℕ) * (s : ℕ) = n * (s : ℕ) := by
            rw [← add_mul, Nat.sub_add_cancel (le_of_lt r.isLt)]
          have h2 : (r : ℕ) * t + (r : ℕ) * (s : ℕ) = n * (r : ℕ) := by
            rw [← mul_add, show t + (s : ℕ) = n by omega, mul_comm]
          rw [h1, h2, pow_mul, pow_mul, hζ.pow_eq_one, one_pow, one_pow]
        rw [← sub_div, hpow_eq]
        have hgeom : (∑ a ∈ Finset.range t, (ζ ^ (r : ℕ)) ^ a) * (ζ ^ (r : ℕ) - 1) =
            (ζ ^ (r : ℕ)) ^ t - 1 := geom_sum_mul (ζ ^ (r : ℕ)) t
        rw [div_eq_iff hden, ← hgeom]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hinner : ∀ a ∈ Finset.range t,
          ∑ r ∈ Finset.univ.erase (0 : Fin n), (ζ ^ a) ^ (r : ℕ) =
            if a = 0 then ((n : ℂ) - 1) else -1 := by
        intro a ha
        have halt : a < t := Finset.mem_range.mp ha
        by_cases ha0 : a = 0
        · rw [if_pos ha0]
          simp only [ha0, pow_zero, one_pow, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
        · rw [if_neg ha0]
          have hne1 : ζ ^ a ≠ 1 :=
            hζ.pow_ne_one_of_pos_of_lt ha0 (lt_trans halt ht_lt)
          have hfull : ∑ r : Fin n, (ζ ^ a) ^ (r : ℕ) = 0 := by
            have hrange : ∑ r : Fin n, (ζ ^ a) ^ (r : ℕ) = ∑ i ∈ Finset.range n, (ζ ^ a) ^ i :=
              Fin.sum_univ_eq_sum_range (fun i => (ζ ^ a) ^ i) n
            rw [hrange]
            have hg := geom_sum_mul (ζ ^ a) n
            have hpow : (ζ ^ a) ^ n = 1 := by
              rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
            rw [hpow, sub_self] at hg
            exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne1)
          have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin n => (ζ ^ a) ^ (r : ℕ))
            (Finset.mem_univ (0 : Fin n))
          rw [hfull] at hsplit
          simp only [Fin.val_zero, pow_zero] at hsplit
          linear_combination hsplit
      rw [Finset.sum_congr rfl hinner]
      have h0mem : 0 ∈ Finset.range t := Finset.mem_range.mpr ht_pos
      rw [← Finset.add_sum_erase _ _ h0mem, if_pos rfl]
      have hrest : ∑ a ∈ (Finset.range t).erase 0, (if a = 0 then (n : ℂ) - 1 else -1) =
          -(((t : ℂ) - 1)) := by
        have hneg : ∀ a ∈ (Finset.range t).erase 0,
            (if a = 0 then (n : ℂ) - 1 else -1) = (-1 : ℂ) := by
          intro a ha
          rw [if_neg (Finset.mem_erase.mp ha).1]
        rw [Finset.sum_congr rfl hneg, Finset.sum_const, Finset.card_erase_of_mem h0mem,
          Finset.card_range, nsmul_eq_mul, Nat.cast_sub ht_pos, Nat.cast_one]
        ring
      rw [hrest]
      have htcast : (t : ℂ) = (n : ℂ) - ((s : ℕ) : ℂ) := by
        dsimp [t]
        rw [Nat.cast_sub (le_of_lt s.isLt)]
      rw [htcast]
      ring
    rw [sum_inv_zeta_sub_one hζ] at hdiff
    linear_combination hdiff

lemma prod_eigenvalues_doubleFactorial (m : ℕ) :
    ((-4 : ℂ) ^ (m + 1)) *
      ∏ s : Fin (2 * m + 2), ((2 * ((s : ℕ) : ℂ) - ((2 * m + 2 : ℕ) : ℂ) + 1) / 2) =
      (((2 * m + 1).doubleFactorial : ℕ) : ℂ) ^ 2 := by
  induction m with
  | zero =>
    rw [Fin.prod_univ_two]
    norm_num [Nat.doubleFactorial]
  | succ k ih =>
    have hsplit :
        ∏ s : Fin (2 * (k + 1) + 2),
          ((2 * ((s : ℕ) : ℂ) - ((2 * (k + 1) + 2 : ℕ) : ℂ) + 1) / 2) =
        (-(((2 * k + 3 : ℕ) : ℂ) ^ 2) / 4) *
          ∏ s : Fin (2 * k + 2), ((2 * ((s : ℕ) : ℂ) - ((2 * k + 2 : ℕ) : ℂ) + 1) / 2) := by
      rw [Fin.prod_univ_succ]
      rw [Fin.prod_univ_castSucc]
      have h0 : (2 * (((0 : Fin (2 * (k + 1) + 2)) : ℕ) : ℂ) -
          ((2 * (k + 1) + 2 : ℕ) : ℂ) + 1) / 2 = -((2 * k + 3 : ℕ) : ℂ) / 2 := by
        simp only [Fin.val_zero, Nat.cast_zero]
        push_cast
        ring
      have hlast : (2 * ((((Fin.last (2 * (k + 1))).succ : Fin (2 * (k + 1) + 2)) : ℕ) : ℂ) -
          ((2 * (k + 1) + 2 : ℕ) : ℂ) + 1) / 2 = ((2 * k + 3 : ℕ) : ℂ) / 2 := by
        simp only [Fin.val_succ, Fin.val_last]
        push_cast
        ring
      have hmid :
          (∏ i : Fin (2 * (k + 1)),
            (2 * (((i.castSucc.succ : Fin (2 * (k + 1) + 2)) : ℕ) : ℂ) -
              ((2 * (k + 1) + 2 : ℕ) : ℂ) + 1) / 2) =
          ∏ s : Fin (2 * k + 2), ((2 * ((s : ℕ) : ℂ) - ((2 * k + 2 : ℕ) : ℂ) + 1) / 2) := by
        refine Fintype.prod_equiv (finCongr (by omega)) _ _ fun i => ?_
        simp only [Fin.val_succ, Fin.val_castSucc, finCongr_apply, Fin.val_cast]
        push_cast
        ring
      rw [h0, hlast, hmid]
      ring
    rw [hsplit]
    have hdf : (2 * (k + 1) + 1).doubleFactorial =
        (2 * k + 3) * (2 * k + 1).doubleFactorial := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
      exact Nat.doubleFactorial_add_two (2 * k + 1)
    rw [hdf, Nat.cast_mul, mul_pow]
    have halg : (-4 : ℂ) ^ (k + 1 + 1) * (-(((2 * k + 3 : ℕ) : ℂ) ^ 2) / 4 *
        ∏ s : Fin (2 * k + 2), ((2 * ((s : ℕ) : ℂ) - ((2 * k + 2 : ℕ) : ℂ) + 1) / 2)) =
      (((2 * k + 3 : ℕ) : ℂ) ^ 2) * ((-4 : ℂ) ^ (k + 1) *
        ∏ s : Fin (2 * k + 2), ((2 * ((s : ℕ) : ℂ) - ((2 * k + 2 : ℕ) : ℂ) + 1) / 2)) := by
      rw [pow_succ]
      ring
    rw [halg, ih]

lemma eval_roots_of_unity (m : ℕ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * m + 2)) :
    ((-4 : ℂ) ^ (m + 1)) * (∏ j : Fin (2 * m + 2), ζ ^ (j : ℕ)) *
      (matD (fun j : Fin (2 * m + 2) => ζ ^ (j : ℕ))).det =
      (((2 * m + 1).doubleFactorial : ℕ) : ℂ) ^ 2 := by
  let n : ℕ := 2 * m + 2
  have hn : 0 < n := by omega
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hζn : ζ ^ n = 1 := hζ.pow_eq_one
  let x : Fin n → ℂ := fun j => ζ ^ (j : ℕ)
  let C : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun j k => if j = k then 0 else ζ ^ (k : ℕ) / (ζ ^ (j : ℕ) - ζ ^ (k : ℕ))
  have hmul : (∏ j : Fin n, x j) * (matD x).det = C.det := by
    rw [← Matrix.det_mul_row x (matD x)]
    congr 1
    ext j k
    simp only [Matrix.of_apply, matD, C, x]
    split_ifs <;> ring
  rw [mul_assoc, hmul]
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.vandermonde x
  let lam : Fin n → ℂ := fun s => (2 * ((s : ℕ) : ℂ) - ((n : ℂ) - 1)) / 2
  have hCV : C * V = V * Matrix.diagonal lam := by
    ext j s
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hV : ∀ a b : Fin n, V a b = ζ ^ ((a : ℕ) * (b : ℕ)) := by
      intro a b
      simp [V, Matrix.vandermonde_apply, x, ← pow_mul]
    rw [hV j s]
    have hsum1 : ∑ k : Fin n, C j k * V k s =
        ∑ k ∈ Finset.univ.erase j,
          (ζ ^ (k : ℕ) / (ζ ^ (j : ℕ) - ζ ^ (k : ℕ))) * ζ ^ ((k : ℕ) * (s : ℕ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hj0 : C j j * V j s = 0 := by simp [C]
      rw [hj0, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      simp [C, if_neg hjk, hV]
    rw [hsum1]
    let invJ : Fin n → Fin n := fun k => ⟨((j : ℕ) + n - (k : ℕ)) % n, Nat.mod_lt _ hn⟩
    have hinvJ_inv : ∀ k : Fin n, invJ (invJ k) = k := by
      intro k
      ext
      dsimp [invJ]
      have hj := j.isLt
      have hk := k.isLt
      by_cases hle : (k : ℕ) ≤ (j : ℕ)
      · have h1 : ((j : ℕ) + n - (k : ℕ)) % n = (j : ℕ) - (k : ℕ) := by
          rw [show (j : ℕ) + n - (k : ℕ) = ((j : ℕ) - (k : ℕ)) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show (j : ℕ) + n - ((j : ℕ) - (k : ℕ)) = (k : ℕ) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have h1 : ((j : ℕ) + n - (k : ℕ)) % n = (j : ℕ) + n - (k : ℕ) :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1, show (j : ℕ) + n - ((j : ℕ) + n - (k : ℕ)) = (k : ℕ) by omega,
          Nat.mod_eq_of_lt hk]
    have hinvJ_j : invJ j = 0 := by
      ext
      dsimp [invJ]
      have : (j : ℕ) + n - (j : ℕ) = n := by omega
      rw [this, Nat.mod_self]
    have hinvJ_mem : ∀ k ∈ Finset.univ.erase j, invJ k ∈ Finset.univ.erase (0 : Fin n) := by
      intro k hk
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      have := congrArg invJ h0
      rw [hinvJ_inv k] at this
      have h0j : invJ 0 = j := by
        rw [← hinvJ_j, hinvJ_inv j]
      rw [h0j] at this
      exact (Finset.mem_erase.mp hk).1 this
    have hsum2 :
        ∑ k ∈ Finset.univ.erase j,
          (ζ ^ (k : ℕ) / (ζ ^ (j : ℕ) - ζ ^ (k : ℕ))) * ζ ^ ((k : ℕ) * (s : ℕ)) =
        ∑ r ∈ Finset.univ.erase (0 : Fin n),
          ζ ^ ((j : ℕ) * (s : ℕ)) * (ζ ^ ((n - (r : ℕ)) * (s : ℕ)) / (ζ ^ (r : ℕ) - 1)) := by
      refine Finset.sum_nbij invJ hinvJ_mem ?_ ?_ ?_
      · intro a _ b _ hab
        have := congrArg invJ hab
        rwa [hinvJ_inv a, hinvJ_inv b] at this
      · intro r hr
        refine ⟨invJ r, ?_, hinvJ_inv r⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hEq
        have := congrArg invJ hEq
        rw [hinvJ_inv r, hinvJ_j] at this
        exact (Finset.mem_erase.mp hr).1 this
      · intro k _
        set r := invJ k
        have hkr : ((k : ℕ) + (r : ℕ)) % n = (j : ℕ) := by
          dsimp [r, invJ]
          have hj := j.isLt
          have hk' := k.isLt
          by_cases hle : (k : ℕ) ≤ (j : ℕ)
          · have h1 : ((j : ℕ) + n - (k : ℕ)) % n = (j : ℕ) - (k : ℕ) := by
              rw [show (j : ℕ) + n - (k : ℕ) = ((j : ℕ) - (k : ℕ)) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show (k : ℕ) + ((j : ℕ) - (k : ℕ)) = (j : ℕ) by omega, Nat.mod_eq_of_lt hj]
          · have h1 : ((j : ℕ) + n - (k : ℕ)) % n = (j : ℕ) + n - (k : ℕ) :=
              Nat.mod_eq_of_lt (by omega)
            rw [h1, show (k : ℕ) + ((j : ℕ) + n - (k : ℕ)) = (j : ℕ) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        have hzj : ζ ^ (j : ℕ) = ζ ^ (k : ℕ) * ζ ^ (r : ℕ) := by
          rw [← pow_add]
          apply pow_mod_eq hζ
          rw [hkr, Nat.mod_eq_of_lt j.isLt]
        have hzk_ne : ζ ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (Nat.ne_of_gt hn))
        have hfrac : ζ ^ (k : ℕ) / (ζ ^ (j : ℕ) - ζ ^ (k : ℕ)) = 1 / (ζ ^ (r : ℕ) - 1) := by
          rw [hzj]
          have hfac : ζ ^ (k : ℕ) * ζ ^ (r : ℕ) - ζ ^ (k : ℕ) =
              ζ ^ (k : ℕ) * (ζ ^ (r : ℕ) - 1) := by ring
          rw [hfac, div_mul_eq_div_div, div_self hzk_ne]
        have hzks : ζ ^ ((k : ℕ) * (s : ℕ)) =
            ζ ^ ((j : ℕ) * (s : ℕ)) * ζ ^ ((n - (r : ℕ)) * (s : ℕ)) := by
          have hne0 : ζ ^ ((r : ℕ) * (s : ℕ)) ≠ 0 :=
            pow_ne_zero _ (hζ.ne_zero (Nat.ne_of_gt hn))
          apply mul_right_cancel₀ hne0
          have hL : ζ ^ ((k : ℕ) * (s : ℕ)) * ζ ^ ((r : ℕ) * (s : ℕ)) =
              ζ ^ ((j : ℕ) * (s : ℕ)) := by
            rw [pow_mul, pow_mul, ← mul_pow, ← hzj, ← pow_mul]
          have hR : ζ ^ ((j : ℕ) * (s : ℕ)) * ζ ^ ((n - (r : ℕ)) * (s : ℕ)) *
              ζ ^ ((r : ℕ) * (s : ℕ)) = ζ ^ ((j : ℕ) * (s : ℕ)) := by
            rw [mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (le_of_lt r.isLt),
              pow_mul ζ n (s : ℕ), hζn, one_pow, mul_one]
          rw [hL, hR]
        rw [hfrac, hzks]
        ring
    rw [hsum2, ← Finset.mul_sum, sum_dft_eigenvalue hζ s]
  have hdetCV := congrArg Matrix.det hCV
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm V.det] at hdetCV
  have hVdet_ne : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    apply sub_ne_zero.mpr
    intro heq
    have hinj := hζ.injOn_pow
    have hjeq := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt)) heq
    exact ne_of_gt hij (Fin.ext hjeq)
  have hCdet : C.det = ∏ s : Fin n, lam s := mul_right_cancel₀ hVdet_ne hdetCV
  rw [hCdet]
  have hlam : ∀ s : Fin n, lam s = (2 * ((s : ℕ) : ℂ) - ((2 * m + 2 : ℕ) : ℂ) + 1) / 2 := by
    intro s
    dsimp [lam, n]
    ring
  simp_rw [hlam]
  exact prod_eigenvalues_doubleFactorial m

/-! ### Section 4: Polynomial Divisibility, Block Lemma, and Two-Variable Scaling -/

noncomputable def ev2 (P : Polynomial (Polynomial ℂ)) (a b : ℂ) : ℂ :=
  (P.map (Polynomial.evalRingHom b)).eval a

noncomputable def ev2Hom (a b : ℂ) : Polynomial (Polynomial ℂ) →+* ℂ :=
  (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (Polynomial.evalRingHom b))

lemma ev2Hom_apply (P : Polynomial (Polynomial ℂ)) (a b : ℂ) :
    ev2Hom a b P = ev2 P a b := rfl

lemma ev2_eq_eval_eval (P : Polynomial (Polynomial ℂ)) (a b : ℂ) :
    ev2 P a b = (P.eval (Polynomial.C a)).eval b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [ev2, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | monomial n r =>
    simp only [ev2, Polynomial.map_monomial, Polynomial.eval_monomial,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]

lemma ev2_diag (P : Polynomial (Polynomial ℂ)) (a : ℂ) :
    ev2 P a a = (P.eval Polynomial.X).eval a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [ev2, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | monomial n r =>
    simp only [ev2, Polynomial.map_monomial, Polynomial.eval_monomial,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

lemma poly_eq_zero_of_cofinite (p : Polynomial ℂ) (S : Finset ℂ)
    (h : ∀ a : ℂ, a ∉ S → p.eval a = 0) : p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot p
  have hinf : (Set.univ \ (S : Set ℂ)).Infinite := Set.infinite_univ.sdiff S.finite_toSet
  exact hinf.mono fun a ha => h a ha.2

lemma sq_X_sub_C_Y_dvd_of_symm_diag_zero
    (W : Polynomial (Polynomial ℂ)) (S : Finset ℂ)
    (hsymm : ∀ a : ℂ, a ∉ S → ∀ b : ℂ, b ∉ S → a ≠ b → ev2 W a b = ev2 W b a)
    (hdiag : ∀ a : ℂ, a ∉ S → ev2 W a a = 0) :
    (Polynomial.X - Polynomial.C Polynomial.X) ^ 2 ∣ W := by
  have hWroot : W.eval Polynomial.X = 0 := by
    apply poly_eq_zero_of_cofinite _ S
    intro a ha
    rw [← ev2_diag, hdiag a ha]
  have hdvd1 : Polynomial.X - Polynomial.C Polynomial.X ∣ W :=
    Polynomial.dvd_iff_isRoot.mpr hWroot
  rcases hdvd1 with ⟨G, hG⟩
  have hanti : ∀ a : ℂ, a ∉ S → ∀ b : ℂ, b ∉ S → a ≠ b → ev2 G a b = -ev2 G b a := by
    intro a ha b hb hab
    have hWab : ev2 W a b = (a - b) * ev2 G a b := by
      rw [← ev2Hom_apply, hG, map_mul]
      simp [ev2Hom, ev2]
    have hWba : ev2 W b a = (b - a) * ev2 G b a := by
      rw [← ev2Hom_apply, hG, map_mul]
      simp [ev2Hom, ev2]
    have hEq := hsymm a ha b hb hab
    rw [hWab, hWba] at hEq
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
    apply mul_left_cancel₀ hsub
    linear_combination hEq
  have hGdiag : ∀ a : ℂ, a ∉ S → ev2 G a a = 0 := by
    intro a ha
    let q : Polynomial ℂ := G.eval (Polynomial.C a) + G.map (Polynomial.evalRingHom a)
    have hq0 : q = 0 := by
      apply poly_eq_zero_of_cofinite q (insert a S)
      intro b hb
      have hba : b ≠ a := fun h => hb (Finset.mem_insert.mpr (Or.inl h))
      have hbS : b ∉ S := fun h => hb (Finset.mem_insert.mpr (Or.inr h))
      simp only [q, Polynomial.eval_add, ← ev2_eq_eval_eval]
      change ev2 G a b + ev2 G b a = 0
      rw [hanti a ha b hbS hba.symm]
      ring
    have hqa : q.eval a = 0 := by rw [hq0, Polynomial.eval_zero]
    simp only [q, Polynomial.eval_add, ← ev2_eq_eval_eval] at hqa
    change ev2 G a a + ev2 G a a = 0 at hqa
    linear_combination hqa / 2
  have hGroot : G.eval Polynomial.X = 0 := by
    apply poly_eq_zero_of_cofinite _ S
    intro a ha
    rw [← ev2_diag, hGdiag a ha]
  have hdvd2 : Polynomial.X - Polynomial.C Polynomial.X ∣ G :=
    Polynomial.dvd_iff_isRoot.mpr hGroot
  rcases hdvd2 with ⟨H, hH⟩
  refine ⟨H, ?_⟩
  rw [hG, hH, sq, mul_assoc]

def succ2Equiv (n : ℕ) : Fin n ≃ { i : Fin (n + 2) // 2 ≤ (i : ℕ) } where
  toFun i := ⟨i.succ.succ, by simp⟩
  invFun i := ⟨(i.1 : ℕ) - 2, by have := i.1.isLt; have := i.2; omega⟩
  left_inv i := by ext; simp
  right_inv i := by ext; have := i.2; simp; omega

def liftSwap {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap (0 : Fin (n + 2)) (1 : Fin (n + 2)) * τ.extendDomain (succ2Equiv n)

lemma liftSwap_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    liftSwap τ 0 = (1 : Fin (n + 2)) := by
  have h0 : τ.extendDomain (succ2Equiv n) (0 : Fin (n + 2)) = (0 : Fin (n + 2)) :=
    Equiv.Perm.extendDomain_apply_not_subtype τ (succ2Equiv n) (by simp)
  change (Equiv.swap (0 : Fin (n + 2)) 1) (τ.extendDomain (succ2Equiv n) 0) = 1
  rw [h0, Equiv.swap_apply_left]

lemma liftSwap_one {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    liftSwap τ 1 = (0 : Fin (n + 2)) := by
  have h1 : τ.extendDomain (succ2Equiv n) (1 : Fin (n + 2)) = (1 : Fin (n + 2)) :=
    Equiv.Perm.extendDomain_apply_not_subtype τ (succ2Equiv n) (by simp)
  change (Equiv.swap (0 : Fin (n + 2)) 1) (τ.extendDomain (succ2Equiv n) 1) = 0
  rw [h1, Equiv.swap_apply_right]

lemma liftSwap_succ_succ {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftSwap τ i.succ.succ = (τ i).succ.succ := by
  have himg : τ.extendDomain (succ2Equiv n) i.succ.succ = (τ i).succ.succ := by
    have := Equiv.Perm.extendDomain_apply_image τ (succ2Equiv n) i
    simpa [succ2Equiv] using this
  have hne0 : (τ i).succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
  have hne1 : (τ i).succ.succ ≠ (1 : Fin (n + 2)) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  simp only [liftSwap, Equiv.Perm.coe_mul, Function.comp_apply, himg,
    Equiv.swap_apply_of_ne_of_ne hne0 hne1]

lemma sign_liftSwap {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (liftSwap τ) = -Equiv.Perm.sign τ := by
  have h01 : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  simp only [liftSwap, map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_extendDomain,
    neg_one_mul]

lemma liftSwap_injective {n : ℕ} : Function.Injective (@liftSwap n) := by
  intro τ₁ τ₂ h
  ext i
  have hi := congrArg (fun σ => (σ i.succ.succ : ℕ)) h
  simp only [liftSwap_succ_succ, Fin.val_succ] at hi
  omega

lemma exists_liftSwap_of_swap01 {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (h0 : σ 0 = 1) (h1 : σ 1 = 0) : ∃ τ : Equiv.Perm (Fin n), liftSwap τ = σ := by
  have hge2 : ∀ i : Fin n, 2 ≤ (σ i.succ.succ : ℕ) := by
    intro i
    have hne0 : σ i.succ.succ ≠ 0 := by
      intro h
      have := σ.injective (h.trans h1.symm)
      have hv := congrArg Fin.val this
      simp at hv
    have hne1 : σ i.succ.succ ≠ 1 := by
      intro h
      have := σ.injective (h.trans h0.symm)
      have hv := congrArg Fin.val this
      simp at hv
    have hv0 : (σ i.succ.succ : ℕ) ≠ 0 := fun h => hne0 (Fin.ext h)
    have hv1 : (σ i.succ.succ : ℕ) ≠ 1 := fun h => hne1 (Fin.ext (by simpa using h))
    omega
  have hge2_inv : ∀ i : Fin n, 2 ≤ (σ.symm i.succ.succ : ℕ) := by
    intro i
    have h0' : σ.symm 1 = 0 := by rw [← h0, Equiv.symm_apply_apply]
    have h1' : σ.symm 0 = 1 := by rw [← h1, Equiv.symm_apply_apply]
    have hne0 : σ.symm i.succ.succ ≠ 0 := by
      intro h
      have := σ.symm.injective (h.trans h0'.symm)
      have hv := congrArg Fin.val this
      simp at hv
    have hne1 : σ.symm i.succ.succ ≠ 1 := by
      intro h
      have := σ.symm.injective (h.trans h1'.symm)
      have hv := congrArg Fin.val this
      simp at hv
    have hv0 : (σ.symm i.succ.succ : ℕ) ≠ 0 := fun h => hne0 (Fin.ext h)
    have hv1 : (σ.symm i.succ.succ : ℕ) ≠ 1 := fun h => hne1 (Fin.ext (by simpa using h))
    omega
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun i => (succ2Equiv n).symm ⟨σ i.succ.succ, hge2 i⟩
      invFun := fun i => (succ2Equiv n).symm ⟨σ.symm i.succ.succ, hge2_inv i⟩
      left_inv := fun i => by
        have hsub : ((succ2Equiv n).symm ⟨σ i.succ.succ, hge2 i⟩).succ.succ = σ i.succ.succ := by
          ext; have := hge2 i; simp [succ2Equiv]; omega
        change (succ2Equiv n).symm ⟨σ.symm ((succ2Equiv n).symm ⟨σ i.succ.succ, hge2 i⟩).succ.succ, _⟩ = i
        have hval : σ.symm ((succ2Equiv n).symm ⟨σ i.succ.succ, hge2 i⟩).succ.succ = i.succ.succ := by
          rw [hsub, Equiv.symm_apply_apply]
        rw [← (succ2Equiv n).symm_apply_apply i]
        congr 1
        exact Subtype.ext hval
      right_inv := fun i => by
        have hsub : ((succ2Equiv n).symm ⟨σ.symm i.succ.succ, hge2_inv i⟩).succ.succ =
            σ.symm i.succ.succ := by
          ext; have := hge2_inv i; simp [succ2Equiv]; omega
        change (succ2Equiv n).symm ⟨σ ((succ2Equiv n).symm ⟨σ.symm i.succ.succ, hge2_inv i⟩).succ.succ, _⟩ = i
        have hval : σ ((succ2Equiv n).symm ⟨σ.symm i.succ.succ, hge2_inv i⟩).succ.succ = i.succ.succ := by
          rw [hsub, Equiv.apply_symm_apply]
        rw [← (succ2Equiv n).symm_apply_apply i]
        congr 1
        exact Subtype.ext hval }
  refine ⟨τ, ?_⟩
  ext x
  refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun z => ?_) y) x
  · rw [liftSwap_zero, h0]
  · change (liftSwap τ 1 : ℕ) = (σ 1 : ℕ)
    rw [liftSwap_one, h1]
  · rw [liftSwap_succ_succ]
    have := hge2 z
    simp [τ, succ2Equiv]
    omega

lemma permanent_block2_swap {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) (a b : ℂ)
    (hrow0 : ∀ j, A 0 j = if j = 1 then a else 0)
    (hrow1 : ∀ j, A 1 j = if j = 0 then b else 0) :
    A.permanent = a * b * (Matrix.of fun i j : Fin n => A i.succ.succ j.succ.succ).permanent := by
  rw [← Matrix.permanent_transpose, ← Matrix.permanent_transpose (Matrix.of _)]
  simp only [Matrix.permanent, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
  let S : Finset (Equiv.Perm (Fin (n + 2))) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) => σ 0 = 1 ∧ σ 1 = 0)
  have hfilter : ∑ σ : Equiv.Perm (Fin (n + 2)), ∏ i, A i (σ i) =
      ∑ σ ∈ S, ∏ i, A i (σ i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : σ 0 = 1 ∧ σ 1 = 0
    · rw [if_pos h]
    · rw [if_neg h]
      by_cases h0 : σ 0 = 1
      · have h1 : σ 1 ≠ 0 := fun h1 => h ⟨h0, h1⟩
        exact Finset.prod_eq_zero (Finset.mem_univ (1 : Fin (n + 2))) (by rw [hrow1, if_neg h1])
      · exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 2))) (by rw [hrow0, if_neg h0])
  rw [hfilter]
  symm
  refine Finset.sum_nbij liftSwap ?_ ?_ ?_ ?_
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, liftSwap_zero τ, liftSwap_one τ⟩
  · intro τ₁ _ τ₂ _ h
    exact liftSwap_injective h
  · intro σ hσ
    rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2 with ⟨h0, h1⟩
    rcases exists_liftSwap_of_swap01 σ h0 h1 with ⟨τ, hτ⟩
    exact ⟨τ, Finset.mem_coe.mpr (Finset.mem_univ τ), hτ⟩
  · intro τ _
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h0 : A 0 (liftSwap τ 0) = a := by rw [liftSwap_zero, hrow0, if_pos rfl]
    have h1 : A (Fin.succ (0 : Fin (n + 1))) (liftSwap τ (Fin.succ (0 : Fin (n + 1)))) = b := by
      have hsucc0 : (Fin.succ (0 : Fin (n + 1))) = (1 : Fin (n + 2)) := Fin.ext (by simp)
      rw [hsucc0, liftSwap_one, hrow1, if_pos rfl]
    rw [h0, h1, ← mul_assoc]
    simp_rw [liftSwap_succ_succ]

lemma det_block2_swap {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) (a b : ℂ)
    (hrow0 : ∀ j, A 0 j = if j = 1 then a else 0)
    (hrow1 : ∀ j, A 1 j = if j = 0 then b else 0) :
    A.det = -(a * b) * (Matrix.of fun i j : Fin n => A i.succ.succ j.succ.succ).det := by
  rw [← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.of _)]
  simp only [Matrix.det_apply', Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
  let S : Finset (Equiv.Perm (Fin (n + 2))) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) => σ 0 = 1 ∧ σ 1 = 0)
  have hfilter : ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) * ∏ i, A i (σ i) =
      ∑ σ ∈ S, (Equiv.Perm.sign σ : ℤ) * ∏ i, A i (σ i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : σ 0 = 1 ∧ σ 1 = 0
    · rw [if_pos h]
    · rw [if_neg h]
      by_cases h0 : σ 0 = 1
      · have h1 : σ 1 ≠ 0 := fun h1 => h ⟨h0, h1⟩
        have hz : ∏ i, A i (σ i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (1 : Fin (n + 2))) (by rw [hrow1, if_neg h1])
        rw [hz, mul_zero]
      · have hz : ∏ i, A i (σ i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 2))) (by rw [hrow0, if_neg h0])
        rw [hz, mul_zero]
  rw [hfilter]
  symm
  refine Finset.sum_nbij liftSwap ?_ ?_ ?_ ?_
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, liftSwap_zero τ, liftSwap_one τ⟩
  · intro τ₁ _ τ₂ _ h
    exact liftSwap_injective h
  · intro σ hσ
    rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2 with ⟨h0, h1⟩
    rcases exists_liftSwap_of_swap01 σ h0 h1 with ⟨τ, hτ⟩
    exact ⟨τ, Finset.mem_coe.mpr (Finset.mem_univ τ), hτ⟩
  · intro τ _
    rw [sign_liftSwap, Units.val_neg, Int.cast_neg]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h0 : A 0 (liftSwap τ 0) = a := by rw [liftSwap_zero, hrow0, if_pos rfl]
    have h1 : A (Fin.succ (0 : Fin (n + 1))) (liftSwap τ (Fin.succ (0 : Fin (n + 1)))) = b := by
      have hsucc0 : (Fin.succ (0 : Fin (n + 1))) = (1 : Fin (n + 2)) := Fin.ext (by simp)
      rw [hsucc0, liftSwap_one, hrow1, if_pos rfl]
    rw [h0, h1]
    have hrest : (∏ i : Fin n, A i.succ.succ (liftSwap τ i.succ.succ)) =
        ∏ i : Fin n, A i.succ.succ (τ i).succ.succ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [liftSwap_succ_succ]
    rw [hrest]
    ring

abbrev Poly2 := Polynomial (Polynomial ℂ)

noncomputable def pU : Poly2 := Polynomial.X
noncomputable def pV : Poly2 := Polynomial.C Polynomial.X
noncomputable def pC (c : ℂ) : Poly2 := Polynomial.C (Polynomial.C c)

lemma ev2Hom_pU (a b : ℂ) : ev2Hom a b pU = a := by simp [ev2Hom, pU]
lemma ev2Hom_pV (a b : ℂ) : ev2Hom a b pV = b := by simp [ev2Hom, pV]
lemma ev2Hom_pC (a b c : ℂ) : ev2Hom a b (pC c) = c := by simp [ev2Hom, pC]

noncomputable def matM2 {m : ℕ} (rest : Fin (2 * m) → ℂ) :
    Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) Poly2 :=
  let Pu : Poly2 := ∏ r : Fin (2 * m), (pU - pC (rest r))
  let Pv : Poly2 := ∏ r : Fin (2 * m), (pV - pC (rest r))
  let Pue (k : Fin (2 * m)) : Poly2 := ∏ r ∈ Finset.univ.erase k, (pU - pC (rest r))
  let Pve (k : Fin (2 * m)) : Poly2 := ∏ r ∈ Finset.univ.erase k, (pV - pC (rest r))
  Matrix.of fun i j =>
    Fin.cases
      (Fin.cases ((pU - pV) * Pu)
        (fun j' => Fin.cases ((pU + pV) * Pu)
          (fun k => (pU - pV) * (pU + pC (rest k)) * Pue k) j') j)
      (fun i' => Fin.cases
        (Fin.cases ((pV + pU) * Pv)
          (fun j' => Fin.cases ((pV - pU) * Pv)
            (fun k => (pV - pU) * (pV + pC (rest k)) * Pve k) j') j)
        (fun k => Fin.cases ((pC (rest k) + pU) * (pC (rest k) - pV))
          (fun j' => Fin.cases ((pC (rest k) - pU) * (pC (rest k) + pV))
            (fun l => (pC (rest k) - pU) * (pC (rest k) - pV) * pC (matM rest k l)) j') j) i') i

noncomputable def matD2 {m : ℕ} (rest : Fin (2 * m) → ℂ) :
    Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) Poly2 :=
  let Pu : Poly2 := ∏ r : Fin (2 * m), (pU - pC (rest r))
  let Pv : Poly2 := ∏ r : Fin (2 * m), (pV - pC (rest r))
  let Pue (k : Fin (2 * m)) : Poly2 := ∏ r ∈ Finset.univ.erase k, (pU - pC (rest r))
  let Pve (k : Fin (2 * m)) : Poly2 := ∏ r ∈ Finset.univ.erase k, (pV - pC (rest r))
  Matrix.of fun i j =>
    Fin.cases
      (Fin.cases 0
        (fun j' => Fin.cases Pu
          (fun k => (pU - pV) * Pue k) j') j)
      (fun i' => Fin.cases
        (Fin.cases Pv
          (fun j' => Fin.cases 0
            (fun k => (pV - pU) * Pve k) j') j)
        (fun k => Fin.cases (pC (rest k) - pV)
          (fun j' => Fin.cases (pC (rest k) - pU)
            (fun l => (pC (rest k) - pU) * (pC (rest k) - pV) * pC (matD rest k l)) j') j) i') i

noncomputable def polyW {m : ℕ} (rest : Fin (2 * m) → ℂ) : Poly2 :=
  (matM2 rest).permanent -
    pC ((-4 : ℂ) ^ (m + 1) * ∏ r, rest r) * pU * pV * (matD2 rest).det

lemma ev2_polyW_distinct {m : ℕ} (rest : Fin (2 * m) → ℂ) (a b : ℂ)
    (hab : a ≠ b) (ha : ∀ r, a ≠ rest r) (hb : ∀ r, b ≠ rest r) :
    ev2 (polyW rest) a b =
      -((a - b) ^ 2 * ∏ r : Fin (2 * m), ((a - rest r) ^ 2 * (b - rest r) ^ 2)) *
        diffF (m + 1) (Fin.cons a (Fin.cons b rest)) := by
  let x : Fin (2 * m + 2) → ℂ := Fin.cons a (Fin.cons b rest)
  let s : Fin (2 * m + 2) → ℂ :=
    Fin.cons ((a - b) * ∏ r, (a - rest r))
      (Fin.cons ((b - a) * ∏ r, (b - rest r))
        (fun k => (rest k - a) * (rest k - b)))
  have hM2 : (matM2 rest).map (ev2Hom a b) = Matrix.of fun i j => s i * matM x i j := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun k => ?_) i') i
    · refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun l => ?_) j') j
      · simp only [matM2, matM, Matrix.of_apply, Fin.cases_zero, s, x,
          Fin.cons_zero, ↓reduceIte, map_mul, map_sub, map_prod,
          ev2Hom_pU, ev2Hom_pV, ev2Hom_pC, mul_one]
      · have h01 : (0 : Fin (2 * m + 2)) ≠ (0 : Fin (2 * m + 1)).succ := (Fin.succ_ne_zero _).symm
        simp only [matM2, matM, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, if_neg h01, map_mul, map_add, map_sub, map_prod,
          ev2Hom_pU, ev2Hom_pV, ev2Hom_pC]
        have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
        field_simp [hne]
      · have h0l : (0 : Fin (2 * m + 2)) ≠ l.succ.succ := (Fin.succ_ne_zero _).symm
        simp only [matM2, matM, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, if_neg h0l, map_mul, map_add, map_sub, map_prod,
          ev2Hom_pU, ev2Hom_pV, ev2Hom_pC]
        have hsplit := Finset.mul_prod_erase Finset.univ (fun r => a - rest r) (Finset.mem_univ l)
        have hne : a - rest l ≠ 0 := sub_ne_zero.mpr (ha l)
        rw [← hsplit]
        field_simp [hne]
    · refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun l => ?_) j') j
      · have h10 : (0 : Fin (2 * m + 1)).succ ≠ (0 : Fin (2 * m + 2)) := Fin.succ_ne_zero _
        simp only [matM2, matM, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, if_neg h10, map_mul, map_add, map_sub, map_prod,
          ev2Hom_pU, ev2Hom_pV, ev2Hom_pC]
        have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        field_simp [hne]
      · simp only [matM2, matM, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, ↓reduceIte, map_mul, map_sub, map_prod,
          ev2Hom_pU, ev2Hom_pV, ev2Hom_pC, mul_one]
      · have h1l : (0 : Fin (2 * m + 1)).succ ≠ l.succ.succ := by
          intro h
          exact (Fin.succ_ne_zero l).symm (Fin.succ_injective _ h)
        simp only [matM2, matM, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, if_neg h1l, map_mul, map_add, map_sub, map_prod,
          ev2Hom_pU, ev2Hom_pV, ev2Hom_pC]
        have hsplit := Finset.mul_prod_erase Finset.univ (fun r => b - rest r) (Finset.mem_univ l)
        have hne : b - rest l ≠ 0 := sub_ne_zero.mpr (hb l)
        rw [← hsplit]
        field_simp [hne]
    · refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun l => ?_) j') j
      · have hk0 : k.succ.succ ≠ (0 : Fin (2 * m + 2)) := Fin.succ_ne_zero _
        simp only [matM2, matM, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, if_neg hk0, map_mul, map_add, map_sub,
          ev2Hom_pU, ev2Hom_pV, ev2Hom_pC]
        have hne : rest k - a ≠ 0 := sub_ne_zero.mpr (ha k).symm
        field_simp [hne]
      · have hk1 : k.succ.succ ≠ (0 : Fin (2 * m + 1)).succ := by
          intro h
          exact Fin.succ_ne_zero k (Fin.succ_injective _ h)
        simp only [matM2, matM, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, if_neg hk1, map_mul, map_add, map_sub,
          ev2Hom_pU, ev2Hom_pV, ev2Hom_pC]
        have hne : rest k - b ≠ 0 := sub_ne_zero.mpr (hb k).symm
        field_simp [hne]
      · simp only [matM2, matM, Matrix.of_apply, Fin.cases_succ, s, x,
          Fin.cons_succ, map_mul, map_sub, ev2Hom_pU, ev2Hom_pV, ev2Hom_pC]
        have hiff : k.succ.succ = l.succ.succ ↔ k = l := by
          constructor
          · intro h; exact Fin.succ_injective _ (Fin.succ_injective _ h)
          · intro h; rw [h]
        by_cases hkl : k = l
        · rw [if_pos hkl, if_pos (hiff.mpr hkl)]
        · rw [if_neg hkl, if_neg (mt hiff.mp hkl)]
  have hD2 : (matD2 rest).map (ev2Hom a b) = Matrix.of fun i j => s i * matD x i j := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun k => ?_) i') i
    · refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun l => ?_) j') j
      · simp only [matD2, matD, Matrix.of_apply, Fin.cases_zero,
          ↓reduceIte, map_zero, mul_zero]
      · have h01 : (0 : Fin (2 * m + 2)) ≠ (0 : Fin (2 * m + 1)).succ := (Fin.succ_ne_zero _).symm
        simp only [matD2, matD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, if_neg h01, map_sub, map_prod,
          ev2Hom_pU, ev2Hom_pC]
        have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
        field_simp [hne]
      · have h0l : (0 : Fin (2 * m + 2)) ≠ l.succ.succ := (Fin.succ_ne_zero _).symm
        simp only [matD2, matD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, if_neg h0l, map_mul, map_sub, map_prod,
          ev2Hom_pU, ev2Hom_pV, ev2Hom_pC]
        have hsplit := Finset.mul_prod_erase Finset.univ (fun r => a - rest r) (Finset.mem_univ l)
        have hne : a - rest l ≠ 0 := sub_ne_zero.mpr (ha l)
        rw [← hsplit]
        field_simp [hne]
    · refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun l => ?_) j') j
      · have h10 : (0 : Fin (2 * m + 1)).succ ≠ (0 : Fin (2 * m + 2)) := Fin.succ_ne_zero _
        simp only [matD2, matD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, if_neg h10, map_sub, map_prod,
          ev2Hom_pV, ev2Hom_pC]
        have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        field_simp [hne]
      · simp only [matD2, matD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          ↓reduceIte, map_zero, mul_zero]
      · have h1l : (0 : Fin (2 * m + 1)).succ ≠ l.succ.succ := by
          intro h
          exact (Fin.succ_ne_zero l).symm (Fin.succ_injective _ h)
        simp only [matD2, matD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, if_neg h1l, map_mul, map_sub, map_prod,
          ev2Hom_pU, ev2Hom_pV, ev2Hom_pC]
        have hsplit := Finset.mul_prod_erase Finset.univ (fun r => b - rest r) (Finset.mem_univ l)
        have hne : b - rest l ≠ 0 := sub_ne_zero.mpr (hb l)
        rw [← hsplit]
        field_simp [hne]
    · refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun l => ?_) j') j
      · have hk0 : k.succ.succ ≠ (0 : Fin (2 * m + 2)) := Fin.succ_ne_zero _
        simp only [matD2, matD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, if_neg hk0, map_sub, ev2Hom_pV, ev2Hom_pC]
        have hne : rest k - a ≠ 0 := sub_ne_zero.mpr (ha k).symm
        field_simp [hne]
      · have hk1 : k.succ.succ ≠ (0 : Fin (2 * m + 1)).succ := by
          intro h
          exact Fin.succ_ne_zero k (Fin.succ_injective _ h)
        simp only [matD2, matD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s, x,
          Fin.cons_zero, Fin.cons_succ, if_neg hk1, map_sub, ev2Hom_pU, ev2Hom_pC]
        have hne : rest k - b ≠ 0 := sub_ne_zero.mpr (hb k).symm
        field_simp [hne]
      · simp only [matD2, matD, Matrix.of_apply, Fin.cases_succ, s, x,
          Fin.cons_succ, map_mul, map_sub, ev2Hom_pU, ev2Hom_pV, ev2Hom_pC]
        have hiff : k.succ.succ = l.succ.succ ↔ k = l := by
          constructor
          · intro h; exact Fin.succ_injective _ (Fin.succ_injective _ h)
          · intro h; rw [h]
        by_cases hkl : k = l
        · rw [if_pos hkl, if_pos (hiff.mpr hkl)]
        · rw [if_neg hkl, if_neg (mt hiff.mp hkl)]
  have hprods : ∏ i : Fin (2 * m + 2), s i =
      -((a - b) ^ 2 * ∏ r : Fin (2 * m), ((a - rest r) ^ 2 * (b - rest r) ^ 2)) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [s, Fin.cons_zero, Fin.cons_succ]
    have hprod_comb :
        (∏ r : Fin (2 * m), (a - rest r)) * (∏ r : Fin (2 * m), (b - rest r)) *
          (∏ r : Fin (2 * m), ((rest r - a) * (rest r - b))) =
        ∏ r : Fin (2 * m), ((a - rest r) ^ 2 * (b - rest r) ^ 2) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => by ring
    linear_combination -((a - b) ^ 2) * hprod_comb
  have hprodx : ∏ j : Fin (2 * m + 2), x j = a * b * ∏ r : Fin (2 * m), rest r := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [x, Fin.cons_zero, Fin.cons_succ, mul_assoc]
  rw [← ev2Hom_apply]
  unfold polyW
  rw [map_sub, map_mul, map_mul, map_mul, ev2Hom_pC, ev2Hom_pU, ev2Hom_pV,
    ← permanent_map, RingHom.map_det]
  change ((matM2 rest).map (ev2Hom a b)).permanent -
      ((-4 : ℂ) ^ (m + 1) * ∏ r, rest r) * a * b * ((matD2 rest).map (ev2Hom a b)).det = _
  rw [hM2, hD2, permanent_mul_row_scale, Matrix.det_mul_column, hprods]
  unfold diffF
  change _ = -((a - b) ^ 2 * ∏ r, ((a - rest r) ^ 2 * (b - rest r) ^ 2)) *
    ((matM x).permanent - (-4 : ℂ) ^ (m + 1) * (∏ j, x j) * (matD x).det)
  rw [hprodx]
  ring

lemma ev2_polyW_diag {m : ℕ} (rest : Fin (2 * m) → ℂ) (ih : diffF m rest = 0) (a : ℂ) :
    ev2 (polyW rest) a a = 0 := by
  let Pa : ℂ := ∏ r : Fin (2 * m), (a - rest r)
  have hMrow0 : ∀ j : Fin (2 * m + 2), ((matM2 rest).map (ev2Hom a a)) 0 j =
      if j = 1 then 2 * a * Pa else 0 := by
    intro j
    refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun l => ?_) j') j
    · have h01 : (0 : Fin (2 * m + 2)) ≠ 1 := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      rw [if_neg h01]
      simp only [Matrix.map_apply, matM2, Matrix.of_apply, Fin.cases_zero, map_mul, map_sub,
        ev2Hom_pU, ev2Hom_pV, sub_self, zero_mul]
    · have h1 : (0 : Fin (2 * m + 1)).succ = (1 : Fin (2 * m + 2)) := Fin.ext (by simp)
      rw [if_pos h1]
      simp only [Matrix.map_apply, matM2, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        map_mul, map_add, map_sub, map_prod, ev2Hom_pU, ev2Hom_pV, ev2Hom_pC, Pa]
      ring
    · have hne : l.succ.succ ≠ (1 : Fin (2 * m + 2)) := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      rw [if_neg hne]
      simp only [Matrix.map_apply, matM2, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        map_mul, map_sub, ev2Hom_pU, ev2Hom_pV, sub_self, zero_mul]
  have hMrow1 : ∀ j : Fin (2 * m + 2), ((matM2 rest).map (ev2Hom a a)) 1 j =
      if j = 0 then 2 * a * Pa else 0 := by
    intro j
    have h1 : (1 : Fin (2 * m + 2)) = (0 : Fin (2 * m + 1)).succ := Fin.ext (by simp)
    rw [h1]
    refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun l => ?_) j') j
    · rw [if_pos rfl]
      simp only [Matrix.map_apply, matM2, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        map_mul, map_add, map_sub, map_prod, ev2Hom_pU, ev2Hom_pV, ev2Hom_pC, Pa]
      ring
    · rw [if_neg (Fin.succ_ne_zero _)]
      simp only [Matrix.map_apply, matM2, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        map_mul, map_sub, ev2Hom_pU, ev2Hom_pV, sub_self, zero_mul]
    · rw [if_neg (Fin.succ_ne_zero _)]
      simp only [Matrix.map_apply, matM2, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        map_mul, map_sub, ev2Hom_pU, ev2Hom_pV, sub_self, zero_mul]
  have hDrow0 : ∀ j : Fin (2 * m + 2), ((matD2 rest).map (ev2Hom a a)) 0 j =
      if j = 1 then Pa else 0 := by
    intro j
    refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun l => ?_) j') j
    · have h01 : (0 : Fin (2 * m + 2)) ≠ 1 := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      rw [if_neg h01]
      simp only [Matrix.map_apply, matD2, Matrix.of_apply, Fin.cases_zero, map_zero]
    · have h1 : (0 : Fin (2 * m + 1)).succ = (1 : Fin (2 * m + 2)) := Fin.ext (by simp)
      rw [if_pos h1]
      simp only [Matrix.map_apply, matD2, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        map_prod, map_sub, ev2Hom_pU, ev2Hom_pC, Pa]
    · have hne : l.succ.succ ≠ (1 : Fin (2 * m + 2)) := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      rw [if_neg hne]
      simp only [Matrix.map_apply, matD2, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        map_mul, map_sub, ev2Hom_pU, ev2Hom_pV, sub_self, zero_mul]
  have hDrow1 : ∀ j : Fin (2 * m + 2), ((matD2 rest).map (ev2Hom a a)) 1 j =
      if j = 0 then Pa else 0 := by
    intro j
    have h1 : (1 : Fin (2 * m + 2)) = (0 : Fin (2 * m + 1)).succ := Fin.ext (by simp)
    rw [h1]
    refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun l => ?_) j') j
    · rw [if_pos rfl]
      simp only [Matrix.map_apply, matD2, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        map_prod, map_sub, ev2Hom_pV, ev2Hom_pC, Pa]
    · rw [if_neg (Fin.succ_ne_zero _)]
      simp only [Matrix.map_apply, matD2, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, map_zero]
    · rw [if_neg (Fin.succ_ne_zero _)]
      simp only [Matrix.map_apply, matD2, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        map_mul, map_sub, ev2Hom_pU, ev2Hom_pV, sub_self, zero_mul]
  have hMsub : (Matrix.of fun k l : Fin (2 * m) =>
      ((matM2 rest).map (ev2Hom a a)) k.succ.succ l.succ.succ) =
      Matrix.of fun k l : Fin (2 * m) => (rest k - a) ^ 2 * matM rest k l := by
    ext k l
    simp only [Matrix.of_apply, Matrix.map_apply, matM2, Fin.cases_succ, map_mul, map_sub,
      ev2Hom_pU, ev2Hom_pV, ev2Hom_pC]
    ring
  have hDsub : (Matrix.of fun k l : Fin (2 * m) =>
      ((matD2 rest).map (ev2Hom a a)) k.succ.succ l.succ.succ) =
      Matrix.of fun k l : Fin (2 * m) => (rest k - a) ^ 2 * matD rest k l := by
    ext k l
    simp only [Matrix.of_apply, Matrix.map_apply, matD2, Fin.cases_succ, map_mul, map_sub,
      ev2Hom_pU, ev2Hom_pV, ev2Hom_pC]
    ring
  have hsq : (∏ k : Fin (2 * m), (rest k - a) ^ 2) = Pa ^ 2 := by
    dsimp [Pa]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => by ring
  rw [← ev2Hom_apply]
  unfold polyW
  rw [map_sub, map_mul, map_mul, map_mul, ev2Hom_pC, ev2Hom_pU, ev2Hom_pV,
    ← permanent_map, RingHom.map_det]
  change ((matM2 rest).map (ev2Hom a a)).permanent -
      ((-4 : ℂ) ^ (m + 1) * ∏ r, rest r) * a * a * ((matD2 rest).map (ev2Hom a a)).det = 0
  rw [permanent_block2_swap _ _ _ hMrow0 hMrow1,
    det_block2_swap _ _ _ hDrow0 hDrow1,
    hMsub, hDsub, permanent_mul_row_scale, Matrix.det_mul_column, hsq]
  unfold diffF at ih
  rw [pow_succ]
  linear_combination (4 * a ^ 2 * Pa ^ 4) * ih

lemma sq_X_sub_C_Y_dvd_polyW {m : ℕ} (rest : Fin (2 * m) → ℂ) (ih : diffF m rest = 0) :
    (Polynomial.X - Polynomial.C Polynomial.X) ^ 2 ∣ polyW rest := by
  let S : Finset ℂ := Finset.univ.image rest
  apply sq_X_sub_C_Y_dvd_of_symm_diag_zero (polyW rest) S
  · intro a ha b hb hab
    have ha' : ∀ r, a ≠ rest r := fun r h => ha (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h.symm⟩)
    have hb' : ∀ r, b ≠ rest r := fun r h => hb (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h.symm⟩)
    rw [ev2_polyW_distinct rest a b hab ha' hb', ev2_polyW_distinct rest b a hab.symm hb' ha']
    have hprod_sym :
        (a - b) ^ 2 * ∏ r : Fin (2 * m), ((a - rest r) ^ 2 * (b - rest r) ^ 2) =
        (b - a) ^ 2 * ∏ r : Fin (2 * m), ((b - rest r) ^ 2 * (a - rest r) ^ 2) := by
      have hp : ∏ r : Fin (2 * m), ((a - rest r) ^ 2 * (b - rest r) ^ 2) =
          ∏ r : Fin (2 * m), ((b - rest r) ^ 2 * (a - rest r) ^ 2) :=
        Finset.prod_congr rfl fun r _ => by ring
      rw [hp]
      ring
    have hswap : Fin.cons b (Fin.cons a rest) =
        Fin.cons a (Fin.cons b rest) ∘ Equiv.swap (0 : Fin (2 * m + 2)) (1 : Fin (2 * m + 2)) := by
      ext i
      refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun k => ?_) i') i
      · simp only [Fin.cons_zero, Function.comp_apply, Equiv.swap_apply_left]
        have h1 : (1 : Fin (2 * m + 2)) = (0 : Fin (2 * m + 1)).succ := Fin.ext (by simp)
        rw [h1, Fin.cons_succ, Fin.cons_zero]
      · have h1 : (0 : Fin (2 * m + 1)).succ = (1 : Fin (2 * m + 2)) := Fin.ext (by simp)
        rw [Fin.cons_succ, Fin.cons_zero, Function.comp_apply, h1, Equiv.swap_apply_right,
          Fin.cons_zero]
      · have hne0 : k.succ.succ ≠ (0 : Fin (2 * m + 2)) := Fin.succ_ne_zero _
        have hne1 : k.succ.succ ≠ (1 : Fin (2 * m + 2)) := by
          intro h; have hv := congrArg Fin.val h; simp at hv
        simp only [Fin.cons_succ, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    rw [hprod_sym, hswap, diffF_comp_perm]
  · intro a _
    exact ev2_polyW_diag rest ih a

/-! ### Section 5: Single-Variable Scaling, Constancy, Geometric Progression, and Main Proof -/

lemma natDegree_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a t)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

lemma natDegree_permanent_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (d : Fin n → ℕ) (hA : ∀ i j, (A i j).natDegree ≤ d i) :
    A.permanent.natDegree ≤ ∑ i, d i := by
  unfold Matrix.permanent
  refine natDegree_sum_le_of_forall_le Finset.univ _ _ fun σ _ => ?_
  calc
    (∏ i : Fin n, A (σ i) i).natDegree ≤ ∑ i : Fin n, (A (σ i) i).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i : Fin n, d (σ i) := Finset.sum_le_sum fun i _ => hA (σ i) i
    _ = ∑ i : Fin n, d i := Equiv.sum_comp σ d

lemma natDegree_det_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (d : Fin n → ℕ) (hA : ∀ i j, (A i j).natDegree ≤ d i) :
    A.det.natDegree ≤ ∑ i, d i := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le Finset.univ _ _ fun σ _ => ?_
  have hcast : (((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ)).natDegree = 0 := by
    rw [← Polynomial.C_eq_intCast, Polynomial.natDegree_C]
  calc
    (((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ) * ∏ i : Fin n, A (σ i) i).natDegree
        ≤ (((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ)).natDegree +
          (∏ i : Fin n, A (σ i) i).natDegree := Polynomial.natDegree_mul_le
    _ = (∏ i : Fin n, A (σ i) i).natDegree := by rw [hcast, zero_add]
    _ ≤ ∑ i : Fin n, (A (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i : Fin n, d (σ i) := Finset.sum_le_sum fun i _ => hA (σ i) i
    _ = ∑ i : Fin n, d i := Equiv.sum_comp σ d

noncomputable def matM1 {m : ℕ} (z : Fin (2 * m + 1) → ℂ) :
    Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) (Polynomial ℂ) :=
  let Pz : Polynomial ℂ := ∏ k : Fin (2 * m + 1), (Polynomial.X - Polynomial.C (z k))
  let Pze (k : Fin (2 * m + 1)) : Polynomial ℂ :=
    ∏ r ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (z r))
  Matrix.of fun i j =>
    Fin.cases
      (Fin.cases Pz (fun k => (Polynomial.X + Polynomial.C (z k)) * Pze k) j)
      (fun k => Fin.cases (Polynomial.C (z k) + Polynomial.X)
        (fun l => (Polynomial.C (z k) - Polynomial.X) * Polynomial.C (matM z k l)) j) i

noncomputable def matD1 {m : ℕ} (z : Fin (2 * m + 1) → ℂ) :
    Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) (Polynomial ℂ) :=
  let Pze (k : Fin (2 * m + 1)) : Polynomial ℂ :=
    ∏ r ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (z r))
  Matrix.of fun i j =>
    Fin.cases
      (Fin.cases 0 (fun k => Pze k) j)
      (fun k => Fin.cases 1
        (fun l => (Polynomial.C (z k) - Polynomial.X) * Polynomial.C (matD z k l)) j) i

noncomputable def polyH {m : ℕ} (z : Fin (2 * m + 1) → ℂ) : Polynomial ℂ :=
  (matM1 z).permanent -
    Polynomial.C ((-4 : ℂ) ^ (m + 1) * ∏ k, z k) * Polynomial.X * (matD1 z).det

lemma eval_polyH {m : ℕ} (z : Fin (2 * m + 1) → ℂ) (t : ℂ) (ht : ∀ k, t ≠ z k) :
    (polyH z).eval t =
      -(∏ k : Fin (2 * m + 1), (t - z k) ^ 2) * diffF (m + 1) (Fin.cons t z) := by
  let x : Fin (2 * m + 2) → ℂ := Fin.cons t z
  let r : Fin (2 * m + 2) → ℂ := Fin.cons (∏ k, (t - z k)) (fun k => z k - t)
  have hM1 : (matM1 z).map (Polynomial.evalRingHom t) = Matrix.of fun i j => r i * matM x i j := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp only [matM1, matM, Matrix.of_apply, Fin.cases_zero, r, x, Fin.cons_zero, ↓reduceIte,
          Polynomial.coe_evalRingHom, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, mul_one]
      · simp only [matM1, matM, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, r, x,
          Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero l).symm,
          Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have hsplit := Finset.mul_prod_erase Finset.univ (fun a => t - z a) (Finset.mem_univ l)
        have hne : t - z l ≠ 0 := sub_ne_zero.mpr (ht l)
        rw [← hsplit]
        field_simp [hne]
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp only [matM1, matM, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, r, x,
          Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero k),
          Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        have hne : z k - t ≠ 0 := sub_ne_zero.mpr (ht k).symm
        field_simp [hne]
      · simp only [matM1, matM, Matrix.of_apply, Fin.cases_succ, r, x, Fin.cons_succ,
          Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        have hiff : k.succ = l.succ ↔ k = l := ⟨fun h => Fin.succ_injective _ h, fun h => by rw [h]⟩
        by_cases hkl : k = l
        · rw [if_pos hkl, if_pos (hiff.mpr hkl)]
        · rw [if_neg hkl, if_neg (mt hiff.mp hkl)]
  have hD1 : (matD1 z).map (Polynomial.evalRingHom t) = Matrix.of fun i j => r i * matD x i j := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp only [matD1, matD, Matrix.of_apply, Fin.cases_zero, ↓reduceIte,
          Polynomial.coe_evalRingHom, Polynomial.eval_zero, mul_zero]
      · simp only [matD1, matD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, r, x,
          Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero l).symm,
          Polynomial.coe_evalRingHom, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        have hsplit := Finset.mul_prod_erase Finset.univ (fun a => t - z a) (Finset.mem_univ l)
        have hne : t - z l ≠ 0 := sub_ne_zero.mpr (ht l)
        rw [← hsplit]
        field_simp [hne]
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp only [matD1, matD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, r, x,
          Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero k),
          Polynomial.coe_evalRingHom, Polynomial.eval_one]
        have hne : z k - t ≠ 0 := sub_ne_zero.mpr (ht k).symm
        field_simp [hne]
      · simp only [matD1, matD, Matrix.of_apply, Fin.cases_succ, r, x, Fin.cons_succ,
          Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        have hiff : k.succ = l.succ ↔ k = l := ⟨fun h => Fin.succ_injective _ h, fun h => by rw [h]⟩
        by_cases hkl : k = l
        · rw [if_pos hkl, if_pos (hiff.mpr hkl)]
        · rw [if_neg hkl, if_neg (mt hiff.mp hkl)]
  have hprodr : ∏ i : Fin (2 * m + 2), r i = -(∏ k : Fin (2 * m + 1), (t - z k) ^ 2) := by
    rw [Fin.prod_univ_succ]
    simp only [r, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.prod_mul_distrib]
    have hneg : ∀ k : Fin (2 * m + 1), (t - z k) * (z k - t) = (-1 : ℂ) * (t - z k) ^ 2 := by
      intro k; ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hpow]
    ring
  have hprodx : ∏ j : Fin (2 * m + 2), x j = t * ∏ k : Fin (2 * m + 1), z k := by
    rw [Fin.prod_univ_succ]
    simp only [x, Fin.cons_zero, Fin.cons_succ]
  change (Polynomial.evalRingHom t) (polyH z) = _
  unfold polyH
  rw [map_sub, map_mul, map_mul, ← permanent_map, RingHom.map_det]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  change ((matM1 z).map (Polynomial.evalRingHom t)).permanent -
      ((-4 : ℂ) ^ (m + 1) * ∏ k, z k) * t * ((matD1 z).map (Polynomial.evalRingHom t)).det = _
  rw [hM1, hD1, permanent_mul_row_scale, Matrix.det_mul_column, hprodr]
  unfold diffF
  change _ = -(∏ k, (t - z k) ^ 2) *
    ((matM x).permanent - (-4 : ℂ) ^ (m + 1) * (∏ j, x j) * (matD x).det)
  rw [hprodx]
  ring

lemma natDegree_polyH_le {m : ℕ} (z : Fin (2 * m + 1) → ℂ) :
    (polyH z).natDegree ≤ 2 * (2 * m + 1) := by
  have hdeg_lin_sub : ∀ c : ℂ, (Polynomial.X - Polynomial.C c).natDegree ≤ 1 := fun c => by
    rw [Polynomial.natDegree_X_sub_C]
  have hdeg_lin_add : ∀ c : ℂ, (Polynomial.X + Polynomial.C c).natDegree ≤ 1 := fun c => by
    have : Polynomial.X + Polynomial.C c = Polynomial.X - Polynomial.C (-c) := by
      simp [sub_neg_eq_add]
    rw [this, Polynomial.natDegree_X_sub_C]
  have hdeg_c_sub : ∀ c : ℂ, (Polynomial.C c - Polynomial.X).natDegree ≤ 1 := fun c => by
    have : Polynomial.C c - Polynomial.X = -(Polynomial.X - Polynomial.C c) := by ring
    rw [this, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  have hdeg_c_add : ∀ c : ℂ, (Polynomial.C c + Polynomial.X).natDegree ≤ 1 := fun c => by
    rw [add_comm]
    exact hdeg_lin_add c
  have hdegM : (matM1 z).permanent.natDegree ≤ 2 * (2 * m + 1) := by
    let dM : Fin (2 * m + 2) → ℕ := Fin.cons (2 * m + 1) (fun _ => 1)
    have hsum : ∑ i : Fin (2 * m + 2), dM i = 2 * (2 * m + 1) := by
      rw [Fin.sum_univ_succ]
      simp [dM]
      omega
    rw [← hsum]
    apply natDegree_permanent_le (matM1 z) dM
    intro i j
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp only [matM1, Matrix.of_apply, Fin.cases_zero, dM, Fin.cons_zero]
        calc
          (∏ k : Fin (2 * m + 1), (Polynomial.X - Polynomial.C (z k))).natDegree
              ≤ ∑ k : Fin (2 * m + 1), (Polynomial.X - Polynomial.C (z k)).natDegree :=
                Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _ : Fin (2 * m + 1), (1 : ℕ) :=
                Finset.sum_le_sum (f := fun k : Fin (2 * m + 1) => (Polynomial.X - Polynomial.C (z k)).natDegree)
                  (g := fun _ => 1) fun k _ => hdeg_lin_sub (z k)
          _ = 2 * m + 1 := by simp
      · simp only [matM1, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, dM, Fin.cons_zero]
        have h1 : (∏ r ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (z r))).natDegree ≤
            2 * m := by
          calc
            (∏ r ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (z r))).natDegree
                ≤ ∑ r ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (z r)).natDegree :=
                  Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _ ∈ Finset.univ.erase l, (1 : ℕ) :=
                  Finset.sum_le_sum (f := fun r : Fin (2 * m + 1) => (Polynomial.X - Polynomial.C (z r)).natDegree)
                    (g := fun _ => 1) fun r _ => hdeg_lin_sub (z r)
            _ = 2 * m := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
                Fintype.card_fin]
              simp
        calc
          ((Polynomial.X + Polynomial.C (z l)) *
              ∏ r ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (z r))).natDegree
              ≤ (Polynomial.X + Polynomial.C (z l)).natDegree +
                (∏ r ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (z r))).natDegree :=
                  Polynomial.natDegree_mul_le
          _ ≤ 1 + 2 * m := Nat.add_le_add (hdeg_lin_add (z l)) h1
          _ = 2 * m + 1 := by omega
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp only [matM1, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, dM, Fin.cons_succ]
        exact hdeg_c_add (z k)
      · simp only [matM1, Matrix.of_apply, Fin.cases_succ, dM, Fin.cons_succ]
        calc
          ((Polynomial.C (z k) - Polynomial.X) * Polynomial.C (matM z k l)).natDegree
              ≤ (Polynomial.C (z k) - Polynomial.X).natDegree +
                (Polynomial.C (matM z k l)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + 0 := Nat.add_le_add (hdeg_c_sub (z k)) (by rw [Polynomial.natDegree_C])
          _ = 1 := rfl
  have hdegD : (matD1 z).det.natDegree ≤ 4 * m + 1 := by
    let dD : Fin (2 * m + 2) → ℕ := Fin.cons (2 * m) (fun _ => 1)
    have hsum : ∑ i : Fin (2 * m + 2), dD i = 4 * m + 1 := by
      rw [Fin.sum_univ_succ]
      simp [dD]
      omega
    rw [← hsum]
    apply natDegree_det_le (matD1 z) dD
    intro i j
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp [matD1, dD]
      · simp only [matD1, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, dD, Fin.cons_zero]
        calc
          (∏ r ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (z r))).natDegree
              ≤ ∑ r ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (z r)).natDegree :=
                Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _ ∈ Finset.univ.erase l, (1 : ℕ) :=
                Finset.sum_le_sum (f := fun r : Fin (2 * m + 1) => (Polynomial.X - Polynomial.C (z r)).natDegree)
                  (g := fun _ => 1) fun r _ => hdeg_lin_sub (z r)
          _ = 2 * m := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
              Fintype.card_fin]
            simp
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp [matD1, dD]
      · simp only [matD1, Matrix.of_apply, Fin.cases_succ, dD, Fin.cons_succ]
        calc
          ((Polynomial.C (z k) - Polynomial.X) * Polynomial.C (matD z k l)).natDegree
              ≤ (Polynomial.C (z k) - Polynomial.X).natDegree +
                (Polynomial.C (matD z k l)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + 0 := Nat.add_le_add (hdeg_c_sub (z k)) (by rw [Polynomial.natDegree_C])
          _ = 1 := rfl
  unfold polyH
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdegM ?_)
  calc
    (Polynomial.C ((-4 : ℂ) ^ (m + 1) * ∏ k, z k) * Polynomial.X * (matD1 z).det).natDegree
        ≤ (Polynomial.C ((-4 : ℂ) ^ (m + 1) * ∏ k, z k) * Polynomial.X).natDegree +
          (matD1 z).det.natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C ((-4 : ℂ) ^ (m + 1) * ∏ k, z k)).natDegree +
          (Polynomial.X : Polynomial ℂ).natDegree) + (4 * m + 1) :=
          Nat.add_le_add Polynomial.natDegree_mul_le hdegD
    _ = 2 * (2 * m + 1) := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      omega

def liftSuccPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun k => (e k).succ)
  invFun := Fin.cases 0 (fun k => (e.symm k).succ)
  left_inv i := by refine Fin.cases ?_ (fun k => ?_) i <;> simp
  right_inv i := by refine Fin.cases ?_ (fun k => ?_) i <;> simp

lemma polyH_comp_perm {m : ℕ} (z : Fin (2 * m + 1) → ℂ) (e : Equiv.Perm (Fin (2 * m + 1))) :
    polyH (z ∘ e) = polyH z := by
  have hsub : polyH (z ∘ e) - polyH z = 0 := by
    apply poly_eq_zero_of_cofinite _ (Finset.univ.image z)
    intro t ht
    have htz : ∀ k, t ≠ z k := fun k h => ht (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h.symm⟩)
    have htze : ∀ k, t ≠ (z ∘ e) k := fun k => htz (e k)
    rw [Polynomial.eval_sub, eval_polyH (z ∘ e) t htze, eval_polyH z t htz]
    have hprod : ∏ k : Fin (2 * m + 1), (t - (z ∘ e) k) ^ 2 =
        ∏ k : Fin (2 * m + 1), (t - z k) ^ 2 :=
      Equiv.prod_comp e (fun k => (t - z k) ^ 2)
    have hcons : Fin.cons t (z ∘ e) = Fin.cons t z ∘ liftSuccPerm e := by
      ext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [liftSuccPerm]
      · simp [liftSuccPerm]
    rw [hprod, hcons, diffF_comp_perm, sub_self]
  exact sub_eq_zero.mp hsub

lemma sq_X_sub_C_dvd_polyH {m : ℕ} (z : Fin (2 * m + 1) → ℂ) (hz : Function.Injective z)
    (ih : ∀ y : Fin (2 * m) → ℂ, Function.Injective y → diffF m y = 0)
    (k : Fin (2 * m + 1)) :
    (Polynomial.X - Polynomial.C (z k)) ^ 2 ∣ polyH z := by
  have hzero : ∀ (w : Fin (2 * m + 1) → ℂ), Function.Injective w →
      (Polynomial.X - Polynomial.C (w 0)) ^ 2 ∣ polyH w := by
    intro w hw
    let rest : Fin (2 * m) → ℂ := fun i => w i.succ
    have hrest_inj : Function.Injective rest := fun i j h => Fin.succ_injective _ (hw h)
    have hdvdW : (Polynomial.X - Polynomial.C Polynomial.X) ^ 2 ∣ polyW rest :=
      sq_X_sub_C_Y_dvd_polyW rest (ih rest hrest_inj)
    have hdvdMap : (Polynomial.X - Polynomial.C (w 0)) ^ 2 ∣
        (polyW rest).map (Polynomial.evalRingHom (w 0)) := by
      rcases hdvdW with ⟨q, hq⟩
      refine ⟨q.map (Polynomial.evalRingHom (w 0)), ?_⟩
      have := congrArg (Polynomial.map (Polynomial.evalRingHom (w 0))) hq
      simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub] using this
    let c0 : ℂ := ∏ r : Fin (2 * m), (w 0 - rest r) ^ 2
    have hEq : (polyW rest).map (Polynomial.evalRingHom (w 0)) = Polynomial.C c0 * polyH w := by
      have hsub : (polyW rest).map (Polynomial.evalRingHom (w 0)) - Polynomial.C c0 * polyH w = 0 := by
        apply poly_eq_zero_of_cofinite _ (Finset.univ.image w)
        intro t ht
        have htw : ∀ i, t ≠ w i := fun i h => ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
        have ht0 : t ≠ w 0 := htw 0
        have htrest : ∀ r, t ≠ rest r := fun r => htw r.succ
        have hw0rest : ∀ r, w 0 ≠ rest r := fun r h => (Fin.succ_ne_zero r).symm (hw h)
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        change ev2 (polyW rest) t (w 0) - c0 * (polyH w).eval t = 0
        rw [ev2_polyW_distinct rest t (w 0) ht0 htrest hw0rest, eval_polyH w t htw]
        have hcons : Fin.cons (w 0) rest = w := Fin.cons_self_tail w
        rw [hcons]
        have hprod :
            (t - w 0) ^ 2 * ∏ r : Fin (2 * m), ((t - rest r) ^ 2 * (w 0 - rest r) ^ 2) =
            c0 * ∏ i : Fin (2 * m + 1), (t - w i) ^ 2 := by
          rw [Fin.prod_univ_succ, Finset.prod_mul_distrib]
          dsimp [c0, rest]
          ring
        rw [hprod]
        ring
      exact sub_eq_zero.mp hsub
    have hc0_ne : c0 ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
      exact pow_ne_zero 2 (sub_ne_zero.mpr fun h => (Fin.succ_ne_zero r).symm (hw h))
    rw [hEq] at hdvdMap
    rcases hdvdMap with ⟨q, hq⟩
    refine ⟨Polynomial.C c0⁻¹ * q, ?_⟩
    have hmul := congrArg (fun p => Polynomial.C c0⁻¹ * p) hq
    have hcancel : Polynomial.C c0⁻¹ * (Polynomial.C c0 * polyH w) = polyH w := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0_ne, map_one, one_mul]
    rw [hcancel] at hmul
    rw [hmul]
    ring
  let e : Equiv.Perm (Fin (2 * m + 1)) := Equiv.swap 0 k
  have hze : Function.Injective (z ∘ e) := hz.comp e.injective
  have h := hzero (z ∘ e) hze
  have hz0 : (z ∘ e) 0 = z k := by simp [e]
  rw [hz0, polyH_comp_perm z e] at h
  exact h

lemma diffF_cons_indep {m : ℕ} (z : Fin (2 * m + 1) → ℂ) (hz : Function.Injective z)
    (ih : ∀ y : Fin (2 * m) → ℂ, Function.Injective y → diffF m y = 0)
    (t₁ t₂ : ℂ) (ht₁ : ∀ k, t₁ ≠ z k) (ht₂ : ∀ k, t₂ ≠ z k) :
    diffF (m + 1) (Fin.cons t₁ z) = diffF (m + 1) (Fin.cons t₂ z) := by
  let Q : Polynomial ℂ := ∏ k : Fin (2 * m + 1), (Polynomial.X - Polynomial.C (z k)) ^ 2
  have hcop : (((Finset.univ : Finset (Fin (2 * m + 1))) : Set (Fin (2 * m + 1)))).Pairwise
      (Function.onFun IsCoprime fun k : Fin (2 * m + 1) =>
        (Polynomial.X - Polynomial.C (z k)) ^ 2) := by
    intro a _ b _ hab
    have hne : z a - z b ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h))
    have hlin : IsCoprime (Polynomial.X - Polynomial.C (z a)) (Polynomial.X - Polynomial.C (z b)) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr hne)
    exact (hlin.pow_left).pow_right
  have hdvd : Q ∣ polyH z :=
    Finset.prod_dvd_of_coprime hcop fun k _ => sq_X_sub_C_dvd_polyH z hz ih k
  rcases hdvd with ⟨q, hq⟩
  have hQmonic : Q.Monic := by
    refine Polynomial.monic_prod_of_monic _ _ fun k _ => ?_
    exact (Polynomial.monic_X_sub_C (z k)).pow 2
  have hQdeg : Q.natDegree = 2 * (2 * m + 1) := by
    have hterm : ∀ k : Fin (2 * m + 1), ((Polynomial.X - Polynomial.C (z k)) ^ 2).natDegree = 2 := by
      intro k
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => (Polynomial.monic_X_sub_C (z k)).pow 2)]
    simp_rw [hterm]
    simp [mul_comm]
  have hqC : q = Polynomial.C (q.coeff 0) := by
    apply Polynomial.eq_C_of_natDegree_eq_zero
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hmuldeg : (Q * q).natDegree = Q.natDegree + q.natDegree :=
        hQmonic.natDegree_mul' hq0
      have hle : (Q * q).natDegree ≤ 2 * (2 * m + 1) := by
        rw [← hq]
        exact natDegree_polyH_le z
      omega
  have heval_const : ∀ t : ℂ, (∀ k, t ≠ z k) →
      diffF (m + 1) (Fin.cons t z) = -(q.coeff 0) := by
    intro t ht
    have hQt_ne : Q.eval t ≠ 0 := by
      dsimp [Q]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero 2 (sub_ne_zero.mpr (ht k))
    have hH := congrArg (Polynomial.eval t) hq
    rw [eval_polyH z t ht, hqC, Polynomial.eval_mul, Polynomial.eval_C] at hH
    have hQt_eq : Q.eval t = ∏ k : Fin (2 * m + 1), (t - z k) ^ 2 := by
      dsimp [Q]
      simp only [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    rw [← hQt_eq] at hH
    apply mul_left_cancel₀ hQt_ne
    linear_combination -hH
  rw [heval_const t₁ ht₁, heval_const t₂ ht₂]

lemma diffF_eq_of_diff_one {m : ℕ}
    (ih : ∀ y : Fin (2 * m) → ℂ, Function.Injective y → diffF m y = 0)
    (x y : Fin (2 * m + 2) → ℂ) (hx : Function.Injective x) (hy : Function.Injective y)
    (i : Fin (2 * m + 2)) (hrest : ∀ j, j ≠ i → x j = y j) :
    diffF (m + 1) x = diffF (m + 1) y := by
  let e : Equiv.Perm (Fin (2 * m + 2)) := Equiv.swap 0 i
  rw [← diffF_comp_perm (m + 1) e x, ← diffF_comp_perm (m + 1) e y]
  let z : Fin (2 * m + 1) → ℂ := fun k => (x ∘ e) k.succ
  have hz_inj : Function.Injective z := fun a b h => Fin.succ_injective _ (e.injective (hx h))
  have hxe : x ∘ e = Fin.cons ((x ∘ e) 0) z := (Fin.cons_self_tail (x ∘ e)).symm
  have hye : y ∘ e = Fin.cons ((y ∘ e) 0) z := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp only [Fin.cons_succ, Function.comp_apply, z]
      have hne : e k.succ ≠ i := by
        intro h
        have := e.injective (h.trans (by simp [e] : i = e 0))
        exact Fin.succ_ne_zero k this
      exact (hrest (e k.succ) hne).symm
  have ht1 : ∀ k, (x ∘ e) 0 ≠ z k := fun k h => (Fin.succ_ne_zero k).symm (e.injective (hx h))
  have ht2 : ∀ k, (y ∘ e) 0 ≠ z k := by
    intro k h
    have hzk : z k = (y ∘ e) k.succ := by
      have := congrFun hye k.succ
      simpa using this.symm
    rw [hzk] at h
    exact (Fin.succ_ne_zero k).symm (e.injective (hy h))
  rw [hxe, hye]
  exact diffF_cons_indep z hz_inj ih _ _ ht1 ht2

lemma exists_disjoint_injective (S : Finset ℂ) (k : ℕ) :
    ∃ w : Fin k → ℂ, Function.Injective w ∧ ∀ i, w i ∉ S := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    rcases ih with ⟨w, hw_inj, hw_not⟩
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (S ∪ Finset.univ.image w)
    refine ⟨Fin.cons a w, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · rfl
      · simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exfalso
        exact ha (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', hij.symm⟩))
      · simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exfalso
        exact ha (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', hij⟩))
      · simp only [Fin.cons_succ] at hij
        exact congrArg Fin.succ (hw_inj hij)
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [Fin.cons_zero]
        exact fun h => ha (Finset.mem_union_left _ h)
      · simp only [Fin.cons_succ]
        exact hw_not i'

lemma diffF_eq_of_disjoint {m : ℕ}
    (ih : ∀ y : Fin (2 * m) → ℂ, Function.Injective y → diffF m y = 0)
    (x w : Fin (2 * m + 2) → ℂ) (hx : Function.Injective x) (hw : Function.Injective w)
    (hdisj : ∀ i j, x i ≠ w j) :
    diffF (m + 1) x = diffF (m + 1) w := by
  let mix : ℕ → Fin (2 * m + 2) → ℂ := fun k i => if (i : ℕ) < k then w i else x i
  have hmix_inj : ∀ k, Function.Injective (mix k) := by
    intro k i j hij
    dsimp [mix] at hij
    split_ifs at hij with hi hj hj
    · exact hw hij
    · exact absurd hij.symm (hdisj j i)
    · exact absurd hij (hdisj i j)
    · exact hx hij
  have hstep : ∀ k ≤ 2 * m + 2, diffF (m + 1) x = diffF (m + 1) (mix k) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : mix 0 = x := by ext i; simp [mix]
      rw [h0]
    | succ k ihk =>
      rw [ihk (Nat.le_of_succ_le hk)]
      apply diffF_eq_of_diff_one ih (mix k) (mix (k + 1)) (hmix_inj k) (hmix_inj (k + 1))
        ⟨k, hk⟩
      intro j hj
      have hjne : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      dsimp [mix]
      by_cases hlt : (j : ℕ) < k
      · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
      · have hgt : ¬ ((j : ℕ) < k + 1) := by omega
        rw [if_neg hlt, if_neg hgt]
  have hfinal : mix (2 * m + 2) = w := by
    ext i
    simp [mix, i.isLt]
  rw [hstep (2 * m + 2) le_rfl, hfinal]

lemma diffF_const_step {m : ℕ}
    (ih : ∀ y : Fin (2 * m) → ℂ, Function.Injective y → diffF m y = 0)
    (x y : Fin (2 * m + 2) → ℂ) (hx : Function.Injective x) (hy : Function.Injective y) :
    diffF (m + 1) x = diffF (m + 1) y := by
  let S : Finset ℂ := Finset.univ.image x ∪ Finset.univ.image y
  rcases exists_disjoint_injective S (2 * m + 2) with ⟨w, hw_inj, hw_not⟩
  have hxw : ∀ i j, x i ≠ w j := fun i j h =>
    hw_not j (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩))
  have hyw : ∀ i j, y i ≠ w j := fun i j h =>
    hw_not j (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩))
  rw [diffF_eq_of_disjoint ih x w hx hw_inj hxw, diffF_eq_of_disjoint ih y w hy hw_inj hyw]

lemma diffF_succ_eq_zero {m : ℕ}
    (ih : ∀ y : Fin (2 * m) → ℂ, Function.Injective y → diffF m y = 0)
    (x₀ : Fin (2 * m + 2) → ℂ) (hx₀ : Function.Injective x₀) :
    diffF (m + 1) x₀ = 0 := by
  let N : ℕ := 2 * m + 2
  let c : ℂ := diffF (m + 1) x₀
  let P0 : Polynomial ℂ := ∏ d ∈ Finset.Icc 1 (2 * m + 1), (1 - Polynomial.X ^ d)
  let Qdiv (d : ℕ) : Polynomial ℂ :=
    ∏ r ∈ (Finset.Icc 1 (2 * m + 1)).erase d, (1 - Polynomial.X ^ r)
  have hPQ : ∀ d ∈ Finset.Icc 1 (2 * m + 1), (1 - Polynomial.X ^ d) * Qdiv d = P0 := fun d hd =>
    Finset.mul_prod_erase (Finset.Icc 1 (2 * m + 1)) (fun r => 1 - Polynomial.X ^ r) hd
  let matMq : Matrix (Fin N) (Fin N) (Polynomial ℂ) := Matrix.of fun i j =>
    if i = j then P0
    else if i < j then (1 + Polynomial.X ^ ((j : ℕ) - (i : ℕ))) * Qdiv ((j : ℕ) - (i : ℕ))
    else -((1 + Polynomial.X ^ ((i : ℕ) - (j : ℕ))) * Qdiv ((i : ℕ) - (j : ℕ)))
  let matEq : Matrix (Fin N) (Fin N) (Polynomial ℂ) := Matrix.of fun i j =>
    if i = j then 0
    else if i < j then Qdiv ((j : ℕ) - (i : ℕ))
    else -(Polynomial.X ^ ((i : ℕ) - (j : ℕ)) * Qdiv ((i : ℕ) - (j : ℕ)))
  let G : Polynomial ℂ :=
    matMq.permanent - Polynomial.C ((-4 : ℂ) ^ (m + 1)) * matEq.det - Polynomial.C c * P0 ^ N
  have hG_eval_nat : ∀ q : ℕ, 2 ≤ q → G.eval (q : ℂ) = 0 := by
    intro q hq
    let qc : ℂ := (q : ℂ)
    let xq : Fin N → ℂ := fun i => qc ^ (i : ℕ)
    have hxq_inj : Function.Injective xq := by
      intro i j hij
      dsimp [xq, qc] at hij
      have hnat : q ^ (i : ℕ) = q ^ (j : ℕ) := by
        exact_mod_cast hij
      exact Fin.ext ((Nat.pow_right_injective hq) hnat)
    have hq_ne : qc ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1sub_ne : ∀ d : ℕ, 1 ≤ d → 1 - qc ^ d ≠ 0 := by
      intro d hd
      apply sub_ne_zero.mpr
      intro h
      have hnat : (1 : ℕ) = q ^ d := by
        dsimp [qc] at h
        exact_mod_cast h
      have hge : 2 ≤ q ^ d := le_trans hq (Nat.le_self_pow (by omega) q)
      omega
    have hMq_ev : matMq.map (Polynomial.evalRingHom qc) =
        Matrix.of fun i j => P0.eval qc * matM xq i j := by
      ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, matMq, matM, xq, Polynomial.coe_evalRingHom]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij, mul_one]
      · rw [if_neg hij, if_neg hij]
        by_cases hlt : i < j
        · rw [if_pos hlt]
          have hd_mem : (j : ℕ) - (i : ℕ) ∈ Finset.Icc 1 (2 * m + 1) := by
            simp only [Finset.mem_Icc]
            have hi := i.isLt; have hj := j.isLt; have hlt' : (i : ℕ) < (j : ℕ) := hlt
            omega
          have hP := congrArg (Polynomial.eval qc) (hPQ _ hd_mem)
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_pow, Polynomial.eval_X] at hP
          rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
            Polynomial.eval_X, ← hP]
          have hpow : qc ^ (j : ℕ) = qc ^ (i : ℕ) * qc ^ ((j : ℕ) - (i : ℕ)) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
          rw [hpow]
          have hqi : qc ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hq_ne
          have hd1 : 1 - qc ^ ((j : ℕ) - (i : ℕ)) ≠ 0 := h1sub_ne _ (Finset.mem_Icc.mp hd_mem).1
          have hden : qc ^ (i : ℕ) - qc ^ (i : ℕ) * qc ^ ((j : ℕ) - (i : ℕ)) ≠ 0 := by
            have : qc ^ (i : ℕ) - qc ^ (i : ℕ) * qc ^ ((j : ℕ) - (i : ℕ)) =
                qc ^ (i : ℕ) * (1 - qc ^ ((j : ℕ) - (i : ℕ))) := by ring
            rw [this]
            exact mul_ne_zero hqi hd1
          field_simp [hden]
        · rw [if_neg hlt]
          have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
          have hd_mem : (i : ℕ) - (j : ℕ) ∈ Finset.Icc 1 (2 * m + 1) := by
            simp only [Finset.mem_Icc]
            have hi := i.isLt; have hj := j.isLt; have hgt' : (j : ℕ) < (i : ℕ) := hgt
            omega
          have hP := congrArg (Polynomial.eval qc) (hPQ _ hd_mem)
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_pow, Polynomial.eval_X] at hP
          rw [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
            Polynomial.eval_pow, Polynomial.eval_X, ← hP]
          have hpow : qc ^ (i : ℕ) = qc ^ (j : ℕ) * qc ^ ((i : ℕ) - (j : ℕ)) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
          rw [hpow]
          have hqj : qc ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hq_ne
          have hd1 : 1 - qc ^ ((i : ℕ) - (j : ℕ)) ≠ 0 := h1sub_ne _ (Finset.mem_Icc.mp hd_mem).1
          have hden : qc ^ (j : ℕ) * qc ^ ((i : ℕ) - (j : ℕ)) - qc ^ (j : ℕ) ≠ 0 := by
            have : qc ^ (j : ℕ) * qc ^ ((i : ℕ) - (j : ℕ)) - qc ^ (j : ℕ) =
                -(qc ^ (j : ℕ) * (1 - qc ^ ((i : ℕ) - (j : ℕ)))) := by ring
            rw [this]
            exact neg_ne_zero.mpr (mul_ne_zero hqj hd1)
          rw [← mul_div_assoc, eq_div_iff hden]
          ring
    have hEq_ev : matEq.map (Polynomial.evalRingHom qc) =
        Matrix.of fun i j => (P0.eval qc * xq i) * matD xq i j := by
      ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, matEq, matD, xq, Polynomial.coe_evalRingHom]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij, Polynomial.eval_zero, mul_zero]
      · rw [if_neg hij, if_neg hij]
        by_cases hlt : i < j
        · rw [if_pos hlt]
          have hd_mem : (j : ℕ) - (i : ℕ) ∈ Finset.Icc 1 (2 * m + 1) := by
            simp only [Finset.mem_Icc]
            have hi := i.isLt; have hj := j.isLt; have hlt' : (i : ℕ) < (j : ℕ) := hlt
            omega
          have hP := congrArg (Polynomial.eval qc) (hPQ _ hd_mem)
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_pow, Polynomial.eval_X] at hP
          rw [← hP]
          have hpow : qc ^ (j : ℕ) = qc ^ (i : ℕ) * qc ^ ((j : ℕ) - (i : ℕ)) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
          rw [hpow]
          have hqi : qc ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hq_ne
          have hd1 : 1 - qc ^ ((j : ℕ) - (i : ℕ)) ≠ 0 := h1sub_ne _ (Finset.mem_Icc.mp hd_mem).1
          have hden : qc ^ (i : ℕ) - qc ^ (i : ℕ) * qc ^ ((j : ℕ) - (i : ℕ)) ≠ 0 := by
            have : qc ^ (i : ℕ) - qc ^ (i : ℕ) * qc ^ ((j : ℕ) - (i : ℕ)) =
                qc ^ (i : ℕ) * (1 - qc ^ ((j : ℕ) - (i : ℕ))) := by ring
            rw [this]
            exact mul_ne_zero hqi hd1
          field_simp [hden]
        · rw [if_neg hlt]
          have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
          have hd_mem : (i : ℕ) - (j : ℕ) ∈ Finset.Icc 1 (2 * m + 1) := by
            simp only [Finset.mem_Icc]
            have hi := i.isLt; have hj := j.isLt; have hgt' : (j : ℕ) < (i : ℕ) := hgt
            omega
          have hP := congrArg (Polynomial.eval qc) (hPQ _ hd_mem)
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_pow, Polynomial.eval_X] at hP
          rw [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hP]
          have hpow : qc ^ (i : ℕ) = qc ^ (j : ℕ) * qc ^ ((i : ℕ) - (j : ℕ)) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
          rw [hpow]
          have hqj : qc ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hq_ne
          have hd1 : 1 - qc ^ ((i : ℕ) - (j : ℕ)) ≠ 0 := h1sub_ne _ (Finset.mem_Icc.mp hd_mem).1
          have hden : qc ^ (j : ℕ) * qc ^ ((i : ℕ) - (j : ℕ)) - qc ^ (j : ℕ) ≠ 0 := by
            have : qc ^ (j : ℕ) * qc ^ ((i : ℕ) - (j : ℕ)) - qc ^ (j : ℕ) =
                -(qc ^ (j : ℕ) * (1 - qc ^ ((i : ℕ) - (j : ℕ)))) := by ring
            rw [this]
            exact neg_ne_zero.mpr (mul_ne_zero hqj hd1)
          rw [mul_one_div, eq_div_iff hden]
          ring
    dsimp [G]
    rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_C]
    have hperm_ev : Polynomial.eval qc matMq.permanent =
        (matMq.map (Polynomial.evalRingHom qc)).permanent :=
      (permanent_map (Polynomial.evalRingHom qc) matMq).symm
    have hdet_ev : Polynomial.eval qc matEq.det =
        (matEq.map (Polynomial.evalRingHom qc)).det :=
      RingHom.map_det (Polynomial.evalRingHom qc) matEq
    rw [hperm_ev, hdet_ev, hMq_ev, hEq_ev, permanent_mul_row_scale, Matrix.det_mul_column,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hc_eq : diffF (m + 1) xq = c := diffF_const_step ih xq x₀ hxq_inj hx₀
    unfold diffF at hc_eq
    linear_combination (P0.eval qc) ^ N * hc_eq
  have hG_zero : G = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot G
    have hinf : (Set.Ici (2 : ℕ)).Infinite := Set.Ici_infinite 2
    have hinfC : ((fun q : ℕ => (q : ℂ)) '' Set.Ici (2 : ℕ)).Infinite :=
      hinf.image (Nat.cast_injective.injOn)
    refine hinfC.mono ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hG_eval_nat q hq
  have hP0_zero : P0.eval 0 = 1 := by
    dsimp [P0]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun d hd => ?_
    have hd1 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    simp [zero_pow hd1]
  have hQdiv_zero : ∀ d : ℕ, (Qdiv d).eval 0 = 1 := by
    intro d
    dsimp [Qdiv]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun r hr => ?_
    have hr1 : r ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_erase.mp hr).2).1; omega
    simp [zero_pow hr1]
  have hMq_zero : matMq.map (Polynomial.evalRingHom 0) = matT N := by
    ext i j
    simp only [Matrix.map_apply, matMq, matT, Matrix.of_apply, Polynomial.coe_evalRingHom]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (le_of_eq hij), hP0_zero]
    · rw [if_neg hij]
      by_cases hlt : i < j
      · rw [if_pos hlt, if_pos (le_of_lt hlt), Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, hQdiv_zero]
        have hd : (j : ℕ) - (i : ℕ) ≠ 0 := by have : (i : ℕ) < (j : ℕ) := hlt; omega
        rw [zero_pow hd]
        ring
      · rw [if_neg hlt]
        have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
        rw [if_neg (not_le.mpr hgt), Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, hQdiv_zero]
        have hd : (i : ℕ) - (j : ℕ) ≠ 0 := by have : (j : ℕ) < (i : ℕ) := hgt; omega
        rw [zero_pow hd]
        ring
  have hEq_zero_det : (matEq.map (Polynomial.evalRingHom 0)).det = 0 := by
    have htri : (matEq.map (Polynomial.evalRingHom 0)).IsUpperTriangular := by
      intro i j hij
      have hij' : j < i := hij
      simp only [Matrix.map_apply, matEq, Matrix.of_apply, Polynomial.coe_evalRingHom]
      rw [if_neg (ne_of_gt hij'), if_neg (not_lt.mpr (le_of_lt hij')),
        Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      have hd : (i : ℕ) - (j : ℕ) ≠ 0 := by have : (j : ℕ) < (i : ℕ) := hij'; omega
      rw [zero_pow hd, zero_mul, neg_zero]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin N)) ?_
    simp [matEq]
  have hG0 : Polynomial.eval (0 : ℂ) G = 0 := by rw [hG_zero, Polynomial.eval_zero]
  dsimp [G] at hG0
  rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_C] at hG0
  have hperm0 : Polynomial.eval (0 : ℂ) matMq.permanent =
      (matMq.map (Polynomial.evalRingHom 0)).permanent :=
    (permanent_map (Polynomial.evalRingHom 0) matMq).symm
  have hdet0 : Polynomial.eval (0 : ℂ) matEq.det =
      (matEq.map (Polynomial.evalRingHom 0)).det :=
    RingHom.map_det (Polynomial.evalRingHom 0) matEq
  rw [hperm0, hdet0, hMq_zero, permanent_matT_even m, hEq_zero_det, hP0_zero] at hG0
  linear_combination -hG0

lemma diffF_eq_zero (m : ℕ) :
    ∀ x : Fin (2 * m) → ℂ, Function.Injective x → diffF m x = 0 := by
  induction m with
  | zero =>
    intro x _
    unfold diffF
    have hM : (matM x).permanent = 1 := by
      simp [Matrix.permanent]
    have hEmpty : IsEmpty (Fin (2 * 0)) := ⟨fun i => (Nat.not_lt_zero i.val) i.isLt⟩
    have hD : (matD x).det = 1 := @Matrix.det_isEmpty (Fin (2 * 0)) _ _ _ _ hEmpty _
    simp [hM, hD]
  | succ m ih =>
    intro x hx
    exact diffF_succ_eq_zero ih x hx

theorem main_proof : ∀ (n : ℕ) (ζ : ℂ), 0 < n → Even n → IsPrimitiveRoot ζ n →
    Matrix.permanent (Matrix.of fun j k : Fin n =>
      if j = k then (1 : ℂ)
      else (1 + ζ ^ (j : ℕ) / ζ ^ (k : ℕ)) / (1 - ζ ^ (j : ℕ) / ζ ^ (k : ℕ)))
      = (((n - 1).doubleFactorial : ℕ) : ℂ) ^ 2 := by
  intro n ζ hn heven hζ
  rcases heven with ⟨k, hk⟩
  have hk_pos : 0 < k := by omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hn_eq : n = 2 * m + 2 := by omega
  subst hn_eq
  let x : Fin (2 * m + 2) → ℂ := fun j => ζ ^ (j : ℕ)
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hinj := hζ.injOn_pow
    exact Fin.ext (hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt)) hij)
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hmat :
      (Matrix.of fun j k : Fin (2 * m + 2) =>
        if j = k then (1 : ℂ)
        else (1 + ζ ^ (j : ℕ) / ζ ^ (k : ℕ)) / (1 - ζ ^ (j : ℕ) / ζ ^ (k : ℕ))) =
      (matM x).transpose := by
    ext j k
    simp only [Matrix.of_apply, Matrix.transpose_apply, matM, x]
    by_cases hjk : j = k
    · rw [if_pos hjk, if_pos hjk.symm]
    · rw [if_neg hjk, if_neg (Ne.symm hjk)]
      have hzk : ζ ^ (k : ℕ) ≠ 0 := pow_ne_zero _ hζ_ne
      have hsub : ζ ^ (k : ℕ) - ζ ^ (j : ℕ) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hjk (hx_inj h.symm))
      have h1sub : 1 - ζ ^ (j : ℕ) / ζ ^ (k : ℕ) ≠ 0 := by
        intro h
        have hmul := congrArg (fun u => u * ζ ^ (k : ℕ)) h
        simp only [sub_mul, one_mul, div_mul_cancel₀ _ hzk, zero_mul] at hmul
        exact hsub hmul
      field_simp [hzk, hsub, h1sub]
  rw [hmat, Matrix.permanent_transpose]
  have hdiff := diffF_eq_zero (m + 1) x hx_inj
  unfold diffF at hdiff
  have hperm : (matM x).permanent =
      ((-4 : ℂ) ^ (m + 1)) * (∏ j : Fin (2 * m + 2), ζ ^ (j : ℕ)) * (matD x).det :=
    sub_eq_zero.mp hdiff
  rw [hperm]
  simpa [show 2 * m + 2 - 1 = 2 * m + 1 by omega] using eval_roots_of_unity m hζ

end MO427232

theorem OMA.solution : type_of% @OMA.S_mo_427232.main :=
  MO427232.main_proof
