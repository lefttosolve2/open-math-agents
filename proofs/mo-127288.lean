import OMAStatements.S_mo_127288

namespace OMA.P_mo_127288

open OMA.S_mo_127288

universe u

/-! ### Section 1: Sign and inversion helpers -/

section SignHelpers

private lemma neg_one_pow_add_zsmul {M : Type*} [AddCommGroup M] (a b : ℕ) (x : M) :
    ((-1 : ℤ) ^ a) • (((-1 : ℤ) ^ b) • x) = ((-1 : ℤ) ^ (a + b)) • x := by
  rw [← mul_zsmul, ← pow_add]

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    ((-1 : ℤ) ^ a) = (-1 : ℤ) ^ b := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hb : Even b := Nat.even_iff.mpr (by omega)
    rcases hb with ⟨l, rfl⟩
    rw [show k + k = 2 * k by omega, show l + l = 2 * l by omega, pow_mul, pow_mul]
    norm_num
  · have hb : Odd b := Nat.odd_iff.mpr (by omega)
    rcases hb with ⟨l, rfl⟩
    rw [pow_add, pow_add, pow_mul, pow_mul]
    norm_num

private lemma neg_one_pow_add_neg_one_pow_eq_zero {a b : ℕ} (h : Odd (a + b)) :
    ((-1 : ℤ) ^ a) + (-1 : ℤ) ^ b = 0 := by
  rcases Nat.even_or_odd a with ha | ha
  · have hb : Odd b := by
      rcases ha with ⟨k, rfl⟩
      rcases h with ⟨m, hm⟩
      exact ⟨m - k, by omega⟩
    rw [ha.neg_one_pow, hb.neg_one_pow]; ring
  · have hb : Even b := by
      rcases ha with ⟨k, rfl⟩
      rcases h with ⟨m, hm⟩
      exact ⟨m - k, by omega⟩
    rw [ha.neg_one_pow, hb.neg_one_pow]; ring

end SignHelpers

section KoszulInvHelpers

private lemma koszulInv_empty_left {k : ℕ} (T : Finset (Fin k)) :
    koszulInv (∅ : Finset (Fin k)) T = 0 := by
  simp [koszulInv]

private lemma koszulInv_empty_right {k : ℕ} (S : Finset (Fin k)) :
    koszulInv S (∅ : Finset (Fin k)) = 0 := by
  simp [koszulInv]

private lemma koszulInv_union_left {k : ℕ} {S T U : Finset (Fin k)} (hST : Disjoint S T) :
    koszulInv (S ∪ T) U = koszulInv S U + koszulInv T U := by
  unfold koszulInv
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
  exact Finset.disjoint_left.mp hST hp1.1.1 hp2.1.1

private lemma koszulInv_union_right {k : ℕ} {S T U : Finset (Fin k)} (hTU : Disjoint T U) :
    koszulInv S (T ∪ U) = koszulInv S T + koszulInv S U := by
  unfold koszulInv
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
  exact Finset.disjoint_left.mp hTU hp1.1.2 hp2.1.2

private lemma koszulInv_singleton_left {k : ℕ} (i : Fin k) (T : Finset (Fin k)) :
    koszulInv {i} T = (T.filter (· < i)).card := by
  unfold koszulInv
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp
    rw [Finset.mem_filter]
    exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) h
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨(i, j), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    exact ⟨⟨rfl, hj.1⟩, hj.2⟩

private lemma koszulInv_singleton_right {k : ℕ} (S : Finset (Fin k)) (j : Fin k) :
    koszulInv S {j} = (S.filter (j < ·)).card := by
  unfold koszulInv
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp
    rw [Finset.mem_filter]
    exact ⟨hp.1.1, hp.1.2 ▸ hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext h (hp₁.1.2.trans hp₂.1.2.symm)
  · intro i hi
    rw [Finset.mem_filter] at hi
    refine ⟨(i, j), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    exact ⟨⟨hi.1, rfl⟩, hi.2⟩

private lemma koszulInv_insert_left {k : ℕ} {i : Fin k} {S T : Finset (Fin k)} (hi : i ∉ S) :
    koszulInv (insert i S) T = koszulInv S T + (T.filter (· < i)).card := by
  rw [← Finset.singleton_union, koszulInv_union_left (Finset.disjoint_singleton_left.mpr hi),
    koszulInv_singleton_left, add_comm]

private lemma koszulInv_insert_right {k : ℕ} {j : Fin k} {S T : Finset (Fin k)} (hj : j ∉ T) :
    koszulInv S (insert j T) = koszulInv S T + (S.filter (j < ·)).card := by
  rw [← Finset.singleton_union, koszulInv_union_right (Finset.disjoint_singleton_left.mpr hj),
    koszulInv_singleton_right, add_comm]

private lemma koszulInv_add_symm {k : ℕ} {S T : Finset (Fin k)} (hST : Disjoint S T) :
    koszulInv S T + koszulInv T S = S.card * T.card := by
  unfold koszulInv
  have hswap : ((T ×ˢ S).filter fun p => p.2 < p.1).card =
      ((S ×ˢ T).filter fun p => p.1 < p.2).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  rw [hswap, ← Finset.card_union_of_disjoint, ← Finset.card_product]
  · congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ⟨hi, hj⟩
      have hne : i ≠ j := fun heq => Finset.disjoint_left.mp hST hi (heq ▸ hj)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨⟨hi, hj⟩, h⟩
      · exact Or.inl ⟨⟨hi, hj⟩, h⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2

private lemma card_filter_lt_add_gt {k : ℕ} {S : Finset (Fin k)} {i : Fin k} (hi : i ∉ S) :
    (S.filter (· < i)).card + (S.filter (i < ·)).card = S.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext s
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hs
      have hne : s ≠ i := fun h => hi (h ▸ hs)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, h⟩
  · rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [Finset.mem_filter] at hs1 hs2
    exact lt_asymm hs1.2 hs2.2

private lemma card_filter_lt_union {k : ℕ} {S T : Finset (Fin k)} (hST : Disjoint S T) (i : Fin k) :
    ((S ∪ T).filter (· < i)).card = (S.filter (· < i)).card + (T.filter (· < i)).card := by
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hST

end KoszulInvHelpers

/-! ### Section 2: Bigraded Koszul DGA structure -/

section KoszulAlgebra

private lemma koszulMul_add_left {A : Type*} [CommRing A] {k : ℕ}
    (x y z : KoszulChain A k) :
    koszulMul (x + y) z = koszulMul x z + koszulMul y z := by
  ext U
  simp only [koszulMul, Pi.add_apply, add_mul, smul_add, Finset.sum_add_distrib]

private lemma koszulMul_add_right {A : Type*} [CommRing A] {k : ℕ}
    (x y z : KoszulChain A k) :
    koszulMul x (y + z) = koszulMul x y + koszulMul x z := by
  ext U
  simp only [koszulMul, Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib]

private lemma koszulMul_zero_left {A : Type*} [CommRing A] {k : ℕ}
    (y : KoszulChain A k) :
    koszulMul (0 : KoszulChain A k) y = 0 := by
  ext U; simp [koszulMul]

private lemma koszulMul_zero_right {A : Type*} [CommRing A] {k : ℕ}
    (x : KoszulChain A k) :
    koszulMul x (0 : KoszulChain A k) = 0 := by
  ext U; simp [koszulMul]

private def koszulOne (A : Type*) [CommRing A] (k : ℕ) : KoszulChain A k :=
  fun U => if U = ∅ then 1 else 0

private lemma koszulMul_one_left {A : Type*} [CommRing A] {k : ℕ}
    (x : KoszulChain A k) :
    koszulMul (koszulOne A k) x = x := by
  ext U
  unfold koszulMul koszulOne
  rw [Finset.sum_eq_single ∅]
  · simp [koszulInv_empty_left]
  · intro S _ hS; simp [hS]
  · intro h; exact absurd (Finset.empty_mem_powerset U) h

private lemma koszulMul_one_right {A : Type*} [CommRing A] {k : ℕ}
    (x : KoszulChain A k) :
    koszulMul x (koszulOne A k) = x := by
  ext U
  unfold koszulMul koszulOne
  rw [Finset.sum_eq_single U]
  · simp [koszulInv_empty_right]
  · intro S hS hne
    have hne' : U \ S ≠ ∅ := by
      intro h
      rw [Finset.sdiff_eq_empty_iff_subset] at h
      exact hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hS) h)
    simp [hne']
  · intro h; exact absurd (Finset.mem_powerset_self U) h

private lemma koszulMul_assoc {A : Type*} [CommRing A] {k : ℕ}
    (x y z : KoszulChain A k) :
    koszulMul (koszulMul x y) z = koszulMul x (koszulMul y z) := by
  ext U
  unfold koszulMul
  have lhs_eq :
      ∑ V ∈ U.powerset, ((-1 : ℤ) ^ koszulInv V (U \ V)) •
        ((∑ S ∈ V.powerset, ((-1 : ℤ) ^ koszulInv S (V \ S)) • (x S * y (V \ S))) * z (U \ V)) =
      ∑ p ∈ ((U.powerset ×ˢ U.powerset).filter fun p => p.1 ⊆ p.2),
        ((-1 : ℤ) ^ (koszulInv p.1 (p.2 \ p.1) + koszulInv p.2 (U \ p.2))) •
          (x p.1 * y (p.2 \ p.1) * z (U \ p.2)) := by
    simp_rw [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, neg_one_pow_add_zsmul]
    rw [Finset.sum_sigma']
    apply Finset.sum_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      exact ⟨⟨hp.2.trans hp.1, hp.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
      have h1 : a₁ = a₂ := congrArg Prod.snd h
      have h2 : b₁ = b₂ := congrArg Prod.fst h
      subst h1; exact Sigma.ext rfl (heq_of_eq h2)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨hq.1.2, hq.2⟩
    · intro p _; rw [add_comm]
  have rhs_eq :
      ∑ S ∈ U.powerset, ((-1 : ℤ) ^ koszulInv S (U \ S)) •
        (x S * ∑ T ∈ (U \ S).powerset,
          ((-1 : ℤ) ^ koszulInv T ((U \ S) \ T)) • (y T * z ((U \ S) \ T))) =
      ∑ p ∈ ((U.powerset ×ˢ U.powerset).filter fun p => p.1 ⊆ p.2),
        ((-1 : ℤ) ^ (koszulInv p.1 (U \ p.1) + koszulInv (p.2 \ p.1) (U \ p.2))) •
          (x p.1 * y (p.2 \ p.1) * z (U \ p.2)) := by
    simp_rw [Finset.mul_sum, Finset.smul_sum, mul_smul_comm, neg_one_pow_add_zsmul, mul_assoc]
    rw [Finset.sum_sigma']
    apply Finset.sum_bij (fun p _ => (p.1, p.1 ∪ p.2))
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      exact ⟨⟨hp.1, Finset.union_subset hp.1 (hp.2.trans Finset.sdiff_subset)⟩,
        Finset.subset_union_left⟩
    · intro p₁ hp₁ p₂ hp₂ h
      rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
      have h1 : a₁ = a₂ := congrArg Prod.fst h
      have h2 : a₁ ∪ b₁ = a₂ ∪ b₂ := congrArg Prod.snd h
      have hd1 : Disjoint a₁ b₁ :=
        Finset.disjoint_of_subset_right hp₁.2 Finset.disjoint_sdiff
      have hd2 : Disjoint a₂ b₂ :=
        Finset.disjoint_of_subset_right hp₂.2 Finset.disjoint_sdiff
      subst h1
      have h2' : b₁ = b₂ := by
        have := congrArg (· \ a₁) h2
        rw [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] at this
        exact this
      exact Sigma.ext rfl (heq_of_eq h2')
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hq
      refine ⟨⟨q.1, q.2 \ q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powerset]
        exact ⟨hq.1.1, Finset.sdiff_subset_sdiff hq.1.2 (Finset.Subset.refl _)⟩
      · ext <;> simp [Finset.union_sdiff_of_subset hq.2]
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      have hd : Disjoint p.1 p.2 :=
        Finset.disjoint_of_subset_right hp.2 Finset.disjoint_sdiff
      have hs2 : U \ (p.1 ∪ p.2) = (U \ p.1) \ p.2 := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      rw [Finset.union_sdiff_cancel_left hd, hs2]
  rw [lhs_eq, rhs_eq]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
  have h1 : p.1 ∪ (p.2 \ p.1) = p.2 := Finset.union_sdiff_of_subset hp.2
  have hd1 : Disjoint p.1 (p.2 \ p.1) := Finset.disjoint_sdiff
  have h2 : (p.2 \ p.1) ∪ (U \ p.2) = U \ p.1 := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨hp.1.2 h1, h2⟩
      · exact ⟨h1, fun hi => h2 (hp.2 hi)⟩
    · intro ⟨hU, hn1⟩
      by_cases h2 : i ∈ p.2
      · exact Or.inl ⟨h2, hn1⟩
      · exact Or.inr ⟨hU, h2⟩
  have hd2 : Disjoint (p.2 \ p.1) (U \ p.2) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_sdiff.mp hi1).1
  have hinv : koszulInv p.1 (p.2 \ p.1) + koszulInv p.2 (U \ p.2) =
      koszulInv p.1 (U \ p.1) + koszulInv (p.2 \ p.1) (U \ p.2) := by
    have ha : koszulInv p.2 (U \ p.2) =
        koszulInv p.1 (U \ p.2) + koszulInv (p.2 \ p.1) (U \ p.2) := by
      calc koszulInv p.2 (U \ p.2) = koszulInv (p.1 ∪ (p.2 \ p.1)) (U \ p.2) := by rw [h1]
        _ = koszulInv p.1 (U \ p.2) + koszulInv (p.2 \ p.1) (U \ p.2) := koszulInv_union_left hd1
    have hb : koszulInv p.1 (U \ p.1) =
        koszulInv p.1 (p.2 \ p.1) + koszulInv p.1 (U \ p.2) := by
      calc koszulInv p.1 (U \ p.1) = koszulInv p.1 ((p.2 \ p.1) ∪ (U \ p.2)) := by rw [h2]
        _ = koszulInv p.1 (p.2 \ p.1) + koszulInv p.1 (U \ p.2) := koszulInv_union_right hd2
    omega
  rw [hinv]

private structure KoszulRing (A : Type*) (k : ℕ) where
  val : KoszulChain A k

private instance koszulRingInst (A : Type*) [CommRing A] (k : ℕ) : Ring (KoszulRing A k) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg KoszulRing.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg KoszulRing.mk (zero_add x.val)
  add_zero x := congrArg KoszulRing.mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg KoszulRing.mk (AddMonoid.nsmul_zero x.val)
  nsmul_succ n x := congrArg KoszulRing.mk (AddMonoid.nsmul_succ n x.val)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val + -y.val⟩
  sub_eq_add_neg _ _ := rfl
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg KoszulRing.mk (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := congrArg KoszulRing.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg KoszulRing.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg KoszulRing.mk (neg_add_cancel x.val)
  add_comm x y := congrArg KoszulRing.mk (add_comm x.val y.val)
  mul x y := ⟨koszulMul x.val y.val⟩
  left_distrib x y z := congrArg KoszulRing.mk (koszulMul_add_right x.val y.val z.val)
  right_distrib x y z := congrArg KoszulRing.mk (koszulMul_add_left x.val y.val z.val)
  zero_mul x := congrArg KoszulRing.mk (koszulMul_zero_left x.val)
  mul_zero x := congrArg KoszulRing.mk (koszulMul_zero_right x.val)
  mul_assoc x y z := congrArg KoszulRing.mk (koszulMul_assoc x.val y.val z.val)
  one := ⟨koszulOne A k⟩
  one_mul x := congrArg KoszulRing.mk (koszulMul_one_left x.val)
  mul_one x := congrArg KoszulRing.mk (koszulMul_one_right x.val)

private lemma koszulMul_comm_graded {A : Type*} [CommRing A] {k : ℕ}
    {p₁ p₂ : ℕ} {x y : KoszulChain A k}
    (hx : ∀ S, S.card ≠ p₁ → x S = 0)
    (hy : ∀ T, T.card ≠ p₂ → y T = 0) :
    koszulMul x y = ((-1 : ℤ) ^ (p₁ * p₂)) • koszulMul y x := by
  ext U
  simp only [koszulMul, Pi.smul_apply, Finset.smul_sum]
  apply Finset.sum_bij (fun S _ => U \ S)
  · intro S _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro S₁ hS₁ S₂ hS₂ h
    rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₁), h,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₂)]
  · intro T hT
    exact ⟨U \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩
  · intro S hS
    have hUS : U \ (U \ S) = S := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    rw [hUS, mul_comm (y (U \ S)) (x S), neg_one_pow_add_zsmul]
    by_cases h1 : S.card = p₁
    · by_cases h2 : (U \ S).card = p₂
      · congr 1
        apply neg_one_pow_eq_of_mod_two
        have hsymm := koszulInv_add_symm (S := S) (T := U \ S) Finset.disjoint_sdiff
        rw [h1, h2] at hsymm; omega
      · rw [hy (U \ S) h2, mul_zero, smul_zero, smul_zero]
    · rw [hx S h1, zero_mul, smul_zero, smul_zero]

private lemma koszulMul_self_odd {A : Type*} [CommRing A] {k : ℕ}
    {p : ℕ} (hp : Odd p) {x : KoszulChain A k}
    (hx : ∀ S, S.card ≠ p → x S = 0) :
    koszulMul x x = 0 := by
  ext U
  simp only [koszulMul, Pi.zero_apply]
  by_cases hU : U.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hU
    rw [← Finset.sum_filter_add_sum_filter_not U.powerset (fun S => i₀ ∈ S)]
    have hbij :
        ∑ S ∈ U.powerset.filter (fun S => i₀ ∉ S),
          ((-1 : ℤ) ^ koszulInv S (U \ S)) • (x S * x (U \ S)) =
        ∑ S ∈ U.powerset.filter (fun S => i₀ ∈ S),
          ((-1 : ℤ) ^ koszulInv (U \ S) S) • (x S * x (U \ S)) := by
      apply Finset.sum_bij (fun S _ => U \ S)
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        exact ⟨Finset.sdiff_subset, Finset.mem_sdiff.mpr ⟨hi₀, hS.2⟩⟩
      · intro S₁ hS₁ S₂ hS₂ h
        rw [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
        rw [← Finset.sdiff_sdiff_eq_self hS₁.1, h, Finset.sdiff_sdiff_eq_self hS₂.1]
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        refine ⟨U \ T, ?_, Finset.sdiff_sdiff_eq_self hT.1⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp h).2 hT.2⟩
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.sdiff_sdiff_eq_self hS.1, mul_comm (x S) (x (U \ S))]
    rw [hbij, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro S _
    rw [← add_zsmul]
    by_cases h1 : S.card = p
    · by_cases h2 : (U \ S).card = p
      · have hsymm : koszulInv S (U \ S) + koszulInv (U \ S) S = p * p := by
          rw [koszulInv_add_symm Finset.disjoint_sdiff, h1, h2]
        rw [neg_one_pow_add_neg_one_pow_eq_zero (hsymm ▸ hp.mul hp), zero_zsmul]
      · rw [hx (U \ S) h2, mul_zero, smul_zero]
    · rw [hx S h1, zero_mul, smul_zero]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU]
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty]
    have hp0 : (∅ : Finset (Fin k)).card ≠ p := by rcases hp with ⟨m, rfl⟩; simp
    rw [hx ∅ hp0, zero_mul, smul_zero]

private lemma koszulDiff_add {A : Type*} [CommRing A] {k : ℕ}
    (a : Fin k → A) (x y : KoszulChain A k) :
    koszulDiff a (x + y) = koszulDiff a x + koszulDiff a y := by
  ext T
  simp only [koszulDiff, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [mul_add, smul_add]

private lemma koszulDiff_koszulDiff {A : Type*} [CommRing A] {k : ℕ}
    (a : Fin k → A) (x : KoszulChain A k) :
    koszulDiff a (koszulDiff a x) = 0 := by
  ext T
  simp only [koszulDiff, Pi.zero_apply]
  have h1 :
      ∑ i : Fin k, (if i ∈ T then 0 else
        ((-1 : ℤ) ^ (T.filter (· < i)).card) •
          (a i * ∑ j : Fin k, if j ∈ insert i T then 0 else
            ((-1 : ℤ) ^ ((insert i T).filter (· < j)).card) •
              (a j * x (insert j (insert i T))))) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter
          (fun p => p.1 ∉ T ∧ p.2 ∉ T ∧ p.1 ≠ p.2),
        ((-1 : ℤ) ^ ((T.filter (· < p.1)).card + ((insert p.1 T).filter (· < p.2)).card)) •
          (a p.1 * a p.2 * x (insert p.2 (insert p.1 T))) := by
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ T
    · simp [hi]
    · simp only [hi, ↓reduceIte, Finset.mul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ T
      · simp [hj, Finset.mem_insert_of_mem hj]
      · by_cases hij : i = j
        · subst hij; simp
        · have hj' : j ∉ insert i T := by simp [Ne.symm hij, hj]
          rw [if_neg hj', mul_smul_comm, neg_one_pow_add_zsmul, mul_assoc]
          simp [hj, hij]
  rw [h1]
  set P := (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter
    (fun p => p.1 ∉ T ∧ p.2 ∉ T ∧ p.1 ≠ p.2)
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p.1 < p.2)]
  have hswap :
      ∑ p ∈ P.filter (fun p => ¬ p.1 < p.2),
        ((-1 : ℤ) ^ ((T.filter (· < p.1)).card + ((insert p.1 T).filter (· < p.2)).card)) •
          (a p.1 * a p.2 * x (insert p.2 (insert p.1 T))) =
      ∑ p ∈ P.filter (fun p => p.1 < p.2),
        ((-1 : ℤ) ^ ((T.filter (· < p.2)).card + ((insert p.2 T).filter (· < p.1)).card)) •
          (a p.1 * a p.2 * x (insert p.2 (insert p.1 T))) := by
    apply Finset.sum_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, lt_of_le_of_ne (not_lt.mp hp.2) (Ne.symm hp.1.2.2)⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨⟨hq.1.2.1, hq.1.1, Ne.symm hq.1.2.2⟩, not_lt.mpr (le_of_lt hq.2)⟩
    · intro p _
      rw [mul_comm (a p.1) (a p.2), Finset.insert_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro p hp
  simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_univ, true_and] at hp
  rw [← add_zsmul]
  have hc1 : ((insert p.1 T).filter (· < p.2)).card = (T.filter (· < p.2)).card + 1 := by
    rw [Finset.filter_insert, if_pos hp.2, Finset.card_insert_of_notMem]
    simp [hp.1.1]
  have hc2 : ((insert p.2 T).filter (· < p.1)).card = (T.filter (· < p.1)).card := by
    rw [Finset.filter_insert, if_neg (not_lt.mpr (le_of_lt hp.2))]
  rw [hc1, hc2]
  have hodd : Odd (((T.filter (· < p.1)).card + ((T.filter (· < p.2)).card + 1)) +
      ((T.filter (· < p.2)).card + (T.filter (· < p.1)).card)) :=
    ⟨(T.filter (· < p.1)).card + (T.filter (· < p.2)).card, by omega⟩
  rw [neg_one_pow_add_neg_one_pow_eq_zero hodd, zero_zsmul]

private lemma koszulDiff_koszulMul {A : Type*} [CommRing A] {k : ℕ}
    (a : Fin k → A) {p : ℕ} {x y : KoszulChain A k}
    (hx : ∀ S, S.card ≠ p → x S = 0) :
    koszulDiff a (koszulMul x y) =
      koszulMul (koszulDiff a x) y + ((-1 : ℤ) ^ p) • koszulMul x (koszulDiff a y) := by
  ext T
  simp only [koszulDiff, koszulMul, Pi.add_apply, Pi.smul_apply]
  have hsplit : ∀ i : Fin k, i ∉ T →
      ((-1 : ℤ) ^ (T.filter (· < i)).card) •
        (a i * ∑ S ∈ (insert i T).powerset,
          ((-1 : ℤ) ^ koszulInv S ((insert i T) \ S)) • (x S * y ((insert i T) \ S))) =
      (∑ S ∈ T.powerset,
        ((-1 : ℤ) ^ ((T.filter (· < i)).card + koszulInv (insert i S) (T \ S))) •
          (a i * x (insert i S) * y (T \ S))) +
      (∑ S ∈ T.powerset,
        ((-1 : ℤ) ^ ((T.filter (· < i)).card + koszulInv S (insert i (T \ S)))) •
          (x S * (a i * y (insert i (T \ S))))) := by
    intro i hi
    rw [← Finset.sum_filter_add_sum_filter_not (insert i T).powerset (fun S => i ∈ S),
      mul_add, smul_add]
    congr 1
    · rw [Finset.mul_sum, Finset.smul_sum]
      apply Finset.sum_bij (fun S _ => S.erase i)
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.mem_powerset]
        intro j hj
        exact (Finset.mem_insert.mp (hS.1 (Finset.mem_of_mem_erase hj))).resolve_left
          (Finset.ne_of_mem_erase hj)
      · intro S₁ hS₁ S₂ hS₂ h
        rw [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, h, Finset.insert_erase hS₂.2]
      · intro S hS
        rw [Finset.mem_powerset] at hS
        refine ⟨insert i S, ?_, Finset.erase_insert (fun h => hi (hS h))⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset_insert i hS, Finset.mem_insert_self i S⟩
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        have hsdiff : insert i T \ S = T \ S.erase i := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | hjT, hjS⟩
            · exact absurd hS.2 hjS
            · exact ⟨hjT, fun h => hjS h.2⟩
          · rintro ⟨hjT, hj⟩
            refine ⟨Or.inr hjT, fun hjS => ?_⟩
            by_cases hji : j = i
            · subst hji; exact hi hjT
            · exact hj ⟨hji, hjS⟩
        rw [Finset.insert_erase hS.2, hsdiff, mul_smul_comm, neg_one_pow_add_zsmul, mul_assoc]
    · rw [Finset.mul_sum, Finset.smul_sum]
      apply Finset.sum_bij (fun S _ => S)
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.mem_powerset]
        intro j hj
        exact (Finset.mem_insert.mp (hS.1 hj)).resolve_left (fun h => hS.2 (h ▸ hj))
      · intro _ _ _ _ h; exact h
      · intro S hS
        rw [Finset.mem_powerset] at hS
        refine ⟨S, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hS.trans (Finset.subset_insert i T), fun h => hi (hS h)⟩
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        have hsdiff : insert i T \ S = insert i (T \ S) := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hjT, hjS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hjT, hjS⟩
          · rintro (rfl | ⟨hjT, hjS⟩)
            · exact ⟨Or.inl rfl, hS.2⟩
            · exact ⟨Or.inr hjT, hjS⟩
        rw [hsdiff, mul_smul_comm, neg_one_pow_add_zsmul]
        congr 1; ring
  have hlhs :
      ∑ i : Fin k, (if i ∈ T then 0 else
        ((-1 : ℤ) ^ (T.filter (· < i)).card) •
          (a i * ∑ S ∈ (insert i T).powerset,
            ((-1 : ℤ) ^ koszulInv S ((insert i T) \ S)) • (x S * y ((insert i T) \ S)))) =
      (∑ i : Fin k, if i ∈ T then 0 else ∑ S ∈ T.powerset,
        ((-1 : ℤ) ^ ((T.filter (· < i)).card + koszulInv (insert i S) (T \ S))) •
          (a i * x (insert i S) * y (T \ S))) +
      (∑ i : Fin k, if i ∈ T then 0 else ∑ S ∈ T.powerset,
        ((-1 : ℤ) ^ ((T.filter (· < i)).card + koszulInv S (insert i (T \ S)))) •
          (x S * (a i * y (insert i (T \ S))))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ T
    · simp [hi]
    · simp only [hi, ↓reduceIte]; exact hsplit i hi
  -- Rewrite the two RHS sums by commuting sums over S and i, and splitting i ∉ T vs i ∈ T
  have hrhs1 :
      ∑ S ∈ T.powerset, ((-1 : ℤ) ^ koszulInv S (T \ S)) •
        ((∑ i : Fin k, if i ∈ S then 0 else
          ((-1 : ℤ) ^ (S.filter (· < i)).card) • (a i * x (insert i S))) * y (T \ S)) =
      (∑ i : Fin k, if i ∈ T then 0 else ∑ S ∈ T.powerset,
        ((-1 : ℤ) ^ ((T.filter (· < i)).card + koszulInv (insert i S) (T \ S))) •
          (a i * x (insert i S) * y (T \ S))) +
      (∑ i ∈ T, ∑ S ∈ T.powerset.filter (fun S => i ∉ S),
        ((-1 : ℤ) ^ (koszulInv S (T \ S) + (S.filter (· < i)).card)) •
          (a i * x (insert i S) * y (T \ S))) := by
    simp_rw [Finset.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) (fun i => i ∉ T)]
    congr 1
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ T
      · simp [hi]
      · simp only [hi, not_false_eq_true, ↓reduceIte]
        apply Finset.sum_congr rfl
        intro S hS
        have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.mp hS h)
        simp only [hiS, ↓reduceIte, smul_mul_assoc, neg_one_pow_add_zsmul]
        congr 1
        apply neg_one_pow_eq_of_mod_two
        have hT : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS)
        have hf : (T.filter (· < i)).card = (S.filter (· < i)).card + ((T \ S).filter (· < i)).card := by
          conv_lhs => rw [← hT]
          exact card_filter_lt_union Finset.disjoint_sdiff i
        rw [koszulInv_insert_left hiS, hf]
        omega
    · have hfilt : (Finset.univ : Finset (Fin k)).filter (fun i => ¬ i ∉ T) = T := by
        ext i; simp
      rw [hfilt]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hiS : i ∈ S
      · simp [hiS]
      · simp only [hiS, ↓reduceIte, smul_mul_assoc, neg_one_pow_add_zsmul, not_false_eq_true]
  have hrhs2 :
      ((-1 : ℤ) ^ p) • ∑ S ∈ T.powerset, ((-1 : ℤ) ^ koszulInv S (T \ S)) •
        (x S * ∑ i : Fin k, if i ∈ T \ S then 0 else
          ((-1 : ℤ) ^ ((T \ S).filter (· < i)).card) • (a i * y (insert i (T \ S)))) =
      (∑ i : Fin k, if i ∈ T then 0 else ∑ S ∈ T.powerset,
        ((-1 : ℤ) ^ ((T.filter (· < i)).card + koszulInv S (insert i (T \ S)))) •
          (x S * (a i * y (insert i (T \ S))))) +
      (∑ i ∈ T, ∑ S ∈ T.powerset.filter (fun S => i ∉ S),
        ((-1 : ℤ) ^ (p + koszulInv (insert i S) ((T \ S).erase i) +
          (((T \ S).erase i).filter (· < i)).card)) •
          (a i * x (insert i S) * y (T \ S))) := by
    simp_rw [Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) (fun i => i ∉ T)]
    congr 1
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ T
      · simp [hi]
      · simp only [hi, not_false_eq_true, ↓reduceIte]
        apply Finset.sum_congr rfl
        intro S hS
        have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.mp hS h)
        have hiTS : i ∉ T \ S := fun h => hi (Finset.mem_sdiff.mp h).1
        simp only [hiTS, ↓reduceIte, mul_smul_comm, neg_one_pow_add_zsmul]
        by_cases hcard : S.card = p
        · congr 1
          apply neg_one_pow_eq_of_mod_two
          have hT : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS)
          have hf : (T.filter (· < i)).card = (S.filter (· < i)).card + ((T \ S).filter (· < i)).card := by
            conv_lhs => rw [← hT]
            exact card_filter_lt_union Finset.disjoint_sdiff i
          have hltgt : (S.filter (· < i)).card + (S.filter (i < ·)).card = p := by
            rw [card_filter_lt_add_gt hiS, hcard]
          rw [koszulInv_insert_right hiTS, hf]
          omega
        · rw [hx S hcard, zero_mul, smul_zero, smul_zero]
    · have hfilt : (Finset.univ : Finset (Fin k)).filter (fun i => ¬ i ∉ T) = T := by
        ext i; simp
      rw [hfilt]
      apply Finset.sum_congr rfl
      intro i hiT
      have hfiltS :
          ∑ S ∈ T.powerset, ((-1 : ℤ) ^ p) • (((-1 : ℤ) ^ koszulInv S (T \ S)) •
            (x S * if i ∈ T \ S then 0 else
              ((-1 : ℤ) ^ ((T \ S).filter (· < i)).card) • (a i * y (insert i (T \ S))))) =
          ∑ S ∈ T.powerset.filter (fun S => i ∈ S),
            ((-1 : ℤ) ^ (p + koszulInv S (T \ S) + ((T \ S).filter (· < i)).card)) •
              (a i * x S * y (insert i (T \ S))) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro S hS
        by_cases hiS : i ∈ S
        · have hiTS : i ∉ T \ S := fun h => (Finset.mem_sdiff.mp h).2 hiS
          simp only [hiS, hiTS, ↓reduceIte, mul_smul_comm, neg_one_pow_add_zsmul]
          rw [add_assoc]
          congr 1; ring
        · have hiTS : i ∈ T \ S := Finset.mem_sdiff.mpr ⟨hiT, hiS⟩
          simp [hiS, hiTS]
      rw [hfiltS]
      apply Finset.sum_bij (fun S _ => S.erase i)
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        exact ⟨(Finset.erase_subset i S).trans hS.1, Finset.notMem_erase i S⟩
      · intro S₁ hS₁ S₂ hS₂ h
        rw [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, h, Finset.insert_erase hS₂.2]
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        refine ⟨insert i S, ?_, Finset.erase_insert hS.2⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset_iff.mpr ⟨hiT, hS.1⟩, Finset.mem_insert_self i S⟩
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        have hsdiff : T \ S = (T \ S.erase i).erase i := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro ⟨hjT, hjS⟩
            exact ⟨fun h => hjS (h ▸ hS.2), hjT, fun h => hjS h.2⟩
          · rintro ⟨hji, hjT, hj⟩
            exact ⟨hjT, fun hjS => hj ⟨hji, hjS⟩⟩
        have hins_sdiff : insert i (T \ S) = T \ S.erase i := by
          rw [hsdiff, Finset.insert_erase]
          exact Finset.mem_sdiff.mpr ⟨hiT, Finset.notMem_erase i S⟩
        rw [Finset.insert_erase hS.2, hins_sdiff, hsdiff]
  rw [hlhs, hrhs1, hrhs2]
  -- Cancel the i ∈ T boundary terms
  have hcancel :
      (∑ i ∈ T, ∑ S ∈ T.powerset.filter (fun S => i ∉ S),
        ((-1 : ℤ) ^ (koszulInv S (T \ S) + (S.filter (· < i)).card)) •
          (a i * x (insert i S) * y (T \ S))) +
      (∑ i ∈ T, ∑ S ∈ T.powerset.filter (fun S => i ∉ S),
        ((-1 : ℤ) ^ (p + koszulInv (insert i S) ((T \ S).erase i) +
          (((T \ S).erase i).filter (· < i)).card)) •
          (a i * x (insert i S) * y (T \ S))) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i hiT
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [← add_zsmul]
    by_cases hcard : (insert i S).card = p
    · have hScard : S.card + 1 = p := by
        rwa [Finset.card_insert_of_notMem hS.2] at hcard
      have hiTS : i ∈ T \ S := Finset.mem_sdiff.mpr ⟨hiT, hS.2⟩
      have hinv1 : koszulInv S (T \ S) =
          koszulInv S ((T \ S).erase i) + (S.filter (i < ·)).card := by
        conv_lhs => rw [← Finset.insert_erase hiTS]
        exact koszulInv_insert_right (Finset.notMem_erase i (T \ S))
      have hinv2 : koszulInv (insert i S) ((T \ S).erase i) =
          koszulInv S ((T \ S).erase i) + (((T \ S).erase i).filter (· < i)).card :=
        koszulInv_insert_left hS.2
      have hltgt := card_filter_lt_add_gt hS.2
      have hodd : Odd ((koszulInv S (T \ S) + (S.filter (· < i)).card) +
          (p + koszulInv (insert i S) ((T \ S).erase i) +
            (((T \ S).erase i).filter (· < i)).card)) := by
        rw [hinv1, hinv2]
        refine ⟨koszulInv S ((T \ S).erase i) + (((T \ S).erase i).filter (· < i)).card +
          S.card, ?_⟩
        omega
      rw [neg_one_pow_add_neg_one_pow_eq_zero hodd, zero_zsmul]
    · rw [hx (insert i S) hcard, mul_zero, zero_mul, smul_zero]
  set A1 := ∑ i : Fin k, if i ∈ T then 0 else ∑ S ∈ T.powerset,
    ((-1 : ℤ) ^ ((T.filter (· < i)).card + koszulInv (insert i S) (T \ S))) •
      (a i * x (insert i S) * y (T \ S))
  set A2 := ∑ i : Fin k, if i ∈ T then 0 else ∑ S ∈ T.powerset,
    ((-1 : ℤ) ^ ((T.filter (· < i)).card + koszulInv S (insert i (T \ S)))) •
      (x S * (a i * y (insert i (T \ S))))
  set B1 := ∑ i ∈ T, ∑ S ∈ T.powerset.filter (fun S => i ∉ S),
    ((-1 : ℤ) ^ (koszulInv S (T \ S) + (S.filter (· < i)).card)) •
      (a i * x (insert i S) * y (T \ S))
  set B2 := ∑ i ∈ T, ∑ S ∈ T.powerset.filter (fun S => i ∉ S),
    ((-1 : ℤ) ^ (p + koszulInv (insert i S) ((T \ S).erase i) +
      (((T \ S).erase i).filter (· < i)).card)) •
      (a i * x (insert i S) * y (T \ S))
  calc A1 + A2 = A1 + A2 + (B1 + B2) := by rw [hcancel, add_zero]
    _ = (A1 + B1) + (A2 + B2) := by abel

/-! ### Section 3: Grading projections on the Koszul complex -/

private lemma graded_proj_mem {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    (m : ℤ) (r : A) : GradedRing.proj 𝒜 m r ∈ 𝒜 m := by
  rw [GradedRing.proj_apply]
  exact (DirectSum.decompose 𝒜 r m).2

private lemma graded_proj_of_mem {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    {m m' : ℤ} {r : A} (hr : r ∈ 𝒜 m) :
    GradedRing.proj 𝒜 m' r = if m' = m then r else 0 := by
  rw [GradedRing.proj_apply]
  by_cases h : m' = m
  · subst h
    simp [DirectSum.decompose_of_mem_same 𝒜 hr]
  · simp [h, DirectSum.decompose_of_mem_ne 𝒜 hr (Ne.symm h)]

private lemma graded_proj_mul_left_mem {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A)
    [GradedRing 𝒜] {i : ℤ} {a : A} (ha : a ∈ 𝒜 i) (m : ℤ) (b : A) :
    GradedRing.proj 𝒜 m (a * b) = a * GradedRing.proj 𝒜 (m - i) b := by
  have hm : m = i + (m - i) := by omega
  conv_lhs => rw [hm]
  rw [GradedRing.proj_apply, GradedRing.proj_apply]
  exact DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 ha

private lemma graded_sum_proj {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    (r : A) : ∃ s : Finset ℤ, r = ∑ m ∈ s, GradedRing.proj 𝒜 m r := by
  classical
  refine ⟨(DirectSum.decompose 𝒜 r).support, ?_⟩
  have h := DirectSum.sum_support_decompose 𝒜 r
  conv_lhs => rw [← h]
  apply Finset.sum_congr rfl
  intro m _
  rw [GradedRing.proj_apply]

private def koszulProj {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    {k : ℕ} (deg : Fin k → ℤ) (m : ℤ) (p : ℕ) :
    KoszulChain A k →+ KoszulChain A k where
  toFun x S := if S.card = p then GradedRing.proj 𝒜 (m - ∑ i ∈ S, deg i) (x S) else 0
  map_zero' := by ext S; simp
  map_add' x y := by
    ext S
    simp only [Pi.add_apply]
    split_ifs <;> simp

private lemma koszulProj_apply {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    {k : ℕ} (deg : Fin k → ℤ) (m : ℤ) (p : ℕ) (x : KoszulChain A k) (S : Finset (Fin k)) :
    koszulProj 𝒜 deg m p x S =
      if S.card = p then GradedRing.proj 𝒜 (m - ∑ i ∈ S, deg i) (x S) else 0 := rfl

private lemma koszulProj_homog {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    {k : ℕ} (deg : Fin k → ℤ) (m : ℤ) (p : ℕ) (x : KoszulChain A k) :
    IsKoszulHomog 𝒜 deg m p (koszulProj 𝒜 deg m p x) := by
  intro S
  constructor
  · intro hne; simp [koszulProj, hne]
  · rw [koszulProj_apply]
    split_ifs
    · exact graded_proj_mem 𝒜 _ _
    · exact (𝒜 _).zero_mem

private lemma koszulProj_of_homog {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    {k : ℕ} (deg : Fin k → ℤ) {m m' : ℤ} {p p' : ℕ} {x : KoszulChain A k}
    (hx : IsKoszulHomog 𝒜 deg m p x) :
    koszulProj 𝒜 deg m' p' x = if m' = m ∧ p' = p then x else 0 := by
  ext S
  rw [koszulProj_apply]
  by_cases hmp : m' = m ∧ p' = p
  · rcases hmp with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    by_cases hcard : S.card = p'
    · rw [if_pos hcard, graded_proj_of_mem 𝒜 (hx S).2, if_pos rfl]
    · rw [if_neg hcard, (hx S).1 hcard]
  · rw [if_neg hmp, Pi.zero_apply]
    split_ifs with hcard
    · by_cases hp : p' = p
      · subst hp
        have hm : m' ≠ m := fun h => hmp ⟨h, rfl⟩
        rw [graded_proj_of_mem 𝒜 (hx S).2, if_neg (by omega)]
      · rw [(hx S).1 (by omega), map_zero]
    · rfl

private lemma koszulSum_proj {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    {k : ℕ} (deg : Fin k → ℤ) (x : KoszulChain A k) :
    ∃ s : Finset (ℤ × ℕ), x = ∑ mp ∈ s, koszulProj 𝒜 deg mp.1 mp.2 x := by
  classical
  have hS : ∀ S : Finset (Fin k), ∃ t : Finset ℤ, x S = ∑ n ∈ t, GradedRing.proj 𝒜 n (x S) :=
    fun S => graded_sum_proj 𝒜 (x S)
  choose t ht using hS
  let s : Finset (ℤ × ℕ) :=
    (Finset.univ : Finset (Finset (Fin k))).biUnion fun S =>
      (t S).image fun n => (n + ∑ i ∈ S, deg i, S.card)
  refine ⟨s, ?_⟩
  ext S
  rw [Finset.sum_apply, ht S]
  have hsub : ∀ n ∈ t S, (n + ∑ i ∈ S, deg i, S.card) ∈ s := by
    intro n hn
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ S, Finset.mem_image.mpr ⟨n, hn, rfl⟩⟩
  have hzero : ∀ mp ∈ s, mp ∉ (t S).image (fun n => (n + ∑ i ∈ S, deg i, S.card)) →
      koszulProj 𝒜 deg mp.1 mp.2 x S = 0 := by
    intro mp _ hnot
    rw [koszulProj_apply]
    split_ifs with hcard
    · rw [ht S, map_sum]
      apply Finset.sum_eq_zero
      intro n hn
      rw [graded_proj_of_mem 𝒜 (graded_proj_mem 𝒜 n (x S)), if_neg]
      intro heq
      apply hnot
      refine Finset.mem_image.mpr ⟨n, hn, ?_⟩
      ext
      · dsimp; omega
      · exact hcard
    · rfl
  rw [← Finset.sum_subset (by intro mp hmp; rcases Finset.mem_image.mp hmp with ⟨n, hn, rfl⟩; exact hsub n hn) hzero]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro n _
    rw [koszulProj_apply, if_pos rfl]; simp
  · intro n₁ _ n₂ _ h
    have h1 := congrArg Prod.fst h
    dsimp at h1; omega

private lemma koszulDiff_comm_proj {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    {k : ℕ} {a : Fin k → A} {deg : Fin k → ℤ} (ha : ∀ i, a i ∈ 𝒜 (deg i))
    (m : ℤ) (p : ℕ) (x : KoszulChain A k) :
    koszulDiff a (koszulProj 𝒜 deg m (p + 1) x) =
      koszulProj 𝒜 deg m p (koszulDiff a x) := by
  ext T
  simp only [koszulDiff, koszulProj_apply]
  by_cases hcard : T.card = p
  · rw [if_pos hcard, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ T
    · simp [hi]
    · have hc : (insert i T).card = p + 1 := by rw [Finset.card_insert_of_notMem hi, hcard]
      have hsum : ∑ j ∈ insert i T, deg j = deg i + ∑ j ∈ T, deg j := Finset.sum_insert hi
      simp only [hi, ↓reduceIte, hc, map_zsmul]
      congr 1
      rw [graded_proj_mul_left_mem 𝒜 (ha i), hsum,
        show m - (deg i + ∑ j ∈ T, deg j) = m - ∑ j ∈ T, deg j - deg i by omega]
  · rw [if_neg hcard]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ T
    · simp [hi]
    · have hc : (insert i T).card ≠ p + 1 := by
        rw [Finset.card_insert_of_notMem hi]; omega
      rw [if_neg hi, if_neg hc, mul_zero, smul_zero]

private lemma koszul_bigradedDGA {A : Type u} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    {k : ℕ} (a : Fin k → A) (deg : Fin k → ℤ) (ha : ∀ i, a i ∈ 𝒜 (deg i)) :
    ∃ (K : Type u) (_ : Ring K) (D : BigradedDGA K) (e : K ≃+ KoszulChain A k),
      (∀ x y, e (x * y) = koszulMul (e x) (e y)) ∧
      (∀ x, e (D.d x) = koszulDiff a (e x)) ∧
      (∀ m p x, x ∈ D.part m p ↔ IsKoszulHomog 𝒜 deg m p (e x)) := by
  let partK : ℤ → ℕ → AddSubgroup (KoszulRing A k) := fun m p =>
    { carrier := {x | IsKoszulHomog 𝒜 deg m p x.val}
      zero_mem' := fun S => ⟨fun _ => rfl, (𝒜 _).zero_mem⟩
      add_mem' := fun {x y} hx hy S =>
        ⟨fun h => by
          have : (x + y).val S = x.val S + y.val S := rfl
          rw [this, (hx S).1 h, (hy S).1 h, add_zero],
         (𝒜 _).add_mem (hx S).2 (hy S).2⟩
      neg_mem' := fun {x} hx S =>
        ⟨fun h => by
          have : (-x).val S = -x.val S := rfl
          rw [this, (hx S).1 h, neg_zero],
         (𝒜 _).neg_mem (hx S).2⟩ }
  let projK : ℤ → ℕ → KoszulRing A k →+ KoszulRing A k := fun m p =>
    { toFun := fun x => ⟨koszulProj 𝒜 deg m p x.val⟩
      map_zero' := congrArg KoszulRing.mk (map_zero _)
      map_add' := fun x y => congrArg KoszulRing.mk (map_add _ x.val y.val) }
  let dK : KoszulRing A k →+ KoszulRing A k :=
    { toFun := fun x => ⟨koszulDiff a x.val⟩
      map_zero' := congrArg KoszulRing.mk (by ext T; change koszulDiff a 0 T = 0; simp [koszulDiff])
      map_add' := fun x y => congrArg KoszulRing.mk (koszulDiff_add a x.val y.val) }
  let e : KoszulRing A k ≃+ KoszulChain A k :=
    { toFun := KoszulRing.val
      invFun := KoszulRing.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let D : BigradedDGA (KoszulRing A k) :=
    { part := partK
      proj := projK
      proj_mem := fun m p x => koszulProj_homog 𝒜 deg m p x.val
      proj_of_mem := fun {m p m' p' x} hx => by
        have h := koszulProj_of_homog 𝒜 deg (m' := m') (p' := p') hx
        split_ifs at h ⊢
        · exact congrArg KoszulRing.mk h
        · exact congrArg KoszulRing.mk h
      sum_proj := fun x => by
        obtain ⟨s, hs⟩ := koszulSum_proj 𝒜 deg x.val
        refine ⟨s, ?_⟩
        apply e.injective
        rw [map_sum]
        exact hs
      one_mem := fun S => by
        constructor
        · intro hne
          change koszulOne A k S = 0
          unfold koszulOne
          rw [if_neg (fun h => hne (by simp [h]))]
        · change koszulOne A k S ∈ 𝒜 (0 - ∑ i ∈ S, deg i)
          unfold koszulOne
          split_ifs with hS
          · subst hS; simpa using SetLike.GradedOne.one_mem (A := 𝒜)
          · exact (𝒜 _).zero_mem
      mul_mem := fun {m₁ p₁ m₂ p₂ x y} hx hy U => by
        constructor
        · intro hne
          change koszulMul x.val y.val U = 0
          unfold koszulMul
          apply Finset.sum_eq_zero
          intro S hS
          by_cases h1 : S.card = p₁
          · have h2 : (U \ S).card ≠ p₂ := by
              have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hS)
              omega
            rw [(hy (U \ S)).1 h2, mul_zero, smul_zero]
          · rw [(hx S).1 h1, zero_mul, smul_zero]
        · change koszulMul x.val y.val U ∈ 𝒜 (m₁ + m₂ - ∑ i ∈ U, deg i)
          unfold koszulMul
          apply (𝒜 _).sum_mem
          intro S hS
          apply (𝒜 _).zsmul_mem
          have hsum : ∑ i ∈ S, deg i + ∑ i ∈ U \ S, deg i = ∑ i ∈ U, deg i := by
            rw [← Finset.sum_union Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS)]
          have hdeg : (m₁ - ∑ i ∈ S, deg i) + (m₂ - ∑ i ∈ U \ S, deg i) =
              m₁ + m₂ - ∑ i ∈ U, deg i := by omega
          rw [← hdeg]
          exact SetLike.GradedMul.mul_mem (hx S).2 (hy (U \ S)).2
      mul_comm_graded := fun {m₁ p₁ m₂ p₂ x y} hx hy => by
        apply e.injective
        rw [map_zsmul]
        exact koszulMul_comm_graded (fun S => (hx S).1) (fun T => (hy T).1)
      mul_self_odd := fun {m p x} hp hx =>
        congrArg KoszulRing.mk (koszulMul_self_odd hp (fun S => (hx S).1))
      d := dK
      d_d := fun x => congrArg KoszulRing.mk (koszulDiff_koszulDiff a x.val)
      d_mem := fun {m p x} hx T => by
        constructor
        · intro hne
          change koszulDiff a x.val T = 0
          unfold koszulDiff
          apply Finset.sum_eq_zero
          intro i _
          split_ifs with hi
          · rfl
          · have hc : (insert i T).card ≠ p := by
              rw [Finset.card_insert_of_notMem hi]; omega
            rw [(hx (insert i T)).1 hc, mul_zero, smul_zero]
        · change koszulDiff a x.val T ∈ 𝒜 (m - ∑ i ∈ T, deg i)
          unfold koszulDiff
          apply (𝒜 _).sum_mem
          intro i _
          split_ifs with hi
          · exact (𝒜 _).zero_mem
          · apply (𝒜 _).zsmul_mem
            have hsum : ∑ j ∈ insert i T, deg j = deg i + ∑ j ∈ T, deg j := Finset.sum_insert hi
            have hdeg : deg i + (m - ∑ j ∈ insert i T, deg j) = m - ∑ j ∈ T, deg j := by omega
            rw [← hdeg]
            exact SetLike.GradedMul.mul_mem (ha i) (hx (insert i T)).2
      d_zero_deg := fun {m x} hx => by
        apply congrArg KoszulRing.mk
        ext T
        change koszulDiff a x.val T = 0
        unfold koszulDiff
        apply Finset.sum_eq_zero
        intro i _
        split_ifs with hi
        · rfl
        · have hc : (insert i T).card ≠ 0 := by simp
          rw [(hx (insert i T)).1 hc, mul_zero, smul_zero]
      d_mul := fun {m p x} y hx => by
        apply e.injective
        rw [map_add, map_zsmul]
        exact koszulDiff_koszulMul a (fun S => (hx S).1) }
  exact ⟨KoszulRing A k, inferInstance, D, e, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => Iff.rfl⟩

end KoszulAlgebra

/-! ### Section 4: Graded regularity equivalence, H_0, and graded acyclicity -/

section RegularityAndAcyclicity

private lemma graded_proj_mem_ofList {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A)
    [GradedRing 𝒜] {L : List A} (hL : ∀ r ∈ L, ∃ d : ℤ, r ∈ 𝒜 d)
    {y : A} (hy : y ∈ Ideal.ofList L) (m : ℤ) :
    GradedRing.proj 𝒜 m y ∈ Ideal.ofList L := by
  revert m
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · intro r hr m
    obtain ⟨d, hd⟩ := hL r hr
    rw [graded_proj_of_mem 𝒜 hd]
    split_ifs
    · exact Ideal.subset_span hr
    · exact (Ideal.ofList L).zero_mem
  · intro m; rw [map_zero]; exact (Ideal.ofList L).zero_mem
  · intro x y _ _ hx hy m
    rw [map_add]
    exact (Ideal.ofList L).add_mem (hx m) (hy m)
  · intro c x _ hx m
    obtain ⟨s, hs⟩ := graded_sum_proj 𝒜 c
    change GradedRing.proj 𝒜 m (c * x) ∈ Ideal.ofList L
    rw [hs, Finset.sum_mul, map_sum]
    apply (Ideal.ofList L).sum_mem
    intro n _
    rw [graded_proj_mul_left_mem 𝒜 (graded_proj_mem 𝒜 n c)]
    exact (Ideal.ofList L).mul_mem_left _ (hx (m - n))

private lemma isSMulRegular_quot_iff {A : Type*} [CommRing A] (I : Ideal A) (r : A) :
    IsSMulRegular (A ⧸ (I • ⊤ : Submodule A A)) r ↔ ∀ x : A, r * x ∈ I → x ∈ I := by
  have hItop : (I • ⊤ : Submodule A A) = I := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [hItop]
  constructor
  · intro hreg x hx
    have hq : r • (Ideal.Quotient.mk I x) = r • (0 : A ⧸ I) := by
      rw [smul_zero]
      change (Ideal.Quotient.mk I) (r * x) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hreg hq)
  · intro h u v huv
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
    change (Ideal.Quotient.mk I) (r * x) = (Ideal.Quotient.mk I) (r * y) at huv
    rw [Ideal.Quotient.eq] at huv ⊢
    have hsub : r * (x - y) ∈ I := by rw [mul_sub]; exact huv
    exact h (x - y) hsub

private lemma graded_regular_iff {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    {k : ℕ} (a : Fin k → A) (deg : Fin k → ℤ) (ha : ∀ i, a i ∈ 𝒜 (deg i)) :
    IsGradedWeaklyRegular 𝒜 a ↔ RingTheory.Sequence.IsWeaklyRegular A (List.ofFn a) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  constructor
  · intro hreg i hi
    have hik : i < k := by simpa using hi
    have hget : (List.ofFn a)[i]'hi = a ⟨i, hik⟩ := by simp
    rw [hget, isSMulRegular_quot_iff]
    intro x hx
    obtain ⟨s, hs⟩ := graded_sum_proj 𝒜 x
    rw [hs]
    apply (Ideal.ofList ((List.ofFn a).take i)).sum_mem
    intro m _
    apply hreg ⟨i, hik⟩ m (GradedRing.proj 𝒜 m x) (graded_proj_mem 𝒜 m x)
    have hL : ∀ r ∈ (List.ofFn a).take i, ∃ d : ℤ, r ∈ 𝒜 d := by
      intro r hr
      have hmem : r ∈ List.ofFn a := List.mem_of_mem_take hr
      rw [List.mem_ofFn] at hmem
      rcases hmem with ⟨j, rfl⟩
      exact ⟨deg j, ha j⟩
    have hproj := graded_proj_mem_ofList 𝒜 hL hx (deg ⟨i, hik⟩ + m)
    rw [graded_proj_mul_left_mem 𝒜 (ha ⟨i, hik⟩)] at hproj
    simpa [add_sub_cancel_left] using hproj
  · intro hreg i m x _ hx
    have hi : i.val < (List.ofFn a).length := by simp
    have h1 := hreg i.val hi
    have hget : (List.ofFn a)[i.val]'hi = a i := by simp
    rw [hget, isSMulRegular_quot_iff] at h1
    exact h1 x hx

private lemma koszul_H0_iff {A : Type*} [CommRing A] {k : ℕ} (a : Fin k → A) (c : A) :
    (∃ x : KoszulChain A k, (∀ S, S.card ≠ 1 → x S = 0) ∧ koszulDiff a x ∅ = c) ↔
      c ∈ Ideal.span (Set.range a) := by
  rw [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, _, rfl⟩
    refine ⟨fun i => x {i}, ?_⟩
    simp only [koszulDiff, Finset.notMem_empty, ↓reduceIte, Finset.filter_empty,
      Finset.card_empty, pow_zero, one_zsmul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  · rintro ⟨f, rfl⟩
    refine ⟨fun S => if h : S.card = 1 then f (Finset.card_eq_one.mp h).choose else 0, ?_, ?_⟩
    · intro S hS; simp [hS]
    · simp only [koszulDiff, Finset.notMem_empty, ↓reduceIte, Finset.filter_empty,
        Finset.card_empty, pow_zero, one_zsmul]
      apply Finset.sum_congr rfl
      intro i _
      have h1 : (insert i ∅ : Finset (Fin k)).card = 1 := by simp
      rw [dif_pos h1]
      have hch : (Finset.card_eq_one.mp h1).choose = i := by
        have hspec := (Finset.card_eq_one.mp h1).choose_spec
        exact Finset.singleton_injective hspec.symm
      rw [hch, mul_comm]

private lemma ofList_ofFn_eq_span {A : Type*} [CommRing A] {k : ℕ} (a : Fin k → A) :
    Ideal.ofList (List.ofFn a) = Ideal.span (Set.range a) := by
  unfold Ideal.ofList
  congr 1
  ext r
  simp [List.mem_ofFn]

private lemma isWeaklyRegular_init {A : Type*} [CommRing A] {k : ℕ} (a : Fin (k + 1) → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn a)) :
    RingTheory.Sequence.IsWeaklyRegular A (List.ofFn (fun i : Fin k => a i.castSucc)) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff] at hreg ⊢
  intro i hi
  have hi' : i < (List.ofFn a).length := by simp at hi ⊢; omega
  have h1 := hreg i hi'
  have htake : (List.ofFn (fun j : Fin k => a j.castSucc)).take i = (List.ofFn a).take i := by
    apply List.ext_getElem
    · simp at hi ⊢; omega
    · intro n hn1 hn2
      simp only [List.getElem_take, List.getElem_ofFn]
      rfl
  have hget : (List.ofFn (fun j : Fin k => a j.castSucc))[i]'hi = (List.ofFn a)[i]'hi' := by
    simp only [List.getElem_ofFn]
    rfl
  rw [htake, hget]
  exact h1

private lemma isWeaklyRegular_last {A : Type*} [CommRing A] {k : ℕ} (a : Fin (k + 1) → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn a)) :
    ∀ x : A, a (Fin.last k) * x ∈ Ideal.span (Set.range (fun i : Fin k => a i.castSucc)) →
      x ∈ Ideal.span (Set.range (fun i : Fin k => a i.castSucc)) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff] at hreg
  have hk : k < (List.ofFn a).length := by simp
  have h1 := hreg k hk
  have hget : (List.ofFn a)[k]'hk = a (Fin.last k) := by
    simp only [List.getElem_ofFn]; rfl
  have htake : (List.ofFn a).take k = List.ofFn (fun i : Fin k => a i.castSucc) := by
    apply List.ext_getElem
    · simp
    · intro n hn1 hn2
      simp only [List.getElem_take, List.getElem_ofFn]
      rfl
  rw [hget, htake, ofList_ofFn_eq_span, isSMulRegular_quot_iff] at h1
  exact h1

private def splitCone {A : Type*} {k : ℕ} (z : KoszulChain A (k + 1)) :
    KoszulChain A k × KoszulChain A k :=
  (fun S => z (S.map Fin.castSuccEmb),
   fun S => z (insert (Fin.last k) (S.map Fin.castSuccEmb)))

private noncomputable def mergeCone {A : Type*} {k : ℕ} (x₀ x₁ : KoszulChain A k) :
    KoszulChain A (k + 1) :=
  fun U =>
    if Fin.last k ∈ U then
      x₁ ((U.erase (Fin.last k)).preimage Fin.castSuccEmb (by
        intro a _ b _ h; exact Fin.castSuccEmb.injective h))
    else
      x₀ (U.preimage Fin.castSuccEmb (by
        intro a _ b _ h; exact Fin.castSuccEmb.injective h))

private lemma preimage_map_castSucc {k : ℕ} (S : Finset (Fin k)) :
    (S.map Fin.castSuccEmb).preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h) = S := by
  ext i; simp

private lemma map_preimage_castSucc {k : ℕ} {U : Finset (Fin (k + 1))} (hlast : Fin.last k ∉ U) :
    (U.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)).map Fin.castSuccEmb = U := by
  ext j
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact Finset.mem_preimage.mp hi
  · intro hj
    refine Fin.lastCases ?_ (fun i hi => ⟨i, Finset.mem_preimage.mpr hi, rfl⟩) j hj
    intro h; exact absurd h hlast

private lemma last_notMem_map_castSucc {k : ℕ} (S : Finset (Fin k)) :
    Fin.last k ∉ S.map Fin.castSuccEmb := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro i _ h
  exact Fin.castSucc_ne_last i h

private lemma splitCone_mergeCone {A : Type*} {k : ℕ} (x₀ x₁ : KoszulChain A k) :
    splitCone (mergeCone x₀ x₁) = (x₀, x₁) := by
  ext S
  · simp only [splitCone, mergeCone, if_neg (last_notMem_map_castSucc S)]
    exact congrArg x₀ (preimage_map_castSucc S)
  · simp only [splitCone, mergeCone, if_pos (Finset.mem_insert_self _ _),
      Finset.erase_insert (last_notMem_map_castSucc S)]
    exact congrArg x₁ (preimage_map_castSucc S)

private lemma mergeCone_splitCone {A : Type*} {k : ℕ} (z : KoszulChain A (k + 1)) :
    mergeCone (splitCone z).1 (splitCone z).2 = z := by
  ext U
  simp only [mergeCone, splitCone]
  split_ifs with hlast
  · rw [map_preimage_castSucc (Finset.notMem_erase _ _), Finset.insert_erase hlast]
  · rw [map_preimage_castSucc hlast]

private lemma splitCone_koszulDiff {A : Type*} [CommRing A] {k : ℕ}
    (a : Fin (k + 1) → A) (z : KoszulChain A (k + 1)) :
    (∀ S : Finset (Fin k),
      (splitCone (koszulDiff a z)).1 S =
        koszulDiff (fun i : Fin k => a i.castSucc) (splitCone z).1 S +
          ((-1 : ℤ) ^ S.card) • (a (Fin.last k) * (splitCone z).2 S)) ∧
    (∀ S : Finset (Fin k),
      (splitCone (koszulDiff a z)).2 S =
        koszulDiff (fun i : Fin k => a i.castSucc) (splitCone z).2 S) := by
  constructor
  · intro S
    simp only [splitCone, koszulDiff]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have hmem : i.castSucc ∈ S.map Fin.castSuccEmb ↔ i ∈ S := by simp
      by_cases hi : i ∈ S
      · simp [hi, hmem.mpr hi]
      · simp only [hi, hmem.not.mpr hi, ↓reduceIte]
        have hfilt : ((S.map Fin.castSuccEmb).filter (· < i.castSucc)).card =
            (S.filter (· < i)).card := by
          apply Finset.card_bij (fun x _ => x.castPred (by
            intro h; exact last_notMem_map_castSucc S (h ▸ (Finset.mem_filter.mp ‹_›).1)))
          · intro x hx
            rw [Finset.mem_filter, Finset.mem_map] at hx
            rcases hx.1 with ⟨j, hj, rfl⟩
            rw [Finset.mem_filter]
            simpa [Fin.castPred_castSucc] using ⟨hj, hx.2⟩
          · intro x₁ hx₁ x₂ hx₂ h
            rw [Finset.mem_filter, Finset.mem_map] at hx₁ hx₂
            rcases hx₁.1 with ⟨j₁, _, rfl⟩
            rcases hx₂.1 with ⟨j₂, _, rfl⟩
            simp only [Fin.castSuccEmb_apply, Fin.castPred_castSucc] at h
            exact congrArg Fin.castSucc h
          · intro j hj
            rw [Finset.mem_filter] at hj
            refine ⟨j.castSucc, ?_, by simp⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_map.mpr ⟨j, hj.1, rfl⟩, hj.2⟩
        have hins : insert i.castSucc (S.map Fin.castSuccEmb) =
            (insert i S).map Fin.castSuccEmb := by
          rw [Finset.map_insert]; rfl
        rw [hfilt, hins]
    · rw [if_neg (last_notMem_map_castSucc S)]
      have hfilt : ((S.map Fin.castSuccEmb).filter (· < Fin.last k)).card = S.card := by
        rw [Finset.filter_true_of_mem, Finset.card_map]
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
        exact Fin.castSucc_lt_last j
      rw [hfilt]
  · intro S
    simp only [splitCone, koszulDiff]
    rw [Fin.sum_univ_castSucc, if_pos (Finset.mem_insert_self _ _), add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hmem : i.castSucc ∈ insert (Fin.last k) (S.map Fin.castSuccEmb) ↔ i ∈ S := by
      simp [Fin.castSucc_ne_last]
    by_cases hi : i ∈ S
    · simp [hi, hmem.mpr hi]
    · simp only [hi, hmem.not.mpr hi, ↓reduceIte]
      have hfilt : ((insert (Fin.last k) (S.map Fin.castSuccEmb)).filter (· < i.castSucc)).card =
          (S.filter (· < i)).card := by
        rw [Finset.filter_insert, if_neg (not_lt.mpr (le_of_lt (Fin.castSucc_lt_last i)))]
        apply Finset.card_bij (fun x _ => x.castPred (by
          intro h; exact last_notMem_map_castSucc S (h ▸ (Finset.mem_filter.mp ‹_›).1)))
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_map] at hx
          rcases hx.1 with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter]
          simpa [Fin.castPred_castSucc] using ⟨hj, hx.2⟩
        · intro x₁ hx₁ x₂ hx₂ h
          rw [Finset.mem_filter, Finset.mem_map] at hx₁ hx₂
          rcases hx₁.1 with ⟨j₁, _, rfl⟩
          rcases hx₂.1 with ⟨j₂, _, rfl⟩
          simp only [Fin.castSuccEmb_apply, Fin.castPred_castSucc] at h
          exact congrArg Fin.castSucc h
        · intro j hj
          rw [Finset.mem_filter] at hj
          refine ⟨j.castSucc, ?_, by simp⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_map.mpr ⟨j, hj.1, rfl⟩, hj.2⟩
      have hins : insert i.castSucc (insert (Fin.last k) (S.map Fin.castSuccEmb)) =
          insert (Fin.last k) ((insert i S).map Fin.castSuccEmb) := by
        rw [Finset.insert_comm, Finset.map_insert]; rfl
      rw [hfilt, hins]

private lemma koszulDiff_acyclic_ungraded {A : Type*} [CommRing A] :
    ∀ (k : ℕ) (a : Fin k → A),
      RingTheory.Sequence.IsWeaklyRegular A (List.ofFn a) →
      ∀ (p : ℕ), 1 ≤ p →
      ∀ (z : KoszulChain A k),
        (∀ S, S.card ≠ p → z S = 0) →
        koszulDiff a z = 0 →
        ∃ w : KoszulChain A k,
          (∀ S, S.card ≠ p + 1 → w S = 0) ∧ koszulDiff a w = z
  | 0, a, _, p, hp, z, hsupp, _ => by
    refine ⟨0, fun _ _ => rfl, ?_⟩
    ext S
    have hS : S.card = 0 := by simp [Finset.eq_empty_of_isEmpty S]
    rw [hsupp S (by omega)]
    simp [koszulDiff]
  | k + 1, a, hreg, p, hp, z, hsupp, hz => by
    let a' : Fin k → A := fun i => a i.castSucc
    have hreg' : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn a') :=
      isWeaklyRegular_init a hreg
    let z₀ := (splitCone z).1
    let z₁ := (splitCone z).2
    have hsupp₀ : ∀ S : Finset (Fin k), S.card ≠ p → z₀ S = 0 := by
      intro S hS
      exact hsupp (S.map Fin.castSuccEmb) (by simpa using hS)
    have hsupp₁ : ∀ S : Finset (Fin k), S.card ≠ p - 1 → z₁ S = 0 := by
      intro S hS
      apply hsupp (insert (Fin.last k) (S.map Fin.castSuccEmb))
      rw [Finset.card_insert_of_notMem (last_notMem_map_castSucc S), Finset.card_map]
      omega
    have hcone := splitCone_koszulDiff a z
    have hdz₀ : ∀ S, koszulDiff a' z₀ S + ((-1 : ℤ) ^ S.card) • (a (Fin.last k) * z₁ S) = 0 := by
      intro S
      rw [← hcone.1 S, hz]; rfl
    have hdz₁ : koszulDiff a' z₁ = 0 := by
      ext S
      rw [← hcone.2 S, hz]; rfl
    -- Find w₁ with koszulDiff a' w₁ = z₁ and supported in degree p
    have hw₁_ex : ∃ w₁ : KoszulChain A k,
        (∀ S, S.card ≠ p → w₁ S = 0) ∧ koszulDiff a' w₁ = z₁ := by
      by_cases hp2 : 2 ≤ p
      · obtain ⟨w₁, hw₁s, hw₁d⟩ :=
          koszulDiff_acyclic_ungraded k a' hreg' (p - 1) (by omega) z₁ hsupp₁ hdz₁
        refine ⟨w₁, ?_, hw₁d⟩
        intro S hS; exact hw₁s S (by omega)
      · have hp1 : p = 1 := by omega
        subst hp1
        have h0 := hdz₀ ∅
        simp only [Finset.card_empty, pow_zero, one_zsmul] at h0
        have hmem : a (Fin.last k) * z₁ ∅ ∈ Ideal.span (Set.range a') := by
          have heq : a (Fin.last k) * z₁ ∅ = koszulDiff a' (-z₀) ∅ := by
            have hneg : koszulDiff a' (-z₀) = -koszulDiff a' z₀ := by
              ext T
              simp only [koszulDiff, Pi.neg_apply, ← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i _; split_ifs <;> simp
            rw [hneg, Pi.neg_apply]
            exact eq_neg_of_add_eq_zero_right h0
          rw [heq, ← koszul_H0_iff]
          exact ⟨-z₀, fun S hS => by simp [hsupp₀ S hS], rfl⟩
        have hz₁_mem := isWeaklyRegular_last a hreg (z₁ ∅) hmem
        obtain ⟨w₁, hw₁s, hw₁d⟩ := (koszul_H0_iff a' (z₁ ∅)).mpr hz₁_mem
        refine ⟨w₁, hw₁s, ?_⟩
        ext S
        by_cases hS : S = ∅
        · subst hS; exact hw₁d
        · have hcard : S.card ≠ 0 := by simp [hS]
          rw [hsupp₁ S hcard]
          unfold koszulDiff
          apply Finset.sum_eq_zero
          intro i _
          split_ifs with hi
          · rfl
          · have hc : (insert i S).card ≠ 1 := by
              rw [Finset.card_insert_of_notMem hi]; omega
            rw [hw₁s (insert i S) hc, mul_zero, smul_zero]
    obtain ⟨w₁, hw₁s, hw₁d⟩ := hw₁_ex
    -- Form the adjusted cycle z₀' = z₀ - (-1)^p • (a (Fin.last k) • w₁)
    let z₀' : KoszulChain A k :=
      fun S => z₀ S - ((-1 : ℤ) ^ p) • (a (Fin.last k) * w₁ S)
    have hsupp₀' : ∀ S, S.card ≠ p → z₀' S = 0 := by
      intro S hS
      simp [z₀', hsupp₀ S hS, hw₁s S hS]
    have hdz₀' : koszulDiff a' z₀' = 0 := by
      ext S
      have hlin : koszulDiff a' z₀' S =
          koszulDiff a' z₀ S - ((-1 : ℤ) ^ p) • (a (Fin.last k) * koszulDiff a' w₁ S) := by
        simp only [koszulDiff, z₀', Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs with hi
        · simp
        · simp only [mul_sub, smul_sub, mul_smul_comm]
          congr 1
          rw [smul_comm ((-1 : ℤ) ^ (S.filter (· < i)).card) ((-1 : ℤ) ^ p)]
          congr 2; ring
      rw [hlin, hw₁d]
      by_cases hcard : S.card = p - 1
      · have h0 := hdz₀ S
        rw [hcard] at h0
        have hsign : ((-1 : ℤ) ^ p) = -((-1 : ℤ) ^ (p - 1)) := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
          ring
        rw [hsign, neg_zsmul, sub_neg_eq_add]
        exact h0
      · have h1 : koszulDiff a' z₀ S = 0 := by
          unfold koszulDiff
          apply Finset.sum_eq_zero
          intro i _
          split_ifs with hi
          · rfl
          · have hc : (insert i S).card ≠ p := by
              rw [Finset.card_insert_of_notMem hi]; omega
            rw [hsupp₀ (insert i S) hc, mul_zero, smul_zero]
        rw [h1, hsupp₁ S hcard, mul_zero, smul_zero, sub_zero]; rfl
    obtain ⟨w₀, hw₀s, hw₀d⟩ :=
      koszulDiff_acyclic_ungraded k a' hreg' p hp z₀' hsupp₀' hdz₀'
    refine ⟨mergeCone w₀ w₁, ?_, ?_⟩
    · intro U hU
      simp only [mergeCone]
      split_ifs with hlast
      · apply hw₁s
        have hc : ((U.erase (Fin.last k)).preimage Fin.castSuccEmb
            (fun _ _ _ _ h => Fin.castSuccEmb.injective h)).card = U.card - 1 := by
          have := congrArg Finset.card (map_preimage_castSucc (Finset.notMem_erase (Fin.last k) U))
          rw [Finset.card_map, Finset.card_erase_of_mem hlast] at this
          exact this
        omega
      · apply hw₀s
        have hc : (U.preimage Fin.castSuccEmb
            (fun _ _ _ _ h => Fin.castSuccEmb.injective h)).card = U.card := by
          have := congrArg Finset.card (map_preimage_castSucc hlast)
          rwa [Finset.card_map] at this
        omega
    · have hsc := splitCone_koszulDiff a (mergeCone w₀ w₁)
      rw [splitCone_mergeCone] at hsc
      rw [← mergeCone_splitCone (koszulDiff a (mergeCone w₀ w₁)), ← mergeCone_splitCone z]
      congr 1
      · ext S
        rw [hsc.1 S, hw₀d]
        dsimp [z₀']
        by_cases hcard : S.card = p
        · rw [hcard]; abel
        · rw [hw₁s S hcard, mul_zero, smul_zero, sub_zero, smul_zero, add_zero]
      · ext S
        rw [hsc.2 S, hw₁d]

private lemma koszulDiff_acyclic_graded {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A)
    [GradedRing 𝒜] {k : ℕ} (a : Fin k → A) (deg : Fin k → ℤ) (ha : ∀ i, a i ∈ 𝒜 (deg i))
    (hreg : IsGradedWeaklyRegular 𝒜 a) (m : ℤ) (p : ℕ) (hp : 1 ≤ p)
    (z : KoszulChain A k) (hz_hom : IsKoszulHomog 𝒜 deg m p z) (hz : koszulDiff a z = 0) :
    ∃ w : KoszulChain A k, IsKoszulHomog 𝒜 deg m (p + 1) w ∧ koszulDiff a w = z := by
  have hreg' := (graded_regular_iff 𝒜 a deg ha).mp hreg
  obtain ⟨w₀, _, hw₀d⟩ := koszulDiff_acyclic_ungraded k a hreg' p hp z (fun S => (hz_hom S).1) hz
  refine ⟨koszulProj 𝒜 deg m (p + 1) w₀, koszulProj_homog 𝒜 deg m (p + 1) w₀, ?_⟩
  rw [koszulDiff_comm_proj 𝒜 ha m p w₀, hw₀d, koszulProj_of_homog 𝒜 deg hz_hom, if_pos ⟨rfl, rfl⟩]

end RegularityAndAcyclicity

/-! ### Section 5: Parity automorphism and Graded Tate Adjunction -/

section TateAdjunction

private lemma proj_eq_zero_of_notMem {R : Type*} [Ring R] (D : BigradedDGA R)
    {x : R} {s : Finset (ℤ × ℕ)} (hs : x = ∑ mp ∈ s, D.proj mp.1 mp.2 x)
    {mp : ℤ × ℕ} (hmp : mp ∉ s) :
    D.proj mp.1 mp.2 x = 0 := by
  conv_lhs => rw [hs, map_sum]
  apply Finset.sum_eq_zero
  intro pq hpq
  rw [D.proj_of_mem (D.proj_mem pq.1 pq.2 x), if_neg]
  intro ⟨h1, h2⟩
  exact hmp (by cases mp; cases pq; simp at h1 h2; subst h1; subst h2; exact hpq)

private lemma sum_proj_parity_eq {R : Type*} [Ring R] (D : BigradedDGA R)
    {x : R} {s t : Finset (ℤ × ℕ)}
    (hs : x = ∑ mp ∈ s, D.proj mp.1 mp.2 x)
    (ht : x = ∑ mp ∈ t, D.proj mp.1 mp.2 x) :
    ∑ mp ∈ s, ((-1 : ℤ) ^ mp.2) • D.proj mp.1 mp.2 x =
      ∑ mp ∈ t, ((-1 : ℤ) ^ mp.2) • D.proj mp.1 mp.2 x := by
  classical
  have h1 : ∑ mp ∈ s, ((-1 : ℤ) ^ mp.2) • D.proj mp.1 mp.2 x =
      ∑ mp ∈ s ∪ t, ((-1 : ℤ) ^ mp.2) • D.proj mp.1 mp.2 x := by
    apply Finset.sum_subset Finset.subset_union_left
    intro mp _ hnot
    rw [proj_eq_zero_of_notMem D hs hnot, smul_zero]
  have h2 : ∑ mp ∈ t, ((-1 : ℤ) ^ mp.2) • D.proj mp.1 mp.2 x =
      ∑ mp ∈ s ∪ t, ((-1 : ℤ) ^ mp.2) • D.proj mp.1 mp.2 x := by
    apply Finset.sum_subset Finset.subset_union_right
    intro mp _ hnot
    rw [proj_eq_zero_of_notMem D ht hnot, smul_zero]
  exact h1.trans h2.symm

private noncomputable def dgaSigma {R : Type*} [Ring R] (D : BigradedDGA R) (x : R) : R :=
  ∑ mp ∈ (D.sum_proj x).choose, ((-1 : ℤ) ^ mp.2) • D.proj mp.1 mp.2 x

private lemma dgaSigma_eq_sum {R : Type*} [Ring R] (D : BigradedDGA R)
    {x : R} {s : Finset (ℤ × ℕ)} (hs : x = ∑ mp ∈ s, D.proj mp.1 mp.2 x) :
    dgaSigma D x = ∑ mp ∈ s, ((-1 : ℤ) ^ mp.2) • D.proj mp.1 mp.2 x :=
  sum_proj_parity_eq D (D.sum_proj x).choose_spec hs

private lemma dgaSigma_of_mem {R : Type*} [Ring R] (D : BigradedDGA R)
    {m : ℤ} {p : ℕ} {x : R} (hx : x ∈ D.part m p) :
    dgaSigma D x = ((-1 : ℤ) ^ p) • x := by
  have hs : x = ∑ mp ∈ ({(m, p)} : Finset (ℤ × ℕ)), D.proj mp.1 mp.2 x := by
    simp [D.proj_of_mem hx]
  rw [dgaSigma_eq_sum D hs]
  simp [D.proj_of_mem hx]

private lemma dgaSigma_zero {R : Type*} [Ring R] (D : BigradedDGA R) :
    dgaSigma D 0 = 0 := by
  rw [dgaSigma_of_mem D (D.part 0 0).zero_mem, smul_zero]

private lemma dgaSigma_one {R : Type*} [Ring R] (D : BigradedDGA R) :
    dgaSigma D 1 = 1 := by
  rw [dgaSigma_of_mem D D.one_mem]; simp

private lemma dgaSigma_add {R : Type*} [Ring R] (D : BigradedDGA R) (x y : R) :
    dgaSigma D (x + y) = dgaSigma D x + dgaSigma D y := by
  classical
  obtain ⟨sx, hsx⟩ := D.sum_proj x
  obtain ⟨sy, hsy⟩ := D.sum_proj y
  have hsx' : x = ∑ mp ∈ sx ∪ sy, D.proj mp.1 mp.2 x := by
    conv_lhs => rw [hsx]
    apply Finset.sum_subset Finset.subset_union_left
    intro mp _ hnot; exact proj_eq_zero_of_notMem D hsx hnot
  have hsy' : y = ∑ mp ∈ sx ∪ sy, D.proj mp.1 mp.2 y := by
    conv_lhs => rw [hsy]
    apply Finset.sum_subset Finset.subset_union_right
    intro mp _ hnot; exact proj_eq_zero_of_notMem D hsy hnot
  have hxy : x + y = ∑ mp ∈ sx ∪ sy, D.proj mp.1 mp.2 (x + y) := by
    simp_rw [map_add, Finset.sum_add_distrib, ← hsx', ← hsy']
  rw [dgaSigma_eq_sum D hxy, dgaSigma_eq_sum D hsx', dgaSigma_eq_sum D hsy',
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro mp _
  rw [map_add, smul_add]

private lemma dgaSigma_neg {R : Type*} [Ring R] (D : BigradedDGA R) (x : R) :
    dgaSigma D (-x) = -dgaSigma D x := by
  have h := dgaSigma_add D x (-x)
  rw [add_neg_cancel, dgaSigma_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma dgaSigma_zsmul {R : Type*} [Ring R] (D : BigradedDGA R) (n : ℤ) (x : R) :
    dgaSigma D (n • x) = n • dgaSigma D x := by
  let f : R →+ R := ⟨⟨dgaSigma D, dgaSigma_zero D⟩, dgaSigma_add D⟩
  exact map_zsmul f n x

private lemma dgaSigma_nsmul {R : Type*} [Ring R] (D : BigradedDGA R) (n : ℕ) (x : R) :
    dgaSigma D (n • x) = n • dgaSigma D x := by
  let f : R →+ R := ⟨⟨dgaSigma D, dgaSigma_zero D⟩, dgaSigma_add D⟩
  exact map_nsmul f n x

private lemma dgaSigma_mul {R : Type*} [Ring R] (D : BigradedDGA R) (x y : R) :
    dgaSigma D (x * y) = dgaSigma D x * dgaSigma D y := by
  obtain ⟨sx, hsx⟩ := D.sum_proj x
  obtain ⟨sy, hsy⟩ := D.sum_proj y
  conv_lhs => rw [hsx, hsy, Finset.sum_mul]
  rw [dgaSigma_eq_sum D hsx, dgaSigma_eq_sum D hsy, Finset.sum_mul]
  let f : R →+ R := ⟨⟨dgaSigma D, dgaSigma_zero D⟩, dgaSigma_add D⟩
  change f (∑ mp ∈ sx, D.proj mp.1 mp.2 x * ∑ nq ∈ sy, D.proj nq.1 nq.2 y) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro mp _
  rw [Finset.mul_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro nq _
  change dgaSigma D (D.proj mp.1 mp.2 x * D.proj nq.1 nq.2 y) = _
  rw [dgaSigma_of_mem D (D.mul_mem (D.proj_mem mp.1 mp.2 x) (D.proj_mem nq.1 nq.2 y)),
    smul_mul_assoc, mul_smul_comm, neg_one_pow_add_zsmul]

private lemma dgaSigma_dgaSigma {R : Type*} [Ring R] (D : BigradedDGA R) (x : R) :
    dgaSigma D (dgaSigma D x) = x := by
  obtain ⟨s, hs⟩ := D.sum_proj x
  rw [dgaSigma_eq_sum D hs]
  let f : R →+ R := ⟨⟨dgaSigma D, dgaSigma_zero D⟩, dgaSigma_add D⟩
  change f (∑ mp ∈ s, ((-1 : ℤ) ^ mp.2) • D.proj mp.1 mp.2 x) = x
  rw [map_sum]
  conv_rhs => rw [hs]
  apply Finset.sum_congr rfl
  intro mp _
  change dgaSigma D (((-1 : ℤ) ^ mp.2) • D.proj mp.1 mp.2 x) = D.proj mp.1 mp.2 x
  rw [dgaSigma_zsmul, dgaSigma_of_mem D (D.proj_mem mp.1 mp.2 x), neg_one_pow_add_zsmul]
  have hev : Even (mp.2 + mp.2) := ⟨mp.2, rfl⟩
  rw [hev.neg_one_pow, one_zsmul]

private lemma dga_d_dgaSigma {R : Type*} [Ring R] (D : BigradedDGA R) (x : R) :
    D.d (dgaSigma D x) = -dgaSigma D (D.d x) := by
  obtain ⟨s, hs⟩ := D.sum_proj x
  rw [dgaSigma_eq_sum D hs, map_sum]
  conv_rhs => rw [hs, map_sum]
  let f : R →+ R := ⟨⟨dgaSigma D, dgaSigma_zero D⟩, dgaSigma_add D⟩
  change ∑ mp ∈ s, D.d (((-1 : ℤ) ^ mp.2) • D.proj mp.1 mp.2 x) =
    -f (∑ mp ∈ s, D.d (D.proj mp.1 mp.2 x))
  rw [map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro mp _
  change D.d (((-1 : ℤ) ^ mp.2) • D.proj mp.1 mp.2 x) = -dgaSigma D (D.d (D.proj mp.1 mp.2 x))
  rw [map_zsmul, dgaSigma_of_mem D (D.d_mem (D.proj_mem mp.1 mp.2 x))]
  rcases mp with ⟨m, p⟩
  cases p with
  | zero =>
    rw [D.d_zero_deg (D.proj_mem m 0 x), smul_zero, smul_zero, neg_zero]
  | succ p =>
    simp only [Nat.add_sub_cancel]
    rw [pow_succ, mul_neg_one, neg_zsmul]

private lemma dga_d_mul_global {R : Type*} [Ring R] (D : BigradedDGA R) (x y : R) :
    D.d (x * y) = D.d x * y + dgaSigma D x * D.d y := by
  obtain ⟨s, hs⟩ := D.sum_proj x
  conv_lhs => rw [hs, Finset.sum_mul, map_sum]
  rw [dgaSigma_eq_sum D hs]
  conv_rhs =>
    lhs; lhs; rw [hs]
  rw [map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro mp _
  rw [D.d_mul y (D.proj_mem mp.1 mp.2 x), smul_mul_assoc]

private lemma dga_mul_comm_even {R : Type*} [Ring R] (D : BigradedDGA R)
    {m q : _} {z : R} (hz : z ∈ D.part m q) (hq : Even q) (y : R) :
    z * y = y * z := by
  obtain ⟨s, hs⟩ := D.sum_proj y
  conv_lhs => rw [hs, Finset.mul_sum]
  conv_rhs => rw [hs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro mp _
  rw [D.mul_comm_graded hz (D.proj_mem mp.1 mp.2 y)]
  have hev : Even (q * mp.2) := hq.mul_right mp.2
  rw [hev.neg_one_pow, one_zsmul]

private lemma dga_sigma_mul_odd {R : Type*} [Ring R] (D : BigradedDGA R)
    {m q : _} {z : R} (hz : z ∈ D.part m q) (hq : Odd q) (y : R) :
    dgaSigma D y * z = z * y := by
  obtain ⟨s, hs⟩ := D.sum_proj y
  rw [dgaSigma_eq_sum D hs, Finset.sum_mul]
  conv_rhs => rw [hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mp _
  rw [D.mul_comm_graded hz (D.proj_mem mp.1 mp.2 y), smul_mul_assoc]
  congr 1
  apply neg_one_pow_eq_of_mod_two
  rcases hq with ⟨k, rfl⟩
  have h1 : (2 * k + 1) * mp.2 = 2 * (k * mp.2) + mp.2 := by ring
  omega

private lemma dgaSigma_mem {R : Type*} [Ring R] (D : BigradedDGA R)
    {m : ℤ} {p : ℕ} {x : R} (hx : x ∈ D.part m p) :
    dgaSigma D x ∈ D.part m p := by
  rw [dgaSigma_of_mem D hx]
  exact (D.part m p).zsmul_mem hx _

private lemma dga_proj_d {R : Type*} [Ring R] (D : BigradedDGA R) (m : ℤ) (p : ℕ) (x : R) :
    D.proj m p (D.d x) = D.d (D.proj m (p + 1) x) := by
  obtain ⟨s, hs⟩ := D.sum_proj x
  conv_lhs => rw [hs, map_sum, map_sum]
  conv_rhs => rw [hs, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro mp _
  rw [D.proj_of_mem (D.d_mem (D.proj_mem mp.1 mp.2 x)),
    D.proj_of_mem (D.proj_mem mp.1 mp.2 x)]
  rcases mp with ⟨m', p'⟩
  cases p' with
  | zero =>
    simp [D.d_zero_deg (D.proj_mem m' 0 x)]
  | succ p' =>
    simp only [Nat.add_sub_cancel, Nat.succ.injEq]
    split_ifs <;> simp

/-! #### Case 1: Even `q` — Exterior Tate Adjunction `R⟨T | dT = z⟩` -/

private structure TateExt (R : Type*) where
  fst : R
  snd : R

private noncomputable abbrev tateExtRing {R : Type*} [Ring R] (D : BigradedDGA R) :
    Ring (TateExt R) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  add_assoc x y z := by cases x; cases y; cases z; exact congrArg₂ TateExt.mk (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0⟩
  zero_add x := by cases x; exact congrArg₂ TateExt.mk (zero_add _) (zero_add _)
  add_zero x := by cases x; exact congrArg₂ TateExt.mk (add_zero _) (add_zero _)
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  nsmul_zero x := by cases x; exact congrArg₂ TateExt.mk (AddMonoid.nsmul_zero _) (AddMonoid.nsmul_zero _)
  nsmul_succ n x := by cases x; exact congrArg₂ TateExt.mk (AddMonoid.nsmul_succ _ _) (AddMonoid.nsmul_succ _ _)
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst + -y.fst, x.snd + -y.snd⟩
  sub_eq_add_neg _ _ := rfl
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul_zero' x := by cases x; exact congrArg₂ TateExt.mk (SubNegMonoid.zsmul_zero' _) (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' n x := by cases x; exact congrArg₂ TateExt.mk (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' n x := by cases x; exact congrArg₂ TateExt.mk (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel x := by cases x; exact congrArg₂ TateExt.mk (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := by cases x; cases y; exact congrArg₂ TateExt.mk (add_comm _ _) (add_comm _ _)
  mul x y := ⟨x.fst * y.fst, x.fst * y.snd + x.snd * dgaSigma D y.fst⟩
  left_distrib x y z := by
    cases x with | mk x0 x1 =>
    cases y with | mk y0 y1 =>
    cases z with | mk z0 z1 =>
    refine congrArg₂ TateExt.mk (mul_add x0 y0 z0) ?_
    change x0 * (y1 + z1) + x1 * dgaSigma D (y0 + z0) =
      (x0 * y1 + x1 * dgaSigma D y0) + (x0 * z1 + x1 * dgaSigma D z0)
    rw [mul_add, dgaSigma_add, mul_add]; abel
  right_distrib x y z := by
    cases x with | mk x0 x1 =>
    cases y with | mk y0 y1 =>
    cases z with | mk z0 z1 =>
    refine congrArg₂ TateExt.mk (add_mul x0 y0 z0) ?_
    change (x0 + y0) * z1 + (x1 + y1) * dgaSigma D z0 =
      (x0 * z1 + x1 * dgaSigma D z0) + (y0 * z1 + y1 * dgaSigma D z0)
    rw [add_mul, add_mul]; abel
  zero_mul x := by
    cases x with | mk x0 x1 =>
    refine congrArg₂ TateExt.mk (zero_mul x0) ?_
    change 0 * x1 + 0 * dgaSigma D x0 = 0
    simp
  mul_zero x := by
    cases x with | mk x0 x1 =>
    refine congrArg₂ TateExt.mk (mul_zero x0) ?_
    change x0 * 0 + x1 * dgaSigma D 0 = 0
    simp [dgaSigma_zero]
  mul_assoc x y z := by
    cases x with | mk x0 x1 =>
    cases y with | mk y0 y1 =>
    cases z with | mk z0 z1 =>
    refine congrArg₂ TateExt.mk (mul_assoc x0 y0 z0) ?_
    change (x0 * y0) * z1 + (x0 * y1 + x1 * dgaSigma D y0) * dgaSigma D z0 =
      x0 * (y0 * z1 + y1 * dgaSigma D z0) + x1 * dgaSigma D (y0 * z0)
    rw [mul_add, add_mul, dgaSigma_mul, mul_assoc, mul_assoc, mul_assoc, add_assoc]
  one := ⟨1, 0⟩
  one_mul x := by
    cases x with | mk x0 x1 =>
    refine congrArg₂ TateExt.mk (one_mul x0) ?_
    change 1 * x1 + 0 * dgaSigma D x0 = x1
    simp
  mul_one x := by
    cases x with | mk x0 x1 =>
    refine congrArg₂ TateExt.mk (mul_one x0) ?_
    change x0 * 0 + x1 * dgaSigma D 1 = x1
    simp [dgaSigma_one]

private lemma tate_even {R : Type u} [Ring R] (D : BigradedDGA R) (m : ℤ) (q : ℕ) (z : R)
    (hz : z ∈ D.part m q) (hdz : D.d z = 0) (hq : Even q) :
    ∃ (R' : Type u) (_ : Ring R') (D' : BigradedDGA R') (ι : R →+* R'),
      (∀ x, D'.d (ι x) = ι (D.d x)) ∧
      (∀ m' p' x, x ∈ D.part m' p' → ι x ∈ D'.part m' p') ∧
      (∃ t ∈ D'.part m (q + 1), D'.d t = ι z) ∧
      (∀ m' i, i ≤ q → ∀ y ∈ D'.part m' i, D'.d y = 0 →
        ∃ x ∈ D.part m' i, D.d x = 0 ∧ ι x = y) ∧
      (∀ m' i, i < q → ∀ x ∈ D.part m' i,
        (∃ u ∈ D'.part m' (i + 1), D'.d u = ι x) →
        ∃ v ∈ D.part m' (i + 1), D.d v = x) := by
  let _instE : Ring (TateExt R) := tateExtRing D
  let fstHom : TateExt R →+ R := ⟨⟨TateExt.fst, rfl⟩, fun _ _ => rfl⟩
  let sndHom : TateExt R →+ R := ⟨⟨TateExt.snd, rfl⟩, fun _ _ => rfl⟩
  have hfst_zsmul : ∀ (n : ℤ) (x : TateExt R), (n • x).fst = n • x.fst :=
    fun n x => map_zsmul fstHom n x
  have hsnd_zsmul : ∀ (n : ℤ) (x : TateExt R), (n • x).snd = n • x.snd :=
    fun n x => map_zsmul sndHom n x
  let partE : ℤ → ℕ → AddSubgroup (TateExt R) := fun m' p' =>
    { carrier := {x | x.fst ∈ D.part m' p' ∧
        if q + 1 ≤ p' then x.snd ∈ D.part (m' - m) (p' - (q + 1)) else x.snd = 0}
      zero_mem' := ⟨(D.part m' p').zero_mem, by
        split_ifs
        · exact (D.part _ _).zero_mem
        · rfl⟩
      add_mem' := fun {x y} hx hy => ⟨(D.part m' p').add_mem hx.1 hy.1, by
        split_ifs with h
        · exact (D.part _ _).add_mem (by simpa [h] using hx.2) (by simpa [h] using hy.2)
        · have hx2 : x.snd = 0 := by simpa [h] using hx.2
          have hy2 : y.snd = 0 := by simpa [h] using hy.2
          change x.snd + y.snd = 0; rw [hx2, hy2, add_zero]⟩
      neg_mem' := fun {x} hx => ⟨(D.part m' p').neg_mem hx.1, by
        split_ifs with h
        · exact (D.part _ _).neg_mem (by simpa [h] using hx.2)
        · have hx2 : x.snd = 0 := by simpa [h] using hx.2
          change -x.snd = 0; rw [hx2, neg_zero]⟩ }
  let projE : ℤ → ℕ → TateExt R →+ TateExt R := fun m' p' =>
    { toFun := fun x =>
        ⟨D.proj m' p' x.fst, if q + 1 ≤ p' then D.proj (m' - m) (p' - (q + 1)) x.snd else 0⟩
      map_zero' := by
        refine congrArg₂ TateExt.mk (map_zero _) ?_
        change (if q + 1 ≤ p' then D.proj (m' - m) (p' - (q + 1)) 0 else 0) = 0
        split_ifs <;> simp
      map_add' := fun x y => by
        exact congrArg₂ TateExt.mk (map_add _ x.fst y.fst)
          (by split_ifs; exact map_add _ x.snd y.snd; exact (add_zero 0).symm) }
  let dE : TateExt R →+ TateExt R :=
    { toFun := fun x => ⟨D.d x.fst + dgaSigma D x.snd * z, D.d x.snd⟩
      map_zero' := congrArg₂ TateExt.mk
        (by change D.d 0 + dgaSigma D 0 * z = 0; simp [dgaSigma_zero]) (map_zero _)
      map_add' := fun x y =>
        congrArg₂ TateExt.mk
          (by change D.d (x.fst + y.fst) + dgaSigma D (x.snd + y.snd) * z =
                (D.d x.fst + dgaSigma D x.snd * z) + (D.d y.fst + dgaSigma D y.snd * z)
              rw [map_add, dgaSigma_add, add_mul]; abel)
          (map_add _ _ _) }
  let D' : BigradedDGA (TateExt R) :=
    { part := partE
      proj := projE
      proj_mem := fun m' p' x => ⟨D.proj_mem m' p' x.fst, by
        change if q + 1 ≤ p' then
          (if q + 1 ≤ p' then D.proj (m' - m) (p' - (q + 1)) x.snd else 0) ∈ D.part _ _
          else (if q + 1 ≤ p' then D.proj (m' - m) (p' - (q + 1)) x.snd else 0) = 0
        split_ifs with h
        · exact D.proj_mem _ _ _
        · rfl⟩
      proj_of_mem := fun {m₁ p₁ m₂ p₂ x} hx => by
        have h1 := D.proj_of_mem (m' := m₂) (p' := p₂) hx.1
        split_ifs with hmp
        · rcases hmp with ⟨rfl, rfl⟩
          cases x with | mk x0 x1 =>
          change TateExt.mk _ _ = TateExt.mk x0 x1
          congr 1
          · simpa using h1
          · split_ifs with hq1
            · have hx2 : x1 ∈ D.part (m₂ - m) (p₂ - (q + 1)) := by simpa [hq1] using hx.2
              simpa using D.proj_of_mem (m' := m₂ - m) (p' := p₂ - (q + 1)) hx2
            · exact (by simpa [hq1] using hx.2 : x1 = 0).symm
        · cases x with | mk x0 x1 =>
          change TateExt.mk _ _ = TateExt.mk 0 0
          congr 1
          · simpa [hmp] using h1
          · split_ifs with hq2
            · by_cases hq1 : q + 1 ≤ p₁
              · have hx2 : x1 ∈ D.part (m₁ - m) (p₁ - (q + 1)) := by simpa [hq1] using hx.2
                rw [D.proj_of_mem hx2, if_neg]
                intro ⟨hm, hp⟩; apply hmp; constructor <;> omega
              · have hx2 : x1 = 0 := by simpa [hq1] using hx.2
                rw [hx2, map_zero]
            · rfl
      sum_proj := fun x => by
        classical
        cases x with | mk x0 x1 =>
        obtain ⟨s0, hs0⟩ := D.sum_proj x0
        obtain ⟨s1, hs1⟩ := D.sum_proj x1
        let s := s0 ∪ s1.image (fun mp => (mp.1 + m, mp.2 + (q + 1)))
        refine ⟨s, ?_⟩
        have hfst_sum : (∑ mp ∈ s, projE mp.1 mp.2 ⟨x0, x1⟩).fst =
            ∑ mp ∈ s, D.proj mp.1 mp.2 x0 := map_sum fstHom _ s
        have hsnd_sum : (∑ mp ∈ s, projE mp.1 mp.2 ⟨x0, x1⟩).snd =
            ∑ mp ∈ s, (if q + 1 ≤ mp.2 then D.proj (mp.1 - m) (mp.2 - (q + 1)) x1 else 0) :=
          map_sum sndHom _ s
        cases hsum_eq : ∑ mp ∈ s, projE mp.1 mp.2 ⟨x0, x1⟩ with | mk y0 y1 =>
        rw [hsum_eq] at hfst_sum hsnd_sum
        dsimp at hfst_sum hsnd_sum
        congr 1
        · rw [hfst_sum]
          conv_lhs => rw [hs0]
          apply Finset.sum_subset Finset.subset_union_left
          intro mp _ hnot
          exact proj_eq_zero_of_notMem D hs0 hnot
        · rw [hsnd_sum]
          have hsub :
              ∑ mp ∈ s, (if q + 1 ≤ mp.2 then D.proj (mp.1 - m) (mp.2 - (q + 1)) x1 else 0) =
              ∑ mp ∈ s1.image (fun mp => (mp.1 + m, mp.2 + (q + 1))),
                (if q + 1 ≤ mp.2 then D.proj (mp.1 - m) (mp.2 - (q + 1)) x1 else 0) := by
            symm
            apply Finset.sum_subset Finset.subset_union_right
            intro mp _ hnot
            split_ifs with hq2
            · refine proj_eq_zero_of_notMem D hs1 (mp := (mp.1 - m, mp.2 - (q + 1))) ?_
              intro hmem
              apply hnot
              refine Finset.mem_image.mpr ⟨(mp.1 - m, mp.2 - (q + 1)), hmem, ?_⟩
              ext <;> dsimp <;> omega
            · rfl
          rw [hsub, Finset.sum_image]
          · conv_lhs => rw [hs1]
            apply Finset.sum_congr rfl
            intro mp _
            simp [show q + 1 ≤ mp.2 + (q + 1) by omega]
          · intro a _ b _ h
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            dsimp at h1 h2
            ext <;> omega
      one_mem := ⟨D.one_mem, by change if q + 1 ≤ 0 then _ else (0 : R) = 0; simp⟩
      mul_mem := fun {m₁ p₁ m₂ p₂ x y} hx hy => by
        constructor
        · exact D.mul_mem hx.1 hy.1
        · change if q + 1 ≤ p₁ + p₂ then
            x.fst * y.snd + x.snd * dgaSigma D y.fst ∈ D.part (m₁ + m₂ - m) (p₁ + p₂ - (q + 1))
            else x.fst * y.snd + x.snd * dgaSigma D y.fst = 0
          split_ifs with hq12
          · apply (D.part _ _).add_mem
            · by_cases hq2 : q + 1 ≤ p₂
              · have hy2 : y.snd ∈ D.part (m₂ - m) (p₂ - (q + 1)) := by simpa [hq2] using hy.2
                have hmul := D.mul_mem hx.1 hy2
                have hm : m₁ + (m₂ - m) = m₁ + m₂ - m := by omega
                have hp : p₁ + (p₂ - (q + 1)) = p₁ + p₂ - (q + 1) := by omega
                rwa [hm, hp] at hmul
              · have hy2 : y.snd = 0 := by simpa [hq2] using hy.2
                rw [hy2, mul_zero]; exact (D.part _ _).zero_mem
            · by_cases hq1 : q + 1 ≤ p₁
              · have hx2 : x.snd ∈ D.part (m₁ - m) (p₁ - (q + 1)) := by simpa [hq1] using hx.2
                have hmul := D.mul_mem hx2 (dgaSigma_mem D hy.1)
                have hm : m₁ - m + m₂ = m₁ + m₂ - m := by omega
                have hp : p₁ - (q + 1) + p₂ = p₁ + p₂ - (q + 1) := by omega
                rwa [hm, hp] at hmul
              · have hx2 : x.snd = 0 := by simpa [hq1] using hx.2
                rw [hx2, zero_mul]; exact (D.part _ _).zero_mem
          · have hq1 : ¬ q + 1 ≤ p₁ := by omega
            have hq2 : ¬ q + 1 ≤ p₂ := by omega
            have hx2 : x.snd = 0 := by simpa [hq1] using hx.2
            have hy2 : y.snd = 0 := by simpa [hq2] using hy.2
            rw [hx2, hy2, mul_zero, zero_mul, add_zero]
      mul_comm_graded := fun {m₁ p₁ m₂ p₂ x y} hx hy => by
        cases x with | mk x0 x1 =>
        cases y with | mk y0 y1 =>
        have hfst : ((⟨x0, x1⟩ : TateExt R) * ⟨y0, y1⟩).fst =
            (((-1 : ℤ) ^ (p₁ * p₂)) • ((⟨y0, y1⟩ : TateExt R) * ⟨x0, x1⟩)).fst := by
          rw [hfst_zsmul]; exact D.mul_comm_graded hx.1 hy.1
        have hsnd : ((⟨x0, x1⟩ : TateExt R) * ⟨y0, y1⟩).snd =
            (((-1 : ℤ) ^ (p₁ * p₂)) • ((⟨y0, y1⟩ : TateExt R) * ⟨x0, x1⟩)).snd := by
          rw [hsnd_zsmul]
          change x0 * y1 + x1 * dgaSigma D y0 =
            ((-1 : ℤ) ^ (p₁ * p₂)) • (y0 * x1 + y1 * dgaSigma D x0)
          rw [smul_add, add_comm (((-1 : ℤ) ^ (p₁ * p₂)) • (y0 * x1))]
          congr 1
          · by_cases hq2 : q + 1 ≤ p₂
            · have hy2 : y1 ∈ D.part (m₂ - m) (p₂ - (q + 1)) := by simpa [hq2] using hy.2
              have hx1' : x0 ∈ D.part m₁ p₁ := hx.1
              rw [dgaSigma_of_mem D hx1', mul_smul_comm, neg_one_pow_add_zsmul,
                D.mul_comm_graded hx1' hy2]
              congr 1
              apply neg_one_pow_eq_of_mod_two
              rcases hq with ⟨k, rfl⟩
              have h1 : p₁ * p₂ + p₁ = p₁ * (p₂ - (k + k + 1)) + p₁ * (2 * k + 2) := by
                have : p₂ = (p₂ - (k + k + 1)) + (2 * k + 1) := by omega
                calc p₁ * p₂ + p₁ = p₁ * (p₂ + 1) := by ring
                  _ = p₁ * ((p₂ - (k + k + 1)) + (2 * k + 2)) := by congr 1; omega
                  _ = p₁ * (p₂ - (k + k + 1)) + p₁ * (2 * k + 2) := by ring
              have h2 : p₁ * (2 * k + 2) = 2 * (p₁ * (k + 1)) := by ring
              omega
            · have hy2 : y1 = 0 := by simpa [hq2] using hy.2
              simp [hy2]
          · by_cases hq1 : q + 1 ≤ p₁
            · have hx2 : x1 ∈ D.part (m₁ - m) (p₁ - (q + 1)) := by simpa [hq1] using hx.2
              have hy1' : y0 ∈ D.part m₂ p₂ := hy.1
              rw [dgaSigma_of_mem D hy1', mul_smul_comm, D.mul_comm_graded hx2 hy1',
                neg_one_pow_add_zsmul]
              congr 1
              apply neg_one_pow_eq_of_mod_two
              rcases hq with ⟨k, rfl⟩
              have h1 : p₂ + (p₁ - (k + k + 1)) * p₂ + (2 * k) * p₂ = p₁ * p₂ := by
                have : p₁ = (p₁ - (k + k + 1)) + (2 * k + 1) := by omega
                calc p₂ + (p₁ - (k + k + 1)) * p₂ + (2 * k) * p₂
                    = ((p₁ - (k + k + 1)) + (2 * k + 1)) * p₂ := by ring
                  _ = p₁ * p₂ := by rw [← this]
              have h2 : (2 * k) * p₂ = 2 * (k * p₂) := by ring
              omega
            · have hx2 : x1 = 0 := by simpa [hq1] using hx.2
              simp [hx2]
        cases hL : ((⟨x0, x1⟩ : TateExt R) * ⟨y0, y1⟩) with | mk l0 l1 =>
        cases hR : (((-1 : ℤ) ^ (p₁ * p₂)) • ((⟨y0, y1⟩ : TateExt R) * ⟨x0, x1⟩)) with | mk r0 r1 =>
        rw [hL, hR] at hfst hsnd
        exact congrArg₂ TateExt.mk hfst hsnd
      mul_self_odd := fun {m₁ p₁ x} hp₁ hx => by
        cases x with | mk x0 x1 =>
        change TateExt.mk _ _ = TateExt.mk 0 0
        congr 1
        · exact D.mul_self_odd hp₁ hx.1
        · by_cases hq1 : q + 1 ≤ p₁
          · have hx2 : x1 ∈ D.part (m₁ - m) (p₁ - (q + 1)) := by simpa [hq1] using hx.2
            rw [dgaSigma_of_mem D hx.1, hp₁.neg_one_pow, neg_one_zsmul, mul_neg,
              D.mul_comm_graded hx2 hx.1]
            have hev : Even ((p₁ - (q + 1)) * p₁) := by
              rcases hq with ⟨k, rfl⟩
              rcases hp₁ with ⟨l, rfl⟩
              exact Even.mul_right ⟨l - k, by omega⟩ _
            rw [hev.neg_one_pow, one_zsmul, add_neg_cancel]
          · have hx2 : x1 = 0 := by simpa [hq1] using hx.2
            simp [hx2]
      d := dE
      d_d := fun x => by
        cases x with | mk x0 x1 =>
        refine congrArg₂ TateExt.mk ?_ (D.d_d x1)
        change D.d (D.d x0 + dgaSigma D x1 * z) + dgaSigma D (D.d x1) * z = 0
        rw [map_add, D.d_d, zero_add, dga_d_mul_global, hdz, mul_zero, add_zero,
          dga_d_dgaSigma, neg_mul, neg_add_cancel]
      d_mem := fun {m₁ p₁ x} hx => by
        constructor
        · apply (D.part m₁ (p₁ - 1)).add_mem (D.d_mem hx.1)
          by_cases hq1 : q + 1 ≤ p₁
          · have hx2 : x.snd ∈ D.part (m₁ - m) (p₁ - (q + 1)) := by simpa [hq1] using hx.2
            have hmul := D.mul_mem (dgaSigma_mem D hx2) hz
            have hm : m₁ - m + m = m₁ := by omega
            have hp : p₁ - (q + 1) + q = p₁ - 1 := by omega
            rwa [hm, hp] at hmul
          · have hx2 : x.snd = 0 := by simpa [hq1] using hx.2
            rw [hx2, dgaSigma_zero, zero_mul]; exact (D.part _ _).zero_mem
        · change if q + 1 ≤ p₁ - 1 then D.d x.snd ∈ D.part (m₁ - m) (p₁ - 1 - (q + 1))
            else D.d x.snd = 0
          split_ifs with hq2
          · have hq1 : q + 1 ≤ p₁ := by omega
            have hx2 : x.snd ∈ D.part (m₁ - m) (p₁ - (q + 1)) := by simpa [hq1] using hx.2
            have hd := D.d_mem hx2
            have hp : p₁ - (q + 1) - 1 = p₁ - 1 - (q + 1) := by omega
            rwa [hp] at hd
          · by_cases hq1 : q + 1 ≤ p₁
            · have hp1 : p₁ = q + 1 := by omega
              have hx2 : x.snd ∈ D.part (m₁ - m) 0 := by
                have := hx.2; rw [if_pos hq1, hp1, Nat.sub_self] at this; exact this
              exact D.d_zero_deg hx2
            · have hx2 : x.snd = 0 := by simpa [hq1] using hx.2
              rw [hx2, map_zero]
      d_zero_deg := fun {m₁ x} hx => by
        cases x with | mk x0 x1 =>
        have hx2 : x1 = 0 := by simpa using hx.2
        change TateExt.mk _ _ = TateExt.mk 0 0
        rw [hx2, D.d_zero_deg hx.1, dgaSigma_zero, zero_mul, add_zero, map_zero]
      d_mul := fun {m₁ p₁ x} y hx => by
        cases x with | mk x0 x1 =>
        cases y with | mk y0 y1 =>
        have hsx1 : dgaSigma D x1 = -(((-1 : ℤ) ^ p₁) • x1) := by
          by_cases hq1 : q + 1 ≤ p₁
          · have hx2 : x1 ∈ D.part (m₁ - m) (p₁ - (q + 1)) := by simpa [hq1] using hx.2
            rw [dgaSigma_of_mem D hx2, ← neg_zsmul]
            congr 1
            have hodd : Odd ((p₁ - (q + 1)) + p₁) := by
              rcases hq with ⟨k, rfl⟩
              exact ⟨p₁ - k - 1, by omega⟩
            have h0 := neg_one_pow_add_neg_one_pow_eq_zero hodd
            omega
          · have hx2 : x1 = 0 := by simpa [hq1] using hx.2
            simp [hx2, dgaSigma_zero]
        have hsz : dgaSigma D z = z := by
          rw [dgaSigma_of_mem D hz, hq.neg_one_pow, one_zsmul]
        have hfst : (dE (⟨x0, x1⟩ * ⟨y0, y1⟩)).fst =
            (dE ⟨x0, x1⟩ * ⟨y0, y1⟩ + ((-1 : ℤ) ^ p₁) • (⟨x0, x1⟩ * dE ⟨y0, y1⟩)).fst := by
          change D.d (x0 * y0) + dgaSigma D (x0 * y1 + x1 * dgaSigma D y0) * z =
            (D.d x0 + dgaSigma D x1 * z) * y0 +
              (((-1 : ℤ) ^ p₁) • (⟨x0, x1⟩ * dE ⟨y0, y1⟩)).fst
          rw [hfst_zsmul]
          change D.d (x0 * y0) + dgaSigma D (x0 * y1 + x1 * dgaSigma D y0) * z =
            (D.d x0 + dgaSigma D x1 * z) * y0 +
              ((-1 : ℤ) ^ p₁) • (x0 * (D.d y0 + dgaSigma D y1 * z))
          rw [dga_d_mul_global, dgaSigma_add, dgaSigma_mul, dgaSigma_mul, dgaSigma_dgaSigma,
            dgaSigma_of_mem D hx.1, smul_mul_assoc, smul_mul_assoc, add_mul, mul_add, add_mul,
            smul_add, smul_mul_assoc]
          have hcomm : dgaSigma D x1 * y0 * z = dgaSigma D x1 * z * y0 := by
            rw [mul_assoc, mul_assoc, dga_mul_comm_even D hz hq y0]
          rw [hcomm, mul_assoc]
          abel
        have hsnd : (dE (⟨x0, x1⟩ * ⟨y0, y1⟩)).snd =
            (dE ⟨x0, x1⟩ * ⟨y0, y1⟩ + ((-1 : ℤ) ^ p₁) • (⟨x0, x1⟩ * dE ⟨y0, y1⟩)).snd := by
          change D.d (x0 * y1 + x1 * dgaSigma D y0) =
            ((D.d x0 + dgaSigma D x1 * z) * y1 + D.d x1 * dgaSigma D y0) +
              (((-1 : ℤ) ^ p₁) • (⟨x0, x1⟩ * dE ⟨y0, y1⟩)).snd
          rw [hsnd_zsmul]
          change D.d (x0 * y1 + x1 * dgaSigma D y0) =
            ((D.d x0 + dgaSigma D x1 * z) * y1 + D.d x1 * dgaSigma D y0) +
              ((-1 : ℤ) ^ p₁) • (x0 * D.d y1 + x1 * dgaSigma D (D.d y0 + dgaSigma D y1 * z))
          have hx0 : x0 ∈ D.part m₁ p₁ := hx.1
          rw [map_add, dga_d_mul_global, dga_d_mul_global, dga_d_dgaSigma,
            dgaSigma_of_mem D hx0, smul_mul_assoc, hsx1, neg_mul, mul_neg, neg_neg,
            smul_mul_assoc, dgaSigma_add, dgaSigma_mul, dgaSigma_dgaSigma, hsz,
            add_mul, mul_add, smul_add, smul_add]
          have hcancel : dgaSigma D x1 * z * y1 + ((-1 : ℤ) ^ p₁) • (x1 * (y1 * z)) = 0 := by
            rw [hsx1, neg_mul, neg_mul, smul_mul_assoc, smul_mul_assoc,
              mul_assoc, dga_mul_comm_even D hz hq y1, neg_add_cancel]
          have h1 : D.d x0 * y1 + ((-1 : ℤ) ^ p₁) • (x0 * D.d y1) +
              (D.d x1 * dgaSigma D y0 + ((-1 : ℤ) ^ p₁) • (x1 * dgaSigma D (D.d y0))) =
              D.d x0 * y1 + D.d x1 * dgaSigma D y0 +
              ((-1 : ℤ) ^ p₁) • (x0 * D.d y1) +
              ((-1 : ℤ) ^ p₁) • (x1 * dgaSigma D (D.d y0)) +
              (dgaSigma D x1 * z * y1 + ((-1 : ℤ) ^ p₁) • (x1 * (y1 * z))) := by
            rw [hcancel, add_zero]; abel
          rw [h1, hsx1]; abel
        cases hL : dE (⟨x0, x1⟩ * ⟨y0, y1⟩) with | mk l0 l1 =>
        cases hR : dE ⟨x0, x1⟩ * ⟨y0, y1⟩ + ((-1 : ℤ) ^ p₁) • (⟨x0, x1⟩ * dE ⟨y0, y1⟩) with | mk r0 r1 =>
        rw [hL, hR] at hfst hsnd
        exact congrArg₂ TateExt.mk hfst hsnd }
  let ι : R →+* TateExt R :=
    { toFun := fun r => ⟨r, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by change TateExt.mk _ _ = TateExt.mk _ _; simp
      map_zero' := rfl
      map_add' := fun x y => by change TateExt.mk _ _ = TateExt.mk _ _; simp }
  refine ⟨TateExt R, inferInstance, D', ι, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine congrArg₂ TateExt.mk ?_ (map_zero _)
    change D.d x + dgaSigma D 0 * z = D.d x
    simp [dgaSigma_zero]
  · intro m' p' x hx
    refine ⟨hx, ?_⟩
    change if q + 1 ≤ p' then (0 : R) ∈ D.part (m' - m) (p' - (q + 1)) else (0 : R) = 0
    split_ifs
    · exact (D.part _ _).zero_mem
    · rfl
  · refine ⟨⟨0, 1⟩, ?_, ?_⟩
    · refine ⟨(D.part m (q + 1)).zero_mem, ?_⟩
      simp only [le_refl, ↓reduceIte, sub_self, Nat.sub_self]
      exact D.one_mem
    · refine congrArg₂ TateExt.mk ?_ (D.d_zero_deg D.one_mem)
      change D.d 0 + dgaSigma D 1 * z = z
      simp [dgaSigma_one]
  · intro m' i hi y hy hdy
    have hy2 : y.snd = 0 := by
      have h := hy.2
      rwa [if_neg (by omega)] at h
    refine ⟨y.fst, hy.1, ?_, ?_⟩
    · have h1 : (dE y).fst = 0 := congrArg TateExt.fst hdy
      dsimp [dE] at h1
      rwa [hy2, dgaSigma_zero, zero_mul, add_zero] at h1
    · cases y; simp at hy2; subst hy2; rfl
  · intro m' i hi x _ hu
    rcases hu with ⟨u, hu_mem, hdu⟩
    have hu2 : u.snd = 0 := by
      have h := hu_mem.2
      rwa [if_neg (by omega)] at h
    refine ⟨u.fst, hu_mem.1, ?_⟩
    have h1 : (dE u).fst = x := congrArg TateExt.fst hdu
    dsimp [dE] at h1
    rwa [hu2, dgaSigma_zero, zero_mul, add_zero] at h1

/-! #### Case 2: Odd `q` — Divided-Power Tate Adjunction `R⟨S | dS = z⟩` -/

private lemma choose_mul_assoc_nat (a b c : ℕ) :
    Nat.choose (a + b) a * Nat.choose (a + b + c) (a + b) =
      Nat.choose (b + c) b * Nat.choose (a + (b + c)) a := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show a + b ≤ a + b + c by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show b ≤ b + c by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + (b + c) by omega)
  simp only [Nat.add_sub_cancel_left] at h1 h2 h3 h4
  have hpos : 0 < a.factorial * b.factorial * c.factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc Nat.choose (a + b) a * Nat.choose (a + b + c) (a + b) * (a.factorial * b.factorial * c.factorial)
      = (Nat.choose (a + b) a * a.factorial * b.factorial) * (Nat.choose (a + b + c) (a + b) * c.factorial) := by ring
    _ = (a + b).factorial * (Nat.choose (a + b + c) (a + b) * c.factorial) := by rw [h1]
    _ = Nat.choose (a + b + c) (a + b) * (a + b).factorial * c.factorial := by ring
    _ = (a + b + c).factorial := h2
    _ = (a + (b + c)).factorial := by rw [add_assoc]
    _ = Nat.choose (a + (b + c)) a * a.factorial * (b + c).factorial := h4.symm
    _ = Nat.choose (a + (b + c)) a * a.factorial * (Nat.choose (b + c) b * b.factorial * c.factorial) := by rw [h3]
    _ = Nat.choose (b + c) b * Nat.choose (a + (b + c)) a * (a.factorial * b.factorial * c.factorial) := by ring

private lemma choose_comm_add (a b : ℕ) :
    Nat.choose (a + b) a = Nat.choose (b + a) b := by
  rw [add_comm b a]
  simpa [Nat.add_sub_cancel_left] using (Nat.choose_symm (show a ≤ a + b by omega)).symm

private structure TateDP (R : Type*) [Zero R] where
  val : ℕ →₀ R

private noncomputable def tateDPMul {R : Type*} [Ring R] (f g : ℕ →₀ R) : ℕ →₀ R :=
  f.sum fun a r => g.sum fun b s =>
    Finsupp.single (a + b) ((Nat.choose (a + b) a) • (r * s))

private lemma tateDPMul_single {R : Type*} [Ring R] (a b : ℕ) (r s : R) :
    tateDPMul (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a + b) ((Nat.choose (a + b) a) • (r * s)) := by
  unfold tateDPMul
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private lemma tateDPMul_zero_left {R : Type*} [Ring R] (g : ℕ →₀ R) :
    tateDPMul (0 : ℕ →₀ R) g = 0 := by
  simp [tateDPMul]

private lemma tateDPMul_zero_right {R : Type*} [Ring R] (f : ℕ →₀ R) :
    tateDPMul f (0 : ℕ →₀ R) = 0 := by
  simp [tateDPMul]

private lemma tateDPMul_add_left {R : Type*} [Ring R] (f₁ f₂ g : ℕ →₀ R) :
    tateDPMul (f₁ + f₂) g = tateDPMul f₁ g + tateDPMul f₂ g := by
  unfold tateDPMul
  rw [Finsupp.sum_add_index']
  · intro a; simp
  · intro a r₁ r₂
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intro b _
    rw [add_mul, smul_add, Finsupp.single_add]

private lemma tateDPMul_add_right {R : Type*} [Ring R] (f g₁ g₂ : ℕ →₀ R) :
    tateDPMul f (g₁ + g₂) = tateDPMul f g₁ + tateDPMul f g₂ := by
  unfold tateDPMul
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro a _
  rw [Finsupp.sum_add_index']
  · intro b; simp
  · intro b s₁ s₂
    rw [mul_add, smul_add, Finsupp.single_add]

private lemma tateDPMul_one_left {R : Type*} [Ring R] (g : ℕ →₀ R) :
    tateDPMul (Finsupp.single 0 (1 : R)) g = g := by
  unfold tateDPMul
  rw [Finsupp.sum_single_index (by simp)]
  simp only [zero_add, Nat.choose_zero_right, one_nsmul, one_mul]
  exact Finsupp.sum_single g

private lemma tateDPMul_one_right {R : Type*} [Ring R] (f : ℕ →₀ R) :
    tateDPMul f (Finsupp.single 0 (1 : R)) = f := by
  unfold tateDPMul
  have h : (fun a r => (Finsupp.single 0 (1 : R)).sum fun b s =>
      Finsupp.single (a + b) ((Nat.choose (a + b) a) • (r * s))) =
      fun a r => Finsupp.single a r := by
    ext a r n
    rw [Finsupp.sum_single_index (by simp)]
    simp
  rw [h]
  exact Finsupp.sum_single f

private lemma tateDPMul_assoc {R : Type*} [Ring R] (f g h : ℕ →₀ R) :
    tateDPMul (tateDPMul f g) h = tateDPMul f (tateDPMul g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [tateDPMul_zero_left]
  | add f₁ f₂ ih₁ ih₂ => simp [tateDPMul_add_left, ih₁, ih₂]
  | single a r =>
    induction g using Finsupp.induction_linear with
    | zero => simp [tateDPMul_zero_left, tateDPMul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => simp [tateDPMul_add_left, tateDPMul_add_right, ih₁, ih₂]
    | single b s =>
      induction h using Finsupp.induction_linear with
      | zero => simp [tateDPMul_zero_right]
      | add h₁ h₂ ih₁ ih₂ => simp [tateDPMul_add_right, ih₁, ih₂]
      | single c t =>
        simp only [tateDPMul_single, smul_mul_assoc, mul_smul_comm, ← mul_nsmul', mul_assoc]
        have hch : Nat.choose (a + b + c) (a + b) * Nat.choose (a + b) a =
            Nat.choose (a + (b + c)) a * Nat.choose (b + c) b := by
          rw [mul_comm, choose_mul_assoc_nat, mul_comm]
        rw [add_assoc a b c] at hch ⊢
        rw [hch]

private noncomputable instance tateDPRing (R : Type*) [Ring R] : Ring (TateDP R) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg TateDP.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg TateDP.mk (zero_add x.val)
  add_zero x := congrArg TateDP.mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg TateDP.mk (AddMonoid.nsmul_zero x.val)
  nsmul_succ n x := congrArg TateDP.mk (AddMonoid.nsmul_succ n x.val)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val + -y.val⟩
  sub_eq_add_neg _ _ := rfl
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg TateDP.mk (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := congrArg TateDP.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg TateDP.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg TateDP.mk (neg_add_cancel x.val)
  add_comm x y := congrArg TateDP.mk (add_comm x.val y.val)
  mul x y := ⟨tateDPMul x.val y.val⟩
  left_distrib x y z := congrArg TateDP.mk (tateDPMul_add_right x.val y.val z.val)
  right_distrib x y z := congrArg TateDP.mk (tateDPMul_add_left x.val y.val z.val)
  zero_mul x := congrArg TateDP.mk (tateDPMul_zero_left x.val)
  mul_zero x := congrArg TateDP.mk (tateDPMul_zero_right x.val)
  mul_assoc x y z := congrArg TateDP.mk (tateDPMul_assoc x.val y.val z.val)
  one := ⟨Finsupp.single 0 1⟩
  one_mul x := congrArg TateDP.mk (tateDPMul_one_left x.val)
  mul_one x := congrArg TateDP.mk (tateDPMul_one_right x.val)

private noncomputable def tateDPDiff {R : Type*} [Ring R] (D : BigradedDGA R) (z : R)
    (f : ℕ →₀ R) : ℕ →₀ R :=
  f.sum fun n r =>
    Finsupp.single n (D.d r) +
      if n = 0 then 0 else Finsupp.single (n - 1) (dgaSigma D r * z)

private lemma tateDPDiff_single {R : Type*} [Ring R] (D : BigradedDGA R) (z : R) (n : ℕ) (r : R) :
    tateDPDiff D z (Finsupp.single n r) =
      Finsupp.single n (D.d r) +
        if n = 0 then 0 else Finsupp.single (n - 1) (dgaSigma D r * z) := by
  unfold tateDPDiff
  rw [Finsupp.sum_single_index]
  simp [dgaSigma_zero]

private lemma tateDPDiff_zero {R : Type*} [Ring R] (D : BigradedDGA R) (z : R) :
    tateDPDiff D z 0 = 0 := by
  simp [tateDPDiff]

private lemma tateDPDiff_add {R : Type*} [Ring R] (D : BigradedDGA R) (z : R) (f g : ℕ →₀ R) :
    tateDPDiff D z (f + g) = tateDPDiff D z f + tateDPDiff D z g := by
  unfold tateDPDiff
  rw [Finsupp.sum_add_index']
  · intro n; simp [dgaSigma_zero]
  · intro n r₁ r₂
    simp only [map_add, dgaSigma_add, add_mul, Finsupp.single_add]
    split_ifs <;> abel

private lemma tateDPDiff_apply {R : Type*} [Ring R] (D : BigradedDGA R) (z : R)
    (f : ℕ →₀ R) (n : ℕ) :
    tateDPDiff D z f n = D.d (f n) + dgaSigma D (f (n + 1)) * z := by
  induction f using Finsupp.induction_linear with
  | zero => simp [tateDPDiff_zero, dgaSigma_zero]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [tateDPDiff_add, Finsupp.add_apply, ih₁, ih₂]
    simp only [Finsupp.add_apply, map_add, dgaSigma_add, add_mul]
    abel
  | single k r =>
    rw [tateDPDiff_single, Finsupp.add_apply]
    cases k with
    | zero =>
      simp only [↓reduceIte, Finsupp.zero_apply, add_zero, Finsupp.single_apply]
      have hne : (0 : ℕ) ≠ n + 1 := Nat.succ_ne_zero n |>.symm
      rw [if_neg hne, dgaSigma_zero, zero_mul, add_zero]
      split_ifs <;> simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Finsupp.single_apply,
        Nat.succ.injEq]
      split_ifs with h1 h2 <;> simp [dgaSigma_zero]

private lemma tateDPDiff_tateDPDiff {R : Type*} [Ring R] (D : BigradedDGA R)
    {m q : _} {z : R} (hz : z ∈ D.part m q) (hdz : D.d z = 0) (hq : Odd q) (f : ℕ →₀ R) :
    tateDPDiff D z (tateDPDiff D z f) = 0 := by
  ext n
  rw [tateDPDiff_apply, tateDPDiff_apply, tateDPDiff_apply, Finsupp.zero_apply]
  rw [map_add, D.d_d, zero_add, dga_d_mul_global, hdz, mul_zero, add_zero,
    dga_d_dgaSigma, dgaSigma_add, dgaSigma_mul, dgaSigma_dgaSigma,
    dgaSigma_of_mem D hz, hq.neg_one_pow, neg_one_zsmul,
    mul_neg, add_mul, neg_mul, neg_mul, mul_assoc, D.mul_self_odd hq hz, mul_zero,
    neg_zero, add_zero, neg_add_cancel]

private lemma tateDPDiff_tateDPMul_single {R : Type*} [Ring R] (D : BigradedDGA R)
    {m q : _} {z : R} (hz : z ∈ D.part m q) (hq : Odd q)
    (a b : ℕ) (r s : R) :
    tateDPDiff D z (tateDPMul (Finsupp.single a r) (Finsupp.single b s)) =
      tateDPMul (tateDPDiff D z (Finsupp.single a r)) (Finsupp.single b s) +
      tateDPMul (Finsupp.single a (dgaSigma D r)) (tateDPDiff D z (Finsupp.single b s)) := by
  rw [tateDPMul_single, tateDPDiff_single, tateDPDiff_single, tateDPDiff_single]
  rw [tateDPMul_add_left, tateDPMul_add_right, tateDPMul_single, tateDPMul_single]
  rw [map_nsmul, dga_d_mul_global, smul_add, Finsupp.single_add,
    dgaSigma_nsmul, dgaSigma_mul, smul_mul_assoc, mul_assoc,
    dga_sigma_mul_odd D hz hq s, ← mul_assoc]
  cases a with
  | zero =>
    cases b with
    | zero =>
      simp [tateDPMul_zero_left, tateDPMul_zero_right]
    | succ b =>
      simp only [zero_add, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        tateDPMul_zero_left, add_zero, tateDPMul_single, Nat.choose_zero_right,
        one_nsmul]
      rw [mul_assoc (dgaSigma D r) z s, ← dga_sigma_mul_odd D hz hq s]
      abel
  | succ a =>
    cases b with
    | zero =>
      simp only [add_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        tateDPMul_zero_right, add_zero, tateDPMul_single, Nat.choose_self, one_nsmul]
      abel
    | succ b =>
      have ha0 : a + 1 ≠ 0 := Nat.succ_ne_zero a
      have hb0 : b + 1 ≠ 0 := Nat.succ_ne_zero b
      have hab0 : a + 1 + (b + 1) ≠ 0 := by omega
      simp only [ha0, hb0, hab0, ↓reduceIte, Nat.add_sub_cancel, tateDPMul_single]
      have hch : Nat.choose (a + 1 + (b + 1)) (a + 1) =
          Nat.choose (a + (b + 1)) a + Nat.choose (a + 1 + b) (a + 1) := by
        have h1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
        have h2 : a + (b + 1) = a + b + 1 := by omega
        have h3 : a + 1 + b = a + b + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ]
      have hidx : a + 1 + (b + 1) - 1 = a + (b + 1) := by omega
      have hidx' : a + 1 + b = a + (b + 1) := by omega
      rw [hch, hidx, hidx', add_nsmul, Finsupp.single_add,
        mul_assoc (dgaSigma D r) z s, ← dga_sigma_mul_odd D hz hq s, ← mul_assoc]
      simp only [add_nsmul, Finsupp.single_add]
      abel

private lemma tate_odd {R : Type u} [Ring R] (D : BigradedDGA R) (m : ℤ) (q : ℕ) (z : R)
    (hz : z ∈ D.part m q) (hdz : D.d z = 0) (hq : Odd q) :
    ∃ (R' : Type u) (_ : Ring R') (D' : BigradedDGA R') (ι : R →+* R'),
      (∀ x, D'.d (ι x) = ι (D.d x)) ∧
      (∀ m' p' x, x ∈ D.part m' p' → ι x ∈ D'.part m' p') ∧
      (∃ t ∈ D'.part m (q + 1), D'.d t = ι z) ∧
      (∀ m' i, i ≤ q → ∀ y ∈ D'.part m' i, D'.d y = 0 →
        ∃ x ∈ D.part m' i, D.d x = 0 ∧ ι x = y) ∧
      (∀ m' i, i < q → ∀ x ∈ D.part m' i,
        (∃ u ∈ D'.part m' (i + 1), D'.d u = ι x) →
        ∃ v ∈ D.part m' (i + 1), D.d v = x) := by
  have hq1_even : Even (q + 1) := hq.add_one
  let partP : ℤ → ℕ → AddSubgroup (TateDP R) := fun m' p' =>
    { carrier := {x | ∀ n : ℕ,
        if n * (q + 1) ≤ p' then
          x.val n ∈ D.part (m' - (n : ℤ) * m) (p' - n * (q + 1))
        else x.val n = 0}
      zero_mem' := fun n => by
        change if n * (q + 1) ≤ p' then (0 : ℕ →₀ R) n ∈ _ else (0 : ℕ →₀ R) n = 0
        split_ifs <;> simp [(D.part _ _).zero_mem]
      add_mem' := fun {x y} hx hy n => by
        specialize hx n; specialize hy n
        split_ifs at hx hy ⊢
        · exact (D.part _ _).add_mem hx hy
        · change x.val n + y.val n = 0; rw [hx, hy, add_zero]
      neg_mem' := fun {x} hx n => by
        specialize hx n
        split_ifs at hx ⊢
        · exact (D.part _ _).neg_mem hx
        · change -x.val n = 0; rw [hx, neg_zero] }
  let projFun : ℤ → ℕ → (ℕ →₀ R) → (ℕ →₀ R) := fun m' p' f =>
    f.sum fun n r =>
      if n * (q + 1) ≤ p' then
        Finsupp.single n (D.proj (m' - (n : ℤ) * m) (p' - n * (q + 1)) r)
      else 0
  have hproj_apply : ∀ m' p' f n,
      projFun m' p' f n =
        if n * (q + 1) ≤ p' then
          D.proj (m' - (n : ℤ) * m) (p' - n * (q + 1)) (f n)
        else 0 := by
    intro m' p' f n
    induction f using Finsupp.induction_linear with
    | zero => simp [projFun]
    | add f₁ f₂ ih₁ ih₂ =>
      have hadd : projFun m' p' (f₁ + f₂) = projFun m' p' f₁ + projFun m' p' f₂ := by
        unfold projFun
        rw [Finsupp.sum_add_index']
        · intro k; split_ifs <;> simp
        · intro k r₁ r₂; split_ifs <;> simp [map_add, Finsupp.single_add]
      rw [hadd, Finsupp.add_apply, ih₁, ih₂, Finsupp.add_apply]
      split_ifs <;> simp [map_add]
    | single k r =>
      unfold projFun
      rw [Finsupp.sum_single_index (by split_ifs <;> simp)]
      by_cases hkn : k = n
      · subst hkn; split_ifs <;> simp
      · split_ifs <;> simp [hkn]
  let projP : ℤ → ℕ → TateDP R →+ TateDP R := fun m' p' =>
    { toFun := fun x => ⟨projFun m' p' x.val⟩
      map_zero' := congrArg TateDP.mk (by
        ext n; change projFun m' p' 0 n = 0; rw [hproj_apply]; split_ifs <;> simp)
      map_add' := fun x y => congrArg TateDP.mk (by
        ext n
        change projFun m' p' (x.val + y.val) n = projFun m' p' x.val n + projFun m' p' y.val n
        rw [hproj_apply, hproj_apply, hproj_apply]
        split_ifs <;> simp [map_add]) }
  let dP : TateDP R →+ TateDP R :=
    { toFun := fun x => ⟨tateDPDiff D z x.val⟩
      map_zero' := congrArg TateDP.mk (tateDPDiff_zero D z)
      map_add' := fun x y => congrArg TateDP.mk (tateDPDiff_add D z x.val y.val) }
  let D' : BigradedDGA (TateDP R) :=
    { part := partP
      proj := projP
      proj_mem := fun m' p' x n => by
        change if n * (q + 1) ≤ p' then
          projFun m' p' x.val n ∈ D.part (m' - (n : ℤ) * m) (p' - n * (q + 1))
          else projFun m' p' x.val n = 0
        rw [hproj_apply]
        split_ifs with h
        · exact D.proj_mem _ _ _
        · rfl
      proj_of_mem := fun {m₁ p₁ m₂ p₂ x} hx => by
        split_ifs with hmp
        · rcases hmp with ⟨rfl, rfl⟩
          cases x with | mk f =>
          apply congrArg TateDP.mk
          ext n
          rw [hproj_apply]
          have hxn := hx n
          split_ifs at hxn ⊢
          · rw [D.proj_of_mem hxn, if_pos ⟨rfl, rfl⟩]
          · exact hxn.symm
        · cases x with | mk f =>
          apply congrArg TateDP.mk
          ext n
          rw [hproj_apply, Finsupp.zero_apply]
          have hxn := hx n
          split_ifs with h2
          · by_cases h1 : n * (q + 1) ≤ p₁
            · rw [if_pos h1] at hxn
              rw [D.proj_of_mem hxn, if_neg]
              intro ⟨hm, hp⟩
              apply hmp
              constructor <;> omega
            · rw [if_neg h1] at hxn
              rw [hxn, map_zero]
          · rfl
      sum_proj := fun x => by
        classical
        have hfn : ∀ n ∈ x.val.support,
            ∃ tn : Finset (ℤ × ℕ), x.val n = ∑ mp ∈ tn, D.proj mp.1 mp.2 (x.val n) :=
          fun n _ => D.sum_proj (x.val n)
        let s : Finset (ℤ × ℕ) :=
          x.val.support.biUnion fun n =>
            (D.sum_proj (x.val n)).choose.image fun mp =>
              (mp.1 + (n : ℤ) * m, mp.2 + n * (q + 1))
        refine ⟨s, ?_⟩
        let valHom : TateDP R →+ (ℕ →₀ R) :=
          { toFun := TateDP.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
        have hsum_val : (∑ mp ∈ s, projP mp.1 mp.2 x).val = ∑ mp ∈ s, projFun mp.1 mp.2 x.val :=
          map_sum valHom _ s
        cases x with | mk f =>
        cases hsum_eq : ∑ mp ∈ s, projP mp.1 mp.2 ⟨f⟩ with | mk g =>
        rw [hsum_eq] at hsum_val
        dsimp at hsum_val
        apply congrArg TateDP.mk
        rw [hsum_val]
        ext n
        rw [Finsupp.finsetSum_apply]
        by_cases hn : n ∈ f.support
        · have hs := (D.sum_proj (f n)).choose_spec
          let tn := (D.sum_proj (f n)).choose
          have hsub : tn.image (fun mp => (mp.1 + (n : ℤ) * m, mp.2 + n * (q + 1))) ⊆ s := by
            intro mp hmp
            exact Finset.mem_biUnion.mpr ⟨n, hn, hmp⟩
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_image]
            · conv_lhs => rw [hs]
              apply Finset.sum_congr rfl
              intro mp _
              rw [hproj_apply, if_pos (by omega)]
              simp
            · intro a _ b _ h
              have h1 := congrArg Prod.fst h
              have h2 := congrArg Prod.snd h
              dsimp at h1 h2
              ext <;> omega
          · intro mp _ hnot
            rw [hproj_apply]
            split_ifs with hle
            · refine proj_eq_zero_of_notMem D hs (mp := (mp.1 - (n : ℤ) * m, mp.2 - n * (q + 1))) ?_
              intro hmem
              apply hnot
              refine Finset.mem_image.mpr ⟨(mp.1 - (n : ℤ) * m, mp.2 - n * (q + 1)), hmem, ?_⟩
              ext <;> dsimp <;> omega
            · rfl
        · have hfn0 : f n = 0 := Finsupp.notMem_support_iff.mp hn
          rw [hfn0]
          symm
          apply Finset.sum_eq_zero
          intro mp _
          rw [hproj_apply, hfn0]
          split_ifs <;> simp
      one_mem := fun n => by
        cases n with
        | zero =>
          simp only [zero_mul, le_refl, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.sub_zero]
          change Finsupp.single 0 (1 : R) 0 ∈ D.part 0 0
          simpa using D.one_mem
        | succ n =>
          have hgt : ¬ (n + 1) * (q + 1) ≤ 0 := by
            intro h; have : 1 ≤ (n + 1) * (q + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos q); omega
          change if (n + 1) * (q + 1) ≤ 0 then _ else Finsupp.single 0 (1 : R) (n + 1) = 0
          rw [if_neg hgt]; simp
      mul_mem := fun {m₁ p₁ m₂ p₂ x y} hx hy n => by
        have hsingle : ∀ a b : ℕ, ∀ r s : R,
            (if a * (q + 1) ≤ p₁ then r ∈ D.part (m₁ - (a : ℤ) * m) (p₁ - a * (q + 1)) else r = 0) →
            (if b * (q + 1) ≤ p₂ then s ∈ D.part (m₂ - (b : ℤ) * m) (p₂ - b * (q + 1)) else s = 0) →
            if n * (q + 1) ≤ p₁ + p₂ then
              (Finsupp.single (a + b) ((Nat.choose (a + b) a) • (r * s)) n) ∈
                D.part (m₁ + m₂ - (n : ℤ) * m) (p₁ + p₂ - n * (q + 1))
            else Finsupp.single (a + b) ((Nat.choose (a + b) a) • (r * s)) n = 0 := by
          intro a b r s hr hs
          by_cases hab : a + b = n
          · subst hab
            by_cases ha : a * (q + 1) ≤ p₁
            · by_cases hb : b * (q + 1) ≤ p₂
              · rw [if_pos ha] at hr; rw [if_pos hb] at hs
                have hle : (a + b) * (q + 1) ≤ p₁ + p₂ := by rw [add_mul]; omega
                rw [if_pos hle, Finsupp.single_eq_same]
                apply (D.part _ _).nsmul_mem
                have hmul := D.mul_mem hr hs
                have hm : (m₁ - (a : ℤ) * m) + (m₂ - (b : ℤ) * m) = m₁ + m₂ - ((a + b : ℕ) : ℤ) * m := by
                  push_cast; ring
                have hp : (p₁ - a * (q + 1)) + (p₂ - b * (q + 1)) = p₁ + p₂ - (a + b) * (q + 1) := by
                  rw [add_mul]; omega
                rwa [hm, hp] at hmul
              · rw [if_neg hb] at hs; subst hs
                split_ifs <;> simp [(D.part _ _).zero_mem]
            · rw [if_neg ha] at hr; subst hr
              split_ifs <;> simp [(D.part _ _).zero_mem]
          · split_ifs <;> simp [hab, (D.part _ _).zero_mem]
        change if n * (q + 1) ≤ p₁ + p₂ then
          tateDPMul x.val y.val n ∈ D.part (m₁ + m₂ - (n : ℤ) * m) (p₁ + p₂ - n * (q + 1))
          else tateDPMul x.val y.val n = 0
        unfold tateDPMul
        split_ifs with hle
        · rw [Finsupp.sum, Finsupp.finsetSum_apply]
          apply (D.part _ _).sum_mem
          intro a _
          rw [Finsupp.sum, Finsupp.finsetSum_apply]
          apply (D.part _ _).sum_mem
          intro b _
          have h := hsingle a b (x.val a) (y.val b) (hx a) (hy b)
          rwa [if_pos hle] at h
        · rw [Finsupp.sum, Finsupp.finsetSum_apply]
          apply Finset.sum_eq_zero
          intro a _
          rw [Finsupp.sum, Finsupp.finsetSum_apply]
          apply Finset.sum_eq_zero
          intro b _
          have h := hsingle a b (x.val a) (y.val b) (hx a) (hy b)
          rwa [if_neg hle] at h
      mul_comm_graded := fun {m₁ p₁ m₂ p₂ x y} hx hy => by
        cases x with | mk f =>
        cases y with | mk g =>
        apply congrArg TateDP.mk
        unfold tateDPMul
        change (∑ a ∈ f.support, ∑ b ∈ g.support,
            Finsupp.single (a + b) ((Nat.choose (a + b) a) • (f a * g b))) =
          ((-1 : ℤ) ^ (p₁ * p₂)) •
            (∑ b ∈ g.support, ∑ a ∈ f.support,
              Finsupp.single (b + a) ((Nat.choose (b + a) b) • (g b * f a)))
        conv_rhs => rw [Finset.sum_comm]
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro b _
        have hxa := hx a; have hyb := hy b
        by_cases ha : a * (q + 1) ≤ p₁
        · by_cases hb : b * (q + 1) ≤ p₂
          · rw [if_pos ha] at hxa; rw [if_pos hb] at hyb
            rw [Finsupp.smul_single, choose_comm_add a b, add_comm a b,
              D.mul_comm_graded hxa hyb, smul_comm]
            congr 2
            apply neg_one_pow_eq_of_mod_two
            rcases hq1_even with ⟨k, hk⟩
            have haq : a * (q + 1) = 2 * (a * k) := by rw [hk]; ring
            have hbq : b * (q + 1) = 2 * (b * k) := by rw [hk]; ring
            have h1 : p₁ = (p₁ - a * (q + 1)) + 2 * (a * k) := by omega
            have h2 : p₂ = (p₂ - b * (q + 1)) + 2 * (b * k) := by omega
            have h3 : p₁ * p₂ = (p₁ - a * (q + 1)) * (p₂ - b * (q + 1)) +
                2 * ((p₁ - a * (q + 1)) * (b * k) + (a * k) * (p₂ - b * (q + 1)) +
                  2 * (a * k) * (b * k)) := by
              conv_lhs => rw [h1, h2]
              ring
            omega
          · rw [if_neg hb] at hyb; simp [hyb]
        · rw [if_neg ha] at hxa; simp [hxa]
      mul_self_odd := fun {m₁ p₁ x} hp₁ hx => by
        cases x with | mk f =>
        apply congrArg TateDP.mk
        unfold tateDPMul
        change ∑ a ∈ f.support, ∑ b ∈ f.support,
            Finsupp.single (a + b) ((Nat.choose (a + b) a) • (f a * f b)) = 0
        rw [← Finset.sum_product']
        set S := f.support ×ˢ f.support
        rw [← Finset.sum_filter_add_sum_filter_not S (fun ab => ab.1 = ab.2)]
        have hdiag : ∑ ab ∈ S.filter (fun ab => ab.1 = ab.2),
            Finsupp.single (ab.1 + ab.2) ((Nat.choose (ab.1 + ab.2) ab.1) • (f ab.1 * f ab.2)) = 0 := by
          apply Finset.sum_eq_zero
          intro ab hab
          rw [Finset.mem_filter] at hab
          have heq : ab.1 = ab.2 := hab.2
          rw [heq]
          have hxb := hx ab.2
          by_cases hb : ab.2 * (q + 1) ≤ p₁
          · rw [if_pos hb] at hxb
            have hodd' : Odd (p₁ - ab.2 * (q + 1)) := by
              rcases hq1_even with ⟨k, hk⟩
              rcases hp₁ with ⟨l, rfl⟩
              have hbq : ab.2 * (q + 1) = 2 * (ab.2 * k) := by rw [hk]; ring
              exact ⟨l - ab.2 * k, by omega⟩
            rw [D.mul_self_odd hodd' hxb, smul_zero, Finsupp.single_zero]
          · rw [if_neg hb] at hxb; simp [hxb]
        rw [hdiag, zero_add]
        set S' := S.filter (fun ab => ab.1 ≠ ab.2)
        rw [← Finset.sum_filter_add_sum_filter_not S' (fun ab => ab.1 < ab.2)]
        have hswap :
            ∑ ab ∈ S'.filter (fun ab => ¬ ab.1 < ab.2),
              Finsupp.single (ab.1 + ab.2) ((Nat.choose (ab.1 + ab.2) ab.1) • (f ab.1 * f ab.2)) =
            ∑ ab ∈ S'.filter (fun ab => ab.1 < ab.2),
              Finsupp.single (ab.1 + ab.2) ((Nat.choose (ab.1 + ab.2) ab.1) • (f ab.2 * f ab.1)) := by
          apply Finset.sum_bij (fun ab _ => (ab.2, ab.1))
          · intro ab hab
            simp only [Finset.mem_filter, S', S, Finset.mem_product] at hab ⊢
            exact ⟨⟨⟨hab.1.1.2, hab.1.1.1⟩, Ne.symm hab.1.2⟩,
              lt_of_le_of_ne (not_lt.mp hab.2) (Ne.symm hab.1.2)⟩
          · intro p₁ _ p₂ _ h
            exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro ab hab
            simp only [Finset.mem_filter, S', S, Finset.mem_product] at hab
            refine ⟨(ab.2, ab.1), ?_, rfl⟩
            simp only [Finset.mem_filter, S', S, Finset.mem_product]
            exact ⟨⟨⟨hab.1.1.2, hab.1.1.1⟩, Ne.symm hab.1.2⟩, not_lt.mpr (le_of_lt hab.2)⟩
          · intro ab _
            dsimp
            rw [choose_comm_add ab.1 ab.2, add_comm ab.1 ab.2]
        rw [hswap, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro ab _
        rw [← Finsupp.single_add, ← smul_add]
        have hxa := hx ab.1; have hxb := hx ab.2
        by_cases ha : ab.1 * (q + 1) ≤ p₁
        · by_cases hb : ab.2 * (q + 1) ≤ p₁
          · rw [if_pos ha] at hxa; rw [if_pos hb] at hxb
            have hodd1 : Odd (p₁ - ab.1 * (q + 1)) := by
              rcases hq1_even with ⟨k, hk⟩; rcases hp₁ with ⟨l, rfl⟩
              have haq : ab.1 * (q + 1) = 2 * (ab.1 * k) := by rw [hk]; ring
              exact ⟨l - ab.1 * k, by omega⟩
            have hodd2 : Odd (p₁ - ab.2 * (q + 1)) := by
              rcases hq1_even with ⟨k, hk⟩; rcases hp₁ with ⟨l, rfl⟩
              have hbq : ab.2 * (q + 1) = 2 * (ab.2 * k) := by rw [hk]; ring
              exact ⟨l - ab.2 * k, by omega⟩
            rw [D.mul_comm_graded hxa hxb, (hodd1.mul hodd2).neg_one_pow,
              neg_one_zsmul, neg_add_cancel, smul_zero, Finsupp.single_zero]
          · rw [if_neg hb] at hxb; simp [hxb]
        · rw [if_neg ha] at hxa; simp [hxa]
      d := dP
      d_d := fun x => congrArg TateDP.mk (tateDPDiff_tateDPDiff D hz hdz hq x.val)
      d_mem := fun {m₁ p₁ x} hx n => by
        change if n * (q + 1) ≤ p₁ - 1 then
          tateDPDiff D z x.val n ∈ D.part (m₁ - (n : ℤ) * m) (p₁ - 1 - n * (q + 1))
          else tateDPDiff D z x.val n = 0
        rw [tateDPDiff_apply]
        have hxn := hx n
        have hxn1 := hx (n + 1)
        split_ifs with hle
        · have hle0 : n * (q + 1) ≤ p₁ := by omega
          rw [if_pos hle0] at hxn
          apply (D.part _ _).add_mem
          · have hd := D.d_mem hxn
            have hp : p₁ - n * (q + 1) - 1 = p₁ - 1 - n * (q + 1) := by omega
            rwa [hp] at hd
          · by_cases hle1 : (n + 1) * (q + 1) ≤ p₁
            · rw [if_pos hle1] at hxn1
              have hmul := D.mul_mem (dgaSigma_mem D hxn1) hz
              have hm : m₁ - ((n + 1 : ℕ) : ℤ) * m + m = m₁ - (n : ℤ) * m := by
                push_cast; ring
              have hp : p₁ - (n + 1) * (q + 1) + q = p₁ - 1 - n * (q + 1) := by
                rw [add_mul, one_mul] at hle1 ⊢; omega
              rwa [hm, hp] at hmul
            · rw [if_neg hle1] at hxn1
              rw [hxn1, dgaSigma_zero, zero_mul]; exact (D.part _ _).zero_mem
        · have hle1 : ¬ (n + 1) * (q + 1) ≤ p₁ := by rw [add_mul, one_mul]; omega
          rw [if_neg hle1] at hxn1
          rw [hxn1, dgaSigma_zero, zero_mul, add_zero]
          by_cases hle0 : n * (q + 1) ≤ p₁
          · rw [if_pos hle0] at hxn
            have h0 : p₁ - n * (q + 1) = 0 := by omega
            rw [h0] at hxn
            exact D.d_zero_deg hxn
          · rw [if_neg hle0] at hxn
            rw [hxn, map_zero]
      d_zero_deg := fun {m₁ x} hx => by
        cases x with | mk f =>
        apply congrArg TateDP.mk
        ext n
        rw [tateDPDiff_apply, Finsupp.zero_apply]
        have hxn1 := hx (n + 1)
        have hgt : ¬ (n + 1) * (q + 1) ≤ 0 := by
          intro h; have : 1 ≤ (n + 1) * (q + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos q); omega
        rw [if_neg hgt] at hxn1
        rw [hxn1, dgaSigma_zero, zero_mul, add_zero]
        have hxn := hx n
        cases n with
        | zero =>
          simp only [zero_mul, le_refl, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.sub_zero] at hxn
          exact D.d_zero_deg hxn
        | succ n =>
          have hgt0 : ¬ (n + 1) * (q + 1) ≤ 0 := by
            intro h; have : 1 ≤ (n + 1) * (q + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos q); omega
          rw [if_neg hgt0] at hxn
          rw [hxn, map_zero]
      d_mul := fun {m₁ p₁ x} y hx => by
        cases x with | mk f =>
        cases y with | mk g =>
        apply congrArg TateDP.mk
        change tateDPDiff D z (tateDPMul f g) =
          tateDPMul (tateDPDiff D z f) g + ((-1 : ℤ) ^ p₁) • tateDPMul f (tateDPDiff D z g)
        have hfg : ∀ a ∈ f.support, dgaSigma D (f a) = ((-1 : ℤ) ^ p₁) • f a := by
          intro a _
          have hxa := hx a
          by_cases ha : a * (q + 1) ≤ p₁
          · rw [if_pos ha] at hxa
            rw [dgaSigma_of_mem D hxa]
            congr 1
            apply neg_one_pow_eq_of_mod_two
            rcases hq1_even with ⟨k, hk⟩
            have haq : a * (q + 1) = 2 * (a * k) := by rw [hk]; ring
            have : p₁ = (p₁ - a * (q + 1)) + 2 * (a * k) := by omega
            omega
          · rw [if_neg ha] at hxa; simp [hxa, dgaSigma_zero]
        have hf_sum : f = ∑ a ∈ f.support, Finsupp.single a (f a) := (Finsupp.sum_single f).symm
        have hg_sum : g = ∑ b ∈ g.support, Finsupp.single b (g b) := (Finsupp.sum_single g).symm
        have hgen : ∀ (s₁ : Finset ℕ) (s₂ : Finset ℕ),
            (∀ a ∈ s₁, dgaSigma D (f a) = ((-1 : ℤ) ^ p₁) • f a) →
            tateDPDiff D z (tateDPMul (∑ a ∈ s₁, Finsupp.single a (f a)) (∑ b ∈ s₂, Finsupp.single b (g b))) =
              tateDPMul (tateDPDiff D z (∑ a ∈ s₁, Finsupp.single a (f a))) (∑ b ∈ s₂, Finsupp.single b (g b)) +
              ((-1 : ℤ) ^ p₁) • tateDPMul (∑ a ∈ s₁, Finsupp.single a (f a)) (tateDPDiff D z (∑ b ∈ s₂, Finsupp.single b (g b))) := by
          intro s₁ s₂ hs₁
          induction s₁ using Finset.cons_induction with
          | empty => simp [tateDPMul_zero_left, tateDPDiff_zero]
          | cons a s₁ ha ih =>
            have hs1_sub : ∀ a' ∈ s₁, dgaSigma D (f a') = ((-1 : ℤ) ^ p₁) • f a' :=
              fun a' ha' => hs₁ a' (Finset.mem_cons_of_mem ha')
            rw [Finset.sum_cons, tateDPMul_add_left, tateDPDiff_add, tateDPDiff_add,
              tateDPMul_add_left, tateDPMul_add_left, smul_add, ih hs1_sub]
            have hsingle_s2 :
                tateDPDiff D z (tateDPMul (Finsupp.single a (f a)) (∑ b ∈ s₂, Finsupp.single b (g b))) =
                tateDPMul (tateDPDiff D z (Finsupp.single a (f a))) (∑ b ∈ s₂, Finsupp.single b (g b)) +
                ((-1 : ℤ) ^ p₁) • tateDPMul (Finsupp.single a (f a)) (tateDPDiff D z (∑ b ∈ s₂, Finsupp.single b (g b))) := by
              clear ih
              induction s₂ using Finset.cons_induction with
              | empty => simp [tateDPMul_zero_right, tateDPDiff_zero]
              | cons b s₂ hb ih₂ =>
                rw [Finset.sum_cons, tateDPMul_add_right, tateDPDiff_add, tateDPDiff_add,
                  tateDPMul_add_right, tateDPMul_add_right, smul_add, ih₂,
                  tateDPDiff_tateDPMul_single D hz hq a b (f a) (g b),
                  hs₁ a (Finset.mem_cons_self a s₁)]
                have hsmul : tateDPMul (Finsupp.single a (((-1 : ℤ) ^ p₁) • f a))
                    (tateDPDiff D z (Finsupp.single b (g b))) =
                    ((-1 : ℤ) ^ p₁) • tateDPMul (Finsupp.single a (f a))
                      (tateDPDiff D z (Finsupp.single b (g b))) := by
                  unfold tateDPMul
                  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                    Finsupp.smul_sum]
                  apply Finsupp.sum_congr
                  intro c _
                  rw [Finsupp.smul_single, smul_mul_assoc, smul_comm]
                rw [hsmul]; abel
            rw [hsingle_s2]; abel
        conv_lhs => rw [hf_sum, hg_sum]
        conv_rhs => rw [hf_sum, hg_sum]
        exact hgen f.support g.support hfg }
  let ι : R →+* TateDP R :=
    { toFun := fun r => ⟨Finsupp.single 0 r⟩
      map_one' := rfl
      map_mul' := fun x y => congrArg TateDP.mk (by
        change Finsupp.single 0 (x * y) = tateDPMul (Finsupp.single 0 x) (Finsupp.single 0 y)
        rw [tateDPMul_single]; simp)
      map_zero' := congrArg TateDP.mk (Finsupp.single_zero 0)
      map_add' := fun x y => congrArg TateDP.mk (Finsupp.single_add 0 x y) }
  refine ⟨TateDP R, inferInstance, D', ι, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply congrArg TateDP.mk
    change tateDPDiff D z (Finsupp.single 0 x) = Finsupp.single 0 (D.d x)
    rw [tateDPDiff_single]; simp
  · intro m' p' x hx n
    cases n with
    | zero =>
      simp only [zero_mul, Nat.zero_le, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.sub_zero]
      change Finsupp.single 0 x 0 ∈ D.part m' p'
      simpa using hx
    | succ n =>
      change if (n + 1) * (q + 1) ≤ p' then
        Finsupp.single 0 x (n + 1) ∈ D.part _ _ else Finsupp.single 0 x (n + 1) = 0
      split_ifs <;> simp [(D.part _ _).zero_mem]
  · refine ⟨⟨Finsupp.single 1 1⟩, ?_, ?_⟩
    · intro n
      by_cases hn : n = 1
      · subst hn
        simp only [one_mul, le_refl, ↓reduceIte, Nat.cast_one, sub_self, Nat.sub_self,
          Finsupp.single_eq_same]
        exact D.one_mem
      · split_ifs <;> simp [hn, (D.part _ _).zero_mem]
    · apply congrArg TateDP.mk
      change tateDPDiff D z (Finsupp.single 1 1) = Finsupp.single 0 z
      rw [tateDPDiff_single]
      simp [D.d_zero_deg D.one_mem, dgaSigma_one]
  · intro m' i hi y hy hdy
    have hy0 : ∀ n, 1 ≤ n → y.val n = 0 := by
      intro n hn
      have h := hy n
      have hgt : ¬ n * (q + 1) ≤ i := by
        have : 1 * (q + 1) ≤ n * (q + 1) := Nat.mul_le_mul_right (q + 1) hn
        omega
      rwa [if_neg hgt] at h
    refine ⟨y.val 0, by simpa using hy 0, ?_, ?_⟩
    · have h0 := congrArg (fun u : TateDP R => u.val 0) hdy
      change tateDPDiff D z y.val 0 = 0 at h0
      rw [tateDPDiff_apply, hy0 1 le_rfl, dgaSigma_zero, zero_mul, add_zero] at h0
      exact h0
    · cases y with | mk f =>
      apply congrArg TateDP.mk
      ext n
      cases n with
      | zero => simp
      | succ n => simp [hy0 (n + 1) (Nat.succ_pos n)]
  · intro m' i hi x _ hu
    rcases hu with ⟨u, hu_mem, hdu⟩
    have hu1 : u.val 1 = 0 := by
      have h := hu_mem 1
      have hgt : ¬ 1 * (q + 1) ≤ i + 1 := by omega
      rwa [if_neg hgt] at h
    refine ⟨u.val 0, by simpa using hu_mem 0, ?_⟩
    have h0 := congrArg (fun v : TateDP R => v.val 0) hdu
    change tateDPDiff D z u.val 0 = Finsupp.single 0 x 0 at h0
    rw [tateDPDiff_apply, hu1, dgaSigma_zero, zero_mul, add_zero, Finsupp.single_eq_same] at h0
    exact h0

private lemma tate_adjunction {R : Type u} [Ring R] (D : BigradedDGA R) (m : ℤ) (q : ℕ) (z : R)
    (hz : z ∈ D.part m q) (hdz : D.d z = 0) :
    ∃ (R' : Type u) (_ : Ring R') (D' : BigradedDGA R') (ι : R →+* R'),
      (∀ x, D'.d (ι x) = ι (D.d x)) ∧
      (∀ m' p' x, x ∈ D.part m' p' → ι x ∈ D'.part m' p') ∧
      (∃ t ∈ D'.part m (q + 1), D'.d t = ι z) ∧
      (∀ m' i, i ≤ q → ∀ y ∈ D'.part m' i, D'.d y = 0 →
        ∃ x ∈ D.part m' i, D.d x = 0 ∧ ι x = y) ∧
      (∀ m' i, i < q → ∀ x ∈ D.part m' i,
        (∃ u ∈ D'.part m' (i + 1), D'.d u = ι x) →
        ∃ v ∈ D.part m' (i + 1), D.d v = x) := by
  rcases Nat.even_or_odd q with hq | hq
  · exact tate_even D m q z hz hdz hq
  · exact tate_odd D m q z hz hdz hq

end TateAdjunction

end OMA.P_mo_127288

theorem OMA.solution : type_of% @OMA.S_mo_127288.main := by
  constructor
  · intro A _ 𝒜 _ k a deg ha
    exact ⟨OMA.P_mo_127288.koszul_bigradedDGA 𝒜 a deg ha,
      OMA.P_mo_127288.graded_regular_iff 𝒜 a deg ha,
      OMA.P_mo_127288.koszul_H0_iff a,
      OMA.P_mo_127288.koszulDiff_acyclic_graded 𝒜 a deg ha⟩
  · intro R _ D m q z hz hdz
    exact OMA.P_mo_127288.tate_adjunction D m q z hz hdz
