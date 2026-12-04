import OMAStatements.S_mo_285327

namespace OMA.X_mo_285327
open OMA.S_mo_285327

theorem p1 {V A T : Type*} [Fintype V] [AddCommGroup A] (ρ : RootActions V A T) (a : A) (k : ℤ) :
    distinctRootActions ρ (k • a) ≤ distinctRootActions ρ a := by
  unfold distinctRootActions
  have : Set.range (fun v => ρ v (k • a)) = (fun f => k • f) '' Set.range (fun v => ρ v a) := by
    rw [← Set.range_comp]; ext f; simp [map_zsmul]
  rw [this]
  exact Nat.card_image_le (Set.finite_range _)

theorem p2 {V A T : Type*} [Fintype V] [AddCommGroup A] (ρ : RootActions V A T) (a b : A)
    (h : AddSubgroup.zmultiples a = AddSubgroup.zmultiples b) :
    distinctRootActions ρ a = distinctRootActions ρ b := by
  have hb : b ∈ AddSubgroup.zmultiples a := by rw [h]; exact AddSubgroup.mem_zmultiples b
  have ha : a ∈ AddSubgroup.zmultiples b := by rw [← h]; exact AddSubgroup.mem_zmultiples a
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hb
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 ha
  apply le_antisymm
  · have := p1 ρ b j; rwa [hj] at this
  · have := p1 ρ a k; rwa [hk] at this

theorem p3 {V A T : Type*} [AddCommGroup A] (ρ : RootActions V A T) (t₀ : T) (label : V → A ≃ T)
    (h : ∀ v a, (Additive.toMul (ρ v a)) t₀ = label v a) (u v : V) (a : A) :
    ρ u a = ρ v a ↔
      ∀ x : A, (label u).symm (label v (x + a)) = (label u).symm (label v x) + a := by
  have key : ∀ w x, label w (x + a) = Additive.toMul (ρ w a) (label w x) := by
    intro w x
    rw [← h w (x + a), ← h w x, add_comm, map_add, toMul_add, Equiv.Perm.mul_apply]
  constructor
  · intro he x
    rw [key v x, ← he]
    have hy : label v x = label u ((label u).symm (label v x)) := (Equiv.apply_symm_apply _ _).symm
    rw [hy, ← key u, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · intro H
    apply Additive.toMul.injective
    ext t
    obtain ⟨x, rfl⟩ := (label v).surjective t
    have := congrArg (label u) (H x)
    rw [Equiv.apply_symm_apply, key u] at this
    rw [Equiv.apply_symm_apply] at this
    rw [← key v x, this]

theorem p4 {V A T : Type*} [Fintype V] [AddCommGroup A] [Finite A] (ρ : RootActions V A T)
    (r : Setoid V) :
    exactPatternCount ρ r = (Nat.card {a : A // ∀ u v, r.r u v ↔ ρ u a = ρ v a} : ℤ) := by
  classical
  haveI := Fintype.ofFinite A
  unfold exactPatternCount
  simp only
  set cross := (Finset.univ : Finset (V × V)).filter (fun p => ¬ r.r p.1 p.2) with hcross
  have hc : ∀ (P : A → Prop), (Nat.card {a : A // P a} : ℤ) =
      ∑ a : A, if P a then (1 : ℤ) else 0 := by
    intro P
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast; rfl
  have hc' : ∀ J : Finset (V × V), (Nat.card (agreeingDivisors ρ r J) : ℤ) =
      ∑ a : A, if a ∈ agreeingDivisors ρ r J then (1 : ℤ) else 0 := fun J => hc _
  rw [hc]
  simp_rw [hc', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  set F := cross.filter (fun p => ρ p.1 a = ρ p.2 a) with hF
  by_cases hB : ∀ u v, r.r u v → ρ u a = ρ v a
  · have hterm : ∀ J ∈ cross.powerset, (-1 : ℤ) ^ J.card *
        (if a ∈ agreeingDivisors ρ r J then (1 : ℤ) else 0) =
        if J ⊆ F then (-1 : ℤ) ^ J.card else 0 := by
      intro J hJ
      have hiff : a ∈ agreeingDivisors ρ r J ↔ J ⊆ F := by
        simp only [agreeingDivisors, Set.mem_setOf_eq]
        constructor
        · rintro ⟨_, hJa⟩ p hp
          exact Finset.mem_filter.2 ⟨Finset.mem_powerset.1 hJ hp, hJa p hp⟩
        · intro hsub
          exact ⟨hB, fun p hp => (Finset.mem_filter.1 (hsub hp)).2⟩
      by_cases hs : J ⊆ F
      · rw [if_pos (hiff.2 hs), if_pos hs, mul_one]
      · rw [if_neg (fun h => hs (hiff.1 h)), if_neg hs, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfil : cross.powerset.filter (fun J => J ⊆ F) = F.powerset := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩
    rw [hfil, Finset.sum_powerset_neg_one_pow_card]
    have hP : F = ∅ ↔ ∀ u v, r.r u v ↔ ρ u a = ρ v a := by
      rw [hF, Finset.filter_eq_empty_iff]
      constructor
      · intro hE u v
        refine ⟨hB u v, fun hagr => ?_⟩
        by_contra hr
        exact hE (Finset.mem_filter.2 ⟨Finset.mem_univ (u, v), hr⟩) hagr
      · intro hP p hp hagr
        exact (Finset.mem_filter.1 hp).2 ((hP p.1 p.2).2 hagr)
    by_cases hE : F = ∅
    · rw [if_pos hE, if_pos (hP.1 hE)]
    · rw [if_neg hE, if_neg (fun h => hE (hP.2 h))]
  · have hnot : ∀ J : Finset (V × V), a ∉ agreeingDivisors ρ r J := by
      intro J hm
      exact hB hm.1
    simp only [hnot, if_false, mul_zero, Finset.sum_const_zero]
    rw [if_neg]
    intro hP
    exact hB (fun u v huv => (hP u v).1 huv)

theorem range_two {α : Type*} (x y : α) :
    Set.range (fun i : Fin 2 => if i = 0 then x else y) = {x, y} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

theorem card_two_eq {α : Type*} (x y : α) (h : x = y) :
    Nat.card (Set.range (fun i : Fin 2 => if i = 0 then x else y)) = 1 := by
  rw [range_two, Nat.card_coe_set_eq, h]; simp

theorem card_two_ne {α : Type*} (x y : α) (h : x ≠ y) :
    Nat.card (Set.range (fun i : Fin 2 => if i = 0 then x else y)) = 2 := by
  rw [range_two, Nat.card_coe_set_eq]; exact Set.ncard_pair h

end OMA.X_mo_285327

open OMA.S_mo_285327 OMA.X_mo_285327

theorem OMA.solution : type_of% @OMA.S_mo_285327.main := by
  refine ⟨fun ρ => ⟨fun a k => p1 ρ a k, fun a b h => p2 ρ a b h,
    fun t₀ label h u v a => p3 ρ t₀ label h u v a, fun r => p4 ρ r⟩, ?_, ?_⟩
  · intro m σ τ hm hσ hτ
    have hσ1 : σ ^ m = 1 := by have := pow_orderOf_eq_one σ; rwa [hσ] at this
    have hτ1 : τ ^ m = 1 := by have := pow_orderOf_eq_one τ; rwa [hτ] at this
    have hm' : σ ^ (m : ℤ) = τ ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_natCast, zpow_natCast, hσ1, hτ1, inv_one]
    have hex : ∃ d : ℕ, 0 < d ∧ σ ^ (d : ℤ) = τ ^ (-(d : ℤ)) := ⟨m, hm, hm'⟩
    classical
    let d := Nat.find hex
    have hd : 0 < d ∧ σ ^ (d : ℤ) = τ ^ (-(d : ℤ)) := Nat.find_spec hex
    have hmin : ∀ e : ℕ, e < d → ¬ (0 < e ∧ σ ^ (e : ℤ) = τ ^ (-(e : ℤ))) :=
      fun e he => Nat.find_min hex he
    have hpow : ∀ q : ℤ, σ ^ ((d : ℤ) * q) = τ ^ (-((d : ℤ) * q)) := by
      intro q
      rw [zpow_mul, hd.2, ← zpow_mul, neg_mul]
    have hiff : ∀ k : ℤ, σ ^ k = τ ^ (-k) ↔ (d : ℤ) ∣ k := by
      intro k
      have hdpos : (0 : ℤ) < d := by exact_mod_cast hd.1
      have hk : k = (d : ℤ) * (k / d) + k % d := (Int.mul_ediv_add_emod k d).symm
      constructor
      · intro he
        rw [Int.dvd_iff_emod_eq_zero]
        by_contra hne
        have h0 : 0 ≤ k % d := Int.emod_nonneg k hdpos.ne'
        have h1 : k % d < d := Int.emod_lt_of_pos k hdpos
        have hrem : σ ^ (k % d) = τ ^ (-(k % d)) := by
          rw [hk, zpow_add, neg_add, zpow_add, hpow] at he
          exact mul_left_cancel he
        apply hmin (k % d).toNat (by omega)
        refine ⟨by omega, ?_⟩
        rw [Int.toNat_of_nonneg h0]; exact hrem
      · rintro ⟨q, rfl⟩
        exact hpow q
    refine ⟨d, hd.1, ?_, fun k => ?_⟩
    · exact_mod_cast (hiff m).1 hm'
    · unfold edgeBundleAction
      by_cases h : (d : ℤ) ∣ k
      · rw [card_two_eq _ _ ((hiff k).2 h), if_pos h]
      · rw [card_two_ne _ _ (fun he => h ((hiff k).1 he)), if_neg h]
  · intro m σ hm hσ k
    unfold edgeBundleAction
    have hiff : σ ^ k = σ ^ (-k) ↔ (m : ℤ) ∣ 2 * k := by
      have e1 : ((orderOf σ : ℕ) : ℤ) ∣ 2 * k ↔ σ ^ (2 * k) = 1 := orderOf_dvd_iff_zpow_eq_one
      rw [hσ] at e1
      rw [e1, zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add, two_mul]
    by_cases h : (m : ℤ) ∣ 2 * k
    · rw [card_two_eq _ _ (hiff.2 h), if_pos h]
    · rw [card_two_ne _ _ (fun he => h (hiff.1 he)), if_neg h]
