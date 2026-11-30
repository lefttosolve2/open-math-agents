import OMAStatements.S_mo_285327
import Mathlib

open OMA.S_mo_285327

theorem s24_card_fin2 {X : Type*} [DecidableEq X] (f : Fin 2 → X) :
    Nat.card (Set.range f) = if f 0 = f 1 then 1 else 2 := by
  have hr : Set.range f = {f 0, f 1} := by
    ext x; simp [Fin.exists_fin_two, eq_comm]
  rw [hr, Nat.card_coe_set_eq]
  split_ifs with h
  · rw [h, Set.pair_eq_singleton, Set.ncard_singleton]
  · exact Set.ncard_pair h

theorem s24_ie {A ι : Type*} [Finite A] (B : Set A) (P : ι → Set A) (s : Finset ι) :
    ∑ J ∈ s.powerset, (-1 : ℤ) ^ J.card * (Nat.card ↥(B ∩ {a | ∀ p ∈ J, a ∈ P p}) : ℤ) =
      (Nat.card ↥(B ∩ {a | ∀ p ∈ s, a ∉ P p}) : ℤ) := by
  classical
  haveI := Fintype.ofFinite A
  have hc : ∀ S : Set A, (Nat.card S : ℤ) = ∑ a, if a ∈ S then (1 : ℤ) else 0 := by
    intro S
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones,
      ← Finset.sum_filter]
    push_cast
    congr 1; ext; simp
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hB : a ∈ B
  · calc _ = ∑ J ∈ s.powerset, if J ∈ (s.filter (fun p => a ∈ P p)).powerset
            then (-1 : ℤ) ^ J.card else 0 := by
          refine Finset.sum_congr rfl fun J hJ => ?_
          rw [Finset.mem_powerset] at hJ
          by_cases hq : ∀ p ∈ J, a ∈ P p
          · have : J ∈ (s.filter (fun p => a ∈ P p)).powerset := by
              rw [Finset.mem_powerset]; intro p hp; exact Finset.mem_filter.2 ⟨hJ hp, hq p hp⟩
            rw [if_pos (show a ∈ B ∩ {a | ∀ p ∈ J, a ∈ P p} from ⟨hB, hq⟩), if_pos this, mul_one]
          · have : J ∉ (s.filter (fun p => a ∈ P p)).powerset := by
              rw [Finset.mem_powerset]; intro h; exact hq fun p hp => (Finset.mem_filter.1 (h hp)).2
            rw [if_neg (fun h => hq h.2), if_neg this, mul_zero]
      _ = _ := ?_
    rw [← Finset.sum_filter]
    have h2 : s.powerset.filter (fun J => J ∈ (s.filter (fun p => a ∈ P p)).powerset)
        = (s.filter (fun p => a ∈ P p)).powerset := by
      ext J; simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
      intro h; exact h.trans (Finset.filter_subset _ _)
    rw [h2, Finset.sum_powerset_neg_one_pow_card]
    simp [hB, Finset.filter_eq_empty_iff]
  · simp [hB]

theorem OMA.solution : type_of% @OMA.S_mo_285327.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V A T _ _ _ ρ
    have p1 : ∀ (a : A) (k : ℤ), distinctRootActions ρ (k • a) ≤ distinctRootActions ρ a := by
      intro a k
      unfold distinctRootActions
      have : (Set.range fun v => ρ v (k • a)) = (fun x => k • x) '' Set.range (fun v => ρ v a) := by
        rw [← Set.range_comp]; ext x; simp [map_zsmul]
      rw [this]
      exact Nat.card_image_le (Set.finite_range _)
    refine ⟨p1, ?_, ?_, ?_⟩
    · intro a b h
      have ha : a ∈ AddSubgroup.zmultiples b := h ▸ AddSubgroup.mem_zmultiples a
      have hb : b ∈ AddSubgroup.zmultiples a := h ▸ AddSubgroup.mem_zmultiples b
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ha
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 hb
      apply le_antisymm
      · rw [← hk]; exact p1 b k
      · rw [← hj]; exact p1 a j
    · intro t₀ label hl u v a
      have key : ∀ w x, (Additive.toMul (ρ w a)) (label w x) = label w (x + a) := by
        intro w x
        rw [← hl w x, ← hl w (x + a), add_comm x a, map_add, toMul_add, Equiv.Perm.mul_apply]
      constructor
      · intro h x
        have e1 : label v x = label u ((label u).symm (label v x)) := by simp
        rw [← key v x, ← h, e1, key u]; simp
      · intro h
        apply Additive.toMul.injective
        apply Equiv.ext
        intro t
        obtain ⟨x, rfl⟩ := (label v).surjective t
        have e1 : label v x = label u ((label u).symm (label v x)) := by simp
        rw [key v x]
        conv_lhs => rw [e1]
        rw [key u, ← h x, Equiv.apply_symm_apply]
    · intro r
      classical
      unfold exactPatternCount
      simp only
      have := s24_ie (A := A) {a | ∀ u v, r.r u v → ρ u a = ρ v a}
        (fun p : V × V => {a | ρ p.1 a = ρ p.2 a})
        ((Finset.univ : Finset (V × V)).filter (fun p => ¬ r.r p.1 p.2))
      have hs : {a : A | ∀ u v, r.r u v ↔ ρ u a = ρ v a} = {a | ∀ u v, r.r u v → ρ u a = ρ v a} ∩
          {a | ∀ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => ¬ r.r p.1 p.2),
            a ∉ (fun p : V × V => {a | ρ p.1 a = ρ p.2 a}) p} := by
        ext a
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_filter, Finset.mem_univ,
          true_and, Prod.forall]
        constructor
        · intro h; exact ⟨fun u v huv => (h u v).1 huv, fun u v huv e => huv ((h u v).2 e)⟩
        · intro h u v; exact ⟨h.1 u v, fun e => by_contra fun hn => h.2 u v hn e⟩
      convert this using 2
      · rfl
      · rw [← hs]; rfl
  · intro m σ τ hm hσ hτ
    let S : ℤ → Prop := fun k => σ ^ k = τ ^ (-k)
    have Sadd : ∀ a b, S a → S b → S (a + b) := by
      intro a b ha hb; show σ ^ (a + b) = τ ^ (-(a + b))
      rw [zpow_add, ha, hb, ← zpow_add, neg_add]
    have Sneg : ∀ a, S a → S (-a) := by
      intro a ha; show σ ^ (-a) = τ ^ (-(-a))
      rw [zpow_neg, ha, ← zpow_neg]
    have Sm : S m := by
      show σ ^ (m : ℤ) = τ ^ (-(m : ℤ))
      rw [zpow_neg, zpow_natCast, zpow_natCast, orderOf_dvd_iff_pow_eq_one.1 (by rw [hσ]),
        orderOf_dvd_iff_pow_eq_one.1 (by rw [hτ]), inv_one]
    have hex : ∃ d : ℕ, 0 < d ∧ S d := ⟨m, hm, Sm⟩
    classical
    let d := Nat.find hex
    have hd : 0 < d ∧ S d := Nat.find_spec hex
    have Smul : ∀ j : ℤ, S (d * j) := by
      intro j; show σ ^ ((d : ℤ) * j) = τ ^ (-((d : ℤ) * j))
      rw [zpow_mul, hd.2, ← zpow_mul, neg_mul]
    have hiff : ∀ k, S k ↔ (d : ℤ) ∣ k := by
      intro k
      constructor
      · intro hk
        have hr : S (k % d) := by
          have := Sadd _ _ hk (Sneg _ (Smul (k / d)))
          have e : k + -(↑d * (k / ↑d)) = k % d := by linarith [Int.mul_ediv_add_emod k d]
          rwa [e] at this
        have h0 : 0 ≤ k % d := Int.emod_nonneg _ (by exact_mod_cast hd.1.ne')
        have hlt : k % d < d := Int.emod_lt_of_pos _ (by exact_mod_cast hd.1)
        by_contra hnd
        have hne : k % d ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
        rw [hn] at hr hlt hne
        have hn0 : 0 < n := by omega
        have hnd' : n < d := by exact_mod_cast hlt
        have := Nat.find_min' hex ⟨hn0, hr⟩
        exact absurd this (not_le.2 hnd')
      · rintro ⟨j, rfl⟩; exact Smul j
    refine ⟨d, hd.1, ?_, ?_⟩
    · exact Int.natCast_dvd_natCast.1 ((hiff m).1 Sm)
    · intro k
      rw [s24_card_fin2]
      have h0 : edgeBundleAction σ τ k 0 = σ ^ k := by simp [edgeBundleAction]
      have h1 : edgeBundleAction σ τ k 1 = τ ^ (-k) := by simp [edgeBundleAction]
      have e : (edgeBundleAction σ τ k 0 = edgeBundleAction σ τ k 1) ↔ S k := by
        rw [h0, h1]
      by_cases hk : S k
      · rw [if_pos (e.2 hk), if_pos ((hiff k).1 hk)]
      · rw [if_neg (fun h => hk (e.1 h)), if_neg (fun h => hk ((hiff k).2 h))]
  · intro m σ hm hσ k
    classical
    rw [s24_card_fin2]
    have h0 : edgeBundleAction σ σ k 0 = σ ^ k := by simp [edgeBundleAction]
    have h1 : edgeBundleAction σ σ k 1 = σ ^ (-k) := by simp [edgeBundleAction]
    have e : (edgeBundleAction σ σ k 0 = edgeBundleAction σ σ k 1) ↔ (m : ℤ) ∣ 2 * k := by
      rw [h0, h1, show ((m : ℕ) : ℤ) = ((orderOf σ : ℕ) : ℤ) from by rw [hσ],
        orderOf_dvd_iff_zpow_eq_one, two_mul, zpow_add, zpow_neg, eq_inv_iff_mul_eq_one]
    by_cases hk : (m : ℤ) ∣ 2 * k
    · rw [if_pos (e.2 hk), if_pos hk]
    · rw [if_neg (fun h => hk (e.1 h)), if_neg hk]
