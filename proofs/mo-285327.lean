import OMAStatements.S_mo_285327
import Mathlib
namespace OMA.P285327

theorem card1 {X : Type*} (f : Fin 2 → X) (h : f 0 = f 1) : Nat.card (Set.range f) = 1 := by
  have hr : Set.range f = {f 0} := by
    ext x; simp [Fin.exists_fin_two, eq_comm, h]
  rw [hr, Nat.card_coe_set_eq, Set.ncard_singleton]

theorem card2 {X : Type*} (f : Fin 2 → X) (h : f 0 ≠ f 1) : Nat.card (Set.range f) = 2 := by
  have hr : Set.range f = {f 0, f 1} := by
    ext x; simp [Fin.exists_fin_two, eq_comm]
  rw [hr, Nat.card_coe_set_eq]
  exact Set.ncard_pair h

theorem cardI {X : Type*} (f : Fin 2 → X) (P : Prop) [Decidable P] (h : f 0 = f 1 ↔ P) :
    Nat.card (Set.range f) = if P then 1 else 2 := by
  split_ifs with hp
  · exact card1 f (h.2 hp)
  · exact card2 f (fun e => hp (h.1 e))

theorem a1 {V A T : Type*} [Fintype V] [AddCommGroup A]
    (ρ : V → (A →+ Additive (Equiv.Perm T))) (a : A) (k : ℤ) :
    Nat.card (Set.range (fun v => ρ v (k • a))) ≤ Nat.card (Set.range (fun v => ρ v a)) := by
  have : Set.range (fun v => ρ v (k • a)) = (fun g => k • g) '' Set.range (fun v => ρ v a) := by
    rw [← Set.range_comp]; ext; simp [map_zsmul]
  rw [this]; exact Nat.card_image_le (Set.finite_range _)

theorem labstep {A T : Type*} [AddCommGroup A] (ρ : A →+ Additive (Equiv.Perm T)) (t₀ : T)
    (label : A ≃ T) (h : ∀ a, (Additive.toMul (ρ a)) t₀ = label a) (x a : A) :
    label (x + a) = (Additive.toMul (ρ a)) (label x) := by
  rw [← h, ← h, add_comm, map_add, toMul_add, Equiv.Perm.mul_apply]

theorem a3 {V A T : Type*} [AddCommGroup A]
    (ρ : V → (A →+ Additive (Equiv.Perm T))) (t₀ : T) (label : V → A ≃ T)
    (h : ∀ v a, (Additive.toMul (ρ v a)) t₀ = label v a) (u v : V) (a : A) :
    (ρ u a = ρ v a ↔
      ∀ x : A, (label u).symm (label v (x + a)) = (label u).symm (label v x) + a) := by
  constructor
  · intro e x
    apply (label u).injective
    rw [Equiv.apply_symm_apply, labstep (ρ u) t₀ (label u) (h u), Equiv.apply_symm_apply,
      labstep (ρ v) t₀ (label v) (h v), e]
  · intro H
    apply Additive.toMul.injective
    ext t
    have := congrArg (label u) (H ((label v).symm t))
    rw [Equiv.apply_symm_apply, labstep (ρ u) t₀ (label u) (h u), Equiv.apply_symm_apply,
      labstep (ρ v) t₀ (label v) (h v), Equiv.apply_symm_apply] at this
    exact this.symm

theorem ie {A P : Type*} [Fintype A] [DecidableEq P] (R : A → Prop) (ag : P → A → Prop)
    (C : Finset P) :
    (∑ J ∈ C.powerset, (-1 : ℤ) ^ J.card * (Nat.card {a | R a ∧ ∀ p ∈ J, ag p a} : ℤ)) =
      (Nat.card {a | R a ∧ ∀ p ∈ C, ¬ ag p a} : ℤ) := by
  classical
  have hc : ∀ Q : A → Prop, (Nat.card {a | Q a} : ℤ) = ∑ a, if Q a then (1 : ℤ) else 0 := by
    intro Q
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [Finset.sum_boole]
  simp only [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have key : (∏ p ∈ C, ((-(if ag p a then (1 : ℤ) else 0)) + 1)) =
      ∑ J ∈ C.powerset, (∏ p ∈ J, (-(if ag p a then (1 : ℤ) else 0))) *
        ∏ p ∈ C \ J, (1 : ℤ) := Finset.prod_add _ _ _
  have l1 : ∀ J : Finset P, (∏ p ∈ J, (-(if ag p a then (1 : ℤ) else 0))) =
      (-1) ^ J.card * if ∀ p ∈ J, ag p a then 1 else 0 := by
    intro J
    rw [Finset.prod_neg, Finset.prod_boole]
  have l2 : (∏ p ∈ C, ((-(if ag p a then (1 : ℤ) else 0)) + 1)) =
      if ∀ p ∈ C, ¬ ag p a then 1 else 0 := by
    rw [← Finset.prod_boole]
    apply Finset.prod_congr rfl
    intro p _; split_ifs <;> simp
  simp only [Finset.prod_const_one, mul_one, l1] at key
  rw [l2] at key
  by_cases hR : R a
  · simp only [hR, true_and, key]
  · simp [hR]

theorem a4 {V A T : Type*} [Fintype V] [AddCommGroup A] [Finite A]
    (ρ : V → (A →+ Additive (Equiv.Perm T))) (r : Setoid V) :
    OMA.S_mo_285327.exactPatternCount ρ r =
      (Nat.card {a : A // ∀ u v, r.r u v ↔ ρ u a = ρ v a} : ℤ) := by
  classical
  have := Fintype.ofFinite A
  unfold OMA.S_mo_285327.exactPatternCount OMA.S_mo_285327.agreeingDivisors
  have key := ie (fun a => ∀ u v, r.r u v → ρ u a = ρ v a) (fun p a => ρ p.1 a = ρ p.2 a)
    (Finset.univ.filter (fun p : V × V => ¬ r.r p.1 p.2))
  rw [key]
  congr 1
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight ?_
  intro a
  simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩ u v
    exact ⟨h1 u v, fun e => by_contra fun hn => h2 (u, v) hn e⟩
  · intro h
    exact ⟨fun u v => (h u v).1, fun p hp e => hp ((h p.1 p.2).2 e)⟩

theorem partB (m : ℕ) (σ τ : Equiv.Perm (Fin m)) (hm : 0 < m) (hσ : orderOf σ = m)
    (hτ : orderOf τ = m) :
    ∃ d : ℕ, 0 < d ∧ d ∣ m ∧ ∀ k : ℤ,
      Nat.card (Set.range (OMA.S_mo_285327.edgeBundleAction σ τ k)) =
        if (d : ℤ) ∣ k then 1 else 2 := by
  classical
  have h1 : σ ^ m = 1 := by have := pow_orderOf_eq_one σ; rwa [hσ] at this
  have h2 : τ ^ m = 1 := by have := pow_orderOf_eq_one τ; rwa [hτ] at this
  have hm' : σ ^ (m : ℤ) = τ ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast, zpow_natCast, h1, h2, inv_one]
  have hex : ∃ n : ℕ, 0 < n ∧ σ ^ (n : ℤ) = τ ^ (-(n : ℤ)) := ⟨m, hm, hm'⟩
  let d := Nat.find hex
  have hd : 0 < d ∧ σ ^ (d : ℤ) = τ ^ (-(d : ℤ)) := Nat.find_spec hex
  have hmin : ∀ n : ℕ, n < d → ¬ (0 < n ∧ σ ^ (n : ℤ) = τ ^ (-(n : ℤ))) :=
    fun n hn => Nat.find_min hex hn
  have iff : ∀ k : ℤ, σ ^ k = τ ^ (-k) ↔ (d : ℤ) ∣ k := by
    intro k
    constructor
    · intro hk
      have hdz : (0 : ℤ) < d := by exact_mod_cast hd.1
      have e := Int.emod_add_mul_ediv k d
      set q := k / d
      set r := k % d
      have r0 : 0 ≤ r := Int.emod_nonneg _ hdz.ne'
      have r1 : r < d := Int.emod_lt_of_pos _ hdz
      have hq : σ ^ ((d : ℤ) * q) = τ ^ (-((d : ℤ) * q)) := by
        rw [zpow_mul, hd.2, ← zpow_mul, neg_mul]
      have hr : σ ^ r = τ ^ (-r) := by
        have : r = k - d * q := by omega
        rw [this, zpow_sub, hk, hq, ← zpow_sub]
        congr 1; ring
      by_contra hnd
      have rpos : 0 < r := by
        rcases r0.lt_or_eq with h | h
        · exact h
        · exfalso; apply hnd; exact Int.dvd_of_emod_eq_zero h.symm
      apply hmin r.toNat (by omega)
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg r0]; exact hr
    · rintro ⟨j, rfl⟩
      rw [zpow_mul, hd.2, ← zpow_mul, neg_mul]
  refine ⟨d, hd.1, ?_, ?_⟩
  · exact_mod_cast (iff m).1 hm'
  · intro k
    apply cardI
    simp only [OMA.S_mo_285327.edgeBundleAction, if_true,
      show ¬ ((1 : Fin 2) = 0) by decide, if_false]
    exact iff k

theorem partC (m : ℕ) (σ : Equiv.Perm (Fin m)) (hσ : orderOf σ = m) (k : ℤ) :
    Nat.card (Set.range (OMA.S_mo_285327.edgeBundleAction σ σ k)) =
      if (m : ℤ) ∣ 2 * k then 1 else 2 := by
  classical
  apply cardI
  simp only [OMA.S_mo_285327.edgeBundleAction, if_true,
    show ¬ ((1 : Fin 2) = 0) by decide, if_false]
  have := orderOf_dvd_iff_zpow_eq_one (x := σ) (i := 2 * k)
  rw [hσ] at this
  rw [this, zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add, two_mul]

end OMA.P285327

open OMA.P285327 in
theorem OMA.solution : type_of% @OMA.S_mo_285327.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V A T _ _ _ ρ
    refine ⟨fun a k => a1 ρ a k, ?_, fun t₀ label h u v a => a3 ρ t₀ label h u v a,
      fun r => a4 ρ r⟩
    intro a b hab
    have h1 : a ∈ AddSubgroup.zmultiples b := hab ▸ AddSubgroup.mem_zmultiples a
    have h2 : b ∈ AddSubgroup.zmultiples a := hab ▸ AddSubgroup.mem_zmultiples b
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
    apply le_antisymm (a1 ρ b k)
    have := a1 ρ (k • b) j
    rw [hj] at this
    exact this
  · intro m σ τ hm hσ hτ
    exact partB m σ τ hm hσ hτ
  · intro m σ hm hσ k
    exact partC m σ hσ k
