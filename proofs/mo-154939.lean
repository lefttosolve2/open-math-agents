import OMAStatements.S_mo_154939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_154939.main := by
  refine ⟨?_, ?_⟩
  · intro k hk σ c₁ c₂ hσ hc₁ hc₂ hmul
    have hs1 : Equiv.Perm.sign c₁ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, hc₁]
      simp [pow_add, pow_mul]
    have hs2 : Equiv.Perm.sign c₂ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, hc₂]
      simp [pow_add, pow_mul]
    have hss : Equiv.Perm.sign σ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, hσ]
      simp [Multiset.sum_replicate, Multiset.card_replicate, pow_add, pow_mul]
      exact hk.neg_one_pow
    have hsign := congrArg Equiv.Perm.sign hmul
    rw [map_mul, hs1, hs2, hss] at hsign
    norm_num at hsign
  · let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let α : Equiv.Perm (Fin 4) :=
      { toFun := ![2, 3, 1, 0]
        invFun := ![3, 2, 0, 1]
        left_inv := fun x => by fin_cases x <;> rfl
        right_inv := fun x => by fin_cases x <;> rfl }
    have hα_cyc : α.IsCycle := by
      refine ⟨0, by decide, fun y _ => ?_⟩
      fin_cases y
      · exact ⟨(0 : ℤ), rfl⟩
      · exact ⟨(2 : ℤ), rfl⟩
      · exact ⟨(1 : ℤ), rfl⟩
      · exact ⟨(3 : ℤ), rfl⟩
    have hα_supp : α.support = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro x
      rw [Equiv.Perm.mem_support]
      fin_cases x <;> decide
    have hα_ct : α.cycleType = {4} := by
      rw [hα_cyc.cycleType, hα_supp]
      simp
    have hα_inv_ct : α⁻¹.cycleType = {4} := by
      rw [Equiv.Perm.cycleType_inv, hα_ct]
    have hα_sq : α * α = τ := by
      ext x
      fin_cases x <;> rfl
    have hα_inv_sq : α⁻¹ * α⁻¹ = τ := by
      ext x
      fin_cases x <;> rfl
    have hne : (α, α) ≠ (α⁻¹, α⁻¹) := by
      intro h
      have h1 : α 0 = α⁻¹ 0 := congrFun (congrArg DFunLike.coe (congrArg Prod.fst h)) 0
      revert h1
      decide
    have hset :
        Finset.univ.filter (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
          p.1.cycleType = {4} ∧ p.2.cycleType = {4} ∧ p.1 * p.2 = τ) =
        {(α, α), (α⁻¹, α⁻¹)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hc1, hc2, hmul⟩
        have hc1_card : p.1.support.card = 4 := by
          rw [← Equiv.Perm.sum_cycleType, hc1]
          simp
        have hc1_supp : p.1.support = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hc1_card)
        have hfp1 : ∀ x : Fin 4, p.1 x ≠ x := by
          intro x
          rw [← Equiv.Perm.mem_support, hc1_supp]
          exact Finset.mem_univ x
        have hc1_cyc : p.1.IsCycle :=
          Equiv.Perm.card_cycleType_eq_one.mp (by rw [hc1]; simp)
        have hc1_ord : orderOf p.1 = 4 := by
          rw [hc1_cyc.orderOf, hc1_card]
        have hsq1 : p.1 ^ 2 ≠ 1 := by
          intro h
          have hdvd := orderOf_dvd_of_pow_eq_one h
          rw [hc1_ord] at hdvd
          norm_num at hdvd
        have hc2_card : p.2.support.card = 4 := by
          rw [← Equiv.Perm.sum_cycleType, hc2]
          simp
        have hc2_supp : p.2.support = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hc2_card)
        have hfp2 : ∀ x : Fin 4, p.2 x ≠ x := by
          intro x
          rw [← Equiv.Perm.mem_support, hc2_supp]
          exact Finset.mem_univ x
        have hntau : ∀ x : Fin 4, p.1 x ≠ τ x := by
          intro x hx
          have hpx : p.2 x = x := by
            apply p.1.injective
            have hmulx := congrArg (fun f : Equiv.Perm (Fin 4) => f x) hmul
            simpa [Equiv.Perm.mul_apply, hx] using hmulx
          exact hfp2 x hpx
        have h00 : p.1 0 ≠ 0 := hfp1 0
        have h01 : p.1 0 ≠ 1 := hntau 0
        have h10 : p.1 1 ≠ 0 := hntau 1
        have h11 : p.1 1 ≠ 1 := hfp1 1
        have h22 : p.1 2 ≠ 2 := hfp1 2
        have h23 : p.1 2 ≠ 3 := hntau 2
        have h32 : p.1 3 ≠ 2 := hntau 3
        have h33 : p.1 3 ≠ 3 := hfp1 3
        have h01_ne : p.1 0 ≠ p.1 1 := fun h => by have := p.1.injective h; contradiction
        have h23_ne : p.1 2 ≠ p.1 3 := fun h => by have := p.1.injective h; contradiction
        have h0_cases : p.1 0 = 2 ∨ p.1 0 = 3 := by
          match h : p.1 0 with
          | 0 => exact absurd h h00
          | 1 => exact absurd h h01
          | 2 => exact Or.inl rfl
          | 3 => exact Or.inr rfl
        have h2_cases : p.1 2 = 0 ∨ p.1 2 = 1 := by
          match h : p.1 2 with
          | 0 => exact Or.inl rfl
          | 1 => exact Or.inr rfl
          | 2 => exact absurd h h22
          | 3 => exact absurd h h23
        rcases h0_cases with h0 | h0 <;> rcases h2_cases with h2 | h2
        · exfalso
          have h1 : p.1 1 = 3 := by
            match h : p.1 1 with
            | 0 => exact absurd h h10
            | 1 => exact absurd h h11
            | 2 => exact absurd (h0.trans h.symm) h01_ne
            | 3 => rfl
          have h3 : p.1 3 = 1 := by
            match h : p.1 3 with
            | 0 => exact absurd (h2.trans h.symm) h23_ne
            | 1 => rfl
            | 2 => exact absurd h h32
            | 3 => exact absurd h h33
          apply hsq1
          ext x
          fin_cases x <;> simp [sq, Equiv.Perm.mul_apply, h0, h1, h2, h3]
        · left
          have h1 : p.1 1 = 3 := by
            match h : p.1 1 with
            | 0 => exact absurd h h10
            | 1 => exact absurd h h11
            | 2 => exact absurd (h0.trans h.symm) h01_ne
            | 3 => rfl
          have h3 : p.1 3 = 0 := by
            match h : p.1 3 with
            | 0 => rfl
            | 1 => exact absurd (h2.trans h.symm) h23_ne
            | 2 => exact absurd h h32
            | 3 => exact absurd h h33
          have hp1 : p.1 = α := by
            ext x
            fin_cases x <;> simp [α, h0, h1, h2, h3]
          have hp2 : p.2 = α := by
            have := congrArg (p.1⁻¹ * ·) hmul
            simpa [hp1, ← hα_sq] using this
          exact Prod.ext hp1 hp2
        · right
          have h1 : p.1 1 = 2 := by
            match h : p.1 1 with
            | 0 => exact absurd h h10
            | 1 => exact absurd h h11
            | 2 => rfl
            | 3 => exact absurd (h0.trans h.symm) h01_ne
          have h3 : p.1 3 = 1 := by
            match h : p.1 3 with
            | 0 => exact absurd (h2.trans h.symm) h23_ne
            | 1 => rfl
            | 2 => exact absurd h h32
            | 3 => exact absurd h h33
          have hp1 : p.1 = α⁻¹ := by
            ext x
            fin_cases x <;> simp [α, h0, h1, h2, h3]
          have hp2 : p.2 = α⁻¹ := by
            have := congrArg (p.1⁻¹ * ·) hmul
            simpa [hp1, ← hα_inv_sq] using this
          exact Prod.ext hp1 hp2
        · exfalso
          have h1 : p.1 1 = 2 := by
            match h : p.1 1 with
            | 0 => exact absurd h h10
            | 1 => exact absurd h h11
            | 2 => rfl
            | 3 => exact absurd (h0.trans h.symm) h01_ne
          have h3 : p.1 3 = 0 := by
            match h : p.1 3 with
            | 0 => rfl
            | 1 => exact absurd (h2.trans h.symm) h23_ne
            | 2 => exact absurd h h32
            | 3 => exact absurd h h33
          apply hsq1
          ext x
          fin_cases x <;> simp [sq, Equiv.Perm.mul_apply, h0, h1, h2, h3]
      · rintro (rfl | rfl)
        · exact ⟨hα_ct, hα_ct, hα_sq⟩
        · exact ⟨hα_inv_ct, hα_inv_ct, hα_inv_sq⟩
    change (Finset.univ.filter (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
      p.1.cycleType = {4} ∧ p.2.cycleType = {4} ∧ p.1 * p.2 = τ)).card = 2
    rw [hset, Finset.card_pair hne]
