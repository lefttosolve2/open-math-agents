import OMAStatements.S_mo_154939

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Equiv Equiv.Perm

private lemma cycleType_eq_four_iff (c : Perm (Fin 4)) :
    c.cycleType = {4} ↔ c 0 ≠ 0 ∧ c (c 0) ≠ 0 ∧ c (c (c 0)) ≠ 0 := by
  constructor
  · intro hc
    have hcyc : c.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hc]
      simp
    have hcard : c.support.card = 4 := by
      have := Equiv.Perm.sum_cycleType c
      rw [hc] at this
      simpa using this.symm
    have hsup : c.support = Finset.univ := by
      exact Finset.eq_univ_of_card _ (by simpa using hcard)
    have h0 : (0 : Fin 4) ∈ c.support := by simp [hsup]
    have hord : orderOf c = 4 := by
      rw [hcyc.orderOf, hcard]
    have hpow_ne : ∀ m : ℕ, 0 < m → m < 4 → (c ^ m) 0 ≠ 0 := by
      intro m hm1 hm2 hfix
      have hcm : c ^ m = 1 := by
        ext x
        have hx : x ∈ c.support := by simp [hsup]
        obtain ⟨k, rfl⟩ := hcyc.sameCycle (by simpa using h0) (by simpa using hx)
        have : (c ^ m) ((c ^ k) 0) = (c ^ k) ((c ^ m) 0) := by
          rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
        rw [this, hfix]
        simp
      have hdvd : orderOf c ∣ m := orderOf_dvd_of_pow_eq_one hcm
      rw [hord] at hdvd
      omega
    refine ⟨?_, ?_, ?_⟩
    · simpa using hpow_ne 1 (by omega) (by omega)
    · simpa [pow_succ] using hpow_ne 2 (by omega) (by omega)
    · simpa [pow_succ] using hpow_ne 3 (by omega) (by omega)
  · rintro ⟨h1, h2, h3⟩
    have h01 : (0 : Fin 4) ≠ c 0 := h1.symm
    have h02 : (0 : Fin 4) ≠ c (c 0) := h2.symm
    have h03 : (0 : Fin 4) ≠ c (c (c 0)) := h3.symm
    have h12 : c 0 ≠ c (c 0) := fun h => h1 (c.injective h).symm
    have h13 : c 0 ≠ c (c (c 0)) := fun h => h2 (c.injective h).symm
    have h23 : c (c 0) ≠ c (c (c 0)) := fun h => h1 (c.injective (c.injective h)).symm
    have huniv : ({0, c 0, c (c 0), c (c (c 0))} : Finset (Fin 4)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp [Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
    have hall : ∀ y : Fin 4, ∃ i : ℕ, (c ^ i) 0 = y := by
      intro y
      have hy : y ∈ ({0, c 0, c (c 0), c (c (c 0))} : Finset (Fin 4)) := by
        rw [huniv]; exact Finset.mem_univ y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp [pow_succ]⟩
      · exact ⟨3, by simp [pow_succ]⟩
    have hcyc : c.IsCycle := by
      refine ⟨0, h1, fun y _ => ?_⟩
      obtain ⟨i, rfl⟩ := hall y
      exact ⟨i, by simp⟩
    have hsup : c.support = Finset.univ := by
      ext y
      simp only [Perm.mem_support, Finset.mem_univ, iff_true]
      obtain ⟨i, rfl⟩ := hall y
      intro hfix
      have : (c ^ i) (c 0) = (c ^ i) 0 := by
        rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, hfix]
      exact h1 ((c ^ i).injective this)
    rw [hcyc.cycleType, hsup]
    simp

private lemma eq_mk4_of_four_cycle (c : Perm (Fin 4))
    (h1 : c 0 ≠ 0) (h2 : c (c 0) ≠ 0) (h3 : c (c (c 0)) ≠ 0) :
    c = Equiv.swap 0 (c 0) * Equiv.swap (c 0) (c (c 0)) * Equiv.swap (c (c 0)) (c (c (c 0))) := by
  set a := c 0
  set b := c a
  set d := c b
  have h0a : (0 : Fin 4) ≠ a := h1.symm
  have h0b : (0 : Fin 4) ≠ b := h2.symm
  have h0d : (0 : Fin 4) ≠ d := h3.symm
  have hab : a ≠ b := fun h => h1 (c.injective h).symm
  have had : a ≠ d := fun h => h2 (c.injective h).symm
  have hbd : b ≠ d := fun h => h1 (c.injective (c.injective h)).symm
  have huniv : ({0, a, b, d} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem, h0a, h0b, h0d, hab, had, hbd]
  have hcd : c d = 0 := by
    have hmem : c d ∈ ({0, a, b, d} : Finset (Fin 4)) := by
      rw [huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact h
    · exact absurd (c.injective h) h3
    · exact absurd (c.injective h) had.symm
    · exact absurd (c.injective h) hbd.symm
  ext x
  have hx : x ∈ ({0, a, b, d} : Finset (Fin 4)) := by
    rw [huniv]; exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h0b, h0d, h0a, a]
  · simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, had, h0b.symm, hab.symm, b]
  · simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, had.symm, hbd.symm, h0d.symm, d]
  · simp [Perm.mul_apply, hcd, a]

theorem OMA.solution : type_of% @OMA.S_mo_154939.main := by
  constructor
  · intro k hk σ c₁ c₂ hσ h1 h2 heq
    have hsign : Perm.sign (c₁ * c₂) = Perm.sign σ := congrArg Perm.sign heq
    rw [map_mul] at hsign
    have hs : ∀ p : Perm (Fin (2 * k)), Perm.sign p = (-1 : ℤˣ) ^ (p.cycleType.sum + p.cycleType.card) := by
      intro p
      exact Perm.sign_of_cycleType p
    rw [hs c₁, hs c₂, hs σ, h1, h2, hσ] at hsign
    simp only [Multiset.sum_singleton, Multiset.card_singleton, Multiset.sum_replicate,
      smul_eq_mul, Multiset.card_replicate] at hsign
    rw [← pow_add] at hsign
    obtain ⟨m, rfl⟩ := hk
    have hL : (-1 : ℤˣ) ^ (2 * (2 * m + 1) + 1 + (2 * (2 * m + 1) + 1)) = 1 := by
      have : 2 * (2 * m + 1) + 1 + (2 * (2 * m + 1) + 1) = 2 * (4 * m + 3) := by ring
      rw [this, pow_mul]
      norm_num
    have hR : (-1 : ℤˣ) ^ ((2 * m + 1) * 2 + (2 * m + 1)) = -1 := by
      have : (2 * m + 1) * 2 + (2 * m + 1) = 2 * (3 * m + 1) + 1 := by ring
      rw [this, pow_succ, pow_mul]
      norm_num
    rw [hL, hR] at hsign
    exact absurd hsign (by decide)
  · let α : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3
    let β : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2
    have hset :
        Finset.univ.filter (fun p : Perm (Fin 4) × Perm (Fin 4) =>
          p.1.cycleType = {4} ∧ p.2.cycleType = {4} ∧
            p.1 * p.2 = Equiv.swap 0 1 * Equiv.swap 2 3) =
        {(α, α), (β, β)} := by
      ext ⟨c₁, c₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, cycleType_eq_four_iff]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, hc2, hprod⟩
        have hc2_eq : c₂ = c₁⁻¹ * (Equiv.swap 0 1 * Equiv.swap 2 3) :=
          eq_inv_mul_of_mul_eq hprod
        subst hc2_eq
        have hc1_eq := eq_mk4_of_four_cycle c₁ h1 h2 h3
        have hab : c₁ 0 ≠ c₁ (c₁ 0) := fun h => h1 (c₁.injective h).symm
        have had : c₁ 0 ≠ c₁ (c₁ (c₁ 0)) := fun h => h2 (c₁.injective h).symm
        have hbd : c₁ (c₁ 0) ≠ c₁ (c₁ (c₁ 0)) := fun h => h1 (c₁.injective (c₁.injective h)).symm
        generalize ha : c₁ 0 = a at h1 h2 h3 hab had hbd hc1_eq
        generalize hb : c₁ a = b at h2 h3 hab had hbd hc1_eq
        generalize hd : c₁ b = d at h3 had hbd hc1_eq
        clear ha hb hd
        subst hc1_eq
        fin_cases a <;> fin_cases b <;> fin_cases d <;>
          first
          | exact absurd rfl h1
          | exact absurd rfl h2
          | exact absurd rfl h3
          | exact absurd rfl hab
          | exact absurd rfl had
          | exact absurd rfl hbd
          | (revert hc2; decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    rw [hset, Finset.card_pair]
    decide
