import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1

namespace Quartic

lemma prod_union_le (s t : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
    ∏ p ∈ s ∪ t, p ≤ (∏ p ∈ s, p) * ∏ p ∈ t, p := by
  rw [← Finset.prod_union_inter]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun p hp => ?_))
  exact hs p (Finset.mem_inter.mp hp).1

lemma sixteen (a b : ℕ) (B : ℕ) (hab : a.Coprime b) (h : a ^ 4 + B = (a + b) ^ 4) :
    16 ∣ a ^ 4 * B * (a + b) ^ 4 := by
  have even4 : ∀ n : ℕ, 2 ∣ n → 16 ∣ n ^ 4 := by
    intro n hn
    exact pow_dvd_pow_of_dvd hn 4
  rcases Nat.even_or_odd a with ha | ⟨i, hi⟩
  · exact ((even4 a ha.two_dvd).mul_right _).mul_right _
  rcases Nat.even_or_odd (a + b) with hc | ⟨j, hj⟩
  · exact (even4 _ hc.two_dvd).mul_left _
  have odd4 : ∀ k : ℕ, ∃ m, (2 * k + 1) ^ 4 = 16 * m + 1 := by
    intro k
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
    refine ⟨t * (2 * k * (k + 1) + 1), ?_⟩
    have e : (2 * k + 1) ^ 4 = 8 * (k * (k + 1)) * (2 * (k * (k + 1)) + 1) + 1 := by ring
    rw [e, ht]
    have : 2 * k * (k + 1) = 2 * (t + t) := by rw [← ht]; ring
    rw [this]
    ring
  obtain ⟨x, hx⟩ := odd4 i
  obtain ⟨y, hy⟩ := odd4 j
  rw [← hi] at hx
  rw [← hj] at hy
  have : 16 ∣ B := by
    refine ⟨y - x, ?_⟩
    omega
  exact (this.mul_left _).mul_right _

end Quartic

theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1.H2 := by
  intro a b c ha hb hc hpw habc
  have hab : a.Coprime b := by
    by_cases h : a = b
    · have hac : a.Coprime c := hpw (by simp) (by simp) (by omega)
      have h2 : a.Coprime (a + a) := by
        have e : c = a + a := by omega
        rwa [e] at hac
      rw [← h]
      exact Nat.coprime_self_add_right.mp h2
    · exact hpw (by simp) (by simp) h
  subst habc
  have hac : a.Coprime (a + b) := Nat.coprime_self_add_right.mpr hab
  have hlt : a ^ 4 < (a + b) ^ 4 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B, B = (a + b) ^ 4 - a ^ 4 := ⟨_, rfl⟩
  have hsum : a ^ 4 + B = (a + b) ^ 4 := by omega
  have hfac : B = b * (a + b + a) * ((a + b) ^ 2 + a ^ 2) := by
    have : a ^ 4 + b * (a + b + a) * ((a + b) ^ 2 + a ^ 2) = (a + b) ^ 4 := by ring
    omega
  have hAC : (a ^ 4).Coprime ((a + b) ^ 4) := Nat.Coprime.pow 4 4 hac
  have hAB : (a ^ 4).Coprime B := by
    rw [← hsum] at hAC
    exact Nat.coprime_self_add_right.mp hAC
  have hBC : B.Coprime ((a + b) ^ 4) := by
    rw [← hsum]
    exact Nat.coprime_add_self_right.mpr hAB.symm
  have hA0 : 0 < a ^ 4 := pow_pos ha 4
  have hB0 : 0 < B := by omega
  have hC0 : 0 < (a + b) ^ 4 := pow_pos hc 4
  refine ⟨a ^ 4, B, (a + b) ^ 4, hA0, hB0, hC0, ?_, hsum, rfl, rfl,
    Quartic.sixteen a b B hab hsum, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | assumption
      | exact Nat.Coprime.symm (by assumption)
  · unfold ABC.radical
    simp only [id_eq]
    set X := (a + b + a) * ((a + b) ^ 2 + a ^ 2) with hX
    have hX0 : 0 < X := by
      have : 0 < (a + b) ^ 2 := pow_pos hc 2
      exact Nat.mul_pos (by omega) (by omega)
    have hXle : X ≤ 4 * (a + b) ^ 3 := by
      have h1 : a + b + a ≤ 2 * (a + b) := by omega
      have h2 : (a + b) ^ 2 + a ^ 2 ≤ 2 * (a + b) ^ 2 := by
        have : a ^ 2 ≤ (a + b) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      refine (Nat.mul_le_mul h1 h2).trans (le_of_eq ?_)
      ring
    have hsub : (a ^ 4 * B * (a + b) ^ 4).primeFactors
        ⊆ (a * b * (a + b)).primeFactors ∪ X.primeFactors := by
      intro p hp
      obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
      have habc0 : a * b * (a + b) ≠ 0 := (Nat.mul_pos (Nat.mul_pos ha hb) hc).ne'
      rw [Finset.mem_union, Nat.mem_primeFactors, Nat.mem_primeFactors]
      rcases (Nat.Prime.dvd_mul hpp).mp hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hpp).mp hd with hd | hd
        · have := hpp.dvd_of_dvd_pow hd
          exact Or.inl ⟨hpp, (this.mul_right _).mul_right _, habc0⟩
        · rw [hfac, mul_assoc, ← hX] at hd
          rcases (Nat.Prime.dvd_mul hpp).mp hd with hd | hd
          · exact Or.inl ⟨hpp, (hd.mul_left _).mul_right _, habc0⟩
          · exact Or.inr ⟨hpp, hd, hX0.ne'⟩
      · have := hpp.dvd_of_dvd_pow hd
        exact Or.inl ⟨hpp, this.mul_left _, habc0⟩
    have pos : ∀ n : ℕ, ∀ p ∈ n.primeFactors, 0 < p := fun n p hp =>
      (Nat.prime_of_mem_primeFactors hp).pos
    have h1 : ∏ p ∈ (a ^ 4 * B * (a + b) ^ 4).primeFactors, p
        ≤ ∏ p ∈ (a * b * (a + b)).primeFactors ∪ X.primeFactors, p := by
      refine Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => ?_)
      rcases Finset.mem_union.mp hp with h | h
      · exact pos _ p h
      · exact pos _ p h
    have h2 : ∏ p ∈ X.primeFactors, p ≤ X :=
      Nat.le_of_dvd hX0 (Nat.prod_primeFactors_dvd X)
    refine h1.trans ((Quartic.prod_union_le _ _ (pos _)).trans ?_)
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (h2.trans hXle)
