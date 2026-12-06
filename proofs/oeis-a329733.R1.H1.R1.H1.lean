import OMAReductions.R_oeis_a329733_R1_H1_R1

namespace A329733Narrow

open OMA.S_oeis_a329733

private theorem least_le {n m : ℕ} {S : Finset ℕ} (h : validSet n m S) : a732 n ≤ m :=
  Nat.sInf_le (s := {m | ∃ S : Finset ℕ, validSet n m S}) ⟨S, h⟩

private theorem least_valid {n m : ℕ} {S : Finset ℕ} (h : validSet n m S) :
    ∃ T : Finset ℕ, validSet n (a732 n) T :=
  Nat.sInf_mem (s := {m | ∃ S : Finset ℕ, validSet n m S}) ⟨m, S, h⟩

private theorem valid_sets_finite (n m : ℕ) : {S : Finset ℕ | validSet n m S}.Finite := by
  apply ((Finset.Icc n m).powerset.finite_toSet).subset
  intro S hs
  exact Finset.mem_powerset.mpr (fun x hx => Finset.mem_Icc.mpr (hs.2.2.1 x hx))

/-- A positive valuation below three rules out a cube. -/
private theorem no_cube {p l u : ℕ} {S : Finset ℕ} (hl : 0 < l)
    (hS : S ⊆ Finset.Icc l u) (hp : ∃ x ∈ S, 0 < x.factorization p)
    (hu : (∑ x ∈ Finset.Icc l u, x.factorization p) < 3)
    (hCube : ∃ c : ℕ, (∏ x ∈ S, x) = c ^ 3) : False := by
  have hnonzero (x : ℕ) (hx : x ∈ S) : x ≠ 0 :=
    (hl.trans_le (Finset.mem_Icc.mp (hS hx)).1).ne'
  obtain ⟨x, hx, hp⟩ := hp
  obtain ⟨c, hc⟩ := hCube
  have hfactor : (∑ x ∈ S, x.factorization p) = 3 * c.factorization p := by
    rw [← Nat.factorization_prod_apply hnonzero, hc, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
  have hlow : x.factorization p ≤ ∑ t ∈ S, t.factorization p :=
    Finset.single_le_sum (fun t _ => Nat.zero_le (t.factorization p)) hx
  have hhigh : (∑ t ∈ S, t.factorization p) ≤ ∑ t ∈ Finset.Icc l u, t.factorization p :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun t _ _ => Nat.zero_le (t.factorization p))
  omega

private theorem valuation_two : 0 < (2 : ℕ).factorization 2 := by
  rw [Nat.prime_two.factorization_self]
  decide

private theorem valuation_three : 0 < (3 : ℕ).factorization 3 := by
  rw [Nat.prime_three.factorization_self]
  decide

private theorem window_two : (∑ x ∈ Finset.Icc 2 3, x.factorization 2) < 3 := by
  rw [show Finset.Icc 2 3 = {2, 3} by decide]
  norm_num [Finset.sum_insert, Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]

private theorem window_three_at_two : (∑ x ∈ Finset.Icc 2 4, x.factorization 3) < 3 := by
  rw [show Finset.Icc 2 4 = {2, 3, 4} by decide]
  norm_num [Finset.sum_insert, Nat.prime_three.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4)]

private theorem window_three : (∑ x ∈ Finset.Icc 3 8, x.factorization 3) < 3 := by
  have h6 : (6 : ℕ).factorization 3 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
      Nat.prime_three.factorization_self, zero_add]
  rw [show Finset.Icc 3 8 = {3, 4, 5, 6, 7, 8} by decide]
  norm_num [Finset.sum_insert, Nat.prime_three.factorization_self, h6,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 5),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 7),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 8)]

private theorem cube_count (t : ℕ) : a (t ^ 3) = 1 := by
  let n := t ^ 3
  have h : validSet n n ({n} : Finset ℕ) := by
    refine ⟨by simp, by simp, ?_, ⟨t, by simp [n]⟩⟩
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨S, hs⟩ := least_valid h
  have hm : a732 n = n := le_antisymm (least_le h) (hs.2.2.1 n hs.1).2
  change {S : Finset ℕ | validSet n (a732 n) S}.ncard = 1
  rw [hm]
  have hset : {S : Finset ℕ | validSet n n S} = {({n} : Finset ℕ)} := by
    ext T
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hT
      ext x
      simp only [Finset.mem_singleton]
      refine ⟨fun hx => le_antisymm (hT.2.2.1 x hx).2 (hT.2.2.1 x hx).1, ?_⟩
      rintro rfl
      exact hT.1
    · rintro rfl
      exact h
  rw [hset]
  simp

private theorem two_count : a 2 ≤ 1 := by
  have hw : validSet 2 4 ({2, 4} : Finset ℕ) := by
    refine ⟨by decide, by decide, ?_, ⟨2, by norm_num [Finset.prod_insert]⟩⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  have hwidth : a732 2 ≤ 4 := least_le hw
  have hsub : {S : Finset ℕ | validSet 2 (a732 2) S} ⊆ {({2, 4} : Finset ℕ)} := by
    intro S hS
    change validSet 2 (a732 2) S at hS
    have hupper (x : ℕ) (hx : x ∈ S) : 2 ≤ x ∧ x ≤ 4 :=
      ⟨(hS.2.2.1 x hx).1, (hS.2.2.1 x hx).2.trans hwidth⟩
    have h4 : 4 ∈ S := by
      by_contra! h4
      have hI : S ⊆ Finset.Icc 2 3 := by
        intro x hx
        have h := hupper x hx
        have hx4 : x ≠ 4 := fun e => h4 (e ▸ hx)
        exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
      exact no_cube (by decide : 0 < 2) hI ⟨2, hS.1, valuation_two⟩ window_two hS.2.2.2
    have h3 : 3 ∉ S := by
      intro h3
      have hI : S ⊆ Finset.Icc 2 4 := fun x hx => Finset.mem_Icc.mpr (hupper x hx)
      exact no_cube (by decide : 0 < 2) hI ⟨3, h3, valuation_three⟩ window_three_at_two hS.2.2.2
    apply Set.mem_singleton_iff.mpr
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have h := hupper x hx
      have hx3 : x ≠ 3 := fun e => h3 (e ▸ hx)
      omega
    · rintro (rfl | rfl)
      · exact hS.1
      · exact h4
  unfold a
  simpa using Set.ncard_le_ncard hsub

private theorem three_count : 2 ≤ a 3 := by
  have hleft : validSet 3 9 ({3, 9} : Finset ℕ) := by
    refine ⟨by decide, by decide, ?_, ⟨3, by norm_num [Finset.prod_insert]⟩⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  have hright : validSet 3 9 ({3, 8, 9} : Finset ℕ) := by
    refine ⟨by decide, by decide, ?_, ⟨6, by norm_num [Finset.prod_insert]⟩⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  obtain ⟨S, hS⟩ := least_valid hleft
  have hm : a732 3 = 9 := by
    refine le_antisymm (least_le hleft) ?_
    by_contra! hlt
    have hI : S ⊆ Finset.Icc 3 8 := by
      intro x hx
      have h := hS.2.2.1 x hx
      exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
    exact no_cube (by decide : 0 < 3) hI ⟨3, hS.1, valuation_three⟩ window_three hS.2.2.2
  let A : Finset ℕ := {3, 9}
  let B : Finset ℕ := {3, 8, 9}
  have hne : A ≠ B := by decide
  have hsub : ({A, B} : Set (Finset ℕ)) ⊆ {S | validSet 3 9 S} := by
    intro S hs
    rcases Set.mem_insert_iff.mp hs with rfl | hs
    · exact hleft
    · obtain rfl := Set.mem_singleton_iff.mp hs
      exact hright
  unfold a
  rw [hm, ← Set.ncard_pair hne]
  exact Set.ncard_le_ncard hsub (valid_sets_finite 3 9)

private theorem narrow_count {n m : ℕ} (hm : m ≤ n + 2) :
    {S : Finset ℕ | validSet n m S}.ncard ≤ 2 := by
  let A : Finset ℕ := {n, m}
  let B : Finset ℕ := {n, n + 1, m}
  have hsub : {S : Finset ℕ | validSet n m S} ⊆ ({A, B} : Set (Finset ℕ)) := by
    intro S hs
    change validSet n m S at hs
    have hcases (x : ℕ) (hx : x ∈ S) : x = n ∨ x = n + 1 ∨ x = m := by
      have h := hs.2.2.1 x hx
      omega
    by_cases hmid : n + 1 ∈ S
    · apply Set.mem_insert_of_mem
      apply Set.mem_singleton_iff.mpr
      ext x
      simp only [B, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨hcases x, ?_⟩
      rintro (rfl | rfl | rfl)
      · exact hs.1
      · exact hmid
      · exact hs.2.1
    · apply Set.mem_insert_iff.mpr
      left
      ext x
      simp only [A, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases hcases x hx with h | h | h
        · exact Or.inl h
        · exact (hmid (h ▸ hx)).elim
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact hs.1
        · exact hs.2.1
  exact (Set.ncard_le_ncard hsub).trans (by
    simpa using Set.ncard_insert_le A ({B} : Set (Finset ℕ)))

theorem holds : OMA.R_oeis_a329733_R1_H1_R1.H1 := by
  intro n hn hrecord
  by_cases hn3 : n ≤ 3
  · interval_cases n
    · exact Or.inl rfl
    · have h0 : a 0 = 1 := cube_count 0
      have h1 : a 1 = 1 := cube_count 1
      have h := hrecord 0 (by decide)
      omega
    · have h0 : a 0 = 1 := cube_count 0
      have h := hrecord 0 (by decide)
      have h2 := two_count
      omega
    · exact Or.inr (by decide)
  · have h := hrecord 3 (by omega)
    have hn' : a n ≤ 2 := narrow_count hn
    have h3 := three_count
    omega

end A329733Narrow

theorem OMA.solution : OMA.R_oeis_a329733_R1_H1_R1.H1 := A329733Narrow.holds
