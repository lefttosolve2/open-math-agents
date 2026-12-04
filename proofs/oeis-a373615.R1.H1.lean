import OMAReductions.R_oeis_a373615_R1

-- Step oeis-a373615.R1.H1: hypothesis H1 of reduction oeis-a373615.R1
-- Credit: @josusanmartin
-- Write m = q a + b with b < q; a is a sum of divisors of c, b at most sigma(c) is a sum of divisors of c by the greedy characterisation of practical numbers, and the two sets {d q} and B are disjoint since elements of B are below q.

lemma oma_L (c : ℕ) (hc : OMA.S_oeis_a373615.IsPractical c) : ∀ k m : ℕ,
    m ≤ ∑ d ∈ c.divisors.filter (· ≤ k), d → ∃ s ⊆ c.divisors.filter (· ≤ k), ∑ i ∈ s, i = m := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have h0 : ∑ d ∈ c.divisors.filter (· ≤ 0), d = 0 :=
      Finset.sum_eq_zero (fun d hd => by simp at hd; omega)
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp
    omega
  | succ k ih =>
    intro m hm
    have hsub : c.divisors.filter (· ≤ k) ⊆ c.divisors.filter (· ≤ k + 1) := by
      intro d hd
      simp only [Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, by omega⟩
    by_cases hk : k + 1 ∈ c.divisors
    · have hins : c.divisors.filter (· ≤ k + 1) = insert (k + 1) (c.divisors.filter (· ≤ k)) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · intro h
          by_cases e : d = k + 1
          · exact Or.inl e
          · exact Or.inr ⟨h.1, by omega⟩
        · rintro (e | h)
          · subst e; exact ⟨hk, le_refl _⟩
          · exact ⟨h.1, by omega⟩
      have hnot : k + 1 ∉ c.divisors.filter (· ≤ k) := by
        simp
      rw [hins, Finset.sum_insert hnot] at hm
      have hgreedy : k + 1 ≤ (∑ d ∈ c.divisors.filter (· ≤ k), d) + 1 := by
        by_contra hlt
        have hkc : k + 1 ≤ c := Nat.divisor_le hk
        obtain ⟨s, hs, hssum⟩ := hc.2 ((∑ d ∈ c.divisors.filter (· ≤ k), d) + 1) (by omega)
        have hs' : s ⊆ c.divisors.filter (· ≤ k) := by
          intro i hi
          have hle : i ≤ ∑ j ∈ s, j := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hi
          simp only [Finset.mem_filter]
          exact ⟨hs hi, by rw [hssum] at hle; omega⟩
        have := Finset.sum_le_sum_of_subset (f := id) hs'
        simp at this
        omega
      by_cases hmS : m ≤ ∑ d ∈ c.divisors.filter (· ≤ k), d
      · obtain ⟨s, hs, hss⟩ := ih m hmS
        exact ⟨s, hs.trans hsub, hss⟩
      · obtain ⟨s, hs, hss⟩ := ih (m - (k + 1)) (by omega)
        have hks : k + 1 ∉ s := fun h => hnot (hs h)
        refine ⟨insert (k + 1) s, ?_, ?_⟩
        · rw [hins]
          exact Finset.insert_subset_insert _ hs
        · rw [Finset.sum_insert hks, hss]
          omega
    · have heq : c.divisors.filter (· ≤ k + 1) = c.divisors.filter (· ≤ k) := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · intro h
          refine ⟨h.1, ?_⟩
          by_contra hd
          exact hk (by rw [show k + 1 = d by omega]; exact h.1)
        · intro h
          exact ⟨h.1, by omega⟩
      rw [heq] at hm ⊢
      exact ih m hm

lemma oma_Lfull (c : ℕ) (hc : OMA.S_oeis_a373615.IsPractical c) (m : ℕ)
    (hm : m ≤ ∑ d ∈ c.divisors, d) : ∃ s ⊆ c.divisors, ∑ i ∈ s, i = m := by
  have e : c.divisors.filter (· ≤ c) = c.divisors :=
    Finset.filter_true_of_mem (fun d hd => Nat.divisor_le hd)
  have := oma_L c hc c m (by rw [e]; exact hm)
  rw [e] at this
  exact this

theorem OMA.solution : OMA.R_oeis_a373615_R1.H1 := by
  intro c q hc hq hqs
  have hc0 : 0 < c := hc.1
  have hq0 : 0 < q := hq.pos
  refine ⟨Nat.mul_pos hc0 hq0, ?_⟩
  intro m hm
  have ha : m / q ≤ c := by
    rw [Nat.div_le_iff_le_mul_add_pred hq0]
    nlinarith
  have hb : m % q < q := Nat.mod_lt _ hq0
  obtain ⟨A, hA, hAs⟩ := hc.2 (m / q) ha
  obtain ⟨B, hB, hBs⟩ := oma_Lfull c hc (m % q) (by omega)
  have hcq : c * q ≠ 0 := by positivity
  have hinj : Set.InjOn (fun d => d * q) (A : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_right hq0 hxy
  have hdisj : Disjoint B (A.image (fun d => d * q)) := by
    rw [Finset.disjoint_left]
    intro x hxB hxA
    obtain ⟨d, hdA, rfl⟩ := Finset.mem_image.mp hxA
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (hA hdA)
    have hle : d * q ≤ ∑ i ∈ B, i := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxB
    rw [hBs] at hle
    nlinarith
  refine ⟨B ∪ A.image (fun d => d * q), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.divisors_subset_of_dvd hcq (dvd_mul_right c q) (hB hx)
    · obtain ⟨d, hdA, rfl⟩ := Finset.mem_image.mp hx
      have hd := Nat.dvd_of_mem_divisors (hA hdA)
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right hd q, hcq⟩
  · rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_mul, hAs, hBs]
    have := Nat.div_add_mod m q
    linarith
