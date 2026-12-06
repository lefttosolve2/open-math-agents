import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R99.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R99.H1.R1.H1.R1
-- Credit: @josusanmartin
-- Average over the p translates c: the sets of n in 1..p with n - c in B are k-AP-free in the integers because reduction mod p is injective on 1..p, and their weights sum to |B| times the total weight, so the best translate does at least the average.

lemma oma_modp_inj (p x y : ℕ) (hx1 : 1 ≤ x) (hxp : x ≤ p) (hy1 : 1 ≤ y) (hyp : y ≤ p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have h' : x % p = y % p := (ZMod.natCast_eq_natCast_iff' x y p).mp h
  rcases Nat.lt_or_ge x p with hx | hx <;> rcases Nat.lt_or_ge y p with hy | hy
  · rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'
  · have : y = p := by omega
    subst this
    rw [Nat.mod_eq_of_lt hx, Nat.mod_self] at h'
    omega
  · have : x = p := by omega
    subst this
    rw [Nat.mod_eq_of_lt hy, Nat.mod_self] at h'
    omega
  · omega

lemma oma_pull (p k : ℕ) (c : ZMod p) (B : Set (ZMod p)) (hB : B.IsAPOfLengthFree k)
    (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x ∧ x ≤ p) (hmap : ∀ x ∈ X, (x : ZMod p) - c ∈ B) :
    X.IsAPOfLengthFree k := by
  intro t ht hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  apply hB ((fun x : ℕ => (x : ZMod p) - c) '' t)
  · rintro _ ⟨x, hx, rfl⟩
    exact hmap x (ht hx)
  · refine ⟨(a : ZMod p) - c, (d : ZMod p), ?_, ?_⟩
    · rw [ENat.card_coe_set_eq] at hcard ⊢
      rw [Set.InjOn.encard_image]
      · exact hcard
      · intro x hx y hy hxy
        have hx' := hX x (ht hx)
        have hy' := hX y (ht hy)
        simp only [sub_left_inj] at hxy
        exact oma_modp_inj p x y hx'.1 hx'.2 hy'.1 hy'.2 hxy
    · ext y
      simp only [Set.mem_image, heq, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by simp only [nsmul_eq_mul]; push_cast; ring⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, by simp only [nsmul_eq_mul]; push_cast; ring⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R1.H2 := by
  classical
  intro k p _ hp B hB w
  have hF : Fact p.Prime := Fact.mk hp
  let A : ZMod p → Finset ℕ := fun c => (Finset.Icc 1 p).filter (fun n => (n : ZMod p) - c ∈ B)
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ (fun c => ∑ n ∈ A c, w n)
    Finset.univ_nonempty
  refine ⟨A c, ?_, ?_⟩
  · apply oma_pull p k c (B : Set (ZMod p)) hB
    · intro x hx
      exact Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  · have hcount : ∀ n : ℕ, (Finset.univ.filter (fun c' : ZMod p => (n : ZMod p) - c' ∈ B)).card = B.card := by
      intro n
      apply Finset.card_nbij' (fun c' => (n : ZMod p) - c') (fun b => (n : ZMod p) - b)
      · intro c' hc'
        try simp only [Finset.mem_coe] at hc' ⊢
        exact (Finset.mem_filter.mp hc').2
      · intro b hb
        try simp only [Finset.mem_coe] at hb ⊢
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa using hb
      · intro c' _
        simp
      · intro b _
        simp
    have hsum : ∑ c', ∑ n ∈ A c', w n = (B.card : ℝ) * ∑ n ∈ Finset.Icc 1 p, w n := by
      simp only [A, Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount n]
      try ring
    have hle : ∑ c', ∑ n ∈ A c', w n ≤ ∑ _c' : ZMod p, ∑ n ∈ A c, w n :=
      Finset.sum_le_sum (fun c' _ => hc c' (Finset.mem_univ _))
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hsum] at hle
    exact hle
