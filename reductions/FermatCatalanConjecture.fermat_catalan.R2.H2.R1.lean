import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_R2

-- Reduction FermatCatalanConjecture.fermat_catalan.R2.H2.R1 of step FermatCatalanConjecture.fermat_catalan.R2.H2
-- Credit: @bravehon8690

/-! Split at exponent 84 to permit a weaker height estimate on the tail. -/

namespace OMA.R_FermatCatalanConjecture_fermat_catalan_R2_H2_R1


open FermatCatalanConjecture Finset

-- A height bound for each fixed small signature, with no uniformity required.
def H1 : Prop :=
  ∀ s : Fin 84 × Fin 84 × Fin 84, ∃ B : ℕ, ∀ f ∈ FermatCatalanSet',
    f 3 = s.1.val → f 4 = s.2.1.val → f 5 = s.2.2.val → f 2 ^ f 5 ≤ B

-- Only the tail needs an abc-type estimate, with the product of bases.
def H2 : Prop :=
  ∃ K : ℕ, ∀ f ∈ FermatCatalanSet', (84 ≤ f 3 ∨ 84 ≤ f 4 ∨ 84 ≤ f 5) →
    (f 2 ^ f 5)^6 ≤ K * (f 0 * f 1 * f 2)^7

lemma pair {f : Fin 6 → ℕ} (hf : f ∈ FermatCatalanSet') {i j : Fin 6}
    (hi : i ∈ Icc (3 : Fin 6) 5) (hj : j ∈ Icc (3 : Fin 6) 5) (hne : i ≠ j) :
    (2 ≤ f i ∧ 3 ≤ f j) ∨ (3 ≤ f i ∧ 2 ≤ f j) := by
  have sub : ({i,j} : Finset (Fin 6)) ⊆ Icc 3 5 := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact hi
    · exact hj
  have h := (sum_le_sum_of_subset_of_nonneg sub
    (f := fun k => (1 / f k : ℝ)) (by intros; positivity)).trans_lt hf.2.2.2
  rw [sum_pair hne] at h
  have pi := hf.1 i
  have pj := hf.1 j
  have ui : f i ≠ 1 := by
    intro he
    rw [he, Nat.cast_one, div_one] at h
    linarith [show (0:ℝ) ≤ 1 / f j by positivity]
  have uj : f j ≠ 1 := by
    intro he
    rw [he, Nat.cast_one, div_one] at h
    linarith [show (0:ℝ) ≤ 1 / f i by positivity]
  by_cases e : f i = 2 ∧ f j = 2
  · norm_num [e.1,e.2] at h
  omega

lemma big {x y z i j k C : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hi : 84 ≤ i) (hj : 2 ≤ j) (hk : 3 ≤ k)
    (h1 : x^i ≤ C) (h2 : y^j ≤ C) (h3 : z^k ≤ C) :
    (x*y*z)^84 ≤ C^71 := by
  have u := (Nat.pow_le_pow_right hx hi).trans h1
  have v := Nat.pow_le_pow_left ((Nat.pow_le_pow_right hy hj).trans h2) 42
  have w := Nat.pow_le_pow_left ((Nat.pow_le_pow_right hz hk).trans h3) 28
  rw [← pow_mul] at v w
  rw [mul_pow, mul_pow]
  calc
    _ ≤ C * C^42 * C^28 := Nat.mul_le_mul (Nat.mul_le_mul u v) w
    _ = C^71 := by rw [← pow_succ', ← pow_add]

lemma tail {f : Fin 6 → ℕ} (hf : f ∈ FermatCatalanSet')
    (ht : 84 ≤ f 3 ∨ 84 ≤ f 4 ∨ 84 ≤ f 5) :
    (f 0 * f 1 * f 2)^84 ≤ (f 2 ^ f 5)^71 := by
  have e := hf.2.2.1
  have u : f 0 ^ f 3 ≤ f 2 ^ f 5 := by omega
  have v : f 1 ^ f 4 ≤ f 2 ^ f 5 := by omega
  have w := le_refl (f 2 ^ f 5)
  rcases ht with h|h|h
  · rcases pair hf (i := 4) (j := 5) (by decide) (by decide) (by decide) with ⟨l,r⟩|⟨r,l⟩
    · exact big (hf.1 _) (hf.1 _) (hf.1 _) h l r u v w
    · rw [show f 0 * f 1 * f 2 = f 0 * f 2 * f 1 by ac_rfl]
      exact big (hf.1 _) (hf.1 _) (hf.1 _) h l r u w v
  · rcases pair hf (i := 3) (j := 5) (by decide) (by decide) (by decide) with ⟨l,r⟩|⟨r,l⟩
    · rw [show f 0 * f 1 * f 2 = f 1 * f 0 * f 2 by ac_rfl]
      exact big (hf.1 _) (hf.1 _) (hf.1 _) h l r v u w
    · rw [show f 0 * f 1 * f 2 = f 1 * f 2 * f 0 by ac_rfl]
      exact big (hf.1 _) (hf.1 _) (hf.1 _) h l r v w u
  · rcases pair hf (i := 3) (j := 4) (by decide) (by decide) (by decide) with ⟨l,r⟩|⟨r,l⟩
    · rw [show f 0 * f 1 * f 2 = f 2 * f 0 * f 1 by ac_rfl]
      exact big (hf.1 _) (hf.1 _) (hf.1 _) h l r w u v
    · rw [show f 0 * f 1 * f 2 = f 2 * f 1 * f 0 by ac_rfl]
      exact big (hf.1 _) (hf.1 _) (hf.1 _) h l r w v u

lemma cancel_height {C D K : ℕ} (hp : 0 < C)
    (g : C^6 ≤ K * D^7) (h : D^84 ≤ C^71) : C ≤ K^12 := by
  have e := Nat.pow_le_pow_left g 12
  rw [mul_pow, ← pow_mul, ← pow_mul] at e
  apply le_of_mul_le_mul_right _ (pow_pos hp 71)
  rw [← pow_succ']
  exact e.trans (Nat.mul_le_mul_left _ h)

theorem main : H1 → H2 → OMA.R_FermatCatalanConjecture_fermat_catalan_R2.H2 := by
  rintro small ⟨K,hK⟩
  unfold H1 at small
  choose B hB using small
  let M := max (univ.sup B) (K^12)
  refine ⟨range (M+1), ?_⟩
  intro f hf p hp
  have bd : f 2 ^ f 5 ≤ M := by
    by_cases h : 84 ≤ f 3 ∨ 84 ≤ f 4 ∨ 84 ≤ f 5
    · apply le_trans _ (le_max_right _ _)
      exact cancel_height (pow_pos (hf.1 2) _) (hK f hf h) (tail hf h)
    · push Not at h
      let s : Fin 84 × Fin 84 × Fin 84 := (⟨_,h.1⟩,⟨_,h.2.1⟩,⟨_,h.2.2⟩)
      exact (hB s f hf rfl rfl rfl).trans ((le_sup (f := B) (mem_univ s)).trans (le_max_left _ _))
  have eq := hf.2.2.1
  rw [mem_range] at hp
  have aux : ∀ x : ℕ, 0 < x → x ≤ M → 4 ∣ x.factorization p := by
    intro x hx hm
    have nd : ¬ p ∣ x := fun d => by have := Nat.le_of_dvd hx d; omega
    rw [Nat.factorization_eq_zero_of_not_dvd nd]
    exact dvd_zero _
  exact ⟨aux _ (pow_pos (hf.1 0) _) (by omega), aux _ (pow_pos (hf.1 1) _) (by omega),
    aux _ (pow_pos (hf.1 2) _) bd⟩

end OMA.R_FermatCatalanConjecture_fermat_catalan_R2_H2_R1

