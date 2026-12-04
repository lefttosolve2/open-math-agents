import OMAReductions.R_wp_furstenberg_R1

/-!
Bridge for the atomic branch of Furstenberg's ×2 ×3 conjecture: if every non-atomic jointly
ergodic invariant probability measure is Lebesgue, then every jointly ergodic invariant
probability measure is Lebesgue or concentrated on a countable set. If `μ` has an atom `x₀`,
the grand orbit of `x₀` under `×2, ×3` is countable, measurable, invariant and has positive
mass, so by ergodicity its complement is null.
-/

namespace OMAFurstH1

open MeasureTheory OMA.S_wp_furstenberg

/-- Solutions of `n • y = z` on the circle form a countable set when `n ≠ 0`. -/
lemma nsmul_fiber_countable (n : ℕ) (hn : n ≠ 0) (z : Circle1) :
    {y : Circle1 | n • y = z}.Countable := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine (Set.countable_range
    (fun k : ℤ => (((s + (k : ℝ)) / (n : ℝ) : ℝ) : Circle1))).mono ?_
  intro y hy
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  simp only [Set.mem_ofPred_eq] at hy
  have h1 : ((n • t - s : ℝ) : Circle1) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_nsmul]
    exact sub_eq_zero.mpr hy
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
  refine ⟨k, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have ht : (s + (k : ℝ)) / (n : ℝ) = t := by
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hk
    field_simp
    linarith
  simp only
  rw [ht]

/-- The grand orbit of a point under `×2, ×3`. -/
def orbit (x₀ : Circle1) : Set Circle1 :=
  {y | ∃ a b c d : ℕ, (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x₀}

lemma orbit_countable (x₀ : Circle1) : (orbit x₀).Countable := by
  have : orbit x₀ = ⋃ a : ℕ, ⋃ b : ℕ, ⋃ c : ℕ, ⋃ d : ℕ,
      {y : Circle1 | (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x₀} := by
    ext y; simp [orbit]
  rw [this]
  refine Set.countable_iUnion fun a => Set.countable_iUnion fun b =>
    Set.countable_iUnion fun c => Set.countable_iUnion fun d => ?_
  exact nsmul_fiber_countable _ (by positivity) _

lemma orbit_preimage (x₀ : Circle1) (k : ℕ) (hk : k = 2 ∨ k = 3) :
    mulBy k ⁻¹' orbit x₀ = orbit x₀ := by
  ext y
  simp only [Set.mem_preimage, orbit, Set.mem_ofPred_eq, mulBy]
  constructor
  · rintro ⟨a, b, c, d, h⟩
    rcases hk with rfl | rfl
    · refine ⟨a + 1, b, c, d, ?_⟩
      rw [← h, smul_smul, pow_succ]; ring_nf
    · refine ⟨a, b + 1, c, d, ?_⟩
      rw [← h, smul_smul, pow_succ]; ring_nf
  · rintro ⟨a, b, c, d, h⟩
    rcases hk with rfl | rfl
    · refine ⟨a, b, c + 1, d, ?_⟩
      rw [smul_smul, mul_comm _ 2, ← smul_smul, h, smul_smul, pow_succ]; ring_nf
    · refine ⟨a, b, c, d + 1, ?_⟩
      rw [smul_smul, mul_comm _ 3, ← smul_smul, h, smul_smul, pow_succ]; ring_nf

end OMAFurstH1

open MeasureTheory OMA.S_wp_furstenberg OMAFurstH1 in
theorem OMA.solution : OMA.R_wp_furstenberg_R1.H1 := by
  intro h2 μ hμ h2p h3p herg
  by_cases hna : ∀ x : Circle1, μ {x} = 0
  · exact Or.inl (h2 μ hμ h2p h3p herg hna)
  · push Not at hna
    obtain ⟨x₀, hx₀⟩ := hna
    right
    refine ⟨orbit x₀, orbit_countable x₀, ?_⟩
    have hmeas : MeasurableSet (orbit x₀) := (orbit_countable x₀).measurableSet
    have hmem : x₀ ∈ orbit x₀ := ⟨0, 0, 0, 0, rfl⟩
    have hpos : μ (orbit x₀) ≠ 0 := by
      intro h0
      exact hx₀ (measure_mono_null (Set.singleton_subset_iff.mpr hmem) h0)
    rcases herg _ hmeas (orbit_preimage x₀ 2 (Or.inl rfl))
      (orbit_preimage x₀ 3 (Or.inr rfl)) with h | h
    · exact absurd h hpos
    · exact h
