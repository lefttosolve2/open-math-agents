import OMAReductions.R_wp_furstenberg_R1

namespace A5FUR

open MeasureTheory

lemma fiber_countable (k : ℕ) (hk : 0 < k) (y : AddCircle (1 : ℝ)) :
    {x : AddCircle (1 : ℝ) | k • x = y}.Countable := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  apply (Set.countable_range
    (fun m : ℤ => (((r + m) / k : ℝ) : AddCircle (1 : ℝ)))).mono
  intro x hx
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [Set.mem_setOf_eq] at hx
  have h1 : ((k • t - r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_nsmul]
    rw [sub_eq_zero]
    exact hx
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
  refine ⟨n, ?_⟩
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have ht : (r + n) / k = t := by
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hn
    rw [div_eq_iff hk']
    linarith
  simp only
  rw [ht]

lemma preimage_countable (k : ℕ) (hk : 0 < k) (A : Set (AddCircle (1 : ℝ))) (hA : A.Countable) :
    ((fun x : AddCircle (1 : ℝ) => k • x) ⁻¹' A).Countable := by
  apply (hA.biUnion (fun y _ => fiber_countable k hk y)).mono
  intro x hx
  exact Set.mem_biUnion hx rfl

end A5FUR

open MeasureTheory OMA.S_wp_furstenberg

theorem OMA.solution : OMA.R_wp_furstenberg_R1.H1 := by
  intro h2 μ hP h2m h3m herg
  set A : Set Circle1 := {x | 0 < μ {x}} with hAdef
  have hA : A.Countable :=
    Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
      (fun x => measurableSet_singleton x)
      (fun x y hxy => Set.disjoint_singleton.mpr hxy) (measure_ne_top μ _)
  have fwd : ∀ k : ℕ, MeasurePreserving (mulBy k) μ μ → ∀ x ∈ A, k • x ∈ A := by
    intro k hk x hx
    have e := hk.measure_preimage (s := {k • x}) (measurableSet_singleton _).nullMeasurableSet
    have hsub : ({x} : Set Circle1) ⊆ mulBy k ⁻¹' {k • x} := by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      rfl
    have := measure_mono (μ := μ) hsub
    rw [e] at this
    exact lt_of_lt_of_le hx this
  set Ainf : Set Circle1 := ⋃ a : ℕ, ⋃ b : ℕ, (fun x : Circle1 => (2 ^ a * 3 ^ b) • x) ⁻¹' A
    with hAinf
  have hc : Ainf.Countable := by
    apply Set.countable_iUnion
    intro a
    apply Set.countable_iUnion
    intro b
    exact A5FUR.preimage_countable _ (by positivity) A hA
  have hm : MeasurableSet Ainf := hc.measurableSet
  have mem : ∀ x : Circle1, x ∈ Ainf ↔ ∃ a b : ℕ, (2 ^ a * 3 ^ b) • x ∈ A := by
    intro x
    simp [hAinf]
  have inv : ∀ k : ℕ, (k = 2 ∨ k = 3) → MeasurePreserving (mulBy k) μ μ →
      mulBy k ⁻¹' Ainf = Ainf := by
    intro k hk hkm
    ext x
    rw [Set.mem_preimage, mem, mem]
    constructor
    · rintro ⟨a, b, hab⟩
      rcases hk with rfl | rfl
      · refine ⟨a + 1, b, ?_⟩
        have : (2 ^ (a + 1) * 3 ^ b) • x = (2 ^ a * 3 ^ b) • mulBy 2 x := by
          simp only [mulBy, smul_smul]
          congr 1
          ring
        rw [this]
        exact hab
      · refine ⟨a, b + 1, ?_⟩
        have : (2 ^ a * 3 ^ (b + 1)) • x = (2 ^ a * 3 ^ b) • mulBy 3 x := by
          simp only [mulBy, smul_smul]
          congr 1
          ring
        rw [this]
        exact hab
    · rintro ⟨a, b, hab⟩
      refine ⟨a, b, ?_⟩
      have := fwd k hkm _ hab
      have e : (2 ^ a * 3 ^ b) • mulBy k x = k • (2 ^ a * 3 ^ b) • x := by
        simp only [mulBy, smul_smul]
        congr 1
        ring
      rw [e]
      exact this
  rcases herg Ainf hm (inv 2 (Or.inl rfl) h2m) (inv 3 (Or.inr rfl) h3m) with h0 | h0
  · left
    apply h2 μ hP h2m h3m herg
    intro x
    by_contra hx
    have hxA : x ∈ Ainf := (mem x).mpr ⟨0, 0, by simpa [hAdef] using pos_iff_ne_zero.mpr hx⟩
    have := measure_mono (μ := μ) (Set.singleton_subset_iff.mpr hxA)
    rw [h0] at this
    exact hx (nonpos_iff_eq_zero.mp this)
  · right
    exact ⟨Ainf, hc, h0⟩
