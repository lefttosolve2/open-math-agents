import OMAReductions.R_mo_508456_R1

-- Reduction mo-508456.R1.H2.R1 of step mo-508456.R1.H2
-- Credit: @para1lel

namespace OMA.R_mo_508456_R1_H2_R1

open Set MeasureTheory Filter
open scoped ENNReal

/-! A uniform positive lower bound for the probability of a large circular hole
at arbitrarily late dyadic sample sizes suffices. The event of bounded normalized
covering radii is forward invariant under doubling, so ergodicity promotes
positive probability to full measure. For lacunary sequences the finite-sample
bound follows from the maximal-gap theorem of Peres and Yang, arXiv:2606.28860. -/

/-- Finite-sample lower bounds for Hadamard-lacunary sequences. -/
def H1 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 0 < x i) →
    (∃ q : ℝ, 1 < q ∧ ∀ i, q * (x i : ℝ) ≤ (x (i + 1) : ℝ)) →
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ M l : ℕ, ∃ k : ℕ, l ≤ k ∧
      ε ≤ volume {α : UnitAddCircle | ∃ y : UnitAddCircle, ∀ i : Fin (2 ^ k),
        (M : ℝ) < ((2 ^ k : ℕ) : ℝ) * dist y (x i • α)}

/-- Finite-sample lower bounds in the remaining summable-reciprocal regime. -/
def H2 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 0 < x i) →
    Summable (fun i ↦ 1 / (x i : ℝ)) →
    (¬ ∃ q : ℝ, 1 < q ∧ ∀ i, q * (x i : ℝ) ≤ (x (i + 1) : ℝ)) →
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ M l : ℕ, ∃ k : ℕ, l ≤ k ∧
      ε ≤ volume {α : UnitAddCircle | ∃ y : UnitAddCircle, ∀ i : Fin (2 ^ k),
        (M : ℝ) < ((2 ^ k : ℕ) : ℝ) * dist y (x i • α)}

lemma isOpen_holes (x : ℕ → ℕ) (n : ℕ) (M : ℝ) :
    IsOpen {α : UnitAddCircle | ∃ y : UnitAddCircle, ∀ i : Fin n,
      M < (n : ℝ) * dist y (x i • α)} := by
  have eq : {α : UnitAddCircle | ∃ y : UnitAddCircle, ∀ i : Fin n,
      M < (n : ℝ) * dist y (x i • α)} =
      ⋃ y : UnitAddCircle, ⋂ i : Fin n, {α : UnitAddCircle | M < (n : ℝ) * dist y (x i • α)} := by
    ext α
    simp
  rw [eq]
  apply isOpen_iUnion
  intro y
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt continuous_const (continuous_const.mul (continuous_const.dist (continuous_nsmul _)))

lemma double_surjective : Function.Surjective (fun α : UnitAddCircle ↦ (2 : ℕ) • α) := by
  intro y
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨((u / 2 : ℝ) : UnitAddCircle), ?_⟩
  change (2 : ℕ) • ((u / 2 : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  ring

lemma dist_double_le (y z : UnitAddCircle) :
    dist ((2 : ℕ) • y) ((2 : ℕ) • z) ≤ 2 * dist y z := by
  simpa only [dist_eq_norm, ← nsmul_sub, Nat.cast_ofNat] using
    (norm_nsmul_le (a := y - z) (n := 2))

lemma circular_almost_everywhere (x : ℕ → ℕ)
    (h : ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ M l : ℕ, ∃ k : ℕ, l ≤ k ∧
      ε ≤ volume {α : UnitAddCircle | ∃ y : UnitAddCircle, ∀ i : Fin (2 ^ k),
        (M : ℝ) < ((2 ^ k : ℕ) : ℝ) * dist y (x i • α)}) :
    ∀ᵐ α : UnitAddCircle ∂volume, ∀ M l : ℕ, ∃ k : ℕ, l ≤ k ∧
      ∃ y : UnitAddCircle, ∀ i : Fin (2 ^ k),
        (M : ℝ) < ((2 ^ k : ℕ) : ℝ) * dist y (x i • α) := by
  let E (M k : ℕ) : Set UnitAddCircle := {α | ∃ y : UnitAddCircle, ∀ i : Fin (2 ^ k),
      (M : ℝ) < ((2 ^ k : ℕ) : ℝ) * dist y (x i • α)}
  let T (M l : ℕ) : Set UnitAddCircle := ⋃ k : ℕ, ⋃ _ : l ≤ k, E M k
  let G : Set UnitAddCircle := ⋂ M : ℕ, ⋂ l : ℕ, T M l
  have tmem {M l : ℕ} {α : UnitAddCircle} : α ∈ T M l ↔ ∃ k : ℕ, l ≤ k ∧ α ∈ E M k := by
    simp [T]
  have gmem {α : UnitAddCircle} : α ∈ G ↔ ∀ M l : ℕ, ∃ k : ℕ, l ≤ k ∧ α ∈ E M k := by
    simp only [G, mem_iInter, tmem]
  have tm (M l : ℕ) : MeasurableSet (T M l) := by
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ (isOpen_holes x (2 ^ k) M).measurableSet
  have gm : MeasurableSet G := MeasurableSet.iInter fun M ↦ MeasurableSet.iInter (tm M)
  have backwards {α : UnitAddCircle} (hα : (2 : ℕ) • α ∈ G) : α ∈ G := by
    apply gmem.mpr
    intro M l
    obtain ⟨k, hl, y, hy⟩ := gmem.mp hα (2 * M) l
    obtain ⟨a, ha⟩ := double_surjective y
    change (2 : ℕ) • a = y at ha
    refine ⟨k, hl, a, fun i ↦ ?_⟩
    have hd := dist_double_le a (x i • α)
    have hs : (2 : ℕ) • (x i • α) = x i • ((2 : ℕ) • α) := by
      rw [← mul_nsmul, ← mul_nsmul, Nat.mul_comm]
    rw [ha, hs] at hd
    have hi := hy i
    have hb := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (2 ^ k))
    push_cast at hi hb ⊢
    linarith only [hi, hb]
  have invariant : Gᶜ ⊆ (fun α : UnitAddCircle ↦ (2 : ℕ) • α) ⁻¹' Gᶜ :=
    fun _ hα h₂α ↦ hα (backwards h₂α)
  have erg : Ergodic (fun α : UnitAddCircle ↦ (2 : ℕ) • α) volume :=
    AddCircle.ergodic_nsmul (by decide)
  rcases erg.ae_empty_or_univ_of_ae_le_preimage gm.compl.nullMeasurableSet
    invariant.eventuallyLE with hempty | hall
  · have hzero := ae_eq_empty.mp hempty
    apply ae_iff.mpr
    convert hzero using 2
    ext α
    simp [gmem, E]
  · exfalso
    have hzero : volume G = 0 := by simpa using ae_eq_univ.mp hall
    obtain ⟨ε, hp, hε⟩ := h
    have ht (M : ℕ) : Antitone (T M) := by
      intro l m hl α hα
      obtain ⟨k, hk, hx⟩ := tmem.mp hα
      exact tmem.mpr ⟨k, hl.trans hk, hx⟩
    have hM : Antitone (fun M ↦ ⋂ l : ℕ, T M l) := by
      intro M N hMN α hα
      apply mem_iInter.mpr
      intro l
      obtain ⟨k, hk, y, hy⟩ := tmem.mp (mem_iInter.mp hα l)
      exact tmem.mpr ⟨k, hk, y, fun i ↦ (Nat.cast_le.mpr hMN).trans_lt (hy i)⟩
    have hlower : ε ≤ volume G := by
      change ε ≤ volume (⋂ M : ℕ, ⋂ l : ℕ, T M l)
      rw [hM.measure_iInter (fun M ↦ (MeasurableSet.iInter (tm M)).nullMeasurableSet)
        ⟨0, measure_ne_top _ _⟩]
      apply le_iInf
      intro M
      rw [(ht M).measure_iInter (fun l ↦ (tm M l).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
      apply le_iInf
      intro l
      obtain ⟨k, hk, hbound⟩ := hε M l
      exact hbound.trans (measure_mono fun α hα ↦ tmem.mpr ⟨k, hk, hα⟩)
    exact hp.not_ge (hzero ▸ hlower)

lemma lift_ae {P : UnitAddCircle → Prop} (h : ∀ᵐ α : UnitAddCircle ∂volume, P α) :
    ∀ᵐ α : ℝ ∂volume, P (α : UnitAddCircle) := by
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← iUnion_Ioc_intCast,
    ae_restrict_iUnion_iff]
  intro j
  exact (UnitAddCircle.measurePreserving_mk (j : ℝ)).quasiMeasurePreserving.ae h

lemma clipped_hole (x : ℕ → ℕ) (α : ℝ) (n M : ℕ) (hn : 0 < n) (y : UnitAddCircle)
    (hy : ∀ i : Fin n, ((M : ℝ) + 1) < (n : ℝ) * dist y (x i • (α : UnitAddCircle))) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      (∀ i < n, Int.fract (α * (x i : ℝ)) ∉ Ioo a b) ∧
      (M : ℝ) < (n : ℝ) * (b - a) := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective y
  let t := Int.fract u
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have ht1 : t ≤ 1 := (Int.fract_lt_one _).le
  have hty : (t : UnitAddCircle) = y := (AddCircle.coe_fract u).trans hu
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let r : ℝ := ((M : ℝ) + 1) / n
  have hr : 0 < r := div_pos (by positivity) hn'
  have far (i : Fin n) : r < dist y (x i • (α : UnitAddCircle)) :=
    (div_lt_iff₀ hn').mpr (by simpa [mul_comm] using hy i)
  have hr1 : r ≤ 1 := by
    let i : Fin n := ⟨0, hn⟩
    have bound := AddCircle.norm_le_half_period (p := (1 : ℝ))
      (x := y - x i • (α : UnitAddCircle)) (by norm_num)
    rw [← dist_eq_norm] at bound
    exact (far i).le.trans (bound.trans (by norm_num))
  let a := max 0 (t - r)
  let b := min 1 (t + r)
  have gap : r ≤ b - a := by
    dsimp [a, b]
    rcases le_total 0 (t - r) with hleft | hleft <;>
      rcases le_total 1 (t + r) with hright | hright <;>
      simp only [max_eq_right, max_eq_left, min_eq_left, min_eq_right, hleft, hright] <;> linarith
  refine ⟨a, b, le_max_left _ _, by linarith, min_le_left _ _, ?_, ?_⟩
  · intro i hi hinside
    let v := Int.fract (α * (x i : ℝ))
    have hv : (v : UnitAddCircle) = x i • (α : UnitAddCircle) := by
      dsimp [v]
      rw [AddCircle.coe_fract, mul_comm, ← nsmul_eq_mul, AddCircle.coe_nsmul]
    have bounds : |t - v| < r := by
      apply abs_lt.mpr
      constructor
      · have := hinside.2.trans_le (min_le_right 1 (t + r))
        linarith
      · have := (le_max_right 0 (t - r)).trans_lt hinside.1
        linarith
    have hd : dist (t : UnitAddCircle) (v : UnitAddCircle) ≤ |t - v| := by
      rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
      simpa using (round_le (t - v) (0 : ℤ))
    rw [hty, hv] at hd
    exact (far ⟨i, hi⟩).not_ge (hd.trans bounds.le)
  · have hrs : (n : ℝ) * r = (M : ℝ) + 1 := by dsimp [r]; field_simp
    have hm := mul_le_mul_of_nonneg_left gap hn'.le
    linarith

theorem main : H1 → H2 → OMA.R_mo_508456_R1.H2 := by
  intro lac other x hmono hpos hsum M start
  have h := circular_almost_everywhere x (by
    by_cases hl : ∃ q : ℝ, 1 < q ∧ ∀ i, q * (x i : ℝ) ≤ (x (i + 1) : ℝ)
    · exact lac x hmono hpos hl
    · exact other x hmono hpos hsum hl)
  filter_upwards [lift_ae h] with α hα
  obtain ⟨k, hk, y, hy⟩ := hα (M + 1) start
  have hn : 0 < (2 : ℕ) ^ k := by positivity
  have hlate : start ≤ (2 : ℕ) ^ k := hk.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨a, b, ha, hab, hb, hempty, hgap⟩ := clipped_hole x α (2 ^ k) M hn y (by exact_mod_cast hy)
  exact ⟨2 ^ k, a, b, hlate, ha, hab, hb, hempty, hgap⟩

end OMA.R_mo_508456_R1_H2_R1
