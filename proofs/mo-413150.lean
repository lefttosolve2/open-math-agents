import OMAStatements.S_mo_413150

open OMA.S_mo_413150

lemma step_int (H : ℕ → ℝ) :
    ∫ x in Set.Icc (0:ℝ) 1, H ⌊4 * x⌋₊ = (∑ k ∈ Finset.range 4, H k) / 4 := by
  have hae : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1)),
      H ⌊4 * x⌋₊ = ∑ k ∈ Finset.range 4,
        (Set.Ico ((k:ℝ) / 4) (((k:ℝ) + 1) / 4)).indicator (fun _ => H k) x := by
    have h1 : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1)), x ≠ 1 := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ≠ 1 :=
        MeasureTheory.measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 1))
      filter_upwards [this] with x hx _ using hx
    have h2 : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1)), x ∈ Set.Icc (0:ℝ) 1 :=
      MeasureTheory.ae_restrict_mem measurableSet_Icc
    filter_upwards [h1, h2] with x hx1 hx2
    have hx3 : x < 1 := lt_of_le_of_ne hx2.2 hx1
    have hlt : ⌊4 * x⌋₊ < 4 := by
      rw [Nat.floor_lt (by linarith [hx2.1])]
      push_cast; linarith
    rw [Finset.sum_eq_single ⌊4 * x⌋₊]
    · have : x ∈ Set.Ico ((⌊4 * x⌋₊ : ℝ) / 4) (((⌊4 * x⌋₊ : ℝ) + 1) / 4) := by
        have a1 := Nat.floor_le (show (0:ℝ) ≤ 4 * x by linarith [hx2.1])
        have a2 := Nat.lt_floor_add_one (4 * x)
        constructor <;> linarith
      rw [Set.indicator_of_mem this]
    · intro k hk hne
      rw [Set.indicator_of_notMem]
      intro hmem
      apply hne
      symm
      rw [Nat.floor_eq_iff (by linarith [hx2.1])]
      constructor <;> linarith [hmem.1, hmem.2]
    · intro h
      exact absurd (Finset.mem_range.2 hlt) h
  rw [MeasureTheory.integral_congr_ae hae]
  rw [MeasureTheory.integral_finsetSum]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk4 : (k:ℝ) + 1 ≤ 4 := by
      have := Finset.mem_range.1 hk
      have : k + 1 ≤ 4 := this
      exact_mod_cast this
    rw [MeasureTheory.integral_indicator measurableSet_Ico,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ico]
    have hsub : Set.Ico ((k:ℝ) / 4) (((k:ℝ) + 1) / 4) ∩ Set.Icc (0:ℝ) 1 =
        Set.Ico ((k:ℝ) / 4) (((k:ℝ) + 1) / 4) := by
      apply Set.inter_eq_left.2
      intro y hy
      constructor
      · have : (0:ℝ) ≤ (k:ℝ) / 4 := by positivity
        linarith [hy.1]
      · linarith [hy.2]
    rw [hsub, MeasureTheory.setIntegral_const, Real.volume_real_Ico_of_le (by linarith)]
    simp
    ring
  · intro k hk
    exact (MeasureTheory.integrable_const (H k)).indicator measurableSet_Ico

lemma nested5 (Ψ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∫ a in Set.Icc (0:ℝ) 1, ∫ b in Set.Icc (0:ℝ) 1, ∫ c in Set.Icc (0:ℝ) 1,
      ∫ d in Set.Icc (0:ℝ) 1, ∫ e in Set.Icc (0:ℝ) 1,
        Ψ ⌊4 * a⌋₊ ⌊4 * b⌋₊ ⌊4 * c⌋₊ ⌊4 * d⌋₊ ⌊4 * e⌋₊ =
    (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, ∑ k ∈ Finset.range 4, ∑ l ∈ Finset.range 4,
      ∑ m ∈ Finset.range 4, Ψ i j k l m) / 4 / 4 / 4 / 4 / 4 := by
  have h5 : ∀ i j k l, ∫ e in Set.Icc (0:ℝ) 1, Ψ i j k l ⌊4 * e⌋₊ =
      (∑ m ∈ Finset.range 4, Ψ i j k l m) / 4 := fun i j k l => step_int (Ψ i j k l)
  have h4 : ∀ i j k, ∫ d in Set.Icc (0:ℝ) 1,
      (∑ m ∈ Finset.range 4, Ψ i j k ⌊4 * d⌋₊ m) / 4 =
      (∑ l ∈ Finset.range 4, ∑ m ∈ Finset.range 4, Ψ i j k l m) / 4 / 4 := by
    intro i j k
    rw [step_int (fun l => (∑ m ∈ Finset.range 4, Ψ i j k l m) / 4), ← Finset.sum_div]
  have h3 : ∀ i j, ∫ c in Set.Icc (0:ℝ) 1,
      (∑ l ∈ Finset.range 4, ∑ m ∈ Finset.range 4, Ψ i j ⌊4 * c⌋₊ l m) / 4 / 4 =
      (∑ k ∈ Finset.range 4, ∑ l ∈ Finset.range 4, ∑ m ∈ Finset.range 4, Ψ i j k l m)
        / 4 / 4 / 4 := by
    intro i j
    rw [step_int (fun k => (∑ l ∈ Finset.range 4, ∑ m ∈ Finset.range 4, Ψ i j k l m) / 4 / 4),
      ← Finset.sum_div, ← Finset.sum_div]
  have h2 : ∀ i, ∫ b in Set.Icc (0:ℝ) 1,
      (∑ k ∈ Finset.range 4, ∑ l ∈ Finset.range 4, ∑ m ∈ Finset.range 4, Ψ i ⌊4 * b⌋₊ k l m)
        / 4 / 4 / 4 =
      (∑ j ∈ Finset.range 4, ∑ k ∈ Finset.range 4, ∑ l ∈ Finset.range 4,
        ∑ m ∈ Finset.range 4, Ψ i j k l m) / 4 / 4 / 4 / 4 := by
    intro i
    rw [step_int (fun j => (∑ k ∈ Finset.range 4, ∑ l ∈ Finset.range 4, ∑ m ∈ Finset.range 4,
      Ψ i j k l m) / 4 / 4 / 4), ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
  have h1 : ∫ a in Set.Icc (0:ℝ) 1,
      (∑ j ∈ Finset.range 4, ∑ k ∈ Finset.range 4, ∑ l ∈ Finset.range 4,
        ∑ m ∈ Finset.range 4, Ψ ⌊4 * a⌋₊ j k l m) / 4 / 4 / 4 / 4 =
      (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, ∑ k ∈ Finset.range 4, ∑ l ∈ Finset.range 4,
      ∑ m ∈ Finset.range 4, Ψ i j k l m) / 4 / 4 / 4 / 4 / 4 := by
    rw [step_int (fun i => (∑ j ∈ Finset.range 4, ∑ k ∈ Finset.range 4, ∑ l ∈ Finset.range 4,
      ∑ m ∈ Finset.range 4, Ψ i j k l m) / 4 / 4 / 4 / 4), ← Finset.sum_div, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.sum_div]
  simp only [h5, h4, h3, h2, h1]

/-- The step function from the answer, as a function of quarter-indices. -/
def G (i j k : ℕ) : ℝ :=
  if j = 0 then (if max i k < 1 then 1 else -1)
  else if j = 1 then (if max i k < 2 then 1 else -1)
  else if j = 2 then (if min i k < 2 then 1 else -1)
  else (if min i k < 3 then 1 else -1)

noncomputable def fc (x y z : ℝ) : ℝ := G ⌊4 * x⌋₊ ⌊4 * y⌋₊ ⌊4 * z⌋₊

lemma G_pm (i j k : ℕ) : G i j k = 1 ∨ G i j k = -1 := by
  unfold G
  split_ifs <;> simp

lemma G_symm (i j k : ℕ) : G i j k = G k j i := by
  unfold G
  rw [max_comm, min_comm]

lemma fc_adm : Admissible fc := by
  refine ⟨?_, fun x _ y _ z _ => G_pm _ _ _, fun x _ y _ z _ => G_symm _ _ _⟩
  have h1 : Measurable (fun p : ℝ × ℝ × ℝ => ⌊4 * p.1⌋₊) :=
    (Nat.measurable_floor (R := ℝ)).comp (by fun_prop)
  have h2 : Measurable (fun p : ℝ × ℝ × ℝ => ⌊4 * p.2.1⌋₊) :=
    (Nat.measurable_floor (R := ℝ)).comp (by fun_prop)
  have h3 : Measurable (fun p : ℝ × ℝ × ℝ => ⌊4 * p.2.2⌋₊) :=
    (Nat.measurable_floor (R := ℝ)).comp (by fun_prop)
  have : Measurable (fun t : ℕ × ℕ × ℕ => G t.1 t.2.1 t.2.2) := measurable_of_countable _
  exact this.comp (h1.prodMk (h2.prodMk h3))

lemma fc_val : E fc = -47 / 128 := by
  have := nested5 (fun i j k l m => G i j k * G j k l + G i j k * G k l m)
  unfold E fc
  rw [this]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, G]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413150.main) := by
  intro h
  have := h.2 ⟨fc, fc_adm, rfl⟩
  rw [fc_val] at this
  norm_num at this
