import OMAReductions.R_Erdos1154_erdos_1154_parts_ii_R2

namespace OMA.R_Erdos1154_erdos_1154_parts_ii_R2_H1_R1

open scoped ENNReal
open Set MeasureTheory

/-- Seek increasing sets of bounded dimension with one step of growth
allowed for each application of (x,y,z) ↦ xy - z. -/
def H1 : Prop :=
  ∀ a ∈ Ioo (0 : ℝ≥0∞) 1, ∃ A : ℕ → Set ℝ,
    Monotone A ∧ 0 ∈ A 0 ∧ 1 ∈ A 0 ∧ a ≤ dimH (A 0) ∧
    (∀ n : ℕ, dimH (A n) ≤ a) ∧
    ∀ (n : ℕ) (x y z : ℝ), x ∈ A n → y ∈ A n → z ∈ A n → x * y - z ∈ A (n + 1)

/-- Countable stability transfers a uniform dimension bound to the union. -/
def H2 : Prop :=
  ∀ (A : ℕ → Set ℝ) (a : ℝ≥0∞), (∀ n : ℕ, dimH (A n) ≤ a) →
    dimH (⋃ n, A n) ≤ a

theorem countable_bound : H2 := by
  intro A a h
  rw [dimH_iUnion]
  exact iSup_le h

theorem main : H1 → H2 → OMA.R_Erdos1154_erdos_1154_parts_ii_R2.H1 := by
  intro seed bound a ha
  rcases ha.1.eq_or_lt with h | h₀
  · obtain ⟨F, hF⟩ := Erdos1154.erdos_1154.variants.exists_subfield_dimH_eq_zero
    exact ⟨F.toSubring, hF.trans h⟩
  rcases ha.2.eq_or_lt with h | h₁
  · exact ⟨⊤, Real.dimH_univ.trans h.symm⟩
  obtain ⟨A, mono, hz₀, ho₀, lower, upper, step⟩ := seed a ⟨h₀, h₁⟩
  let U := ⋃ n, A n
  have base : A 0 ⊆ U := subset_iUnion A 0
  have zero : (0 : ℝ) ∈ U := base hz₀
  have one : (1 : ℝ) ∈ U := base ho₀
  have op : ∀ {x y z : ℝ}, x ∈ U → y ∈ U → z ∈ U → x * y - z ∈ U := by
    intro x y z hx hy hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    let m := max i (max j k)
    apply mem_iUnion.mpr
    refine ⟨m + 1, step m x y z (mono ?_ hi) (mono ?_ hj) (mono ?_ hk)⟩
    all_goals unfold m; omega
  have neg : ∀ {x : ℝ}, x ∈ U → -x ∈ U := by
    intro x hx
    simpa using op zero zero hx
  let R : Subring ℝ :=
    { carrier := U
      zero_mem' := zero
      one_mem' := one
      neg_mem' := neg
      mul_mem' := by
        intro x y hx hy
        simpa using op hx hy zero
      add_mem' := by
        intro x y hx hy
        simpa using op hx one (neg hy) }
  refine ⟨R, le_antisymm (bound A a upper) (lower.trans (dimH_mono base))⟩


end OMA.R_Erdos1154_erdos_1154_parts_ii_R2_H1_R1
