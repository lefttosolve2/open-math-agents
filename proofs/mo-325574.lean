import OMAStatements.S_mo_325574

namespace OMA.X_mo_325574
open Filter Topology

/-- The group `(1/(n+1)) ℤ` inside the reals, with the metric of the reals. -/
abbrev Gn (n : ℕ) : Type := ↥(AddSubgroup.zmultiples (((n : ℝ) + 1)⁻¹))

lemma key (g : ℕ → ℤ → ℝ)
    (h : ∀ x y, Tendsto (fun n => g n (x + y) - (g n x + g n y)) atTop (𝓝 0)) :
    ∀ x : ℤ, Tendsto (fun n => x * g n 1 - g n x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => g n 0) atTop (𝓝 0) := by
    have := (h 0 0).neg
    simpa using this
  have hnat : ∀ k : ℕ, Tendsto (fun n => (k : ℤ) * g n 1 - g n k) atTop (𝓝 0) := by
    intro k
    induction k with
    | zero => simpa using h0.neg
    | succ k ih =>
      have := ih.sub (h k 1)
      rw [sub_zero] at this
      refine (this.congr fun n => ?_)
      push_cast
      ring
  intro x
  rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩
  · exact hnat k
  · have := (((h (-(k : ℤ)) k).sub (hnat k)).sub h0)
    have h3 : (0 : ℝ) - 0 - 0 = 0 := by norm_num
    rw [h3] at this
    refine (this.congr fun n => ?_)
    simp only [neg_add_cancel]
    push_cast
    ring

end OMA.X_mo_325574

open OMA.X_mo_325574 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325574.main) := by
  intro hmain
  have hc : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  let gen : ∀ n, Gn n := fun n => ⟨((n : ℝ) + 1)⁻¹, AddSubgroup.mem_zmultiples _⟩
  let φ : ∀ n, ℤ → Gn n := fun n x => (x / 2) • gen n
  have hφ : ∀ n x, ((φ n x : Gn n) : ℝ) = ((x / 2 : ℤ) : ℝ) * ((n : ℝ) + 1)⁻¹ := by
    intro n x
    simp [φ, gen]
  have H := hmain ℤ Gn
    (by intro n a x y; simp [Subtype.dist_eq, Real.dist_eq])
    (by intro n a x y; simp [Subtype.dist_eq, Real.dist_eq])
    (by
      intro f hf
      refine ⟨fun n => zmultiplesAddHom (Gn n) (f n 1), fun x => ?_⟩
      have hk := key (fun n x => ((f n x : Gn n) : ℝ)) (by
        intro x y
        have := hf x y
        rw [tendsto_zero_iff_abs_tendsto_zero]
        refine this.congr fun n => ?_
        simp [Subtype.dist_eq, Real.dist_eq]) x
      rw [tendsto_zero_iff_abs_tendsto_zero] at hk
      refine hk.congr fun n => ?_
      simp [Subtype.dist_eq, Real.dist_eq])
    φ
    (by
      intro ε hε
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [ht.eventually_lt_const hε] with n hn x y
      rw [Subtype.dist_eq, Real.dist_eq, AddSubgroup.coe_add, hφ, hφ, hφ]
      have e : (((x + y) / 2 : ℤ) : ℝ) * ((n : ℝ) + 1)⁻¹
          - (((x / 2 : ℤ) : ℝ) * ((n : ℝ) + 1)⁻¹ + ((y / 2 : ℤ) : ℝ) * ((n : ℝ) + 1)⁻¹)
          = (((x + y) / 2 - x / 2 - y / 2 : ℤ) : ℝ) * ((n : ℝ) + 1)⁻¹ := by
        push_cast; ring
      rw [e, abs_mul, abs_of_pos (hc n)]
      have h1 : |(((x + y) / 2 - x / 2 - y / 2 : ℤ) : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]
        have : |(x + y) / 2 - x / 2 - y / 2| ≤ 1 := by
          rw [abs_le]; constructor <;> omega
        exact_mod_cast this
      calc _ ≤ 1 * ((n : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right h1 (hc n).le
        _ < ε := by simpa using hn)
  obtain ⟨ψ, hψ⟩ := H
  obtain ⟨n, hn⟩ := (hψ 1 one_pos).exists
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp (ψ n 1).2
  have hx := hn (2 * ((n : ℤ) + 1))
  have h1 : ψ n (2 * ((n : ℤ) + 1)) = (2 * ((n : ℤ) + 1)) • ψ n 1 := by
    rw [← map_zsmul]; simp
  rw [Subtype.dist_eq, Real.dist_eq, h1, hφ, AddSubgroup.coe_zsmul, ← ha] at hx
  have h2 : (2 * ((n : ℤ) + 1)) / 2 = (n : ℤ) + 1 := by omega
  rw [h2] at hx
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have e : ((2 * ((n : ℤ) + 1) : ℤ)) • (a • ((n : ℝ) + 1)⁻¹)
      - (((n : ℤ) + 1 : ℤ) : ℝ) * ((n : ℝ) + 1)⁻¹ = ((2 * a - 1 : ℤ) : ℝ) := by
    simp only [zsmul_eq_mul]
    push_cast
    field_simp
  rw [e, ← Int.cast_abs] at hx
  have : |2 * a - 1| < 1 := by exact_mod_cast hx
  rw [abs_lt] at this
  omega
