import OMAStatements.S_opg_dense_rational_distance_sets_in_the_plane

/-!
Finite certificates use rational coordinates with the squared distance `dx² + d * dy²`.
The same finite menu for a given box must work at every prefix length. Finitely
branching compactness then supplies one sequence that visits every rational box.
The Euclidean lift multiplies the second coordinate by `√d`.
-/

namespace OMA.R_opg_dense_rational_distance_sets_in_the_plane_R1

private def boxAt (i : ℕ) : ℚ × ℚ × ℕ :=
  (Encodable.decode (α := ℚ × ℚ × ℕ) i).getD (0, 0, 0)

private def visitsBox (i : ℕ) (p : ℚ × ℚ) : Prop :=
  |p.1 - (boxAt i).1| < 1 / ((boxAt i).2.2 + 1 : ℚ) ∧
  |p.2 - (boxAt i).2.1| < 1 / ((boxAt i).2.2 + 1 : ℚ)

private def weightedSq (d : ℚ) (p q : ℚ × ℚ) : ℚ :=
  (p.1 - q.1)^2 + d * (p.2 - q.2)^2

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def lift (d : ℚ) (p : ℚ × ℚ) : Plane :=
  WithLp.toLp 2 ![(p.1 : ℝ), Real.sqrt (d : ℝ) * (p.2 : ℝ)]

private theorem dist_sq_coords (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private theorem dist_le_abs_add (x y : Plane) :
    dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
  apply (sq_le_sq₀ dist_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [dist_sq_coords]
  nlinarith only [sq_abs (x 0 - y 0), sq_abs (x 1 - y 1),
    mul_nonneg (abs_nonneg (x 0 - y 0)) (abs_nonneg (x 1 - y 1))]

private theorem lift_dist {d : ℚ} (hd : 0 < d) (p q : ℚ × ℚ) {r : ℚ}
    (hr : 0 ≤ r) (h : weightedSq d p q = r^2) : dist (lift d p) (lift d q) = r := by
  have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd.le
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  apply (sq_eq_sq₀ dist_nonneg hr').mp
  rw [dist_sq_coords]
  change ((p.1 : ℝ) - q.1)^2 +
    (Real.sqrt (d : ℝ) * (p.2 : ℝ) - Real.sqrt (d : ℝ) * (q.2 : ℝ))^2 = (r : ℝ)^2
  rw [← mul_sub, mul_pow, Real.sq_sqrt hd']
  exact_mod_cast h

private theorem dense_lift {d : ℚ} (hd : 0 < d) (f : ℕ → ℚ × ℚ)
    (hf : ∀ i, visitsBox i (f i)) : Dense (Set.range (fun i => lift d (f i))) := by
  rw [Metric.dense_iff]
  intro x ε hε
  let s := Real.sqrt (d : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hd)
  let δ : ℝ := ε / (4 * (1 + s))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨q₀, hq₀⟩ := exists_rat_near (x 0) hδ
  obtain ⟨q₁, hq₁⟩ := exists_rat_near (x 1 / s) hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  let i := Encodable.encode (q₀, q₁, k)
  have hbox : boxAt i = (q₀, q₁, k) := by simp [i, boxAt]
  obtain ⟨h₀, h₁⟩ := hf i
  rw [hbox] at h₀ h₁
  have hnear₀ : |((f i).1 : ℝ) - q₀| < 1 / (k + 1 : ℝ) := by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_add,
      Rat.cast_natCast] using (Rat.cast_lt (K := ℝ)).mpr h₀
  have hnear₁ : |((f i).2 : ℝ) - q₁| < 1 / (k + 1 : ℝ) := by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_add,
      Rat.cast_natCast] using (Rat.cast_lt (K := ℝ)).mpr h₁
  have hx₀ : |((f i).1 : ℝ) - x 0| < 2 * δ := by
    have h := abs_sub_le ((f i).1 : ℝ) (q₀ : ℝ) (x 0)
    rw [abs_sub_comm (q₀ : ℝ) (x 0)] at h
    linarith
  have hx₁ : |((f i).2 : ℝ) - x 1 / s| < 2 * δ := by
    have h := abs_sub_le ((f i).2 : ℝ) (q₁ : ℝ) (x 1 / s)
    rw [abs_sub_comm (q₁ : ℝ) (x 1 / s)] at h
    linarith
  have he₁ : (lift d (f i)) 1 - x 1 = s * (((f i).2 : ℝ) - x 1 / s) := by
    change s * ((f i).2 : ℝ) - x 1 = _
    field_simp [hs.ne']
  have hsum : 2 * δ + s * (2 * δ) = ε / 2 := by
    dsimp [δ]
    field_simp [show 1 + s ≠ 0 by positivity]
    <;> ring
  have hb := dist_le_abs_add (lift d (f i)) x
  change dist (lift d (f i)) x ≤ |((f i).1 : ℝ) - x 0| + |(lift d (f i)) 1 - x 1| at hb
  rw [he₁, abs_mul, abs_of_pos hs] at hb
  refine ⟨lift d (f i), Metric.mem_ball.mpr ?_, ⟨i, rfl⟩⟩
  linarith only [hb, hx₀, mul_lt_mul_of_pos_left hx₁ hs, hsum, hε]

/-- Every finite prefix of boxes has an exact certificate with uniform finite menus. -/
def H1 : Prop :=
  ∃ d : ℚ, 0 < d ∧ ∃ A : ℕ → Finset (ℚ × ℚ),
    (∀ i p, p ∈ A i → visitsBox i p) ∧
    ∀ n : ℕ, ∃ f : Fin n → ℚ × ℚ, (∀ i, f i ∈ A i.val) ∧
      ∀ i j, ∃ r : ℚ, 0 ≤ r ∧ weightedSq d (f i) (f j) = r^2

/-- Finitely branching compactness for pairwise constraints on a sequence. -/
def H2 : Prop :=
  ∀ (α : Type) (A : ℕ → Finset α) (R : α → α → Prop),
    (∀ n : ℕ, ∃ f : Fin n → α, (∀ i, f i ∈ A i.val) ∧ ∀ i j, R (f i) (f j)) →
    ∃ f : ℕ → α, (∀ i, f i ∈ A i) ∧ ∀ i j, R (f i) (f j)

theorem main : H1 → H2 → type_of% @OMA.S_opg_dense_rational_distance_sets_in_the_plane.main := by
  rintro ⟨d, hd, A, hbox, hprefix⟩ hcompact
  obtain ⟨f, hf, hpair⟩ := hcompact (ℚ × ℚ) A
    (fun p q => ∃ r : ℚ, 0 ≤ r ∧ weightedSq d p q = r^2) hprefix
  refine ⟨Set.range (fun i => lift d (f i)), dense_lift hd f (fun i => hbox i _ (hf i)), ?_⟩
  rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ _
  obtain ⟨r, hr, he⟩ := hpair i j
  exact ⟨r, lift_dist hd (f i) (f j) hr he⟩

end OMA.R_opg_dense_rational_distance_sets_in_the_plane_R1
