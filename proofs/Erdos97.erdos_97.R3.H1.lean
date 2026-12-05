import OMAReductions.R_Erdos97_erdos_97_R3

-- Proof of Erdos97.erdos_97.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos97.erdos_97.R3.H1`

Proves:
1. Any nonempty finite set `A : Finset ℝ²` with `HasNEquidistantProperty 4 A` has `5 ≤ A.card`.
2. **Planar Two-Circle Intersection Theorem (arbitrary radii)**: for any distinct centers
   `p ≠ q : ℝ²` and any radii `rp, rq : ℝ`, there do not exist three distinct points
   `x₁, x₂, x₃ : ℝ²` equidistant `rp` from `p` and `rq` from `q` (proved algebraically via the
   radical-axis equation `2 ⟨q - p, x⟩ = ‖q‖² - ‖p‖² + rp² - rq²` and quadratic cancellation).
-/

namespace OMA.P_Erdos97_erdos_97_R3_H1

open EuclideanGeometry Finset
open scoped Classical

lemma dist_sq_eq (u v : ℝ²) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq]

lemma two_circles_at_most_two {p q : ℝ²} (hpq : p ≠ q) (rp rq : ℝ)
    {x y z : ℝ²} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxp : dist p x = rp) (hxq : dist q x = rq)
    (hyp : dist p y = rp) (hyq : dist q y = rq)
    (hzp : dist p z = rp) (hzq : dist q z = rq) : False := by
  set a : ℝ := q 0 - p 0
  set b : ℝ := q 1 - p 1
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hpq
    ext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> linarith [h.1, h.2]
  have hdx : (p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2 = rp ^ 2 := by rw [← dist_sq_eq, hxp]
  have hqx : (q 0 - x 0) ^ 2 + (q 1 - x 1) ^ 2 = rq ^ 2 := by rw [← dist_sq_eq, hxq]
  have hdy : (p 0 - y 0) ^ 2 + (p 1 - y 1) ^ 2 = rp ^ 2 := by rw [← dist_sq_eq, hyp]
  have hqy : (q 0 - y 0) ^ 2 + (q 1 - y 1) ^ 2 = rq ^ 2 := by rw [← dist_sq_eq, hyq]
  have hdz : (p 0 - z 0) ^ 2 + (p 1 - z 1) ^ 2 = rp ^ 2 := by rw [← dist_sq_eq, hzp]
  have hqz : (q 0 - z 0) ^ 2 + (q 1 - z 1) ^ 2 = rq ^ 2 := by rw [← dist_sq_eq, hzq]
  -- Radical axis linear equations: a * (y 0 - x 0) + b * (y 1 - x 1) = 0, etc.
  have hlin_xy : a * (y 0 - x 0) + b * (y 1 - x 1) = 0 := by
    have h1 : (p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2 - ((q 0 - x 0) ^ 2 + (q 1 - x 1) ^ 2) =
        (p 0 - y 0) ^ 2 + (p 1 - y 1) ^ 2 - ((q 0 - y 0) ^ 2 + (q 1 - y 1) ^ 2) := by linarith
    dsimp only [a, b]
    linarith
  have hlin_xz : a * (z 0 - x 0) + b * (z 1 - x 1) = 0 := by
    have h1 : (p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2 - ((q 0 - x 0) ^ 2 + (q 1 - x 1) ^ 2) =
        (p 0 - z 0) ^ 2 + (p 1 - z 1) ^ 2 - ((q 0 - z 0) ^ 2 + (q 1 - z 1) ^ 2) := by linarith
    dsimp only [a, b]
    linarith
  -- Orthogonal vector v = (-b, a) spans the radical axis; parametrize y - x = ty * v, z - x = tz * v
  -- Directly eliminate via two cases: a ≠ 0 or b ≠ 0.
  rcases hab with ha | hb
  · -- x_0 is determined linearly by x_1 along the radical axis, so x 1, y 1, z 1 are pairwise distinct
    have hne_xy1 : y 1 ≠ x 1 := by
      intro heq
      have h0 : y 0 = x 0 := by
        have : a * (y 0 - x 0) = 0 := by rw [heq, sub_self, mul_zero, add_zero] at hlin_xy; exact hlin_xy
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h ha
        · linarith
      apply hxy
      ext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> [exact h0.symm; exact heq.symm]
    have hne_xz1 : z 1 ≠ x 1 := by
      intro heq
      have h0 : z 0 = x 0 := by
        have : a * (z 0 - x 0) = 0 := by rw [heq, sub_self, mul_zero, add_zero] at hlin_xz; exact hlin_xz
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h ha
        · linarith
      apply hxz
      ext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> [exact h0.symm; exact heq.symm]
    have hne_yz1 : y 1 ≠ z 1 := by
      intro heq
      have hlin_yz : a * (y 0 - z 0) + b * (y 1 - z 1) = 0 := by linarith
      have h0 : y 0 = z 0 := by
        have : a * (y 0 - z 0) = 0 := by rw [heq, sub_self, mul_zero, add_zero] at hlin_yz; exact hlin_yz
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h ha
        · linarith
      apply hyz
      ext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> assumption
    -- Substitute a*(y0 - x0) = -b*(y1 - x1) into a^2 * (hdy - hdx) = 0 to get a linear relation in y1 + x1
    have hquad_xy : (a ^ 2 + b ^ 2) * (y 1 - x 1) * (y 1 + x 1 - 2 * p 1) -
        2 * a * b * (y 1 - x 1) * (x 0 - p 0) + 2 * a * b * (y 1 - x 1) * (x 0 - p 0) =
        (a ^ 2 + b ^ 2) * (y 1 - x 1) * (y 1 + x 1) -
        2 * a ^ 2 * p 1 * (y 1 - x 1) - 2 * b ^ 2 * p 1 * (y 1 - x 1) := by ring
    have hfact_xy : (y 1 - x 1) * ((a ^ 2 + b ^ 2) * (y 1 + x 1) -
        2 * a ^ 2 * p 1 + 2 * a * b * (p 0 - x 0) - 2 * b ^ 2 * x 1) = 0 := by
      have hdiff : a ^ 2 * (((p 0 - y 0) ^ 2 + (p 1 - y 1) ^ 2) -
          ((p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2)) = 0 := by rw [hdy, hdx]; ring
      linear_combination hdiff + (2 * a * p 0 - a * y 0 - a * x 0 + b * y 1 - b * x 1) * hlin_xy
    have hfact_xz : (z 1 - x 1) * ((a ^ 2 + b ^ 2) * (z 1 + x 1) -
        2 * a ^ 2 * p 1 + 2 * a * b * (p 0 - x 0) - 2 * b ^ 2 * x 1) = 0 := by
      have hdiff : a ^ 2 * (((p 0 - z 0) ^ 2 + (p 1 - z 1) ^ 2) -
          ((p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2)) = 0 := by rw [hdz, hdx]; ring
      linear_combination hdiff + (2 * a * p 0 - a * z 0 - a * x 0 + b * z 1 - b * x 1) * hlin_xz
    have hlin1 : (a ^ 2 + b ^ 2) * (y 1 + x 1) -
        2 * a ^ 2 * p 1 + 2 * a * b * (p 0 - x 0) - 2 * b ^ 2 * x 1 = 0 :=
      (mul_eq_zero.mp hfact_xy).resolve_left (sub_ne_zero.mpr hne_xy1)
    have hlin2 : (a ^ 2 + b ^ 2) * (z 1 + x 1) -
        2 * a ^ 2 * p 1 + 2 * a * b * (p 0 - x 0) - 2 * b ^ 2 * x 1 = 0 :=
      (mul_eq_zero.mp hfact_xz).resolve_left (sub_ne_zero.mpr hne_xz1)
    have hsub : (a ^ 2 + b ^ 2) * (y 1 - z 1) = 0 := by linarith
    have hab_pos : 0 < a ^ 2 + b ^ 2 := by positivity
    rcases mul_eq_zero.mp hsub with h | h
    · linarith
    · exact hne_yz1 (sub_eq_zero.mp h)
  · -- Symmetric case: b ≠ 0
    have hne_xy0 : y 0 ≠ x 0 := by
      intro heq
      have h1 : y 1 = x 1 := by
        have : b * (y 1 - x 1) = 0 := by rw [heq, sub_self, mul_zero, zero_add] at hlin_xy; exact hlin_xy
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hb
        · linarith
      apply hxy
      ext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> [exact heq.symm; exact h1.symm]
    have hne_xz0 : z 0 ≠ x 0 := by
      intro heq
      have h1 : z 1 = x 1 := by
        have : b * (z 1 - x 1) = 0 := by rw [heq, sub_self, mul_zero, zero_add] at hlin_xz; exact hlin_xz
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hb
        · linarith
      apply hxz
      ext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> [exact heq.symm; exact h1.symm]
    have hne_yz0 : y 0 ≠ z 0 := by
      intro heq
      have hlin_yz : a * (y 0 - z 0) + b * (y 1 - z 1) = 0 := by linarith
      have h1 : y 1 = z 1 := by
        have : b * (y 1 - z 1) = 0 := by rw [heq, sub_self, mul_zero, zero_add] at hlin_yz; exact hlin_yz
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hb
        · linarith
      apply hyz
      ext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> assumption
    have hfact_xy : (y 0 - x 0) * ((a ^ 2 + b ^ 2) * (y 0 + x 0) -
        2 * b ^ 2 * p 0 + 2 * a * b * (p 1 - x 1) - 2 * a ^ 2 * x 0) = 0 := by
      have hdiff : b ^ 2 * (((p 0 - y 0) ^ 2 + (p 1 - y 1) ^ 2) -
          ((p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2)) = 0 := by rw [hdy, hdx]; ring
      linear_combination hdiff + (2 * b * p 1 - b * y 1 - b * x 1 + a * y 0 - a * x 0) * hlin_xy
    have hfact_xz : (z 0 - x 0) * ((a ^ 2 + b ^ 2) * (z 0 + x 0) -
        2 * b ^ 2 * p 0 + 2 * a * b * (p 1 - x 1) - 2 * a ^ 2 * x 0) = 0 := by
      have hdiff : b ^ 2 * (((p 0 - z 0) ^ 2 + (p 1 - z 1) ^ 2) -
          ((p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2)) = 0 := by rw [hdz, hdx]; ring
      linear_combination hdiff + (2 * b * p 1 - b * z 1 - b * x 1 + a * z 0 - a * x 0) * hlin_xz
    have hlin1 : (a ^ 2 + b ^ 2) * (y 0 + x 0) -
        2 * b ^ 2 * p 0 + 2 * a * b * (p 1 - x 1) - 2 * a ^ 2 * x 0 = 0 :=
      (mul_eq_zero.mp hfact_xy).resolve_left (sub_ne_zero.mpr hne_xy0)
    have hlin2 : (a ^ 2 + b ^ 2) * (z 0 + x 0) -
        2 * b ^ 2 * p 0 + 2 * a * b * (p 1 - x 1) - 2 * a ^ 2 * x 0 = 0 :=
      (mul_eq_zero.mp hfact_xz).resolve_left (sub_ne_zero.mpr hne_xz0)
    have hsub : (a ^ 2 + b ^ 2) * (y 0 - z 0) = 0 := by linarith
    have hab_pos : 0 < a ^ 2 + b ^ 2 := by positivity
    rcases mul_eq_zero.mp hsub with h | h
    · linarith
    · exact hne_yz0 (sub_eq_zero.mp h)

end OMA.P_Erdos97_erdos_97_R3_H1

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos97_erdos_97_R3.H1 := by
  intro A hne heq
  classical
  let r : ℝ² → ℝ := fun p =>
    if hp : p ∈ A then (heq p hp).choose else 1
  have hr_spec : ∀ p ∈ A, 0 < r p ∧ 4 ≤ (A.filter fun q => dist p q = r p).card := by
    intro p hp
    have hr_eq : r p = (heq p hp).choose := dif_pos hp
    have hspec := (heq p hp).choose_spec
    refine ⟨hr_eq ▸ hspec.1, ?_⟩
    have hfilt : (A.filter fun q => dist p q = r p) =
        (A.filter fun q => dist p q = (heq p hp).choose) := by
      ext q; simp [hr_eq]
    rw [hfilt]
    exact hspec.2
  refine ⟨?_, r, hr_spec, ?_⟩
  · obtain ⟨p0, hp0⟩ := hne
    obtain ⟨hr0, hcard4⟩ := hr_spec p0 hp0
    let S := A.filter fun q => dist p0 q = r p0
    have hp0_not : p0 ∉ S := by
      intro hmem
      have hd : dist p0 p0 = r p0 := (Finset.mem_filter.mp hmem).2
      rw [dist_self] at hd
      linarith
    have hsub : insert p0 S ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hp0
      · exact (Finset.mem_filter.mp hxS).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hp0_not] at hle
    dsimp only [S] at hle
    omega
  · intro p hp q hq hpq
    by_contra hgt
    have h3 : 3 ≤ ((A.filter fun x => dist p x = r p) ∩ (A.filter fun x => dist q x = r q)).card := by
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hTcard
    have hx := Finset.mem_inter.mp (hTsub (show x ∈ ({x, y, z} : Finset ℝ²) by simp))
    have hy := Finset.mem_inter.mp (hTsub (show y ∈ ({x, y, z} : Finset ℝ²) by simp))
    have hz := Finset.mem_inter.mp (hTsub (show z ∈ ({x, y, z} : Finset ℝ²) by simp))
    exact OMA.P_Erdos97_erdos_97_R3_H1.two_circles_at_most_two hpq (r p) (r q) hxy hxz hyz
      (Finset.mem_filter.mp hx.1).2 (Finset.mem_filter.mp hx.2).2
      (Finset.mem_filter.mp hy.1).2 (Finset.mem_filter.mp hy.2).2
      (Finset.mem_filter.mp hz.1).2 (Finset.mem_filter.mp hz.2).2
