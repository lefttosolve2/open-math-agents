import OMAStatements.S_mo_458920
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction mo-458920.R1 of Periodic orbits in planar smooth billiard table with large periods
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_458920_R1

open Set OMA.S_mo_458920
open scoped ContDiff RealInnerProductSpace

/-- The signed component normal to `u`, scaled by its length. -/
private def normal (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

private def quarter (u : Plane) : Plane := WithLp.toLp 2 ![-u 1, u 0]

private theorem inner_coord (u v : Plane) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private theorem norm_coord (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]
  ring

private theorem dot_normal_sq (u v : Plane) :
    ⟪v, u⟫ ^ 2 + normal u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_coord, norm_coord u, norm_coord v]
  unfold normal
  ring

private theorem frame_decomposition (u v : Plane) :
    ‖u‖ ^ 2 • v = ⟪v, u⟫ • u + normal u v • quarter u := by
  have he := norm_coord u
  ext i
  fin_cases i <;> simp [he, inner_coord, normal, quarter] <;> ring

private theorem reflect_of_stationary_components {u v w : Plane} (hu : u ≠ 0)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hdot : ⟪v, u⟫ = ⟪w, u⟫)
    (hside : normal u v * normal u w < 0) : w = reflect u v := by
  have hnv := dot_normal_sq u v
  have hnw := dot_normal_sq u w
  rw [hv, hdot] at hnv
  rw [hw] at hnw
  have hprod : (normal u v - normal u w) * (normal u v + normal u w) = 0 := by
    nlinarith [hnv, hnw]
  have hn : normal u w = -normal u v := by
    rcases mul_eq_zero.mp hprod with h | h
    · have he : normal u v = normal u w := sub_eq_zero.mp h
      rw [← he] at hside
      nlinarith
    · linarith
  have hpos : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  apply smul_right_injective (M := Plane) hpos
  change ‖u‖ ^ 2 • w = ‖u‖ ^ 2 • reflect u v
  rw [frame_decomposition u w, ← hdot, hn, reflect, smul_sub, smul_smul]
  have hcoef : ‖u‖ ^ 2 * (2 * ⟪v, u⟫ / ‖u‖ ^ 2) = 2 * ⟪v, u⟫ := by
    field_simp
  rw [hcoef, frame_decomposition u v, neg_smul, show 2 * ⟪v, u⟫ = ⟪v, u⟫ + ⟪v, u⟫ by ring, add_smul]
  abel

private theorem norm_direction {a b : Plane} (hab : a ≠ b) : ‖direction a b‖ = 1 := by
  have hp : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private theorem norm_smul_direction {a b : Plane} (hab : a ≠ b) :
    ‖b - a‖ • direction a b = b - a := by
  rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)), one_smul]

private theorem hasDerivAt_chord_norm {f : ℝ → Plane} {t : ℝ} {u : Plane}
    (hf : HasDerivAt f u t) (h : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) (‖f t‖⁻¹ * ⟪f t, u⟫) t := by
  have hn : ‖f t‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hs := hf.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hs
  convert hs using 1
  field_simp

/-- Varying only the middle point of a two-chord length gives specular
reflection whenever the two velocities have opposite, nonzero normal components. -/
theorem reflect_of_stationary_length {γ : ℝ → Plane} {t : ℝ} {u a b c : Plane}
    (hγ : HasDerivAt γ u t) (hb : γ t = b) (hu : u ≠ 0) (hab : a ≠ b) (hbc : b ≠ c)
    (hstat : deriv (fun s => ‖γ s - a‖ + ‖γ s - c‖) t = 0)
    (hside : normal u (b - a) * normal u (c - b) < 0) :
    (∀ r : ℝ, direction a b ≠ r • u) ∧ direction b c = reflect u (direction a b) := by
  have h1 := hasDerivAt_chord_norm (hγ.sub_const a) (by simpa [hb] using sub_ne_zero.mpr hab.symm)
  have h2 := hasDerivAt_chord_norm (hγ.sub_const c) (by simpa [hb] using sub_ne_zero.mpr hbc)
  have he : deriv (fun s => ‖γ s - a‖ + ‖γ s - c‖) t =
      ‖b - a‖⁻¹ * ⟪b - a, u⟫ + ‖b - c‖⁻¹ * ⟪b - c, u⟫ := by
    have hsum : ((fun s => ‖γ s - a‖) + fun s => ‖γ s - c‖) =
        (fun s => ‖γ s - a‖ + ‖γ s - c‖) := by
      funext s
      rfl
    simpa only [hsum, hb] using (h1.add h2).deriv
  rw [hstat] at he
  have hd : ⟪direction a b, u⟫ = ⟪direction b c, u⟫ := by
    have hneg : b - c = -(c - b) := by abel
    rw [hneg, norm_neg, inner_neg_left] at he
    simp only [direction, real_inner_smul_left]
    linarith only [he]
  have hreshape (v : Plane) (r : ℝ) : normal u (r • v) = r * normal u v := by
    simp [normal]
    ring
  have hp : 0 < ‖b-a‖⁻¹ * ‖c-b‖⁻¹ := mul_pos
    (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)))
    (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hbc.symm)))
  have hs : normal u (direction a b) * normal u (direction b c) < 0 := by
    simp only [direction, hreshape]
    calc
      _ = (‖b-a‖⁻¹ * ‖c-b‖⁻¹) * (normal u (b-a) * normal u (c-b)) := by ring
      _ < 0 := mul_neg_of_pos_of_neg hp hside
  refine ⟨?_, reflect_of_stationary_components hu (norm_direction hab) (norm_direction hbc) hd hs⟩
  intro r hr
  have hzero : normal u (direction a b) = 0 := by
    rw [hr, hreshape]
    simp [normal, mul_comm]
  rw [hzero, zero_mul] at hs
  exact (lt_irrefl 0 hs).elim

private theorem inner_hit_of_shorter {a b c : Plane} (hab : a ≠ b) (hac : a ≠ c)
    (hdir : direction a b = direction a c) (hlt : ‖b-a‖ < ‖c-a‖) :
    b ∈ openSegment ℝ a c := by
  have hb : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hc : 0 < ‖c-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hac.symm)
  let r := ‖b-a‖ / ‖c-a‖
  have hr : r ∈ Ioo 0 1 := ⟨div_pos hb hc, (div_lt_one hc).mpr hlt⟩
  have he : AffineMap.lineMap a c r = b := by
    rw [AffineMap.lineMap_apply_module', ← norm_smul_direction hac, ← hdir, smul_smul]
    have hh : r * ‖c-a‖ = ‖b-a‖ := div_mul_cancel₀ _ hc.ne'
    rw [hh, norm_smul_direction hab, sub_add_cancel]
  rw [← he]
  exact lineMap_mem_openSegment ℝ a c hr

/-- Two admissible chords from one boundary point with the same unit velocity
must hit the same boundary point. -/
theorem first_hit_unique {D : Set Plane} (hD : IsOpen D) {a b c : Plane}
    (hb : b ∈ frontier D) (hc : c ∈ frontier D) (hab : a ≠ b) (hac : a ≠ c)
    (hbseg : openSegment ℝ a b ⊆ D) (hcseg : openSegment ℝ a c ⊆ D)
    (hdir : direction a b = direction a c) : b = c := by
  have hnot (p : Plane) (hp : p ∈ frontier D) : p ∉ D := by
    simpa only [frontier, hD.interior_eq] using hp.2
  rcases lt_trichotomy ‖b-a‖ ‖c-a‖ with h | h | h
  · exact (hnot b hb (hcseg (inner_hit_of_shorter hab hac hdir h))).elim
  · have hd : b - a = c - a := by
      rw [← norm_smul_direction hab, ← norm_smul_direction hac, hdir, h]
    exact sub_left_inj.mp hd
  · exact (hnot c hc (hbseg (inner_hit_of_shorter hac hab hdir.symm h))).elim

/-- A stationary closed polygon with genuine impacts and no early recurrence of
its first directed edge. The contacts may revisit a vertex. -/
private structure StationaryPolygon (γ : ℝ → Plane) (n : ℕ) (t : ℕ → ℝ) : Prop where
  periodic : Function.Periodic t n
  adjacent : ∀ i, γ (t i) ≠ γ (t (i + 1))
  stationary : ∀ i, deriv (fun s => ‖γ s - γ (t i)‖ + ‖γ s - γ (t (i + 2))‖) (t (i + 1)) = 0
  transverse : ∀ i,
    normal (deriv γ (t (i + 1))) (γ (t (i + 1)) - γ (t i)) *
      normal (deriv γ (t (i + 1))) (γ (t (i + 2)) - γ (t (i + 1))) < 0
  primitive : ∀ k, 0 < k → k < n →
    ¬ (γ (t k) = γ (t 0) ∧ γ (t (k + 1)) = γ (t 1))

theorem orbit_of_stationary_polygon {D : Set Plane} {γ : ℝ → Plane} {n : ℕ} {t : ℕ → ℝ}
    (hD : IsOpen D) (hγ : Differentiable ℝ γ) (hregular : ∀ r, deriv γ r ≠ 0)
    (hboundary : Set.range γ = frontier D) (hp : StationaryPolygon γ n t)
    (hchord : ∀ i, openSegment ℝ (γ (t i)) (γ (t (i + 1))) ⊆ D) : HasBilliardOrbit D γ n := by
  let x (i : ℕ) := γ (t i)
  have hfrontier (i : ℕ) : x i ∈ frontier D := hboundary ▸ mem_range_self (t i)
  refine ⟨x, t, fun i => congrArg γ (hp.periodic i),
    fun i => ⟨rfl, hp.adjacent i, hchord i⟩, ?_, ?_⟩
  · intro i
    exact reflect_of_stationary_length (hγ _).hasDerivAt rfl (hregular _) (hp.adjacent i)
      (hp.adjacent (i + 1)) (hp.stationary i) (hp.transverse i)
  · intro k hk hkn hkstate
    have hx : x k = x 0 := hkstate.1
    have hkc := hchord k
    have hka := hp.adjacent k
    have he := hkstate.2
    change openSegment ℝ (x k) (x (k + 1)) ⊆ D at hkc
    change x k ≠ x (k + 1) at hka
    rw [hx] at hkc hka he
    exact hp.primitive k hk hkn ⟨hx, first_hit_unique hD (hfrontier (k + 1)) (hfrontier 1)
      hka (hp.adjacent 0) hkc (hchord 0) he⟩

/-- A table where every distinct pair of boundary points has an interior chord. -/
private def AllBoundaryChords (D : Set Plane) : Prop :=
  ∀ a ∈ frontier D, ∀ b ∈ frontier D, a ≠ b → openSegment ℝ a b ⊆ D

/-- The variational existence statement in strictly convex tables. Admissibility
of all the chords follows from the table assumption. -/
def H1 : Prop :=
  ∀ (D : Set Plane) (γ : ℝ → Plane),
    IsOpen D → IsConnected D → Bornology.IsBounded D →
    ContDiff ℝ ∞ γ → Function.Periodic γ 1 → InjOn γ (Ico 0 1) →
    (∀ t, deriv γ t ≠ 0) → Set.range γ = frontier D →
    (∀ a ∈ frontier D, ∀ b ∈ frontier D, a ≠ b → openSegment ℝ a b ⊆ D) →
    ∀ N : ℕ, 0 < N → ∃ n ≥ N, ∃ t : ℕ → ℝ,
      let x i := γ (t i)
      let det (u v : Plane) := u 0 * v 1 - u 1 * v 0
      Function.Periodic t n ∧ (∀ i, x i ≠ x (i + 1)) ∧
      (∀ i, deriv (fun s => ‖γ s - x i‖ + ‖γ s - x (i + 2)‖) (t (i + 1)) = 0) ∧
      (∀ i, let u := deriv γ (t (i + 1))
        det u (x (i + 1) - x i) * det u (x (i + 2) - x (i + 1)) < 0) ∧
      (∀ k, 0 < k → k < n → ¬ (x k = x 0 ∧ x (k + 1) = x 1))

/-- In the remaining tables the stationary polygon has the extra requirement
that its chords stay in the table's interior. -/
def H2 : Prop :=
  ∀ (D : Set Plane) (γ : ℝ → Plane),
    IsOpen D → IsConnected D → Bornology.IsBounded D →
    ContDiff ℝ ∞ γ → Function.Periodic γ 1 → InjOn γ (Ico 0 1) →
    (∀ t, deriv γ t ≠ 0) → Set.range γ = frontier D →
    ¬ (∀ a ∈ frontier D, ∀ b ∈ frontier D, a ≠ b → openSegment ℝ a b ⊆ D) →
    ∀ N : ℕ, 0 < N → ∃ n ≥ N, ∃ t : ℕ → ℝ,
      let x i := γ (t i)
      let det (u v : Plane) := u 0 * v 1 - u 1 * v 0
      Function.Periodic t n ∧ (∀ i, x i ≠ x (i + 1)) ∧
      (∀ i, deriv (fun s => ‖γ s - x i‖ + ‖γ s - x (i + 2)‖) (t (i + 1)) = 0) ∧
      (∀ i, let u := deriv γ (t (i + 1))
        det u (x (i + 1) - x i) * det u (x (i + 2) - x (i + 1)) < 0) ∧
      (∀ k, 0 < k → k < n → ¬ (x k = x 0 ∧ x (k + 1) = x 1)) ∧
      (∀ i, openSegment ℝ (x i) (x (i + 1)) ⊆ D)

theorem main : H1 → H2 → type_of% @OMA.S_mo_458920.main := by
  intro hconv hgen D γ ho hc hb hs hp hi hr hf N hN
  have hd : Differentiable ℝ γ := hs.differentiable (by simp)
  by_cases hchord : AllBoundaryChords D
  · obtain ⟨n, hn, t, ht, hadj, hstat, htrans, hprim⟩ := hconv D γ ho hc hb hs hp hi hr hf hchord N hN
    refine ⟨n, hn, orbit_of_stationary_polygon ho hd hr hf ⟨ht, hadj, hstat, htrans, hprim⟩ (fun i => ?_)⟩
    exact hchord _ (hf ▸ mem_range_self _) _ (hf ▸ mem_range_self _) (hadj i)
  · obtain ⟨n, hn, t, ht, hadj, hstat, htrans, hprim, hv⟩ := hgen D γ ho hc hb hs hp hi hr hf hchord N hN
    exact ⟨n, hn, orbit_of_stationary_polygon ho hd hr hf ⟨ht, hadj, hstat, htrans, hprim⟩ hv⟩

end OMA.R_mo_458920_R1
