import FormalConjectures.ErdosProblems.«507»

/-!
Erdős's construction lifts the finite-field parabola to the integer grid.
Its Vandermonde determinant is nonzero modulo the prime, so the lifted
determinant has absolute value at least one.
-/

open Asymptotics Erdos507 EuclideanGeometry Filter
open scoped EuclideanGeometry

namespace OMA.Heilbronn

private lemma coordinate_area (a b c : ℝ²) :
    triangle_area a b c =
      ((a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1)) / 2 := by
  rw [triangle_area_eq_det, Matrix.det_fin_three]
  simp
  ring

private noncomputable abbrev area (q : Fin 3 → ℝ²) : ℝ := |triangle_area (q 0) (q 1) (q 2)|

private lemma min_areas_bounded {n : ℕ} (hn : 3 ≤ n) :
    BddAbove (minTriangleArea '' {S : Finset ℝ² |
      S.card = n ∧ (S : Set ℝ²) ⊆ Metric.closedBall 0 1 ∧ ¬ Collinear ℝ (S : Set ℝ²)}) := by
  have compact : IsCompact {q : Fin 3 → ℝ² | ∀ i, q i ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have continuousArea : Continuous area := by
    unfold area
    simp_rw [coordinate_area]
    fun_prop
  obtain ⟨M, hM⟩ := compact.bddAbove_image continuousArea.continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨S, ⟨hcard, hball, _⟩, rfl⟩
  obtain ⟨q, hq⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 3) (s := S) (by simpa [hcard] using hn)
  have hmem (i : Fin 3) : q i ∈ S := hq (Set.mem_range_self i)
  have hmin : minTriangleArea S ≤ area q := by
    apply csInf_le
    · exact ⟨0, by rintro _ ⟨r, _, _, rfl⟩; exact abs_nonneg _⟩
    · exact ⟨q, q.injective, hmem, rfl⟩
  exact hmin.trans (hM ⟨q, fun i => hball (hmem i), rfl⟩)

private noncomputable def point {p : ℕ} (s : ℝ) (x : ZMod p) : ℝ² :=
  WithLp.toLp 2 ![(x.val : ℝ) / s, ((x ^ 2).val : ℝ) / s]

private lemma point_injective {p : ℕ} [NeZero p] {s : ℝ} (hs : s ≠ 0) :
    Function.Injective (point (p := p) s) := by
  intro a b hab
  apply ZMod.val_injective p
  have eq := congrArg (fun x : ℝ² => x 0) hab
  exact_mod_cast (div_left_inj' hs).mp (show (a.val : ℝ) / s = (b.val : ℝ) / s from eq)

private lemma point_mem_ball {p : ℕ} [NeZero p] (hp : 0 < p) (x : ZMod p) :
    point (2 * p) x ∈ Metric.closedBall 0 1 := by
  rw [EuclideanSpace.closedBall_zero_eq 1 (by norm_num), Set.mem_ofPred_eq, Fin.sum_univ_two]
  change ((x.val : ℝ) / (2 * p)) ^ 2 + (((x ^ 2).val : ℝ) / (2 * p)) ^ 2 ≤ 1 ^ 2
  have h (y : ZMod p) : ((y.val : ℝ) / (2 * p)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [div_le_iff₀ (by positivity)]
    have : (y.val : ℝ) ≤ p := by exact_mod_cast y.val_lt.le
    linarith
  nlinarith [h x, h (x ^ 2)]

private lemma point_area {p : ℕ} [Fact (Nat.Prime p)] {s : ℝ} (hs : 0 < s)
    {a b c : ZMod p} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    1 / (2 * s ^ 2) ≤ |triangle_area (point s a) (point s b) (point s c)| := by
  let d : ℤ := ((a.val : ℤ) - c.val) * (((b ^ 2).val : ℤ) - (c ^ 2).val) -
    ((b.val : ℤ) - c.val) * (((a ^ 2).val : ℤ) - (c ^ 2).val)
  have hd : (d : ZMod p) = (a - c) * (b - c) * (b - a) := by
    simp [d]
    ring
  have hne : d ≠ 0 := by
    intro h
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hbc))
      (sub_ne_zero.mpr hab.symm)) (by simpa [h] using hd.symm)
  have harea : triangle_area (point s a) (point s b) (point s c) = (d : ℝ) / (2 * s ^ 2) := by
    rw [coordinate_area]
    simp [point, d]
    field_simp
  rw [harea, abs_div, abs_of_pos (by positivity : 0 < 2 * s ^ 2)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hne) (by positivity)

private lemma collinear_area {S : Finset ℝ²} (hc : Collinear ℝ (S : Set ℝ²))
    {q : Fin 3 → ℝ²} (hq : ∀ i, q i ∈ S) : area q = 0 := by
  obtain ⟨a, v, h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hc
  obtain ⟨x, hx⟩ := h (q 0) (hq 0)
  obtain ⟨y, hy⟩ := h (q 1) (hq 1)
  obtain ⟨z, hz⟩ := h (q 2) (hq 2)
  unfold area
  rw [← abs_zero (α := ℝ)]
  congr 1
  simp only [hx, hy, hz, coordinate_area, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end OMA.Heilbronn

open OMA.Heilbronn

theorem OMA.solution : type_of% @Erdos507.erdos_507.variants.lower_erdos := by
  classical
  refine IsBigO.of_bound 32 ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  obtain ⟨p, hp, hnp, hpn⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let s := 2 * (p : ℝ)
  have hs : 0 < s := mul_pos (by norm_num) (Nat.cast_pos.mpr hp.pos)
  let indices (i : Fin n) : ZMod p := i.val
  have hindices : Function.Injective indices := by
    intro i j hij
    exact Fin.ext (by simpa [indices, ZMod.val_natCast_of_lt (i.isLt.trans hnp),
      ZMod.val_natCast_of_lt (j.isLt.trans hnp)] using congrArg ZMod.val hij)
  let f : Fin n ↪ ℝ² := ⟨point s ∘ indices, (point_injective hs.ne').comp hindices⟩
  let S := Finset.univ.map f
  have cardS : S.card = n := by simp [S]
  have inBall : (S : Set ℝ²) ⊆ Metric.closedBall 0 1 := by
    rintro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact point_mem_ball hp.pos (indices i)
  have bound (q : Fin 3 → ℝ²) (hq : Function.Injective q) (hm : ∀ i, q i ∈ S) :
      1 / (2 * s ^ 2) ≤ area q := by
    choose g hg using fun i => Finset.mem_map.mp (hm i)
    have hgi : Function.Injective (indices ∘ g) := by
      intro i j h
      apply hq
      rw [← (hg i).2, ← (hg j).2, hindices h]
    rw [area, ← (hg 0).2, ← (hg 1).2, ← (hg 2).2]
    exact point_area hs (hgi.ne (by decide)) (hgi.ne (by decide)) (hgi.ne (by decide))
  obtain ⟨q, hq⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 3) (s := S) (by simpa [cardS] using hn)
  have hm (i : Fin 3) : q i ∈ S := hq (Set.mem_range_self i)
  have noncollinear : ¬ Collinear ℝ (S : Set ℝ²) := by
    intro hc
    have := bound q q.injective hm
    rw [collinear_area hc hm] at this
    exact (not_le_of_gt (by positivity : 0 < 1 / (2 * s ^ 2))) this
  have lowerMin : 1 / (2 * s ^ 2) ≤ minTriangleArea S := by
    refine le_csInf ⟨area q, q, q.injective, hm, rfl⟩ ?_
    rintro _ ⟨r, hr, hm, rfl⟩
    exact bound r hr hm
  have lower : 1 / (2 * s ^ 2) ≤ α n := lowerMin.trans
    (le_csSup (min_areas_bounded hn) ⟨S, ⟨cardS, inBall, noncollinear⟩, rfl⟩)
  have square : 2 * s ^ 2 ≤ 32 * (n : ℝ) ^ 2 := by
    have h : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hpn
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) h 2]
  have h := (one_div_le_one_div_of_le (by positivity) square).trans lower
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ 1 / (32 * (n : ℝ) ^ 2)).trans h)]
  calc
    1 / (n : ℝ) ^ 2 = 32 * (1 / (32 * (n : ℝ) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
