import OMAReductions.R_Erdos103_erdos_103_R2
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos103.erdos_103.R2.H2`

For any `m : ℕ` and all `n ≥ (18 m + 5)² + 1`, every `(n + 1)`-point `1`-separated set `B ⊂ ℝ²`
with `Metric.diam B ≤ √(2 n)` contains a subset `S ⊆ B` of size at least `m` on which the second
moment `f x = ∑ z ∈ B, dist x z ^ 2` is injective.

Writing `c` for the centroid of `B`, expanding coordinates gives the parallel-axis identity
`f x = (∑ z ∈ B, dist z c ^ 2) + #B * dist x c ^ 2`. In particular:
1. For every `x ∈ B`, `#B * dist x c ^ 2 ≤ ∑ z ∈ B, dist x z ^ 2 ≤ #B * diam(B)²`, so
   `dist x c ≤ √(2 n)`.
2. Two points `x, y ∈ B` have the same second moment iff they lie on the same circle centered at
   `c`. Covering any circle of radius `R ≥ 0` by four `90°` arcs (where one coordinate dominates the
   other in magnitude), `1`-separation forces consecutive points on each arc to have dominant-axis
   spacing at least `2 / 3` (since `(2 / 3)² < 1 / 2`), so each arc holds at most `3 R + 1` points
   and each fiber of `f` on `B` has size at most `12 √(2 n) + 4`.

Summing fiber cardinalities over `B.image f` gives `n + 1 ≤ #(B.image f) * (12 √(2 n) + 4)`, which
forces `m ≤ #(B.image f)` for `n ≥ (18 m + 5)² + 1`. Picking one preimage per value in `B.image f`
yields the desired subset `S ⊆ B`.
-/

open EuclideanGeometry Filter Erdos103
open scoped Classical Finset

private lemma dist_sq_coords (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma one_le_edist_iff (x y : ℝ²) : (1 : ENNReal) ≤ edist x y ↔ 1 ≤ dist x y := by
  rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

private lemma card_separated_interval {F : Finset ℝ²} (coord : ℝ² → ℝ) {R d : ℝ}
    (hd : 0 < d) (hR : 0 ≤ R)
    (hbound : ∀ p ∈ F, -R ≤ coord p ∧ coord p ≤ R)
    (hsep : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → d ≤ |coord p - coord q|) :
    ((#F : ℝ) - 1) * d ≤ 2 * R := by
  by_cases h0 : #F = 0
  · rw [h0]
    simp
    linarith
  have hFpos : 0 < #F := by omega
  have hinj : Set.InjOn coord (F : Set ℝ²) := by
    intro p hp q hq hEq
    by_contra hpq
    have h1 := hsep p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hpq
    rw [hEq, sub_self, abs_zero] at h1
    linarith
  let X : Finset ℝ := F.image coord
  have hXcard : #X = #F := Finset.card_image_iff.mpr hinj
  let k : ℕ := #X
  have hk : 0 < k := by dsimp only [k]; omega
  let e : Fin k ↪o ℝ := X.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin k, e i ∈ X := fun i => Finset.orderEmbOfFin_mem X rfl i
  have hstep : ∀ (i : Fin k) (hi : i.val + 1 < k), e i + d ≤ e ⟨i.val + 1, hi⟩ := by
    intro i hi
    let i' : Fin k := ⟨i.val + 1, hi⟩
    obtain ⟨p, hpF, hpe⟩ := Finset.mem_image.mp (he_mem i)
    obtain ⟨q, hqF, hqe⟩ := Finset.mem_image.mp (he_mem i')
    have hlt : e i < e i' := e.lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
    have hpq : p ≠ q := by
      intro hEq
      rw [hEq] at hpe
      linarith
    have h1 := hsep q hqF p hpF hpq.symm
    rw [hqe, hpe, abs_of_pos (sub_pos.mpr hlt)] at h1
    linarith
  have hind : ∀ j : ℕ, (hj : j < k) → e ⟨0, hk⟩ + (j : ℝ) * d ≤ e ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hst := hstep ⟨j, by omega⟩ hj
      push_cast
      linarith
  have hlast := hind (k - 1) (by omega)
  obtain ⟨p₀, hp₀F, hp₀e⟩ := Finset.mem_image.mp (he_mem ⟨0, hk⟩)
  obtain ⟨p₁, hp₁F, hp₁e⟩ := Finset.mem_image.mp (he_mem ⟨k - 1, by omega⟩)
  have hlo : -R ≤ e ⟨0, hk⟩ := hp₀e ▸ (hbound p₀ hp₀F).1
  have hhi : e ⟨k - 1, by omega⟩ ≤ R := hp₁e ▸ (hbound p₁ hp₁F).2
  have hkcast : ((k - 1 : ℕ) : ℝ) = (#F : ℝ) - 1 := by
    have hkF : k = #F := hXcard
    rw [Nat.cast_sub (by omega : 1 ≤ k), hkF]
    norm_num
  rw [hkcast] at hlast
  linarith

private lemma card_arc_le {G : Finset ℝ²} (coord alt : ℝ² → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hcirc : ∀ p ∈ G, coord p ^ 2 + alt p ^ 2 = R ^ 2)
    (hdom : ∀ p ∈ G, |coord p| ≤ alt p)
    (hsep : ∀ p ∈ G, ∀ q ∈ G, p ≠ q →
      1 ≤ (coord p - coord q) ^ 2 + (alt p - alt q) ^ 2) :
    (#G : ℝ) ≤ 3 * R + 1 := by
  have hbound : ∀ p ∈ G, -R ≤ coord p ∧ coord p ≤ R := by
    intro p hp
    have hsq := hcirc p hp
    have hle : coord p ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (alt p)]
    constructor <;> nlinarith
  have hsep_coord : ∀ p ∈ G, ∀ q ∈ G, p ≠ q → (2 / 3 : ℝ) ≤ |coord p - coord q| := by
    intro p hp q hq hpq
    have hc1 := hcirc p hp
    have hc2 := hcirc q hq
    have hd1 := abs_le.mp (hdom p hp)
    have hd2 := abs_le.mp (hdom q hq)
    have hs := hsep p hp q hq hpq
    have hprod : (alt p - alt q) ^ 2 * (alt p + alt q) ^ 2 =
        (coord p - coord q) ^ 2 * (coord p + coord q) ^ 2 := by
      have hdiff : (alt p - alt q) * (alt p + alt q) =
          -(coord p - coord q) * (coord p + coord q) := by
        linear_combination hc1 - hc2
      calc (alt p - alt q) ^ 2 * (alt p + alt q) ^ 2
          = ((alt p - alt q) * (alt p + alt q)) ^ 2 := by ring
        _ = (-(coord p - coord q) * (coord p + coord q)) ^ 2 := by rw [hdiff]
        _ = (coord p - coord q) ^ 2 * (coord p + coord q) ^ 2 := by ring
    have hsum_le : (coord p + coord q) ^ 2 ≤ (alt p + alt q) ^ 2 := by
      have h1 : -(alt p + alt q) ≤ coord p + coord q := by linarith
      have h2 : coord p + coord q ≤ alt p + alt q := by linarith
      nlinarith
    have halt_pos : 0 < (alt p + alt q) ^ 2 := by
      have hnonneg1 : 0 ≤ alt p := le_trans (abs_nonneg _) (hdom p hp)
      have hnonneg2 : 0 ≤ alt q := le_trans (abs_nonneg _) (hdom q hq)
      by_contra hle
      have hz : alt p + alt q = 0 := by nlinarith
      have hy1 : alt p = 0 := by linarith
      have hy2 : alt q = 0 := by linarith
      have hx1 : coord p = 0 := by linarith
      have hx2 : coord q = 0 := by linarith
      nlinarith
    have hdy_le_dx : (alt p - alt q) ^ 2 ≤ (coord p - coord q) ^ 2 := by
      have hmul : (alt p - alt q) ^ 2 * (alt p + alt q) ^ 2 ≤
          (coord p - coord q) ^ 2 * (alt p + alt q) ^ 2 := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      exact le_of_mul_le_mul_right hmul halt_pos
    have hdx_sq : (2 / 3 : ℝ) ^ 2 ≤ |coord p - coord q| ^ 2 := by
      rw [sq_abs]
      nlinarith
    have habs_nonneg : 0 ≤ |coord p - coord q| := abs_nonneg _
    nlinarith
  have hint := card_separated_interval coord (by norm_num : (0 : ℝ) < 2 / 3) hR hbound hsep_coord
  linarith

private lemma card_circle_separated_le {F : Finset ℝ²} {c : ℝ²} {R : ℝ}
    (hR : 0 ≤ R)
    (hon : ∀ p ∈ F, dist p c = R)
    (hsep : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → 1 ≤ dist p q) :
    (#F : ℝ) ≤ 12 * R + 4 := by
  let F₁ : Finset ℝ² := F.filter fun p => |p 0 - c 0| ≤ p 1 - c 1
  let F₂ : Finset ℝ² := F.filter fun p => |p 0 - c 0| ≤ -(p 1 - c 1)
  let F₃ : Finset ℝ² := F.filter fun p => |p 1 - c 1| ≤ p 0 - c 0
  let F₄ : Finset ℝ² := F.filter fun p => |p 1 - c 1| ≤ -(p 0 - c 0)
  have hcov : F ⊆ F₁ ∪ (F₂ ∪ (F₃ ∪ F₄)) := by
    intro p hp
    simp only [F₁, F₂, F₃, F₄, Finset.mem_union, Finset.mem_filter]
    rcases le_total |p 0 - c 0| |p 1 - c 1| with h | h
    · rcases le_total 0 (p 1 - c 1) with hpos | hneg
      · left
        exact ⟨hp, by rwa [abs_of_nonneg hpos] at h⟩
      · right; left
        exact ⟨hp, by rwa [abs_of_nonpos hneg] at h⟩
    · rcases le_total 0 (p 0 - c 0) with hpos | hneg
      · right; right; left
        exact ⟨hp, by rwa [abs_of_nonneg hpos] at h⟩
      · right; right; right
        exact ⟨hp, by rwa [abs_of_nonpos hneg] at h⟩
  have hcirc_raw : ∀ p ∈ F, (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = R ^ 2 := by
    intro p hp
    rw [← dist_sq_coords, hon p hp]
  have hsep_raw : ∀ p ∈ F, ∀ q ∈ F, p ≠ q →
      1 ≤ ((p 0 - c 0) - (q 0 - c 0)) ^ 2 + ((p 1 - c 1) - (q 1 - c 1)) ^ 2 := by
    intro p hp q hq hpq
    have h1 := hsep p hp q hq hpq
    have hsq : 1 ≤ dist p q ^ 2 := by nlinarith
    rw [dist_sq_coords] at hsq
    calc (1 : ℝ) ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := hsq
      _ = ((p 0 - c 0) - (q 0 - c 0)) ^ 2 + ((p 1 - c 1) - (q 1 - c 1)) ^ 2 := by ring
  have h1 : (#F₁ : ℝ) ≤ 3 * R + 1 := by
    refine card_arc_le (fun p => p 0 - c 0) (fun p => p 1 - c 1) hR ?_ ?_ ?_
    · intro p hp; exact hcirc_raw p (Finset.mem_filter.mp hp).1
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p hp q hq hpq
      exact hsep_raw p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
  have h2 : (#F₂ : ℝ) ≤ 3 * R + 1 := by
    refine card_arc_le (fun p => p 0 - c 0) (fun p => -(p 1 - c 1)) hR ?_ ?_ ?_
    · intro p hp
      linear_combination hcirc_raw p (Finset.mem_filter.mp hp).1
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p hp q hq hpq
      calc (1 : ℝ) ≤ ((p 0 - c 0) - (q 0 - c 0)) ^ 2 + ((p 1 - c 1) - (q 1 - c 1)) ^ 2 :=
            hsep_raw p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
        _ = ((p 0 - c 0) - (q 0 - c 0)) ^ 2 + (-(p 1 - c 1) - -(q 1 - c 1)) ^ 2 := by ring
  have h3 : (#F₃ : ℝ) ≤ 3 * R + 1 := by
    refine card_arc_le (fun p => p 1 - c 1) (fun p => p 0 - c 0) hR ?_ ?_ ?_
    · intro p hp
      linear_combination hcirc_raw p (Finset.mem_filter.mp hp).1
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p hp q hq hpq
      calc (1 : ℝ) ≤ ((p 0 - c 0) - (q 0 - c 0)) ^ 2 + ((p 1 - c 1) - (q 1 - c 1)) ^ 2 :=
            hsep_raw p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
        _ = ((p 1 - c 1) - (q 1 - c 1)) ^ 2 + ((p 0 - c 0) - (q 0 - c 0)) ^ 2 := by ring
  have h4 : (#F₄ : ℝ) ≤ 3 * R + 1 := by
    refine card_arc_le (fun p => p 1 - c 1) (fun p => -(p 0 - c 0)) hR ?_ ?_ ?_
    · intro p hp
      linear_combination hcirc_raw p (Finset.mem_filter.mp hp).1
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p hp q hq hpq
      calc (1 : ℝ) ≤ ((p 0 - c 0) - (q 0 - c 0)) ^ 2 + ((p 1 - c 1) - (q 1 - c 1)) ^ 2 :=
            hsep_raw p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
        _ = ((p 1 - c 1) - (q 1 - c 1)) ^ 2 + (-(p 0 - c 0) - -(q 0 - c 0)) ^ 2 := by ring
  have hcard_le : #F ≤ #F₁ + #F₂ + #F₃ + #F₄ := by
    have hc0 := Finset.card_le_card hcov
    have hc1 := Finset.card_union_le F₁ (F₂ ∪ (F₃ ∪ F₄))
    have hc2 := Finset.card_union_le F₂ (F₃ ∪ F₄)
    have hc3 := Finset.card_union_le F₃ F₄
    omega
  have hcard_r : (#F : ℝ) ≤ (#F₁ : ℝ) + (#F₂ : ℝ) + (#F₃ : ℝ) + (#F₄ : ℝ) := by
    exact_mod_cast hcard_le
  linarith

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R2.H2 := by
  intro m
  rw [Filter.eventually_atTop]
  refine ⟨(18 * m + 5) ^ 2 + 1, fun n hn B hB hBdiam => ?_⟩
  let D : ℝ := Real.sqrt (2 * (n : ℝ))
  have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hBcard : #B = n + 1 := hB.1
  have hBpos : (0 : ℝ) < (#B : ℝ) := by rw [hBcard]; positivity
  let c : ℝ² := !₂[(∑ z ∈ B, z 0) / (#B : ℝ), (∑ z ∈ B, z 1) / (#B : ℝ)]
  have hc0 : ∑ z ∈ B, (z 0 - c 0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change (∑ z ∈ B, z 0) - (#B : ℝ) * ((∑ z ∈ B, z 0) / (#B : ℝ)) = 0
    rw [mul_div_cancel₀ _ hBpos.ne', sub_self]
  have hc1 : ∑ z ∈ B, (z 1 - c 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change (∑ z ∈ B, z 1) - (#B : ℝ) * ((∑ z ∈ B, z 1) / (#B : ℝ)) = 0
    rw [mul_div_cancel₀ _ hBpos.ne', sub_self]
  let f : ℝ² → ℝ := fun x => ∑ z ∈ B, dist x z ^ 2
  have hpar : ∀ x : ℝ², f x = (∑ z ∈ B, dist z c ^ 2) + (#B : ℝ) * dist x c ^ 2 := by
    intro x
    have hterm : ∀ z ∈ B, dist x z ^ 2 =
        (dist z c ^ 2 + dist x c ^ 2) -
          (2 * (x 0 - c 0) * (z 0 - c 0) + 2 * (x 1 - c 1) * (z 1 - c 1)) := by
      intro z _
      rw [dist_sq_coords, dist_sq_coords, dist_sq_coords]
      ring
    dsimp only [f]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      hc0, hc1]
    ring
  have hdist_c : ∀ x ∈ B, dist x c ≤ D := by
    intro x hx
    have hf_le : f x ≤ (#B : ℝ) * D ^ 2 := by
      dsimp only [f]
      calc ∑ z ∈ B, dist x z ^ 2
          ≤ ∑ _z ∈ B, D ^ 2 := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hle1 := Metric.dist_le_diam_of_mem B.finite_toSet.isBounded
              (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hz)
            have hle2 : dist x z ≤ D := le_trans hle1 hBdiam
            have hnn : 0 ≤ dist x z := dist_nonneg
            nlinarith
        _ = (#B : ℝ) * D ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_nn : 0 ≤ ∑ z ∈ B, dist z c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq_le : dist x c ^ 2 ≤ D ^ 2 := by
      have hmul : (#B : ℝ) * dist x c ^ 2 ≤ (#B : ℝ) * D ^ 2 := by
        have := hpar x
        linarith
      exact le_of_mul_le_mul_left hmul hBpos
    have hnn : 0 ≤ dist x c := dist_nonneg
    nlinarith
  have hfiber_le : ∀ v ∈ B.image f, (#({x ∈ B | f x = v}) : ℝ) ≤ 12 * D + 4 := by
    intro v hv
    obtain ⟨x₀, hx₀B, hx₀v⟩ := Finset.mem_image.mp hv
    let R : ℝ := dist x₀ c
    have hR_nn : 0 ≤ R := dist_nonneg
    have hR_le : R ≤ D := hdist_c x₀ hx₀B
    have hcirc_le : (#({x ∈ B | f x = v}) : ℝ) ≤ 12 * R + 4 := by
      refine card_circle_separated_le (c := c) hR_nn ?_ ?_
      · intro p hp
        have ⟨_, hfp⟩ := Finset.mem_filter.mp hp
        have heq1 := hpar p
        have heq2 := hpar x₀
        have hsq : dist p c ^ 2 = R ^ 2 := by
          have : f p = f x₀ := hfp.trans hx₀v.symm
          dsimp only [R]
          exact mul_left_cancel₀ hBpos.ne' (by linarith)
        have hnn : 0 ≤ dist p c := dist_nonneg
        exact le_antisymm (by nlinarith) (by nlinarith)
      · intro p hp q hq hpq
        have hpB := (Finset.mem_filter.mp hp).1
        have hqB := (Finset.mem_filter.mp hq).1
        exact (one_le_edist_iff p q).mp
          (hB.2 (Finset.mem_coe.mpr hpB) (Finset.mem_coe.mpr hqB) hpq)
    linarith
  have hsum_card : (#B : ℝ) ≤ (#(B.image f) : ℝ) * (12 * D + 4) := by
    have hnat : #B = ∑ v ∈ B.image f, #{x ∈ B | f x = v} := Finset.card_eq_sum_card_image f B
    have hreal : (#B : ℝ) = ∑ v ∈ B.image f, (#({x ∈ B | f x = v}) : ℝ) := by
      rw [hnat, Nat.cast_sum]
    rw [hreal]
    calc ∑ v ∈ B.image f, (#({x ∈ B | f x = v}) : ℝ)
        ≤ ∑ _v ∈ B.image f, (12 * D + 4) := Finset.sum_le_sum hfiber_le
      _ = (#(B.image f) : ℝ) * (12 * D + 4) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hm_le_img : m ≤ #(B.image f) := by
    by_cases hm0 : m = 0
    · omega
    by_contra hlt
    have hlt_r : (#(B.image f) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : #(B.image f) ≤ m)
    have hmul_le : (#B : ℝ) ≤ (m : ℝ) * (12 * D + 4) := by
      have hpos : 0 ≤ 12 * D + 4 := by linarith
      exact le_trans hsum_card (mul_le_mul_of_nonneg_right hlt_r hpos)
    have hn_r : ((18 * m + 5 : ℕ) : ℝ) ^ 2 + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hBr : (#B : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hBcard
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hrhs_pos : 0 < (n : ℝ) + 1 - 4 * (m : ℝ) := by
      push_cast at hn_r
      nlinarith
    have hsq_lt : (12 * (m : ℝ) * D) ^ 2 < ((n : ℝ) + 1 - 4 * (m : ℝ)) ^ 2 := by
      have h1 : (12 * (m : ℝ) * D) ^ 2 = 288 * (m : ℝ) ^ 2 * (n : ℝ) := by
        calc (12 * (m : ℝ) * D) ^ 2 = 144 * (m : ℝ) ^ 2 * D ^ 2 := by ring
          _ = 144 * (m : ℝ) ^ 2 * (2 * (n : ℝ)) := by rw [hD_sq]
          _ = 288 * (m : ℝ) ^ 2 * (n : ℝ) := by ring
      rw [h1]
      push_cast at hn_r
      have hgap : 288 * (m : ℝ) ^ 2 + 8 * (m : ℝ) < (n : ℝ) := by nlinarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
      have hprod_pos : 0 < (n : ℝ) * ((n : ℝ) - (288 * (m : ℝ) ^ 2 + 8 * (m : ℝ))) :=
        mul_pos hn_pos (sub_pos.mpr hgap)
      nlinarith [hprod_pos, sq_nonneg (m : ℝ)]
    have hlin : 12 * (m : ℝ) * D < (n : ℝ) + 1 - 4 * (m : ℝ) := by
      have hnn : 0 ≤ 12 * (m : ℝ) * D := by positivity
      nlinarith
    rw [hBr] at hmul_le
    linarith
  let pick : ℝ → ℝ² := fun v =>
    if h : ∃ x ∈ B, f x = v then Classical.choose h else 0
  have hpick_spec : ∀ v ∈ B.image f, pick v ∈ B ∧ f (pick v) = v := by
    intro v hv
    have hex : ∃ x ∈ B, f x = v := Finset.mem_image.mp hv
    dsimp only [pick]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  let S : Finset ℝ² := (B.image f).image pick
  have hSB : S ⊆ B := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick_spec v hv).1
  have hScard : #S = #(B.image f) := by
    dsimp only [S]
    apply Finset.card_image_iff.mpr
    intro v₁ hv₁ v₂ hv₂ hEq
    have h1 := (hpick_spec v₁ (Finset.mem_coe.mp hv₁)).2
    have h2 := (hpick_spec v₂ (Finset.mem_coe.mp hv₂)).2
    rw [← h1, hEq, h2]
  have hSinj : Set.InjOn f (S : Set ℝ²) := by
    intro x hx y hy hEq
    dsimp only [S] at hx hy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨v₁, hv₁, rfl⟩ := hx
    obtain ⟨v₂, hv₂, rfl⟩ := hy
    have hvEq : v₁ = v₂ := by
      rw [← (hpick_spec v₁ hv₁).2, ← (hpick_spec v₂ hv₂).2, hEq]
    rw [hvEq]
  exact ⟨S, hSB, by omega, hSinj⟩
