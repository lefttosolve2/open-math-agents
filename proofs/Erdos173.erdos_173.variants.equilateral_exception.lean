import FormalConjectures.ErdosProblems.«173»

open Affine
open scoped Congruent EuclideanGeometry

namespace OMA

private lemma step (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ⌊a⌋ % 2 = ⌊b⌋ % 2) (h2 : ⌊b⌋ % 2 = ⌊c⌋ % 2)
    (hS : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 = 2) : False := by
  have ha := Int.floor_le a; have ha' := Int.lt_floor_add_one a
  have hb := Int.floor_le b; have hb' := Int.lt_floor_add_one b
  have hc := Int.floor_le c; have hc' := Int.lt_floor_add_one c
  have := Int.floor_mono hab; have := Int.floor_mono hbc
  by_cases e1 : ⌊a⌋ = ⌊b⌋
  · by_cases e2 : ⌊b⌋ = ⌊c⌋
    · rw [e1, e2] at ha; nlinarith
    · have : (⌊b⌋ : ℝ) + 2 ≤ ⌊c⌋ := by exact_mod_cast (by omega : ⌊b⌋ + 2 ≤ ⌊c⌋)
      nlinarith
  · have : (⌊a⌋ : ℝ) + 2 ≤ ⌊b⌋ := by exact_mod_cast (by omega : ⌊a⌋ + 2 ≤ ⌊b⌋)
    nlinarith

private lemma dist_sq_iff (p q : ℝ²) (r : ℝ) (hr : 0 ≤ r) :
    dist p q = r ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_eq_sq (by positivity) hr, Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma vert (p q r : ℝ²) (d : ℝ) (hd : 0 ≤ d) (hd2 : d ^ 2 = 4 / 3)
    (h1 : dist p q = d) (h2 : dist q r = d) (h3 : dist p r = d) :
    (p 1 - q 1) ^ 2 + (q 1 - r 1) ^ 2 + (p 1 - r 1) ^ 2 = 2 := by
  have e1 := (dist_sq_iff p q d hd).1 h1
  have e2 := (dist_sq_iff q r d hd).1 h2
  have e3 := (dist_sq_iff p r d hd).1 h3
  set ax := p 0 - q 0; set bx := q 0 - r 0
  set a := p 1 - q 1; set b := q 1 - r 1
  have hx : p 0 - r 0 = ax + bx := by ring
  have hy : p 1 - r 1 = a + b := by ring
  rw [hx, hy, hd2] at e3; rw [hd2] at e1 e2; rw [hy]
  have h4 : ax * bx = -2 / 3 - a * b := by nlinarith
  have h5 : (ax * bx) ^ 2 = (4 / 3 - a ^ 2) * (4 / 3 - b ^ 2) := by rw [mul_pow]; nlinarith
  rw [h4] at h5
  linear_combination 3 / 2 * h5

end OMA

open OMA in
theorem OMA.solution : type_of% @Erdos173.erdos_173.variants.equilateral_exception := by
  let s : ℝ := (Real.sqrt 3)⁻¹
  have hs : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 / 3 := by norm_num [s]
  let pts : Fin 3 → ℝ² := ![!₂[0, 0], !₂[2 * s, 0], !₂[s, 1]]
  have hdd : dist (pts 0) (pts 1) = 2 * s ∧ dist (pts 1) (pts 2) = 2 * s ∧
      dist (pts 0) (pts 2) = 2 * s := by
    refine ⟨?_, ?_, ?_⟩ <;> apply (dist_sq_iff _ _ _ (by positivity)).2 <;>
      simp [pts] <;> nlinarith
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    rw [collinear_iff_of_mem (p₀ := (!₂[0, 0] : ℝ²)) (by simp)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r1, hr1⟩ := hv (!₂[2 * s, 0]) (by simp)
    obtain ⟨r2, hr2⟩ := hv (!₂[s, 1]) (by simp)
    have a0 := congrArg (· 0) hr1
    have a1 := congrArg (· 1) hr1
    have b1 := congrArg (· 1) hr2
    simp at a0 a1 b1
    rcases a1 with rfl | h <;> simp_all [hs.ne']
  refine ⟨fun p => if ⌊p 1⌋ % 2 = 0 then 0 else 1, ⟨pts, hind⟩, ?_, ?_, ?_⟩
  · rw [hdd.1, hdd.2.1]
  · rw [hdd.2.1, dist_comm, hdd.2.2]
  · rintro ⟨T', hcong, i, hi⟩
    have hp : ∀ j k, ⌊T'.points j 1⌋ % 2 = ⌊T'.points k 1⌋ % 2 := fun j k => by
      have h := (hi j).trans (hi k).symm
      dsimp only at h
      split_ifs at h with h1 h2 <;> omega
    have hS := vert (T'.points 0) (T'.points 1) (T'.points 2) (2 * s) (by positivity)
      (by nlinarith) ((hcong.dist_eq 0 1).trans hdd.1) ((hcong.dist_eq 1 2).trans hdd.2.1)
      ((hcong.dist_eq 0 2).trans hdd.2.2)
    rcases le_total (T'.points 0 1) (T'.points 1 1) with c1 | c1 <;>
      rcases le_total (T'.points 1 1) (T'.points 2 1) with c2 | c2 <;>
      rcases le_total (T'.points 0 1) (T'.points 2 1) with c3 | c3
    all_goals first
      | exact step _ _ _ c1 c2 (hp 0 1) (hp 1 2) (by linear_combination hS)
      | exact step _ _ _ c3 c2 (hp 0 2) (hp 2 1) (by linear_combination hS)
      | exact step _ _ _ c1 c3 (hp 1 0) (hp 0 2) (by linear_combination hS)
      | exact step _ _ _ c2 c3 (hp 1 2) (hp 2 0) (by linear_combination hS)
      | exact step _ _ _ c3 c1 (hp 2 0) (hp 0 1) (by linear_combination hS)
      | exact step _ _ _ c2 c1 (hp 2 1) (hp 1 0) (by linear_combination hS)
