import FormalConjectures.ErdosProblems.«173»

open Affine
open scoped Congruent EuclideanGeometry

theorem OMA.solution : type_of% @Erdos173.erdos_173.variants.equilateral_exception := by
  obtain ⟨hh, hpos, hsq⟩ : ∃ hh : ℝ, 0 < hh ∧ hh ^ 2 = 3 / 4 :=
    ⟨√3 / 2, by positivity, by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩
  have fg (a b : ℝ) (hp : Even ⌊a / hh⌋ ↔ Even ⌊b / hh⌋) :
      (⌊a / hh⌋ = ⌊b / hh⌋ ∧ (a - b) ^ 2 < 3 / 4) ∨ (⌊a / hh⌋ ≠ ⌊b / hh⌋ ∧ 3 / 4 < (a - b) ^ 2) := by
    have ha1 := Int.floor_le (a / hh); have ha2 := Int.lt_floor_add_one (a / hh)
    have hb1 := Int.floor_le (b / hh); have hb2 := Int.lt_floor_add_one (b / hh)
    have hab : (a - b) ^ 2 = 3 / 4 * (a / hh - b / hh) ^ 2 := by
      rw [show a - b = hh * (a / hh - b / hh) by field_simp [hpos.ne'], mul_pow, hsq]
    by_cases he : ⌊a / hh⌋ = ⌊b / hh⌋
    · refine .inl ⟨he, ?_⟩; rw [he] at ha1 ha2; nlinarith
    · refine .inr ⟨he, ?_⟩; rw [Int.even_iff, Int.even_iff] at hp
      rcases (by omega : ⌊a / hh⌋ + 2 ≤ ⌊b / hh⌋ ∨ ⌊b / hh⌋ + 2 ≤ ⌊a / hh⌋) with hc | hc
      · have : (⌊a / hh⌋ : ℝ) + 2 ≤ ⌊b / hh⌋ := mod_cast hc; nlinarith
      · have : (⌊b / hh⌋ : ℝ) + 2 ≤ ⌊a / hh⌋ := mod_cast hc; nlinarith
  have mid (a b c : ℝ) (hab : Even ⌊a / hh⌋ ↔ Even ⌊b / hh⌋) (hbc : Even ⌊b / hh⌋ ↔ Even ⌊c / hh⌋)
      (hS : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 = 3 / 2) (hm : 0 ≤ (a - b) * (b - c)) : False := by
    have : (a - c) ^ 2 = (a - b) ^ 2 + (b - c) ^ 2 + 2 * ((a - b) * (b - c)) := by ring
    rcases fg a c (hab.trans hbc) with ⟨_, h⟩ | ⟨hne, _⟩
    · nlinarith [sq_nonneg (a - b), sq_nonneg (b - c)]
    · rcases fg a b hab with ⟨he, _⟩ | ⟨_, h⟩
      · rcases fg b c hbc with ⟨he', _⟩ | ⟨_, h⟩
        · exact hne (he.trans he')
        · nlinarith [sq_nonneg (a - b)]
      · nlinarith [sq_nonneg (b - c)]
  have d1 (p q : ℝ²) : dist p q = 1 ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  let col (p : ℝ²) : Fin 2 := if Even ⌊p 1 / hh⌋ then 0 else 1
  let pts : Fin 3 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, hh]]
  have dd : dist (pts 0) (pts 1) = 1 ∧ dist (pts 1) (pts 2) = 1 ∧ dist (pts 0) (pts 2) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> apply (d1 _ _).2 <;> simp [pts] <;> nlinarith [hsq]
  have ind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hc; rw [collinear_iff_of_mem (p₀ := (!₂[0, 0] : ℝ²)) (by simp)] at hc
    obtain ⟨v, hv⟩ := hc
    obtain ⟨r1, hr1⟩ := hv (!₂[1, 0]) (by simp)
    obtain ⟨r2, hr2⟩ := hv (!₂[1 / 2, hh]) (by simp)
    have a0 := congrFun (congrArg (fun p : ℝ² => (p : Fin 2 → ℝ)) hr1) 0
    have a1 := congrFun (congrArg (fun p : ℝ² => (p : Fin 2 → ℝ)) hr1) 1
    have b1 := congrFun (congrArg (fun p : ℝ² => (p : Fin 2 → ℝ)) hr2) 1
    simp at a0 a1 b1
    simp [a1.resolve_left fun h => by simp [h] at a0, hpos.ne'] at b1
  refine ⟨col, ⟨pts, ind⟩, by rw [dd.1, dd.2.1], by rw [dd.2.1, dist_comm, dd.2.2], ?_⟩
  rintro ⟨T', hcong, _, hi⟩
  have ceq {p q : ℝ²} (h : col p = col q) : Even ⌊p 1 / hh⌋ ↔ Even ⌊q 1 / hh⌋ := by
    dsimp [col] at h; split_ifs at h <;> simp_all [-Int.not_even_iff_odd]
  obtain ⟨a, ha⟩ : ∃ a, a = T'.points 0 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = T'.points 1 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = T'.points 2 1 := ⟨_, rfl⟩
  have e1 := (d1 (T'.points 0) (T'.points 1)).1 ((hcong.dist_eq 0 1).trans dd.1)
  have e2 := (d1 (T'.points 1) (T'.points 2)).1 ((hcong.dist_eq 1 2).trans dd.2.1)
  have e3 := (d1 (T'.points 0) (T'.points 2)).1 ((hcong.dist_eq 0 2).trans dd.2.2)
  rw [← ha, ← hb] at e1; rw [← hb, ← hc] at e2; rw [← ha, ← hc] at e3
  have hS : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 = 3 / 2 := by
    have h4 : 2 * ((T'.points 0 0 - T'.points 1 0) * (T'.points 1 0 - T'.points 2 0)) = -1 - 2 * ((a - b) * (b - c)) := by
      rw [show T'.points 0 0 - T'.points 2 0 = (T'.points 0 0 - T'.points 1 0) + (T'.points 1 0 - T'.points 2 0) by ring,
        show a - c = (a - b) + (b - c) by ring] at e3; nlinarith
    have h5 : (2 * ((T'.points 0 0 - T'.points 1 0) * (T'.points 1 0 - T'.points 2 0))) ^ 2 =
        4 * (1 - (a - b) ^ 2) * (1 - (b - c) ^ 2) := by
      linear_combination 4 * (1 - (b - c) ^ 2) * e1 + 4 * (T'.points 0 0 - T'.points 1 0) ^ 2 * e2
    rw [h4] at h5; linear_combination h5 / 2
  have hab : Even ⌊a / hh⌋ ↔ Even ⌊b / hh⌋ := ha ▸ hb ▸ ceq ((hi 0).trans (hi 1).symm)
  have hbc : Even ⌊b / hh⌋ ↔ Even ⌊c / hh⌋ := hb ▸ hc ▸ ceq ((hi 1).trans (hi 2).symm)
  by_cases h1 : 0 ≤ (a - b) * (b - c)
  · exact mid a b c hab hbc hS h1
  by_cases h2 : 0 ≤ (b - a) * (a - c)
  · exact mid b a c hab.symm (hab.trans hbc) (by linear_combination hS) h2
  refine mid a c b (hab.trans hbc) hbc.symm (by linear_combination hS) (le_of_not_gt fun h3 => ?_)
  have : 0 < ((a - b) * (a - c)) * ((a - c) * (b - c)) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h1) (sq_nonneg (a - c))]
