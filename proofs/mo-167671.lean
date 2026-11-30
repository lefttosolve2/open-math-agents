import OMAStatements.S_mo_167671
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace FatCoverCounterexample

open OMA.S_mo_167671

/-- Right triangle with vertices `(0, 0)`, `(L, 0)`, and `(0, 1)`. -/
def tri (L : ℝ) : Set (ℝ × ℝ) :=
  { q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + L * q.2 ≤ L }

lemma tri_convex (L : ℝ) : Convex ℝ (tri L) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ a * x.1 + b * y.1
    nlinarith only [ha, hb, hx.1, hy.1]
  · change 0 ≤ a * x.2 + b * y.2
    nlinarith only [ha, hb, hx.2.1, hy.2.1]
  · change (a * x.1 + b * y.1) + L * (a * x.2 + b * y.2) ≤ L
    have h1 : a * (x.1 + L * x.2) ≤ a * L := mul_le_mul_of_nonneg_left hx.2.2 ha
    have h2 : b * (y.1 + L * y.2) ≤ b * L := mul_le_mul_of_nonneg_left hy.2.2 hb
    have heq : (a * x.1 + b * y.1) + L * (a * x.2 + b * y.2) =
        a * (x.1 + L * x.2) + b * (y.1 + L * y.2) := by ring
    have heq2 : a * L + b * L = L := by rw [← add_mul, hab, one_mul]
    linarith

/-- Any two points in a square of side length `s` have squared Euclidean distance at most `2 * s^2`. -/
lemma rotSquare_dist_sq_le {p u q₁ q₂ : ℝ × ℝ} {s : ℝ}
    (hs : u.1 ^ 2 + u.2 ^ 2 = s ^ 2) (h₁ : q₁ ∈ RotSquare p u) (h₂ : q₂ ∈ RotSquare p u) :
    (q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2 ≤ 2 * s ^ 2 := by
  rcases h₁ with ⟨a₁, b₁, ha₁0, ha₁1, hb₁0, hb₁1, rfl⟩
  rcases h₂ with ⟨a₂, b₂, ha₂0, ha₂1, hb₂0, hb₂1, rfl⟩
  have hident :
      ((p.1 + a₁ * u.1 - b₁ * u.2) - (p.1 + a₂ * u.1 - b₂ * u.2)) ^ 2 +
      ((p.2 + a₁ * u.2 + b₁ * u.1) - (p.2 + a₂ * u.2 + b₂ * u.1)) ^ 2 =
      ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) * (u.1 ^ 2 + u.2 ^ 2) := by ring
  rw [hident, hs]
  have ha : (a₁ - a₂) ^ 2 ≤ 1 := by nlinarith only [ha₁0, ha₁1, ha₂0, ha₂1]
  have hb : (b₁ - b₂) ^ 2 ≤ 1 := by nlinarith only [hb₁0, hb₁1, hb₂0, hb₂1]
  nlinarith only [ha, hb, sq_nonneg s]

/-- Every square of side `s` contained in the upper half-plane `{y ≥ 0}` has a point with `y ≥ s`. -/
lemma rotSquare_exists_y_ge {p u : ℝ × ℝ} {s : ℝ}
    (hs : u.1 ^ 2 + u.2 ^ 2 = s ^ 2)
    (hnonneg : ∀ q ∈ RotSquare p u, 0 ≤ q.2) :
    ∃ q ∈ RotSquare p u, s ≤ q.2 := by
  let aMax : ℝ := if 0 ≤ u.2 then 1 else 0
  let bMax : ℝ := if 0 ≤ u.1 then 1 else 0
  let aMin : ℝ := if 0 ≤ u.2 then 0 else 1
  let bMin : ℝ := if 0 ≤ u.1 then 0 else 1
  have hqMax_mem : (p.1 + aMax * u.1 - bMax * u.2, p.2 + aMax * u.2 + bMax * u.1) ∈
      RotSquare p u := by
    refine ⟨aMax, bMax, ?_, ?_, ?_, ?_, rfl⟩ <;> dsimp [aMax, bMax] <;> split_ifs <;> norm_num
  have hqMin_mem : (p.1 + aMin * u.1 - bMin * u.2, p.2 + aMin * u.2 + bMin * u.1) ∈
      RotSquare p u := by
    refine ⟨aMin, bMin, ?_, ?_, ?_, ?_, rfl⟩ <;> dsimp [aMin, bMin] <;> split_ifs <;> norm_num
  have hmin0 : 0 ≤ p.2 + aMin * u.2 + bMin * u.1 := hnonneg _ hqMin_mem
  have hdiff : (p.2 + aMax * u.2 + bMax * u.1) - (p.2 + aMin * u.2 + bMin * u.1) =
      |u.2| + |u.1| := by
    dsimp [aMax, bMax, aMin, bMin]
    by_cases h1 : 0 ≤ u.1 <;> by_cases h2 : 0 ≤ u.2
    · simp [h1, h2, abs_of_nonneg]; ring
    · simp only [h1, h2, ↓reduceIte, abs_of_nonneg h1, abs_of_neg (not_le.mp h2)]
      ring
    · simp only [h1, h2, ↓reduceIte, abs_of_nonneg h2, abs_of_neg (not_le.mp h1)]
      ring
    · simp only [h1, h2, ↓reduceIte, abs_of_neg (not_le.mp h1), abs_of_neg (not_le.mp h2)]
      ring
  have hsq : s ^ 2 ≤ (|u.2| + |u.1|) ^ 2 := by
    have : (|u.2| + |u.1|) ^ 2 = u.2 ^ 2 + u.1 ^ 2 + 2 * |u.2| * |u.1| := by
      rw [add_sq, sq_abs, sq_abs]
      ring
    nlinarith only [this, hs, abs_nonneg u.1, abs_nonneg u.2]
  have habs_nonneg : 0 ≤ |u.2| + |u.1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hs_le : s ≤ |u.2| + |u.1| := by nlinarith only [hsq, habs_nonneg]
  exact ⟨_, hqMax_mem, by linarith⟩

/-- Any subset of a square has bounded-above inscribed square side lengths. -/
lemma inSide_bddAbove {C : Set (ℝ × ℝ)} (hb : IsSquareBounded C) :
    BddAbove { s : ℝ | 0 ≤ s ∧ ∃ p u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = s ^ 2 ∧ RotSquare p u ⊆ C } := by
  rcases hb with ⟨p₀, u₀, hsub⟩
  refine ⟨2 * (|u₀.1| + |u₀.2|), ?_⟩
  rintro s ⟨hs0, p, u, hu, hsq⟩
  have hp0 : p ∈ RotSquare p u := ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  have hp1 : (p.1 + u.1, p.2 + u.2) ∈ RotSquare p u :=
    ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  have hdist := rotSquare_dist_sq_le (s := Real.sqrt (u₀.1 ^ 2 + u₀.2 ^ 2))
    (Real.sq_sqrt (by positivity)).symm (hsub (hsq hp0)) (hsub (hsq hp1))
  have hdist2 : u.1 ^ 2 + u.2 ^ 2 ≤ 2 * (u₀.1 ^ 2 + u₀.2 ^ 2) := by
    rw [Real.sq_sqrt (by positivity)] at hdist
    have heq : (p.1 - (p.1 + u.1)) ^ 2 + (p.2 - (p.2 + u.2)) ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by ring
    linarith
  have hbound : 2 * (u₀.1 ^ 2 + u₀.2 ^ 2) ≤ (2 * (|u₀.1| + |u₀.2|)) ^ 2 := by
    have hsq0 : (2 * (|u₀.1| + |u₀.2|)) ^ 2 =
        4 * u₀.1 ^ 2 + 4 * u₀.2 ^ 2 + 8 * |u₀.1| * |u₀.2| := by
      have : (|u₀.1| + |u₀.2|) ^ 2 = u₀.1 ^ 2 + u₀.2 ^ 2 + 2 * |u₀.1| * |u₀.2| := by
        rw [add_sq, sq_abs, sq_abs]
        ring
      nlinarith only [this]
    nlinarith only [hsq0, abs_nonneg u₀.1, abs_nonneg u₀.2, sq_nonneg u₀.1, sq_nonneg u₀.2]
  have hnonneg : 0 ≤ 2 * (|u₀.1| + |u₀.2|) := by positivity
  nlinarith only [hu, hdist2, hbound, hs0, hnonneg]

lemma tri_sub_square {L : ℝ} (hL : 1 ≤ L) : tri L ⊆ RotSquare (0, 0) (L, 0) := by
  intro q hq
  refine ⟨q.1 / L, q.2 / L, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg hq.1 (by linarith)
  · rw [div_le_one (by linarith)]
    nlinarith only [hL, hq.2.1, hq.2.2]
  · exact div_nonneg hq.2.1 (by linarith)
  · rw [div_le_one (by linarith)]
    nlinarith only [hL, hq.1, hq.2.2]
  · ext
    · dsimp; rw [zero_add, mul_zero, sub_zero, div_mul_cancel₀ _ (by linarith : L ≠ 0)]
    · dsimp; rw [zero_add, mul_zero, zero_add, div_mul_cancel₀ _ (by linarith : L ≠ 0)]

lemma tri_bounded {L : ℝ} (hL : 1 ≤ L) : IsSquareBounded (tri L) :=
  ⟨(0, 0), (L, 0), tri_sub_square hL⟩

lemma tri_minOutSide_ge {L : ℝ} (hL : 1 ≤ L) : L / 2 ≤ minOutSide (tri L) := by
  unfold minOutSide
  apply le_csInf
  · exact ⟨L, by linarith, (0, 0), (L, 0), by ring, tri_sub_square hL⟩
  · rintro s ⟨hs0, p, u, hu, hsub⟩
    have h0 : (0, 0) ∈ tri L := ⟨le_rfl, le_rfl, by linarith⟩
    have h1 : (L, 0) ∈ tri L := ⟨by linarith, le_rfl, by linarith⟩
    have hd := rotSquare_dist_sq_le hu (hsub h0) (hsub h1)
    nlinarith only [hd, hs0, hL]

lemma tri_maxInSide_pos {L : ℝ} (hL : 1 ≤ L) : 0 < maxInSide (tri L) := by
  unfold maxInSide
  have hle : L / (L + 1) ≤ sSup { s : ℝ | 0 ≤ s ∧ ∃ p u : ℝ × ℝ,
      u.1 ^ 2 + u.2 ^ 2 = s ^ 2 ∧ RotSquare p u ⊆ tri L } := by
    apply le_csSup (inSide_bddAbove (tri_bounded hL))
    refine ⟨div_nonneg (by linarith) (by linarith), (0, 0), (L / (L + 1), 0), by ring, ?_⟩
    rintro q ⟨a, b, ha0, ha1, hb0, hb1, rfl⟩
    have hq_nonneg : 0 ≤ L / (L + 1) := div_nonneg (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · dsimp; nlinarith only [ha0, hq_nonneg]
    · dsimp; nlinarith only [hb0, hq_nonneg]
    · dsimp
      have h1 : a * (L / (L + 1)) ≤ L / (L + 1) := by nlinarith only [ha1, hq_nonneg]
      have h2 : b * (L / (L + 1)) ≤ L / (L + 1) := by nlinarith only [hb1, hq_nonneg]
      have hsum : L / (L + 1) + L * (L / (L + 1)) = L := by
        have : L + 1 ≠ 0 := by linarith
        field_simp
        ring
      nlinarith only [h1, h2, hsum, hL]
  have hpos : 0 < L / (L + 1) := div_pos (by linarith) (by linarith)
  linarith

lemma tri_maxInSide_le_one {L : ℝ} (hL : 1 ≤ L) : maxInSide (tri L) ≤ 1 := by
  unfold maxInSide
  apply csSup_le
  · refine ⟨0, le_rfl, (0, 0), (0, 0), by ring, ?_⟩
    rintro q ⟨a, b, _, _, _, _, rfl⟩
    exact ⟨by simp, by simp, by simp; linarith⟩
  · rintro s ⟨_, p, u, hu, hsub⟩
    obtain ⟨q, hq, hys⟩ := rotSquare_exists_y_ge hu (fun x hx => (hsub hx).2.1)
    have hqt := hsub hq
    nlinarith only [hL, hys, hqt.1, hqt.2.2]

end FatCoverCounterexample

/-- Disproof of MathOverflow 167671: for any `R ≥ 1`, the thin right triangle `T_L` with vertices
`(0, 0)`, `(5R, 0)`, `(0, 1)` cannot be exactly covered by ANY finite collection of `R`-fat shapes,
because whichever piece covers infinitely many points approaching the sharp corner `(5R, 0)` must
contain a square of some positive side `r`, forcing its horizontal span to be at least `(5R - 1) r`
and hence its slimness factor to exceed `R`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167671.main) := by
  rintro ⟨R, hR, hcov⟩
  set L : ℝ := 5 * R
  have hL : 1 ≤ L := by linarith
  have hmin_ge : L / 2 ≤ OMA.S_mo_167671.minOutSide (FatCoverCounterexample.tri L) :=
    FatCoverCounterexample.tri_minOutSide_ge hL
  have hmax_pos : 0 < OMA.S_mo_167671.maxInSide (FatCoverCounterexample.tri L) :=
    FatCoverCounterexample.tri_maxInSide_pos hL
  have hmax_le : OMA.S_mo_167671.maxInSide (FatCoverCounterexample.tri L) ≤ 1 :=
    FatCoverCounterexample.tri_maxInSide_le_one hL
  set k : ℝ :=
    (OMA.S_mo_167671.minOutSide (FatCoverCounterexample.tri L) /
      OMA.S_mo_167671.maxInSide (FatCoverCounterexample.tri L)) / R
  have hk_ge : 1 ≤ k := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < R), one_mul, le_div_iff₀ hmax_pos]
    nlinarith only [hmin_ge, hmax_le, hR]
  have hslim :
      OMA.S_mo_167671.minOutSide (FatCoverCounterexample.tri L) /
        OMA.S_mo_167671.maxInSide (FatCoverCounterexample.tri L) = k * R := by
    dsimp [k]
    exact (div_mul_cancel₀ _ (by linarith : R ≠ 0)).symm
  obtain ⟨F, hF_props, hF_union⟩ :=
    hcov k hk_ge (FatCoverCounterexample.tri L) (FatCoverCounterexample.tri_convex L)
      (FatCoverCounterexample.tri_bounded hL) hmax_pos hslim
  let q : ℕ → ℝ × ℝ := fun n => (L - 1 / ((n : ℝ) + 1), 0)
  have hq_mem : ∀ n : ℕ, q n ∈ FatCoverCounterexample.tri L := by
    intro n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hn1
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 1) := div_pos one_pos (by linarith)
    refine ⟨?_, le_rfl, ?_⟩ <;> dsimp [q] <;> linarith
  have hidx : ∀ n : ℕ, ∃ i : Fin (Nat.ceil k), q n ∈ F i := by
    intro n
    have hmem : q n ∈ ⋃ i, F i := by rw [hF_union]; exact hq_mem n
    exact Set.mem_iUnion.mp hmem
  choose f hf using hidx
  obtain ⟨j, hj_inf_inst⟩ := Finite.exists_infinite_fiber f
  have hj_inf : (f ⁻¹' {j}).Infinite := Set.infinite_coe_iff.mp hj_inf_inst
  have hFj_sub : F j ⊆ FatCoverCounterexample.tri L := by
    rw [← hF_union]
    exact Set.subset_iUnion F j
  have hFj_fat := (hF_props j).2
  have hFj_bdd : OMA.S_mo_167671.IsSquareBounded (F j) := hFj_fat.1
  have hFj_ineq : OMA.S_mo_167671.minOutSide (F j) ≤ R * OMA.S_mo_167671.maxInSide (F j) :=
    hFj_fat.2
  have hOut_nonempty : { s : ℝ | 0 ≤ s ∧ ∃ p u : ℝ × ℝ,
      u.1 ^ 2 + u.2 ^ 2 = s ^ 2 ∧ F j ⊆ OMA.S_mo_167671.RotSquare p u }.Nonempty := by
    rcases hFj_bdd with ⟨p₀, u₀, hsub⟩
    exact ⟨Real.sqrt (u₀.1 ^ 2 + u₀.2 ^ 2), Real.sqrt_nonneg _, p₀, u₀,
      (Real.sq_sqrt (by positivity)).symm, hsub⟩
  have hFj_min_pos : 0 < OMA.S_mo_167671.minOutSide (F j) := by
    obtain ⟨n₁, hn₁⟩ := hj_inf.nonempty
    obtain ⟨n₂, hn₂, hne⟩ := (hj_inf.sdiff (Set.finite_singleton n₁)).nonempty
    have hq₁ : q n₁ ∈ F j := by
      have : f n₁ = j := hn₁
      rw [← this]; exact hf n₁
    have hq₂ : q n₂ ∈ F j := by
      have : f n₂ = j := hn₂
      rw [← this]; exact hf n₂
    have hdx_ne : (q n₁).1 ≠ (q n₂).1 := by
      dsimp [q]
      intro heq
      have hinv : (1 : ℝ) / ((n₁ : ℝ) + 1) = 1 / ((n₂ : ℝ) + 1) := by linarith
      have hp1 : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
      have hp2 : (0 : ℝ) < (n₂ : ℝ) + 1 := by positivity
      have hcast : ((n₁ : ℝ) + 1) = ((n₂ : ℝ) + 1) := by
        field_simp at hinv
        linarith
      have : n₁ = n₂ := by exact_mod_cast (by linarith : (n₁ : ℝ) = (n₂ : ℝ))
      exact hne this.symm
    have hd_pos : 0 < |(q n₁).1 - (q n₂).1| / 2 := by
      have : 0 < |(q n₁).1 - (q n₂).1| := abs_pos.mpr (sub_ne_zero.mpr hdx_ne)
      linarith
    have hle : |(q n₁).1 - (q n₂).1| / 2 ≤ OMA.S_mo_167671.minOutSide (F j) := by
      unfold OMA.S_mo_167671.minOutSide
      apply le_csInf hOut_nonempty
      rintro s ⟨hs0, p, u, hu, hsub⟩
      have hd := FatCoverCounterexample.rotSquare_dist_sq_le hu (hsub hq₁) (hsub hq₂)
      have hsq1 : |(q n₁).1 - (q n₂).1| ^ 2 ≤ 2 * s ^ 2 := by
        rw [sq_abs]
        nlinarith only [hd, sq_nonneg ((q n₁).2 - (q n₂).2)]
      nlinarith only [hsq1, hs0, hd_pos]
    linarith
  have hFj_max_pos : 0 < OMA.S_mo_167671.maxInSide (F j) := by
    nlinarith only [hFj_min_pos, hFj_ineq, hR]
  have hIn_nonempty : { s : ℝ | 0 ≤ s ∧ ∃ p u : ℝ × ℝ,
      u.1 ^ 2 + u.2 ^ 2 = s ^ 2 ∧ OMA.S_mo_167671.RotSquare p u ⊆ F j }.Nonempty := by
    obtain ⟨n₀, hn₀⟩ := hj_inf.nonempty
    have hq₀ : q n₀ ∈ F j := by
      have : f n₀ = j := hn₀
      rw [← this]; exact hf n₀
    refine ⟨0, le_rfl, q n₀, (0, 0), by ring, ?_⟩
    rintro x ⟨a, b, _, _, _, _, rfl⟩
    simpa using hq₀
  obtain ⟨r, ⟨_, pIn, uIn, huIn, hsubIn⟩, hr_gt⟩ :=
    exists_lt_of_lt_csSup hIn_nonempty
      (show (4 / 5 : ℝ) * OMA.S_mo_167671.maxInSide (F j) < OMA.S_mo_167671.maxInSide (F j) by
        linarith)
  have hr_pos : 0 < r := by linarith
  obtain ⟨S, ⟨hS0, pOut, uOut, huOut, hsubOut⟩, hS_lt⟩ :=
    exists_lt_of_csInf_lt hOut_nonempty
      (show OMA.S_mo_167671.minOutSide (F j) < (5 / 4 : ℝ) * OMA.S_mo_167671.minOutSide (F j) by
        linarith)
  have hS_bound : S < (25 / 16 : ℝ) * R * r := by
    have h1 : (5 / 4 : ℝ) * OMA.S_mo_167671.minOutSide (F j) ≤
        (5 / 4 : ℝ) * (R * OMA.S_mo_167671.maxInSide (F j)) := by
      nlinarith only [hFj_ineq]
    have h2 : OMA.S_mo_167671.maxInSide (F j) < (5 / 4 : ℝ) * r := by linarith
    have h3 : R * OMA.S_mo_167671.maxInSide (F j) < R * ((5 / 4 : ℝ) * r) :=
      mul_lt_mul_of_pos_left h2 (by linarith)
    nlinarith only [hS_lt, h1, h3]
  obtain ⟨qTop, hqTop_mem, hqTop_y⟩ :=
    FatCoverCounterexample.rotSquare_exists_y_ge huIn
      (fun x hx => (hFj_sub (hsubIn hx)).2.1)
  have hqTop_tri := hFj_sub (hsubIn hqTop_mem)
  have hqTop_x : qTop.1 ≤ L - L * r := by nlinarith only [hqTop_tri.2.2, hqTop_y, hL]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  have hnotfin : ¬ (f ⁻¹' {j} ⊆ (Finset.range (N + 1) : Set ℕ)) := by
    intro hsub
    exact hj_inf ((Finset.finite_toSet (Finset.range (N + 1))).subset hsub)
  obtain ⟨n, hn_mem, hn_not⟩ := Set.not_subset.mp hnotfin
  have hn_ge : N + 1 ≤ n := by
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hn_not
    exact hn_not
  have hqn_mem : q n ∈ F j := by
    have : f n = j := hn_mem
    rw [← this]
    exact hf n
  have hinv_lt : 1 / ((n : ℝ) + 1) < r := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / r < (N : ℝ) := hN
    have h2 : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have h3 : 1 < (N : ℝ) * r := (div_lt_iff₀ hr_pos).mp h1
    nlinarith only [h2, h3, hr_pos]
  have hdist := FatCoverCounterexample.rotSquare_dist_sq_le huOut
    (hsubOut hqn_mem) (hsubOut (hsubIn hqTop_mem))
  have hdx : (L - 1) * r ≤ (q n).1 - qTop.1 := by
    dsimp [q]
    nlinarith only [hqTop_x, hinv_lt]
  have h4R : 4 * R * r ≤ (L - 1) * r := by nlinarith only [hR, hr_pos]
  have h4R_le : 4 * R * r ≤ (q n).1 - qTop.1 := le_trans h4R hdx
  have h4R_nonneg : 0 ≤ 4 * R * r := by nlinarith only [hR, hr_pos]
  have hsq_low : (4 * R * r) ^ 2 ≤ 2 * S ^ 2 := by
    have hsq1 : (4 * R * r) ^ 2 ≤ ((q n).1 - qTop.1) ^ 2 := by
      nlinarith only [h4R_le, h4R_nonneg]
    nlinarith only [hsq1, hdist, sq_nonneg ((q n).2 - qTop.2)]
  have hsq_high : 2 * S ^ 2 < 2 * ((25 / 16 : ℝ) * R * r) ^ 2 := by
    nlinarith only [hS0, hS_bound]
  have hRr_pos : 0 < R * r := mul_pos (by linarith) hr_pos
  have hRr_sq_pos : 0 < (R * r) ^ 2 := sq_pos_of_pos hRr_pos
  have hcontra : 2 * ((25 / 16 : ℝ) * R * r) ^ 2 < (4 * R * r) ^ 2 := by
    have heq1 : (4 * R * r) ^ 2 = 16 * (R * r) ^ 2 := by ring
    have heq2 : 2 * ((25 / 16 : ℝ) * R * r) ^ 2 = (625 / 128 : ℝ) * (R * r) ^ 2 := by ring
    linarith
  linarith
