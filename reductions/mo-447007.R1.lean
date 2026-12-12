import OMAStatements.S_mo_447007

namespace OMA.R_mo_447007_R1

open Filter
open scoped BigOperators Topology

/-- At any finite depth, find a pair of finite prefixes with close values,
while the ternary prefix stays a fixed positive distance from each of the
first finitely many rationals. The depth may grow to meet the avoidance
constraints. All tests on a proposed pair use rational arithmetic. -/
def H1 : Prop :=
  ∀ (q : ℕ → ℚ), Function.Surjective q →
    ∃ δ : ℕ → ℚ, (∀ k, 0 < δ k) ∧ ∀ n : ℕ,
      ∃ (m : ℕ) (a b : Fin m → Bool), n ≤ m ∧
        let x := ∑ i : Fin m, (if a i then (2 : ℝ) else 0) / 3 ^ (i.val + 1)
        let y := ∑ i : Fin m, (if b i then (3 : ℝ) else 0) / 4 ^ (i.val + 1)
        |x - y| ≤ 1 / ((n : ℝ) + 1) ∧ ∀ k < n, (δ k : ℝ) ≤ |x - (q k : ℝ)|

/-- A sequence of longer and longer finite two-digit expansions contains a
subsequence whose values converge to an infinite expansion in the same base. -/
def H2 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (m : ℕ → ℕ) (d : (n : ℕ) → Fin (m n) → Bool),
    Tendsto m atTop atTop → ∃ (s : ℕ → ℕ) (a : ℕ → ℕ),
      StrictMono s ∧ (∀ i, a i = 0 ∨ a i = b - 1) ∧
        Tendsto (fun n => ∑ i : Fin (m (s n)),
          (if d (s n) i then (b : ℝ) - 1 else 0) / (b : ℝ) ^ (i.val + 1)) atTop
          (𝓝 (∑' i : ℕ, (a i : ℝ) / (b : ℝ) ^ (i + 1)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_447007.main := by
  intro hprefix hcompact
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  obtain ⟨δ, hδ, hfinite⟩ := hprefix q hq
  choose m a b hm hab using hfinite
  let x (n : ℕ) : ℝ := ∑ i : Fin (m n), (if a n i then (2 : ℝ) else 0) / 3 ^ (i.val + 1)
  let y (n : ℕ) : ℝ := ∑ i : Fin (m n), (if b n i then (3 : ℝ) else 0) / 4 ^ (i.val + 1)
  have hm_top : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  obtain ⟨s, d, hs, hd, hx⟩ := hcompact 3 (by decide) m a hm_top
  obtain ⟨t, e, ht, he, hy⟩ :=
    hcompact 4 (by decide) (m ∘ s) (fun n => b (s n)) (hm_top.comp hs.tendsto_atTop)
  let X := ∑' i : ℕ, (d i : ℝ) / (3 : ℝ) ^ (i + 1)
  let Y := ∑' i : ℕ, (e i : ℝ) / (4 : ℝ) ^ (i + 1)
  have hx' : Tendsto (fun n => x (s (t n))) atTop (𝓝 X) := by
    convert hx.comp ht.tendsto_atTop using 1 <;> norm_num [x, X, Function.comp_def]
  have hy' : Tendsto (fun n => y (s (t n))) atTop (𝓝 Y) := by
    convert hy using 1 <;> norm_num [y, Y, Function.comp_def] <;> rfl
  have hst : Tendsto (fun n => s (t n)) atTop atTop := hs.tendsto_atTop.comp ht.tendsto_atTop
  have hsmall : Tendsto (fun n => 1 / ((s (t n) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hst
  have hzero : |X - Y| ≤ 0 :=
    le_of_tendsto_of_tendsto' (hx'.sub hy').abs hsmall (fun n => (hab (s (t n))).1)
  have hXY : X = Y := sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  refine ⟨X, ?_, ⟨d, ?_, rfl⟩, ⟨e, ?_, hXY⟩⟩
  · rintro ⟨r, hr⟩
    obtain ⟨k, rfl⟩ := hq r
    have hfar : ∀ᶠ n in atTop, (δ k : ℝ) ≤ |x (s (t n)) - (q k : ℝ)| :=
      (hst.eventually (eventually_gt_atTop k)).mono (fun n hn => (hab (s (t n))).2 k hn)
    have hdist : (δ k : ℝ) ≤ |X - (q k : ℝ)| :=
      le_of_tendsto_of_tendsto tendsto_const_nhds (hx'.sub tendsto_const_nhds).abs hfar
    have hpos : (0 : ℝ) < δ k := by exact_mod_cast hδ k
    rw [← hr, sub_self, abs_zero] at hdist
    exact hpos.not_ge hdist
  · simpa using hd
  · simpa using he

end OMA.R_mo_447007_R1
