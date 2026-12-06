import OMAStatements.S_mo_489640
import Mathlib

/-!
# Stable sets need not converge under pointwise convergence

Proves `OMA.S_mo_489640.main` by an explicit smooth sequence
`f n (x, y) = (-a n * x, ((n : ℝ) + 1) * x ^ 2 / (1 + ((n : ℝ) + 1) * x ^ 2))`, where
- `a (2 * m) = (2 * m + 1) / (2 * m + 2) ∈ (0, 1)` gives global contraction (`stable = Set.univ`),
- `a (2 * m + 1) = (2 * m + 3) / (2 * m + 2) > 1` repels `x ≠ 0` (`stable = {p | p.1 = 0}`),
- `a n → 1` and the rational bump in `x^2` converges pointwise to `if x = 0 then 0 else 1`.
-/

open Filter Topology
open scoped ContDiff
open OMA.S_mo_489640

namespace OMA.P_mo_489640

private noncomputable def a (n : ℕ) : ℝ :=
  if Even n then ((n : ℝ) + 1) / ((n : ℝ) + 2)
  else ((n : ℝ) + 2) / ((n : ℝ) + 1)

private noncomputable def g (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1) * x ^ 2 / (1 + ((n : ℝ) + 1) * x ^ 2)

private noncomputable def fn (n : ℕ) (p : Plane) : Plane :=
  (-a n * p.1, g n p.1)

private lemma a_pos (n : ℕ) : 0 < a n := by
  unfold a
  split_ifs <;> positivity

private lemma a_even_lt_one (m : ℕ) : a (2 * m) < 1 := by
  unfold a
  rw [if_pos (even_two_mul m)]
  rw [div_lt_one (by positivity)]
  linarith

private lemma one_le_a_odd (m : ℕ) : 1 ≤ a (2 * m + 1) := by
  unfold a
  rw [if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m))]
  rw [one_le_div (by positivity)]
  linarith

private lemma tendsto_a : Tendsto a atTop (𝓝 1) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hle : |a n - 1| ≤ 1 / ((n : ℝ) + 1) := by
    unfold a
    split_ifs with he
    · have hsub : ((n : ℝ) + 1) / ((n : ℝ) + 2) - 1 = -(1 / ((n : ℝ) + 2)) := by
        field_simp
        ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · have hsub : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      rw [hsub, abs_of_pos (by positivity)]
  have hNle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  exact lt_of_le_of_lt (hle.trans hNle) hN

private lemma tendsto_g (x : ℝ) : Tendsto (fun n => g n x) atTop (𝓝 (if x = 0 then 0 else 1)) := by
  by_cases hx : x = 0
  · subst hx
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, div_one, ↓reduceIte, tendsto_const_nhds]
  · simp only [if_neg hx]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hrewrite : (fun n : ℕ => g n x) =
        fun n : ℕ => 1 - 1 / (1 + ((n : ℝ) + 1) * x ^ 2) := by
      ext n
      unfold g
      have hden : 1 + ((n : ℝ) + 1) * x ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    rw [hrewrite]
    have hmul : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * x ^ 2) atTop atTop :=
      Tendsto.atTop_mul_const hx2 (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hden : Tendsto (fun n : ℕ => 1 + ((n : ℝ) + 1) * x ^ 2) atTop atTop :=
      tendsto_const_nhds.add_atTop hmul
    have hinv : Tendsto (fun n : ℕ => 1 / (1 + ((n : ℝ) + 1) * x ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa using tendsto_const_nhds.sub hinv

private lemma contDiff_fn (n : ℕ) : ContDiff ℝ ∞ (fn n) := by
  unfold fn g
  refine ContDiff.prodMk (contDiff_const.mul contDiff_fst) ?_
  refine ContDiff.div ?_ ?_ (fun p => by positivity)
  · exact contDiff_const.mul (contDiff_fst.pow 2)
  · exact contDiff_const.add (contDiff_const.mul (contDiff_fst.pow 2))

private lemma fn_iter_fst (n : ℕ) (p : Plane) (k : ℕ) :
    ((fn n)^[k] p).1 = (-a n) ^ k * p.1 := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [fn]
    ring

private lemma fn_iter_snd_succ (n : ℕ) (p : Plane) (k : ℕ) :
    ((fn n)^[k + 1] p).2 = g n (((fn n)^[k] p).1) := by
  rw [Function.iterate_succ_apply']
  rfl

private lemma fn_iter_zero_fst {n : ℕ} {p : Plane} (hp : p.1 = 0) {k : ℕ} (hk : 1 ≤ k) :
    (fn n)^[k] p = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_succ_apply']
  have hfst : ((fn n)^[m] p).1 = 0 := by rw [fn_iter_fst, hp, mul_zero]
  ext <;> simp [fn, g, hfst]

end OMA.P_mo_489640

open OMA.S_mo_489640 OMA.P_mo_489640 in
theorem OMA.solution : type_of% @OMA.S_mo_489640.main := by
  refine ⟨fn, contDiff_fn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    simpa [fn, limitMap] using
      ((tendsto_a.neg).mul_const p.1).prodMk_nhds (tendsto_g p.1)
  · intro hc
    have hu : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))) atTop (𝓝 (0 : Plane)) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rw [show (0 : Plane) = (0, 0) from rfl]
      exact h1.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
    have hcomp := (hc.tendsto.comp hu)
    have h2 : Tendsto (fun k : ℕ => (limitMap ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))).2)
        atTop (𝓝 (limitMap 0).2) :=
      (continuous_snd.tendsto (limitMap 0)).comp hcomp
    have hval : (fun k : ℕ => (limitMap ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))).2) =
        fun _ => (1 : ℝ) := by
      ext k
      simp [limitMap]
      positivity
    rw [hval] at h2
    have h01 : (1 : ℝ) = (limitMap 0).2 := tendsto_nhds_unique tendsto_const_nhds h2
    simp [limitMap] at h01
  · intro p
    rcases p with ⟨x, y⟩
    simp only [limitMap, Prod.ext_iff]
    constructor
    · rintro ⟨hx, hy⟩
      have hx0 : x = 0 := by linarith
      subst hx0
      simp at hy
      exact ⟨rfl, hy.symm⟩
    · rintro ⟨hx, hy⟩
      subst hx hy
      simp
  · intro n p
    rcases p with ⟨x, y⟩
    simp only [fn, g, Prod.ext_iff]
    constructor
    · rintro ⟨hx, hy⟩
      have hap : 0 < 1 + a n := by linarith [a_pos n]
      have hx0 : x = 0 := by
        have hmul : (1 + a n) * x = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hap.ne'
      subst hx0
      simp at hy
      exact ⟨rfl, hy.symm⟩
    · rintro ⟨hx, hy⟩
      subst hx hy
      simp
  · intro n
    ext p
    simp only [Set.mem_univ, iff_true, stable, Set.mem_ofPred_eq]
    have hnorm : ‖-a (2 * n)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (a_pos (2 * n))]
      exact a_even_lt_one n
    have hfst : Tendsto (fun k : ℕ => ((fn (2 * n))^[k] p).1) atTop (𝓝 0) := by
      simp_rw [fn_iter_fst]
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).mul_const p.1
    have hg_cont : Continuous (g (2 * n)) := by
      unfold g
      refine Continuous.div (continuous_const.mul (continuous_pow 2))
        (continuous_const.add (continuous_const.mul (continuous_pow 2))) (fun x => by positivity)
    have hsnd_shift : Tendsto (fun k : ℕ => ((fn (2 * n))^[k + 1] p).2) atTop (𝓝 0) := by
      simp_rw [fn_iter_snd_succ]
      rw [show (0 : ℝ) = g (2 * n) 0 from by simp [g]]
      exact (hg_cont.tendsto 0).comp hfst
    have hsnd : Tendsto (fun k : ℕ => ((fn (2 * n))^[k] p).2) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp hsnd_shift
    rw [show (0 : Plane) = (0, 0) from rfl]
    exact hfst.prodMk_nhds hsnd
  · intro n
    ext p
    simp only [stable, Set.mem_ofPred_eq]
    constructor
    · intro hp
      by_contra hx
      have hfst : Tendsto (fun k : ℕ => |((fn (2 * n + 1))^[k] p).1|) atTop (𝓝 0) := by
        simpa using ((continuous_fst.tendsto (0 : Plane)).comp hp).abs
      have hlb : ∀ k : ℕ, |p.1| ≤ |((fn (2 * n + 1))^[k] p).1| := by
        intro k
        rw [fn_iter_fst, abs_mul, abs_pow, abs_neg, abs_of_pos (a_pos (2 * n + 1))]
        have hpow : 1 ≤ a (2 * n + 1) ^ k := one_le_pow₀ (one_le_a_odd n)
        nlinarith [abs_pos.mpr hx]
      have hge : |p.1| ≤ 0 := ge_of_tendsto hfst (Eventually.of_forall hlb)
      linarith [abs_pos.mpr hx]
    · intro hp
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk => ?_
      exact fn_iter_zero_fst hp hk
