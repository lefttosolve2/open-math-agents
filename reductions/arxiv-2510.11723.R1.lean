import OMAStatements.S_arxiv_2510_11723
import Mathlib

/-!
# Exponential moments for rational-base orbits

Source: https://arxiv.org/abs/2510.11723
Credit: @tyagishubham177
The collision statistic and affine iterate idea come from desk note 499085.
The argument here allows exponential losses with arbitrarily small exponent.
-/

namespace OMA.R_arxiv_2510_11723_R1

open OMA.S_arxiv_2510_11723 Filter Finset
open scoped Topology

/-- The disjoint blocks of a uniform seed have the product moment formula. -/
def H1 : Prop :=
  ∀ p q : ℕ, 0 < q → p.Coprime q → ∀ k m : ℕ, ∀ f : ℕ → ℝ,
    ∃ Z : ℕ → ℝ,
      (∀ y : ℕ, Z (y % ((q ^ k) ^ m)) =
        ∑ i ∈ range m, f (((ceilStep p q)^[k * i] y) % (q ^ k))) ∧
      ∀ t : ℝ, (∑ r ∈ range ((q ^ k) ^ m), Real.exp (t * Z r)) =
        (∑ r ∈ range (q ^ k), Real.exp (t * f r)) ^ m

/-- A single orbit needs some block length m for each small positive rate.
The normalized collision count may be as large as exp(rate * m). -/
def H2 : Prop :=
  ∀ p q x : ℕ, 0 < q → q < p → p.Coprime q → 0 < x →
  ∀ k : ℕ, ∀ rate : ℝ, 0 < rate →
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ N : ℕ in atTop,
      let D := (q ^ k) ^ m
      (D : ℝ) * (∑ r ∈ range D,
        (((range N).filter (fun j => ((ceilStep p q)^[j] x) % D = r)).card : ℝ) ^ 2) ≤
        (N : ℝ) ^ 2 * Real.exp ((m : ℝ) * rate)

lemma moment_one (Q : ℕ) (f : ℕ → ℝ) (hf : ∀ r, |f r| ≤ 1)
    (hz : ∑ r ∈ range Q, f r = 0) (s : ℝ) (hs : |s| ≤ 1) :
    (∑ r ∈ range Q, Real.exp (s * f r)) ≤ Q * Real.exp (s ^ 2) := by
  calc
    _ ≤ ∑ r ∈ range Q, (Real.exp (s ^ 2) + s * f r) := by
      refine sum_le_sum ?_
      intro r _
      have h : |s * f r| ≤ |s| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg s) (hf r)
      have h' := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h.trans hs))).2
      have he : (s * f r) ^ 2 ≤ s ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      linarith only [h', he, Real.add_one_le_exp (s ^ 2)]
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero, sum_const,
                    card_range, nsmul_eq_mul]

lemma transfer (D N : ℕ) (hD : 0 < D) (u : ℕ → ℕ)
    (hu : ∀ j ∈ range N, u j ∈ range D) (Z : ℕ → ℝ) (s A : ℝ)
    (hc : (D : ℝ) * (∑ r ∈ range D,
      (((range N).filter (fun j => u j = r)).card : ℝ) ^ 2) ≤ (N : ℝ) ^ 2 * Real.exp A)
    (he : (∑ r ∈ range D, Real.exp (2 * s * Z r)) ≤ D * Real.exp A) :
    s * (∑ j ∈ range N, Z (u j)) ≤ N * A := by
  let v := fun r => (((range N).filter (fun j => u j = r)).card : ℝ)
  let w := fun r => Real.exp (s * Z r)
  have hw : (∑ r ∈ range D, w r ^ 2) ≤ D * Real.exp A := by
    refine le_trans (le_of_eq ?_) he
    refine sum_congr rfl ?_
    intro r _
    dsimp only [w]
    rw [sq, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have eq : (∑ r ∈ range D, v r * w r) = ∑ j ∈ range N, w (u j) := by
    simpa only [v, sum_const, nsmul_eq_mul] using sum_fiberwise_of_maps_to' hu w
  have hb : (∑ j ∈ range N, w (u j)) ^ 2 ≤ ((N : ℝ) * Real.exp A) ^ 2 := by
    rw [← eq]
    refine (sum_mul_sq_le_sq_mul_sq (range D) v w).trans ?_
    apply le_of_mul_le_mul_of_pos_left _ (Nat.cast_pos.mpr hD : (0 : ℝ) < D)
    rw [← mul_assoc]
    calc
      _ ≤ ((N : ℝ) ^ 2 * Real.exp A) * (D * Real.exp A) :=
        mul_le_mul hc hw (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hb' : (∑ j ∈ range N, w (u j)) ≤ (N : ℝ) * Real.exp A := by
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hb
  have ha : (∑ j ∈ range N, (s * Z (u j) - A + 1)) ≤
      ∑ j ∈ range N, w (u j) / Real.exp A := by
    refine sum_le_sum ?_
    intro j _
    simpa only [Real.exp_sub, w] using Real.add_one_le_exp (s * Z (u j) - A)
  rw [← Finset.sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at ha
  linarith only [ha.trans ((div_le_iff₀ (Real.exp_pos A)).mpr hb')]

lemma shift_err (z : ℕ → ℝ) (hz : ∀ j, |z j| ≤ 1) (N d : ℕ) :
    |(∑ j ∈ range N, z (d + j)) - ∑ j ∈ range N, z j| ≤ 2 * (d : ℝ) := by
  have bound (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) :
      |∑ j ∈ range d, w j| ≤ (d : ℝ) := by
    calc
      _ ≤ ∑ j ∈ range d, |w j| := abs_sum_le_sum_abs w _
      _ ≤ ∑ _j ∈ range d, (1 : ℝ) := sum_le_sum fun j _ => hw j
      _ = _ := by simp
  have h := sum_range_add z d N
  rw [Nat.add_comm d N, sum_range_add z N d] at h
  have eq : (∑ j ∈ range N, z (d + j)) - ∑ j ∈ range N, z j =
      (∑ j ∈ range d, z (N + j)) - ∑ j ∈ range d, z j := by
    linarith only [h]
  rw [eq, two_mul]
  exact (abs_sub _ _).trans
    (add_le_add (bound (fun j => z (N + j)) (fun j => hz (N + j))) (bound z hz))

lemma window_err (z : ℕ → ℝ) (hz : ∀ j, |z j| ≤ 1) (N k m : ℕ) :
    |(∑ j ∈ range N, ∑ i ∈ range m, z (k * i + j)) -
      (m : ℝ) * (∑ j ∈ range N, z j)| ≤ m * (2 * ((k * m : ℕ) : ℝ)) := by
  rw [sum_comm]
  let B := fun i => (∑ j ∈ range N, z (k * i + j)) - ∑ j ∈ range N, z j
  have hb : |∑ i ∈ range m, B i| ≤ (m : ℝ) * (2 * ((k * m : ℕ) : ℝ)) := by
    calc
      _ ≤ ∑ i ∈ range m, |B i| := abs_sum_le_sum_abs B _
      _ ≤ ∑ _i ∈ range m, 2 * ((k * m : ℕ) : ℝ) := by
        refine sum_le_sum fun i hi => (shift_err z hz N (k * i)).trans ?_
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
          (Nat.mul_le_mul_left k (mem_range.mp hi).le)) (by norm_num)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  simpa only [B, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] using hb

lemma finish_estimate (S Y e t d m N : ℝ)
    (ht : 0 < t) (hte : t ≤ e / 8) (hm : 0 < m) (hn : 0 < N)
    (hd : d < e / 2 * N)
    (hshift : |Y - m * S| ≤ m * d)
    (hu : t * Y ≤ N * (m * (2 * t) ^ 2))
    (hl : -t * Y ≤ N * (m * (2 * t) ^ 2)) : |S| < e * N := by
  have hyp : |Y| ≤ m * (4 * t * N) := by
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_of_pos_left _ ht
      linarith only [hl]
    · apply le_of_mul_le_mul_of_pos_left _ ht
      linarith only [hu]
  apply lt_of_mul_lt_mul_left _ hm.le
  calc
    m * |S| = |Y - (Y - m * S)| := by rw [sub_sub_cancel, abs_mul, abs_of_pos hm]
    _ ≤ |Y| + |Y - m * S| := abs_sub _ _
    _ ≤ m * (4 * t * N) + m * d := add_le_add hyp hshift
    _ < m * (e * N) := by
      rw [← mul_add]
      apply mul_lt_mul_of_pos_left _ hm
      linarith only [hd, mul_le_mul_of_nonneg_right hte hn.le]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2510_11723.main := by
  intro moments collisions p q x hq hp hc hx k r
  let Q := q ^ k
  have hQ : 0 < Q := pow_pos hq _
  have hR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hcst : 1 / (Q : ℝ) ≤ 1 := (div_le_one hR).mpr (by exact_mod_cast (show 1 ≤ Q from hQ))
  let f := fun a : ℕ => (if a = r.val then (1 : ℝ) else 0) - 1 / (Q : ℝ)
  have hf : ∀ a, |f a| ≤ 1 := by
    intro a
    have hh : 0 ≤ 1 / (Q : ℝ) := by positivity
    unfold f
    split <;> rw [abs_le] <;> constructor <;> linarith only [hcst, hh]
  have hz : ∑ a ∈ range Q, f a = 0 := by
    have hr : r.val ∈ range Q := mem_range.mpr r.isLt
    simp only [f, sum_sub_distrib, sum_ite_eq', if_pos hr, sum_const, card_range,
      nsmul_eq_mul]
    field_simp <;> ring
  let y := fun j : ℕ => (ceilStep p q)^[j] x
  let z := fun j => f (y j % Q)
  have hz' : ∀ j, |z j| ≤ 1 := fun j => hf _
  refine Metric.tendsto_nhds.mpr ?_
  intro e he
  let t := min (e / 8) (1 / 2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht₁ : t ≤ e / 8 := min_le_left _ _
  have ht₂ : t ≤ 1 / 2 := min_le_right _ _
  obtain ⟨m, hm, hcoll⟩ := collisions p q x hq hp hc hx k ((2 * t) ^ 2) (by positivity)
  obtain ⟨Z, hZ, hprod⟩ := moments p q hq hc k m f
  let D := Q ^ m
  let d := 2 * ((k * m : ℕ) : ℝ)
  have hD : 0 < D := pow_pos hQ _
  obtain ⟨B, hB⟩ := exists_nat_gt (d / (e / 2))
  filter_upwards [hcoll, eventually_ge_atTop B, eventually_ge_atTop 1] with N hcol hB' hn
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd : d < e / 2 * N := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < e / 2)).mp
      (hB.trans_le (Nat.cast_le.mpr hB'))
  let u := fun j => y j % D
  have hu : ∀ j ∈ range N, u j ∈ range D :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hD)
  let Y := ∑ j ∈ range N, Z (u j)
  have hY : Y = ∑ j ∈ range N, ∑ i ∈ range m, z (k * i + j) := by
    refine sum_congr rfl ?_
    intro j _
    simpa only [z, y, Function.iterate_add_apply] using hZ (y j)
  have bound (s : ℝ) (hs : |2 * s| ≤ 1) (hs' : (2 * s) ^ 2 = (2 * t) ^ 2) :
      s * Y ≤ N * ((m : ℝ) * (2 * t) ^ 2) := by
    refine transfer D N hD u hu Z s ((m : ℝ) * (2 * t) ^ 2) hcol ?_
    change (∑ a ∈ range ((q ^ k) ^ m), Real.exp (2 * s * Z a)) ≤ _
    rw [hprod]
    have hw := moment_one Q f hf hz (2 * s) hs
    rw [hs'] at hw
    refine (pow_le_pow_left₀ (sum_nonneg fun i _ => Real.exp_nonneg _) hw m).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    exact le_of_eq (by simp only [D, Nat.cast_pow])
  have hshift : |Y - (m : ℝ) * (∑ j ∈ range N, z j)| ≤ m * d := by
    rw [hY]
    exact window_err z hz' N k m
  have h := finish_estimate _ Y e t d m N ht ht₁ (Nat.cast_pos.mpr hm) hN hd hshift
    (bound t (abs_le.mpr ⟨by linarith only [ht, ht₂], by linarith only [ht, ht₂]⟩) rfl)
    (bound (-t) (abs_le.mpr ⟨by linarith only [ht, ht₂], by linarith only [ht, ht₂]⟩) (by ring))
  have hv : (∑ j ∈ range N, z j) =
      (visits p q x k N r : ℝ) - N * (1 / (Q : ℝ)) := by
    dsimp only [z, f, y]
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_range,
      nsmul_eq_mul, nsmul_eq_mul, mul_one] <;> rfl
  rw [hv] at h
  rw [Real.dist_eq]
  have hrw : (visits p q x k N r : ℝ) / N - 1 / (Q : ℝ) =
      ((visits p q x k N r : ℝ) - N * (1 / (Q : ℝ))) / N := by
    field_simp <;> ring
  change |(visits p q x k N r : ℝ) / N - 1 / (Q : ℝ)| < e
  rw [hrw, abs_div, abs_of_pos hN]
  exact (div_lt_iff₀ hN).mpr h

end OMA.R_arxiv_2510_11723_R1
