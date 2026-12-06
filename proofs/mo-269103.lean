import OMAStatements.S_mo_269103
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open OMA.S_mo_269103

theorem OMA.solution : type_of% @OMA.S_mo_269103.main := fun n A entries positive => by
  have ti (w z : ℝ) (hz : 0 < z) : 2 * w - z ≤ w ^ 2 / z := (le_div_iff₀ hz).mpr <| by nlinarith [sq_nonneg (z - w)]
  let col (j : Fin n) := ∑ i, A i j
  let total := ∑ j, col j
  have hcols (j : Fin n) : col j ≤ (n : ℝ) := (Finset.sum_le_sum fun i _ => (entries i j).2).trans (by simp)
  have ones (i j : Fin n) : A i j = 1 := by
    by_contra h
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have hcol : col j < (n : ℝ) := (Finset.sum_lt_sum (fun k _ => (entries k j).2) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (entries i j).2 h⟩).trans_eq (by simp)
    have htot : total < (n : ℝ) ^ 2 := (Finset.sum_lt_sum (fun k _ => hcols k) ⟨j, Finset.mem_univ _, hcol⟩).trans_eq (by simp [pow_two, nsmul_eq_mul])
    let q := ((n : ℝ) ^ 2 - total) / (2 * n)
    have hq : 0 < q := div_pos (sub_pos.mpr htot) (by positivity)
    have qeq : (n : ℝ) * q = ((n : ℝ) ^ 2 - total) / 2 := by dsimp [q]; field_simp
    let z (k : Fin n) := q + col k
    have hz (k : Fin n) : 0 < z k := add_pos_of_pos_of_nonneg hq (Finset.sum_nonneg fun l _ => (entries l k).1)
    have sumZ : ∑ k, z k = (n : ℝ) * q + total := by simp [z, total, Finset.sum_add_distrib, nsmul_eq_mul]
    have low : 2 * (n : ℝ) ^ 2 - ∑ k, z k ≤ (n : ℝ) ^ 2 * ∑ k, 1 / z k := by
      simpa [Finset.sum_sub_distrib, nsmul_eq_mul, ← Finset.mul_sum, div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm]
        using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => ti (n : ℝ) (z k) (hz k)
    have force : 1 < ∑ k, 1 / z k := by
      by_contra! hle
      have := mul_le_mul_of_nonneg_left hle (sq_nonneg (n : ℝ))
      rw [sumZ, qeq] at low; linarith
    have htest := positive (fun _ => 1 / q) fun _ => (one_div_pos.mpr hq).le
    have frac (k : Fin n) : (1 / q) / (1 + ∑ l, A l k * (1 / q)) = 1 / z k := by
      rw [← Finset.sum_mul, div_div]; congr 1; change q * (1 + col k * (1 / q)) = q + col k; field_simp
    simp only [factor, frac] at htest; linarith
  have dom : Convex ℝ (Set.Ici (0 : Fin n → ℝ)) := fun x hx y hy a b ha hb _ i =>
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  refine ⟨ones, dom, ?_⟩
  let s (x : Fin n → ℝ) := ∑ i, x i
  have den (x : Fin n → ℝ) (hx : x ∈ Set.Ici 0) : 0 < 1 + s x :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hx i)
  have form (x : Fin n → ℝ) (hx : x ∈ Set.Ici 0) : objective A x = 1 - (1 + s x)⁻¹ := by
    simp only [objective, factor, ones, one_mul, div_eq_mul_inv, ← Finset.sum_mul]
    change s x * (1 - s x * (1 + s x)⁻¹) = 1 - (1 + s x)⁻¹; field_simp [(den x hx).ne']; ring
  intro x hx y hy a b ha hb hab
  rw [form x hx, form y hy, form _ (dom hx hy ha hb hab),
    show 1 + s (a • x + b • y) = a * (1 + s x) + b * (1 + s y) by
      simp only [s, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith]
  let u := 1 + s x; let v := 1 + s y; let w := a * u + b * v
  have hw : 0 < w := by
    rcases lt_or_eq_of_le ha with ha' | _
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (den x hx)) (mul_nonneg hb (den y hy).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (den x hx).le) (mul_pos (by linarith) (den y hy))
  have hmix : w ≤ w ^ 2 * (a / u + b / v) := by
    calc w = a * (2 * w - u) + b * (2 * w - v) := by rw [show a * (2 * w - u) + b * (2 * w - v) = 2 * w * (a + b) - w by dsimp [w]; ring, hab]; ring
      _ ≤ a * (w ^ 2 / u) + b * (w ^ 2 / v) := add_le_add (mul_le_mul_of_nonneg_left (ti w u (den x hx)) ha) (mul_le_mul_of_nonneg_left (ti w v (den y hy)) hb)
      _ = _ := by ring
  have hij : w⁻¹ ≤ a * u⁻¹ + b * v⁻¹ := by
    rw [← one_div, div_le_iff₀ hw]; refine le_of_mul_le_mul_left ?_ hw
    simpa [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmix
  simp only [smul_eq_mul]; linarith
