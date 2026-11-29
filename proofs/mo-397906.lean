import OMAStatements.S_mo_397906
import Mathlib

open BoundedContinuousFunction Filter Topology

namespace OMA.P_mo_397906

abbrev X := ℕ →ᵇ ℝ

/-- The coordinate formula of `T`. -/
noncomputable def tf (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m % 3 = 0 then x (3 * (2 * (m / 3)))
  else if m % 3 = 1 then x (3 * (2 * (m / 3) + 1))
  else x (3 * (m / 3) + 1) / ((m / 3 : ℕ) + 1 : ℝ)

lemma tf_bound (x : X) (m : ℕ) : ‖tf x m‖ ≤ ‖x‖ := by
  unfold tf
  split_ifs
  · exact x.norm_coe_le_norm _
  · exact x.norm_coe_le_norm _
  · rw [norm_div]
    have h1 : (1 : ℝ) ≤ ‖((m / 3 : ℕ) + 1 : ℝ)‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith [(Nat.cast_nonneg (m / 3) : (0:ℝ) ≤ _)]
    calc ‖x (3 * (m / 3) + 1)‖ / ‖((m / 3 : ℕ) + 1 : ℝ)‖ ≤ ‖x (3 * (m / 3) + 1)‖ :=
          div_le_self (norm_nonneg _) h1
      _ ≤ ‖x‖ := x.norm_coe_le_norm _

noncomputable def Tfun (x : X) : X :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (tf x) ‖x‖ (tf_bound x)

@[simp] lemma Tfun_apply (x : X) (m : ℕ) : Tfun x m = tf x m := rfl

noncomputable def Tlin : X →ₗ[ℝ] X where
  toFun := Tfun
  map_add' x y := by
    ext m; simp only [Tfun_apply, coe_add, Pi.add_apply, tf]; split_ifs <;> ring
  map_smul' c x := by
    ext m; simp only [Tfun_apply, coe_smul, Pi.smul_apply, smul_eq_mul, tf, RingHom.id_apply]
    split_ifs <;> ring

noncomputable def T : X →L[ℝ] X :=
  Tlin.mkContinuous 1 fun x => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun m => tf_bound x m

@[simp] lemma T_apply (x : X) (m : ℕ) : T x m = tf x m := rfl

/-- Preimage under the X0 part: `u` with `T u = P x`. -/
noncomputable def uf (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m % 3 = 0 then (if (m / 3) % 2 = 0 then x (3 * ((m / 3) / 2)) else x (3 * ((m / 3) / 2) + 1))
  else 0

lemma uf_bound (x : X) (m : ℕ) : ‖uf x m‖ ≤ ‖x‖ := by
  unfold uf
  split_ifs
  · exact x.norm_coe_le_norm _
  · exact x.norm_coe_le_norm _
  · simp

noncomputable def U (x : X) : X :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (uf x) ‖x‖ (uf_bound x)

lemma TU (x : X) : T (T (U x)) = T x := by
  ext m
  simp only [T_apply]
  -- T (U x) agrees with x on residues 0 and 1 mod 3
  have key : ∀ k, k % 3 ≠ 2 → tf (U x) k = x k := by
    intro k hk
    have hU : ∀ j, (U x) j = uf x j := fun j => rfl
    unfold tf
    split_ifs with h0 h1
    · rw [hU]; unfold uf
      have e1 : 3 * (2 * (k / 3)) % 3 = 0 := by omega
      have e2 : 3 * (2 * (k / 3)) / 3 % 2 = 0 := by omega
      rw [if_pos e1, if_pos e2]
      congr 1; omega
    · rw [hU]; unfold uf
      have e1 : 3 * (2 * (k / 3) + 1) % 3 = 0 := by omega
      have e2 : ¬ (3 * (2 * (k / 3) + 1) / 3 % 2 = 0) := by omega
      rw [if_pos e1, if_neg e2]
      congr 1; omega
    · omega
  unfold tf
  split_ifs with h0 h1
  · exact key _ (by omega)
  · exact key _ (by omega)
  · rw [show (T (U x)) (3 * (m / 3) + 1) = tf (U x) (3 * (m / 3) + 1) from rfl, key _ (by omega)]

/-- The target outside the range. -/
noncomputable def yf (m : ℕ) : ℝ := if m % 3 = 2 then 1 / Real.sqrt ((m / 3 : ℕ) + 1) else 0

lemma yf_bound (m : ℕ) : ‖yf m‖ ≤ 1 := by
  unfold yf
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simp
  · simp

noncomputable def ystar : X := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete yf 1 yf_bound

lemma ystar_not_mem : ystar ∉ Set.range T := by
  rintro ⟨x, hx⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (‖x‖ ^ 2)
  have h := congrArg (fun z : X => z (3 * j + 2)) hx
  simp only [T_apply, ystar, tf, yf] at h
  have e0 : ¬ ((3 * j + 2) % 3 = 0) := by omega
  have e1 : ¬ ((3 * j + 2) % 3 = 1) := by omega
  have e2 : (3 * j + 2) % 3 = 2 := by omega
  have e3 : (3 * j + 2) / 3 = j := by omega
  have hc : BoundedContinuousFunction.ofNormedAddCommGroupDiscrete yf 1 yf_bound (3 * j + 2)
      = yf (3 * j + 2) := rfl
  rw [if_neg e0, if_neg e1, hc] at h
  simp only [yf, if_pos e2, e3] at h
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hs : Real.sqrt ((j : ℝ) + 1) ^ 2 = (j : ℝ) + 1 := Real.sq_sqrt hpos.le
  have hsp : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr hpos
  have hxv : x (3 * j + 1) = Real.sqrt ((j : ℝ) + 1) := by
    rw [div_eq_div_iff hpos.ne' hsp.ne'] at h
    nlinarith [hs]
  have hb := x.norm_coe_le_norm (3 * j + 1)
  rw [hxv, Real.norm_eq_abs, abs_of_pos hsp] at hb
  have : (j : ℝ) + 1 ≤ ‖x‖ ^ 2 := by
    rw [← hs]; exact pow_le_pow_left₀ hsp.le hb 2
  linarith

/-- Truncated preimages. -/
noncomputable def xf (N : ℕ) (m : ℕ) : ℝ :=
  if m % 3 = 1 ∧ m / 3 < N then Real.sqrt ((m / 3 : ℕ) + 1) else 0

lemma xf_bound (N : ℕ) (m : ℕ) : ‖xf N m‖ ≤ Real.sqrt (N + 1) := by
  unfold xf
  split_ifs with h
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    have : (m / 3 : ℕ) < N := h.2
    have : ((m / 3 : ℕ) : ℝ) ≤ N := by exact_mod_cast this.le
    linarith
  · simp [Real.sqrt_nonneg]

noncomputable def xN (N : ℕ) : X :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (xf N) _ (xf_bound N)

lemma approx (N : ℕ) : dist (T (xN N)) ystar ≤ 1 / Real.sqrt (N + 1) := by
  rw [dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro m
  simp only [coe_sub, Pi.sub_apply, T_apply]
  have hy : ystar m = yf m := rfl
  have hx : ∀ k, xN N k = xf N k := fun k => rfl
  rw [hy]
  unfold tf
  split_ifs with h0 h1
  · rw [hx]; unfold xf yf
    rw [if_neg (by omega), if_neg (by omega)]; simp
  · rw [hx]; unfold xf yf
    rw [if_neg (by omega), if_neg (by omega)]; simp
  · rw [hx]; unfold xf yf
    have e2 : m % 3 = 2 := by omega
    have e1 : (3 * (m / 3) + 1) % 3 = 1 := by omega
    have e3 : (3 * (m / 3) + 1) / 3 = m / 3 := by omega
    rw [if_pos e2]
    by_cases hlt : m / 3 < N
    · rw [if_pos ⟨e1, by omega⟩, e3]
      have hpos : (0 : ℝ) < ((m / 3 : ℕ) : ℝ) + 1 := by positivity
      have hs : Real.sqrt (((m / 3 : ℕ) : ℝ) + 1) ^ 2 = ((m / 3 : ℕ) : ℝ) + 1 :=
        Real.sq_sqrt hpos.le
      have hsp : 0 < Real.sqrt (((m / 3 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr hpos
      have : Real.sqrt (((m / 3 : ℕ) : ℝ) + 1) / (((m / 3 : ℕ) : ℝ) + 1) -
          1 / Real.sqrt (((m / 3 : ℕ) : ℝ) + 1) = 0 := by
        field_simp; nlinarith [hs]
      rw [this]; simp
    · rw [if_neg (fun h => hlt (by omega))]
      simp only [zero_div, zero_sub, norm_neg]
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      apply Real.sqrt_le_sqrt
      have : N ≤ m / 3 := Nat.le_of_not_lt hlt
      have : (N : ℝ) ≤ ((m / 3 : ℕ) : ℝ) := by exact_mod_cast this
      linarith

lemma ystar_mem_closure : ystar ∈ closure (Set.range T) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨T (xN N), ⟨xN N, rfl⟩, ?_⟩
  rw [dist_comm]
  refine lt_of_le_of_lt (approx N) ?_
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsp : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr hpos
  rw [div_lt_iff₀ hsp]
  have h1 : 1 / ε ^ 2 < (N : ℝ) + 1 := by linarith
  have h2 : 1 < ε ^ 2 * ((N : ℝ) + 1) := by
    rw [div_lt_iff₀ (by positivity)] at h1; linarith
  have hs : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt hpos.le
  have hprod : (ε * Real.sqrt ((N : ℝ) + 1)) ^ 2 = ε ^ 2 * ((N : ℝ) + 1) := by
    rw [mul_pow, hs]
  by_contra hc
  push_neg at hc
  have hnn : 0 ≤ ε * Real.sqrt ((N : ℝ) + 1) := (mul_pos hε hsp).le
  have : (ε * Real.sqrt ((N : ℝ) + 1)) ^ 2 ≤ 1 := by nlinarith
  linarith

end OMA.P_mo_397906

open OMA.P_mo_397906 in

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397906.main) := by
  intro h
  have hrange : Set.range ⇑(T ^ 1) = Set.range ⇑(T ^ (1 + 1)) := by
    rw [show (1 : ℕ) + 1 = 2 from rfl, pow_two, pow_one]
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨U x, TU x⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨T x, rfl⟩
  have hc := h X T 1 le_rfl hrange
  rw [pow_one] at hc
  exact ystar_not_mem (hc.closure_subset ystar_mem_closure)
