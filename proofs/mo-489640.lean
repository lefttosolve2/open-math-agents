import OMAStatements.S_mo_489640
import Mathlib

open Filter Topology
open scoped ContDiff
open OMA.S_mo_489640

theorem OMA.aux489640_iter (a c : ℝ) (p : ℝ × ℝ) (k : ℕ) :
    (fun q : ℝ × ℝ => (-a * q.1, 1 - Real.exp (-c * q.1 ^ 2)))^[k + 1] p
      = ((-a) ^ (k + 1) * p.1, 1 - Real.exp (-c * ((-a) ^ k * p.1) ^ 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    refine Prod.ext ?_ rfl
    simp only
    ring

theorem OMA.aux489640_lt (a c : ℝ) (ha : |a| < 1) (p : ℝ × ℝ) :
    Tendsto (fun k : ℕ => (fun q : ℝ × ℝ => (-a * q.1, 1 - Real.exp (-c * q.1 ^ 2)))^[k] p)
      atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [OMA.aux489640_iter]
  have hpow : Tendsto (fun k : ℕ => (-a) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_neg])
  have h1 : Tendsto (fun k : ℕ => (-a) ^ (k + 1) * p.1) atTop (𝓝 (0 * p.1)) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hpow).mul_const p.1
  have hc : Continuous (fun x : ℝ => 1 - Real.exp (-c * x ^ 2)) := by fun_prop
  have h2 : Tendsto (fun k : ℕ => 1 - Real.exp (-c * ((-a) ^ k * p.1) ^ 2)) atTop
      (𝓝 (1 - Real.exp (-c * (0 * p.1) ^ 2))) :=
    (hc.tendsto _).comp (hpow.mul_const p.1)
  have h3 := h1.prodMk_nhds h2
  have e : ((0 : ℝ) * p.1, 1 - Real.exp (-c * (0 * p.1) ^ 2)) = (0 : ℝ × ℝ) := by simp
  rw [e] at h3
  exact h3

theorem OMA.aux489640_one (c : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun k : ℕ => (fun q : ℝ × ℝ => (-1 * q.1, 1 - Real.exp (-c * q.1 ^ 2)))^[k] p)
      atTop (𝓝 0) ↔ p.1 = 0 := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [OMA.aux489640_iter]
  constructor
  · intro hT
    have h1 : Tendsto (fun k : ℕ => |(-1 : ℝ) ^ (k + 1) * p.1|) atTop (𝓝 |(0 : ℝ × ℝ).1|) :=
      ((continuous_abs.comp continuous_fst).tendsto _).comp hT
    have h2 : (fun k : ℕ => |(-1 : ℝ) ^ (k + 1) * p.1|) = fun _ => |p.1| := by
      funext k
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [h2] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    simpa using h3.symm
  · intro h0
    rw [h0]
    have e : (fun k : ℕ => ((-1 : ℝ) ^ (k + 1) * 0, 1 - Real.exp (-c * ((-1) ^ k * 0) ^ 2)))
        = fun _ => (0 : ℝ × ℝ) := by
      funext k
      simp
    rw [e]
    exact tendsto_const_nhds

theorem OMA.solution : type_of% @OMA.S_mo_489640.main := by
  refine ⟨fun n q => (-(if Even n then (n : ℝ) / ((n : ℝ) + 1) else 1) * q.1,
    1 - Real.exp (-(n : ℝ) * q.1 ^ 2)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    fun_prop
  · intro p
    simp only [limitMap]
    refine Tendsto.prodMk_nhds ?_ ?_
    · have ha : Tendsto (fun n : ℕ => (if Even n then (n : ℝ) / ((n : ℝ) + 1) else 1))
          atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (tendsto_natCast_div_add_atTop (1 : ℝ)) tendsto_const_nhds ?_ ?_
        · intro n
          simp only
          split_ifs
          · exact le_rfl
          · rw [div_le_one (by positivity)]
            linarith
        · intro n
          simp only
          split_ifs
          · rw [div_le_one (by positivity)]
            linarith
          · exact le_rfl
      have h := (ha.neg).mul_const p.1
      simpa using h
    · split_ifs with h0
      · rw [h0]
        simp
      · have hx : 0 < p.1 ^ 2 := by positivity
        have h1 : Tendsto (fun n : ℕ => -(n : ℝ) * p.1 ^ 2) atTop atBot := by
          have h := tendsto_neg_atTop_atBot.comp
            (tendsto_natCast_atTop_atTop.atTop_mul_const hx)
          refine h.congr fun n => ?_
          simp [neg_mul]
        have h2 := (Real.tendsto_exp_atBot.comp h1).const_sub 1
        simpa using h2
  · intro h
    have hseq : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))) atTop
        (𝓝 (0 : ℝ × ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).prodMk_nhds
        (tendsto_const_nhds (x := (0 : ℝ)))
    have h2 := (continuous_snd.tendsto _).comp (h.tendsto.comp hseq)
    have h3 : (Prod.snd ∘ limitMap ∘ fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ)))
        = fun _ => (1 : ℝ) := by
      funext k
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      simp [limitMap, this]
    rw [h3] at h2
    have h4 := tendsto_nhds_unique h2 tendsto_const_nhds
    simp [limitMap] at h4
  · rintro ⟨x, y⟩
    simp only [limitMap, Prod.mk.injEq, Prod.mk_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x = 0 := by linarith
      rw [if_pos hx] at h2
      exact ⟨hx, h2.symm⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · rintro n ⟨x, y⟩
    simp only [Prod.mk.injEq, Prod.mk_eq_zero]
    have ha : 0 ≤ (if Even n then (n : ℝ) / ((n : ℝ) + 1) else 1) := by
      split_ifs <;> positivity
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x = 0 := by
        have h3 : (1 + (if Even n then (n : ℝ) / ((n : ℝ) + 1) else 1)) * x = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h | h
        · linarith
        · exact h
      subst hx
      refine ⟨rfl, ?_⟩
      rw [← h2]
      simp
    · rintro ⟨rfl, rfl⟩
      simp
  · intro n
    apply Set.eq_univ_of_forall
    intro p
    simp only [stable, Set.mem_ofPred_eq, if_pos (even_two_mul n)]
    refine OMA.aux489640_lt _ _ ?_ p
    rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]
    linarith
  · intro n
    ext p
    simp only [stable, Set.mem_ofPred_eq, if_neg (Nat.not_even_two_mul_add_one n)]
    exact OMA.aux489640_one _ p
