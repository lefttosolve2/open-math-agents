import OMAStatements.S_mo_414524
import Mathlib

open Filter Topology

namespace OMA.P_mo_414524

/-- The lattice points used by the partial sum at radius `N`. -/
def A (N : ℕ) : Set (Fin 2 → ℤ) :=
  {m : Fin 2 → ℤ | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ (N : ℝ)}

lemma A_finite (N : ℕ) : (A N).Finite := by
  apply (Set.Finite.pi (t := fun _ : Fin 2 => Set.Icc (-(N : ℤ)) N)
    (fun _ => Set.finite_Icc _ _)).subset
  intro m hm
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro i
  have h1 : ((m i : ℝ)) ^ 2 ≤ ∑ j, (m j : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun j => (m j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h2 : ∑ j, (m j : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    have := hm.2
    rw [Real.sqrt_le_left (by positivity)] at this
    exact this
  have h5 : (m i) ^ 2 ≤ (N : ℤ) ^ 2 := by exact_mod_cast h1.trans h2
  have h6 : (0 : ℤ) ≤ N := by positivity
  constructor <;> nlinarith

lemma term (m : Fin 2 → ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (m i : ℝ) * (0 : Fin 2 → ℝ) i : ℝ) : ℂ)) /
      ((Real.sqrt (∑ i, (m i : ℝ) ^ 2) ^ (1 : ℝ) : ℝ) : ℂ)
      = ((1 / Real.sqrt (∑ i, (m i : ℝ) ^ 2) : ℝ) : ℂ) := by
  simp

def vec (k : ℕ) : Fin 2 → ℤ := ![(k : ℤ) + 1, 0]

lemma vec_zero (k : ℕ) : vec k 0 = (k : ℤ) + 1 := rfl

lemma vec_one (k : ℕ) : vec k 1 = 0 := rfl

lemma vec_norm (k : ℕ) : Real.sqrt (∑ i, (vec k i : ℝ) ^ 2) = (k : ℝ) + 1 := by
  rw [Fin.sum_univ_two, vec_zero, vec_one]
  push_cast
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]

lemma lower (N : ℕ) :
    ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) ≤ ‖OMA.S_mo_414524.S 2 0 1 N‖ := by
  have hS : OMA.S_mo_414524.S 2 0 1 N =
      ((∑ m ∈ (A_finite N).toFinset, 1 / Real.sqrt (∑ i, (m i : ℝ) ^ 2) : ℝ) : ℂ) := by
    unfold OMA.S_mo_414524.S
    rw [show {m : Fin 2 → ℤ | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ ((N : ℕ) : ℝ)} = A N from rfl]
    rw [finsum_mem_eq_finite_toFinset_sum _ (A_finite N)]
    push_cast
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp
  rw [hS, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  let e : ℕ ↪ (Fin 2 → ℤ) := ⟨vec, by
    intro a b h
    have := congrFun h 0
    rw [vec_zero, vec_zero] at this
    exact_mod_cast (add_right_cancel this)⟩
  have hsub : (Finset.range N).map e ⊆ (A_finite N).toFinset := by
    intro m hm
    simp only [Finset.mem_map, Finset.mem_range] at hm
    obtain ⟨k, hk, rfl⟩ := hm
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · intro h
      have := congrFun h 0
      change vec k 0 = 0 at this
      rw [vec_zero] at this
      omega
    · change Real.sqrt (∑ i, (vec k i : ℝ) ^ 2) ≤ N
      rw [vec_norm]
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      exact this
  calc ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1))
      = ∑ m ∈ (Finset.range N).map e, 1 / Real.sqrt (∑ i, (m i : ℝ) ^ 2) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        change 1 / ((k : ℝ) + 1) = 1 / Real.sqrt (∑ i, (vec k i : ℝ) ^ 2)
        rw [vec_norm]
    _ ≤ ∑ m ∈ (A_finite N).toFinset, 1 / Real.sqrt (∑ i, (m i : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

end OMA.P_mo_414524

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414524.main) := by
  intro h
  obtain ⟨L, hL⟩ := (h 2 le_rfl 0 1 one_pos).1 (by norm_num)
  have hb := hL.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖))
  have hb' := tendsto_natCast_atTop_atTop.eventually hb
  have hh := Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (‖L‖ + 1)
  obtain ⟨N, h1, h2⟩ := (hb'.and hh).exists
  have := OMA.P_mo_414524.lower N
  linarith
