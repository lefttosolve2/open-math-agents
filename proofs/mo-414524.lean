import OMAStatements.S_mo_414524
import Mathlib

namespace Aux414

open Filter Topology OMA.S_mo_414524

noncomputable def g (m : Fin 2 → ℤ) : ℝ := (Real.sqrt (∑ i, (m i : ℝ) ^ 2))⁻¹

def e (k : ℕ) : Fin 2 → ℤ := ![(k : ℤ) + 1, 0]

lemma hfin (R : ℝ) :
    {m : Fin 2 → ℤ | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ R}.Finite := by
  refine (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-⌈R⌉) ⌈R⌉).finite_toSet.subset ?_
  rintro m ⟨-, hm⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have h1 : |(m i : ℝ)| ≤ R :=
    (Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))).trans hm
  have h2 := abs_le.mp h1
  have h3 := Int.le_ceil R
  constructor
  · have : ((-⌈R⌉ : ℤ) : ℝ) ≤ m i := by push_cast; linarith
    exact_mod_cast this
  · have : (m i : ℝ) ≤ ((⌈R⌉ : ℤ) : ℝ) := by linarith
    exact_mod_cast this

lemma S_eq (R : ℝ) : S 2 0 1 R = ((∑ m ∈ (hfin R).toFinset, g m : ℝ) : ℂ) := by
  unfold S
  rw [finsum_mem_eq_finite_toFinset_sum _ (hfin R), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [g]

lemma sqrt_e (k : ℕ) : Real.sqrt (∑ i, ((e k i : ℤ) : ℝ) ^ 2) = (k : ℝ) + 1 := by
  have : ∑ i, ((e k i : ℤ) : ℝ) ^ 2 = ((k : ℝ) + 1) ^ 2 := by simp [Fin.sum_univ_two, e]
  rw [this, Real.sqrt_sq (by positivity)]

lemma e_inj {a b : ℕ} (hab : e a = e b) : a = b := by
  have := congrFun hab 0
  simp [e] at this
  exact this

end Aux414

open Filter Topology OMA.S_mo_414524 Aux414 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414524.main) := by
  intro h
  obtain ⟨L, hL⟩ := (h 2 le_rfl 0 1 one_pos).1 (by norm_num)
  have h1 : Tendsto (fun N : ℕ => (S 2 0 1 (N : ℝ)).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp (hL.comp tendsto_natCast_atTop_atTop)
  refine not_tendsto_nhds_of_tendsto_atTop ?_ _ h1
  refine tendsto_atTop_mono (fun N => ?_) Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [S_eq, Complex.ofReal_re]
  calc ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1) = ∑ k ∈ Finset.range N, g (e k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [g, sqrt_e, one_div]
    _ = ∑ m ∈ (Finset.range N).image e, g m :=
        (Finset.sum_image (fun a _ b _ hab => e_inj hab)).symm
    _ ≤ ∑ m ∈ (hfin N).toFinset, g m := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by unfold g; positivity)
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        rw [Set.Finite.mem_toFinset]
        refine ⟨?_, ?_⟩
        · intro h0
          have := congrFun h0 0
          simp [e] at this
          omega
        · rw [sqrt_e]
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
