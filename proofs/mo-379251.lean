import OMAStatements.S_mo_379251
import Mathlib

namespace OMA.MO379251

open Finset

/-- Roots of unity filter in one variable. -/
lemma root_sum (N : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N) (m : ℕ) :
    ∑ a : Fin N, ζ ^ ((a : ℕ) * m) = if N ∣ m then (N : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => ζ ^ (a * m)) N]
  have h1 : ∀ a : ℕ, ζ ^ (a * m) = (ζ ^ m) ^ a := fun a => by rw [mul_comm, pow_mul]
  simp only [h1]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).2 h]; simp
  · have hne : ζ ^ m ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd m).1 h')
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one]; simp

/-- Roots of unity filter in `d` variables. -/
lemma filter_sum (d N : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N) (m : Fin d → ℕ) :
    ∑ a : Fin d → Fin N, ∏ k, ζ ^ ((a k : ℕ) * m k) =
      if ∀ k, N ∣ m k then (N : ℂ) ^ d else 0 := by
  rw [← Fintype.prod_sum (fun k (a : Fin N) => ζ ^ ((a : ℕ) * m k))]
  simp only [root_sum N ζ hζ]
  rw [Fintype.prod_ite_zero]
  simp

lemma core (d : ℕ) (ρ : Fin d → ℝ) (f : (Fin d → ℂ) → ℂ) (c : (Fin d → ℕ) → ℂ) (M : ℝ)
    (hsum : ∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) →
      HasSum (fun i : Fin d → ℕ => c i * ∏ k, z k ^ i k) (f z))
    (hM : ∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) → ‖f z‖ ≤ M)
    (i : Fin d → ℕ) (r : Fin d → ℝ) (hr0 : ∀ k, 0 < r k) (hr : ∀ k, r k < ρ k) :
    ‖c i‖ * ∏ k, r k ^ i k ≤ M := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  set R : (Fin d → ℕ) → ℂ := fun j => ∏ k, (r k : ℂ) ^ j k with hR
  have hRn : ∀ j, ‖R j‖ = ∏ k, r k ^ j k := by
    intro j
    simp only [hR, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact Finset.prod_congr rfl fun k _ => by rw [abs_of_pos (hr0 k)]
  have hz0 : ∀ k, ‖((r k : ℝ) : ℂ)‖ < ρ k := by
    intro k
    rw [Complex.norm_real, Real.norm_of_nonneg (hr0 k).le]
    exact hr k
  set F : (Fin d → ℕ) → ℝ := fun j => ‖c j * R j‖ with hF
  have hS : Summable F := (hsum (fun k => (r k : ℂ)) hz0).summable.norm
  set ε := ‖c i‖ * ∏ k, r k ^ i k - M with hε
  have hεpos : 0 < ε := by linarith
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin d → ℕ), ∑' j, F j - ε < ∑ j ∈ s, F j := by
    have h1 := hS.hasSum
    rw [HasSum, SummationFilter.unconditional_filter] at h1
    have h2 := h1.eventually (Ioi_mem_nhds (show ∑' j, F j - ε < ∑' j, F j by linarith))
    obtain ⟨s, hs⟩ := h2.exists
    exact ⟨s, hs⟩
  set N : ℕ := (∑ j ∈ s, ∑ k, j k) + (∑ k, i k) + 1 with hNdef
  have hN0 : N ≠ 0 := by omega
  have hiN : ∀ k, i k < N := by
    intro k
    have : i k ≤ ∑ k, i k :=
      Finset.single_le_sum (f := i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have hsN : ∀ j ∈ s, ∀ k, j k < N := by
    intro j hj k
    have h1 : j k ≤ ∑ k, j k :=
      Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h2 : ∑ k, j k ≤ ∑ j ∈ s, ∑ k, j k :=
      Finset.single_le_sum (f := fun j : Fin d → ℕ => ∑ k, j k) (fun _ _ => Nat.zero_le _) hj
    omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hζdef
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN0
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hN0
  let z : (Fin d → Fin N) → Fin d → ℂ := fun a k => (r k : ℂ) * ζ ^ (a k : ℕ)
  have hz : ∀ a k, ‖z a k‖ < ρ k := by
    intro a k
    simp only [z, norm_mul, norm_pow, hζn, one_pow, mul_one]
    exact hz0 k
  let w : (Fin d → Fin N) → ℂ := fun a => ∏ k, ζ ^ ((a k : ℕ) * ((N - 1) * i k))
  have hw : ∀ a, ‖w a‖ = 1 := by
    intro a
    simp [w, norm_prod, hζn]
  let Q : (Fin d → ℕ) → Prop := fun j => ∀ k, N ∣ j k + (N - 1) * i k
  set g : (Fin d → ℕ) → ℂ := fun j => c j * R j * (if Q j then (N : ℂ) ^ d else 0) with hg
  let T : ℂ := ∑ a : Fin d → Fin N, w a * f (z a)
  have hT : HasSum g T := by
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin d → Fin N)),
        HasSum (fun j => w a * (c j * ∏ k, z a k ^ j k)) (w a * f (z a)) :=
      fun a _ => (hsum (z a) (hz a)).mul_left (w a)
    have h2 := hasSum_sum h1
    convert h2 using 1
    funext j
    simp only [hg]
    rw [← filter_sum d N ζ hζ (fun k => j k + (N - 1) * i k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [w, z, hR, mul_pow, Finset.prod_mul_distrib, ← pow_mul, mul_add, pow_add]
    ring
  have hTn : ‖T‖ ≤ (N : ℝ) ^ d * M := by
    calc ‖T‖ ≤ ∑ a : Fin d → Fin N, ‖w a * f (z a)‖ := norm_sum_le _ _
      _ ≤ ∑ a : Fin d → Fin N, M := Finset.sum_le_sum fun a _ => by
          rw [norm_mul, hw, one_mul]; exact hM _ (hz a)
      _ = (N : ℝ) ^ d * M := by simp [Finset.sum_const, Finset.card_univ]
  have hQi : Q i := by
    intro k
    refine ⟨i k, ?_⟩
    have h1 : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN0)
    calc i k + (N - 1) * i k = (N - 1 + 1) * i k := by ring
      _ = N * i k := by rw [h1]
  have hQs : ∀ j, Q j → j ≠ i → j ∉ s := by
    intro j hQ hne hjs
    apply hne
    funext k
    have h1 : j k + (N - 1) * i k ≡ i k + (N - 1) * i k [MOD N] :=
      ((Nat.modEq_zero_iff_dvd.2 (hQ k)).trans (Nat.modEq_zero_iff_dvd.2 (hQi k)).symm)
    have h2 : j k ≡ i k [MOD N] := Nat.ModEq.add_right_cancel' _ h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 (hsN j hjs k) (hiN k)
  set h' : (Fin d → ℕ) → ℝ := fun j => if j ∈ s then 0 else F j with hh'
  have hh'0 : ∀ j, 0 ≤ h' j := by
    intro j
    simp only [hh']
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have hh'S : Summable h' := Summable.of_nonneg_of_le hh'0 (fun j => by
    simp only [hh']
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl) hS
  have hsplit : ∑' j, F j = ∑ j ∈ s, F j + ∑' j, h' j := by
    have h1 : ∀ j, F j = (if j ∈ s then F j else 0) + h' j := by
      intro j
      simp only [hh']
      split_ifs <;> simp
    have hS1 : Summable (fun j => if j ∈ s then F j else 0) :=
      summable_of_ne_finset_zero (s := s) (fun j hj => by simp [hj])
    calc ∑' j, F j = ∑' j, ((if j ∈ s then F j else 0) + h' j) := tsum_congr h1
      _ = ∑' j, (if j ∈ s then F j else 0) + ∑' j, h' j := hS1.tsum_add hh'S
      _ = _ := by
        rw [tsum_eq_sum (s := s) (fun j hj => by simp [hj])]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by simp [hj]
  have hh'lt : ∑' j, h' j < ε := by linarith
  have hNd : (0 : ℝ) < (N : ℝ) ^ d := by positivity
  have hrest : ∀ j, ‖(if j = i then 0 else g j)‖ ≤ (N : ℝ) ^ d * h' j := by
    intro j
    by_cases hji : j = i
    · simp only [hji, if_true, norm_zero]
      exact mul_nonneg hNd.le (hh'0 i)
    · simp only [hji, if_false, hg]
      by_cases hQ : Q j
      · have hjs := hQs j hQ hji
        simp only [hQ, if_true, hh', hjs, if_false, hF, norm_mul, norm_pow, Complex.norm_natCast]
        exact le_of_eq (by ring)
      · simp only [hQ, if_false, mul_zero, norm_zero]
        exact mul_nonneg hNd.le (hh'0 j)
  have hrestS : Summable (fun j => ‖(if j = i then 0 else g j)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hrest (hh'S.mul_left _)
  have hdecomp : T = g i + ∑' j, (if j = i then 0 else g j) := by
    rw [← hT.tsum_eq]
    exact hT.summable.tsum_eq_add_tsum_ite i
  have hrn : ‖∑' j, (if j = i then 0 else g j)‖ ≤ (N : ℝ) ^ d * ∑' j, h' j := by
    calc ‖∑' j, (if j = i then 0 else g j)‖
        ≤ ∑' j, ‖(if j = i then 0 else g j)‖ := norm_tsum_le_tsum_norm hrestS
      _ ≤ ∑' j, (N : ℝ) ^ d * h' j := Summable.tsum_le_tsum hrest hrestS (hh'S.mul_left _)
      _ = (N : ℝ) ^ d * ∑' j, h' j := tsum_mul_left
  have hgi : ‖g i‖ = (N : ℝ) ^ d * (‖c i‖ * ∏ k, r k ^ i k) := by
    simp only [hg, hQi, if_true, norm_mul, norm_pow, Complex.norm_natCast, hRn]
    ring
  have hfin : ‖g i‖ ≤ ‖T‖ + ‖∑' j, (if j = i then 0 else g j)‖ := by
    have h1 : g i = T - ∑' j, (if j = i then 0 else g j) := by rw [hdecomp]; ring
    rw [h1]
    exact norm_sub_le _ _
  nlinarith [mul_pos hNd (sub_pos.2 hh'lt)]

end OMA.MO379251

theorem OMA.solution : type_of% @OMA.S_mo_379251.main := by
  intro d ρ f c M hρ _ hsum hM i
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (fun k => by simpa using hρ k))
  have hP : 0 < ∏ k, ρ k ^ i k := Finset.prod_pos fun k _ => pow_pos (hρ k) _
  have key : ‖c i‖ * ∏ k, ρ k ^ i k ≤ M := by
    have hcont : Continuous (fun t : ℝ => ‖c i‖ * ∏ k, (t * ρ k) ^ i k) := by fun_prop
    have htend := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simp only [one_mul] at htend
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact OMA.MO379251.core d ρ f c M hsum hM i (fun k => t * ρ k)
      (fun k => mul_pos ht.1 (hρ k)) (fun k => by nlinarith [hρ k, ht.2])
  have h1 : ‖c i‖ ≤ (∏ k, ρ k ^ i k)⁻¹ * M := by
    rw [inv_mul_eq_div, le_div_iff₀ hP]
    exact key
  have h2 : (1 : ℝ) ≤ (2 * Real.pi) ^ d := one_le_pow₀ (by nlinarith [Real.pi_gt_three])
  calc ‖c i‖ ≤ 1 * ((∏ k, ρ k ^ i k)⁻¹ * M) := by rw [one_mul]; exact h1
    _ ≤ (2 * Real.pi) ^ d * ((∏ k, ρ k ^ i k)⁻¹ * M) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (inv_nonneg.2 hP.le) hM0)
    _ = _ := by ring
