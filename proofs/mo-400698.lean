import OMAStatements.S_mo_400698
import Mathlib

open Matrix OMA.S_mo_400698
open scoped Matrix.Norms.L2Operator

private def hub (n : ℕ) (c : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  of fun i j => if i = 0 then if j = 0 then c else 1 else if j = 0 then 1 else 0

private def loop (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private theorem hub_add (n : ℕ) : hub n 0 + loop n = hub n 1 := by
  ext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hub, loop, hi, hj]

private theorem hub_irred {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    (hub n c).IsIrreducible := by
  have hnon (i j : Fin (n+1)) : 0 ≤ hub n c i j := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hub, hi, hj, hc]
  apply (Matrix.isIrreducible_iff_exists_pow_pos hnon).mpr
  intro i j
  have twoStep (v : Fin (n+1)) (hiv : hub n c i v = 1) (hvj : hub n c v j = 1) :
      0 < (hub n c ^ 2) i j := by
    rw [pow_two, mul_apply]
    apply lt_of_lt_of_le zero_lt_one
    simpa [hiv, hvj] using
      (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) =>
        mul_nonneg (hnon i k) (hnon k j)) (Finset.mem_univ v))
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · have hv : (⟨1, by omega⟩ : Fin (n+1)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
    exact ⟨2, by decide, twoStep ⟨1, by omega⟩ (by simp [hub, hi, hv]) (by simp [hub, hj, hv])⟩
  · exact ⟨1, by decide, by simp [hub, hi, hj]⟩
  · exact ⟨1, by decide, by simp [hub, hi, hj]⟩
  · exact ⟨2, by decide, twoStep 0 (by simp [hub, hi]) (by simp [hub, hj])⟩

private theorem hub_vec {n : ℕ} (c : ℝ) (v : Fin (n+1) → ℂ) :
    ((hub n c).map Complex.ofReal) *ᵥ v =
      Fin.cons ((c : ℂ) * v 0 + ∑ i : Fin n, v i.succ) (fun _ => v 0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [mulVec, dotProduct, Fin.sum_univ_succ, hub]
  · simp [mulVec, dotProduct, Fin.sum_univ_succ, hub]

private theorem radius_hub_zero (n : ℕ) : radius (hub n 0) ≤ Real.sqrt n := by
  unfold radius
  let A := (hub n 0).map Complex.ofReal
  have hh : spectralRadius ℂ A ≤ ENNReal.ofReal (Real.sqrt n) := by
    refine iSup₂_le fun μ hμ => ?_
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    have he : A *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv
    rw [hub_vec] at he
    have hcenter : (∑ i : Fin n, v i.succ) = μ * v 0 := by
      simpa using congrFun he 0
    have hleaf (i : Fin n) : v 0 = μ * v i.succ := by
      simpa using congrFun he i.succ
    have hm : ‖μ‖ ≤ Real.sqrt n := by
      by_cases h0 : μ = 0
      · simp [h0]
      have hvcenter : v 0 ≠ 0 := by
        intro hx
        apply hv0
        funext i
        refine Fin.cases hx (fun j => ?_) i
        exact (mul_eq_zero.mp ((hleaf j).symm.trans hx)).resolve_left h0
      have hh' := congrArg (μ * ·) hcenter
      rw [Finset.mul_sum] at hh'
      simp_rw [← hleaf] at hh'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh'
      have hn : μ ^ 2 = (n : ℂ) := by
        apply mul_right_cancel₀ hvcenter
        rw [pow_two, mul_assoc, ← hh']
      have habs := congrArg norm hn
      simp at habs
      nlinarith [norm_nonneg μ, Real.sqrt_nonneg n, Real.sq_sqrt (Nat.cast_nonneg n)]
    simpa only [← coe_nnnorm, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal (Real.sqrt_nonneg n))

private theorem radius_hub_one (n : ℕ) (r : ℝ) (hr : 0 < r) (heq : r ^ 2 = r + n) :
    r ≤ radius (hub n 1) := by
  let A := (hub n 1).map Complex.ofReal
  let v : Fin (n+1) → ℂ := Fin.cons (r : ℂ) (fun _ => 1)
  have hv0 : v ≠ 0 := by
    intro hv
    have hc := congrFun hv 0
    exact hr.ne' (by simpa [v] using hc)
  have he : A *ᵥ v = (r : ℂ) • v := by
    rw [hub_vec]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hc : (r : ℂ) ^ 2 = (r : ℂ) + (n : ℂ) := by exact_mod_cast heq
      simpa [v, pow_two] using hc.symm
    · simp [v]
  have hm : (r : ℂ) ∈ spectrum ℂ A := by
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    have hv : Module.End.HasEigenvector A.toLin' (r : ℂ) v :=
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv0⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector hv
  have hb : (‖(r : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ A :=
    le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ A) => (‖z‖₊ : ENNReal)) _ hm
  have hf := (spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) A).trans_lt ENNReal.coe_lt_top
  simpa [radius, A, abs_of_pos hr] using ENNReal.toReal_mono hf.ne hb

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400698.main) := by
  intro h
  obtain ⟨C, N, hC, h⟩ := h 1
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C + N + 2)
  let n := k * (k - 1)
  have hk2 : 2 ≤ k := by
    by_contra! hh
    have : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hn : 0 < n := by
    dsimp [n]
    exact Nat.mul_pos (by omega) (by omega)
  have hkn : k ≤ n := Nat.le_mul_of_pos_right _ (by omega)
  have hN : N ≤ n := by
    apply le_trans _ hkn
    exact_mod_cast (show (N : ℝ) ≤ k by linarith)
  have hA : binary (hub n 0) := by
    intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hub, hi, hj]
  have hB : binary (loop n) := by
    intro i j
    by_cases hij : i = 0 ∧ j = 0 <;> simp [loop, hij]
  have hdis i j : loop n i j = 1 → hub n 0 i j = 0 := by
    by_cases hij : i = 0 ∧ j = 0
    · simp [loop, hub, hij.1, hij.2]
    · simp [loop, hij]
  have hcard : Set.ncard {ij : Fin (n+1) × Fin (n+1) | loop n ij.1 ij.2 = 1} ≤ 1 := by
    have he : {ij : Fin (n+1) × Fin (n+1) | loop n ij.1 ij.2 = 1} = {(0, 0)} := by
      ext ⟨i,j⟩
      by_cases hij : i = 0 ∧ j = 0 <;> simp [loop, hij]
    simp [he]
  have hi := h (n + 1) (by omega) (hub n 0) (loop n) hA hB (hub_irred hn le_rfl)
    (by rw [hub_add]; exact hub_irred hn zero_le_one) hdis hcard
  rw [hub_add] at hi
  have hkr : (0 : ℝ) < k := by positivity
  have hknR : (n : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    simp [n, Nat.cast_sub (show 1 ≤ k by omega)]
  have hu := radius_hub_zero n
  have hl := radius_hub_one n k hkr (by rw [hknR]; ring)
  have hs : Real.sqrt n ≤ (k : ℝ) - 1 / 2 := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    apply (Real.sqrt_le_iff).2
    exact ⟨by linarith, by rw [hknR]; nlinarith⟩
  have hbig : (2 * C : ℝ) < (n + 1 : ℕ) := by
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hd : C / (n + 1 : ℕ) < (1 / 2 : ℝ) := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  push_cast at hd
  norm_num at hi
  linarith [le_abs_self (radius (hub n 1) - radius (hub n 0))]
