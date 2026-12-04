import OMAStatements.S_mo_374497
import Mathlib

-- Counterexample to mo-374497: for p = 3, r = 1, K = Q_3, and f(x) = 3x + x^3, at n = 1
-- the torsion set has two distinct roots of x^2 = -3 while preFixed has only 0.
-- Credit: @Oceanswave

open scoped Padic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374497.main) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : FiniteDimensional ℚ_[3] (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3)) :=
    (IntermediateField.botEquiv ℚ_[3] (PadicAlgCl 3)).symm.toLinearEquiv.finiteDimensional
  have hnorm3 : ‖(3 : PadicAlgCl 3)‖ = (3 : ℝ)⁻¹ := by
    have hcast : (3 : PadicAlgCl 3) = (((3 : ℕ) : ℚ_[3]) : PadicAlgCl 3) := by
      rw [map_natCast, Nat.cast_ofNat]
    rw [hcast, PadicAlgCl.norm_extends, Padic.norm_p]
    norm_num
  have hnorm2 : ‖(2 : PadicAlgCl 3)‖ = 1 := by
    have hcast : (2 : PadicAlgCl 3) = (((2 : ℕ) : ℚ_[3]) : PadicAlgCl 3) := by
      rw [map_natCast, Nat.cast_ofNat]
    rw [hcast, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
    decide
  have h3ne0 : (3 : PadicAlgCl 3) ≠ 0 := by
    intro h0
    have hn : ‖(3 : PadicAlgCl 3)‖ = 0 := by rw [h0, norm_zero]
    rw [hnorm3] at hn
    norm_num at hn
  have h2ne0 : (2 : PadicAlgCl 3) ≠ 0 := by
    intro h0
    have hn : ‖(2 : PadicAlgCl 3)‖ = 0 := by rw [h0, norm_zero]
    rw [hnorm2] at hn
    norm_num at hn
  let a : ℕ → PadicAlgCl 3 := fun i => if i = 1 then 3 else if i = 3 then 1 else 0
  let f : PadicAlgCl 3 → PadicAlgCl 3 := fun x => 3 * x + x ^ 3
  have h3mem : (3 : PadicAlgCl 3) ∈ (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3)) := by
    have hcast : (3 : PadicAlgCl 3) = algebraMap ℚ_[3] (PadicAlgCl 3) ((3 : ℕ) : ℚ_[3]) := by
      rw [map_natCast, Nat.cast_ofNat]
    rw [hcast]
    exact (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3)).algebraMap_mem' _
  have h1 : ∀ i, a i ∈ (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3)) ∧ ‖a i‖ ≤ 1 := by
    intro i
    by_cases hi1 : i = 1
    · subst hi1
      refine ⟨h3mem, ?_⟩
      change ‖(3 : PadicAlgCl 3)‖ ≤ 1
      rw [hnorm3]
      norm_num
    · by_cases hi3 : i = 3
      · subst hi3
        refine ⟨one_mem _, ?_⟩
        change ‖(1 : PadicAlgCl 3)‖ ≤ 1
        rw [norm_one]
      · have hai : a i = 0 := by simp [a, hi1, hi3]
        rw [hai]
        refine ⟨zero_mem _, ?_⟩
        rw [norm_zero]
        norm_num
  have h0 : a 0 = 0 := by simp [a]
  have hpos : ∃ i, a i ≠ 0 ∧ ‖a i‖ < 1 ∧ ∀ j < i, a j = 0 := by
    refine ⟨1, h3ne0, ?_, ?_⟩
    · change ‖(3 : PadicAlgCl 3)‖ < 1
      rw [hnorm3]
      norm_num
    · intro j hj
      have hj0 : j = 0 := by omega
      rw [hj0]
      exact h0
  have hpr : ‖a (3 ^ 1)‖ = 1 := by
    change ‖(1 : PadicAlgCl 3)‖ = 1
    exact norm_one
  have hlt : ∀ i < 3 ^ 1, ‖a i‖ < 1 := by
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · change ‖(0 : PadicAlgCl 3)‖ < 1
      rw [norm_zero]
      norm_num
    · change ‖(3 : PadicAlgCl 3)‖ < 1
      rw [hnorm3]
      norm_num
    · change ‖(0 : PadicAlgCl 3)‖ < 1
      rw [norm_zero]
      norm_num
  have hsum_all : ∀ x : PadicAlgCl 3, ‖x‖ < 1 → HasSum (fun i => a i * x ^ i) (f x) := by
    intro x _
    have hsupp : ∀ i ∉ ({1, 3} : Finset ℕ), a i * x ^ i = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [a, hi.1, hi.2]
    have hs : HasSum (fun i => a i * x ^ i) (∑ i ∈ ({1, 3} : Finset ℕ), a i * x ^ i) :=
      hasSum_sum_of_ne_finset_zero hsupp
    have hsum : ∑ i ∈ ({1, 3} : Finset ℕ), a i * x ^ i = f x := by
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
      simp [a, f]
    rwa [hsum] at hs
  obtain ⟨e⟩ := h 3 ⊥ a f 1 h1 h0 hpos hpr hlt hsum_all 1 Nat.zero_lt_one
  have hpre : ∀ y : OMA.S_mo_374497.preFixed 3 f 1, y.1 = 0 := by
    intro y
    obtain ⟨hy1, hy2⟩ := y.2
    have hy2' : 3 * y.1 + y.1 ^ 3 = y.1 := hy2
    have hfac : y.1 * (y.1 ^ 2 + 2) = 0 := by
      calc y.1 * (y.1 ^ 2 + 2) = (3 * y.1 + y.1 ^ 3) - y.1 := by ring
        _ = 0 := sub_eq_zero.mpr hy2'
    rcases mul_eq_zero.mp hfac with hy0 | hsq0
    · exact hy0
    · exfalso
      have hsq : ‖y.1‖ ^ 2 = 1 := by
        rw [← norm_pow, eq_neg_of_add_eq_zero_left hsq0, norm_neg, hnorm2]
      have hlt2 : ‖y.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg y.1]
      linarith
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-(3 : PadicAlgCl 3)) Nat.zero_lt_two
  have hunz : u ≠ 0 := by
    intro hu0
    rw [hu0, zero_pow (by decide : 2 ≠ 0)] at hu
    have h30 : (3 : PadicAlgCl 3) = 0 := by
      calc (3 : PadicAlgCl 3) = -(-3) := by ring
        _ = -0 := by rw [← hu]
        _ = 0 := by ring
    exact h3ne0 h30
  have hnorm_u_sq : ‖u‖ ^ 2 = (3 : ℝ)⁻¹ := by
    rw [← norm_pow, hu, norm_neg, hnorm3]
  have hnorm_u : ‖u‖ < 1 := by
    by_contra hge
    have h1u : 1 ≤ ‖u‖ := le_of_not_gt hge
    have h2u : 1 ≤ ‖u‖ ^ 2 := by nlinarith
    linarith
  have hnorm_nu : ‖-u‖ < 1 := by
    rw [norm_neg]
    exact hnorm_u
  have hfu : f u = 0 := by
    dsimp only [f]
    calc 3 * u + u ^ 3 = u * (3 + u ^ 2) := by ring
      _ = u * (3 + -3) := by rw [hu]
      _ = 0 := by ring
  have hfnu : f (-u) = 0 := by
    dsimp only [f]
    calc 3 * (-u) + (-u) ^ 3 = (-u) * (3 + u ^ 2) := by ring
      _ = (-u) * (3 + -3) := by rw [hu]
      _ = 0 := by ring
  have hnunz : -u ≠ 0 := neg_ne_zero.mpr hunz
  have hne : u ≠ -u := by
    intro heq
    have h2u : (2 : PadicAlgCl 3) * u = 0 := by
      calc (2 : PadicAlgCl 3) * u = u + u := by ring
        _ = u + -u := by rw [← heq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp h2u with h20 | hu0
    · exact h2ne0 h20
    · exact hunz hu0
  let x₁ : OMA.S_mo_374497.torsion 3 f 1 := ⟨u, hnorm_u, hfu, hunz⟩
  let x₂ : OMA.S_mo_374497.torsion 3 f 1 := ⟨-u, hnorm_nu, hfnu, hnunz⟩
  have heq : e x₁ = e x₂ := Subtype.ext ((hpre (e x₁)).trans (hpre (e x₂)).symm)
  exact hne (congrArg Subtype.val (e.injective heq))
