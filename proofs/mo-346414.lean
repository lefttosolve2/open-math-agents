import OMAStatements.S_mo_346414
import Mathlib

-- Problem: mo-346414
-- Upstream: https://mathoverflow.net/questions/346414
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_346414

open MvPolynomial

theorem eval_comp {N n : ℕ}
    (φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) (q : MvPolynomial (Fin N) ℂ) :
    eval x (φ q) = eval (fun i => eval x (φ (X i))) q := by
  have h : (aeval x).comp φ = aeval (fun i => eval x (φ (X i))) := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X, aeval_eq_eval]
  exact AlgHom.congr_fun h q

theorem exists_point {n : ℕ} (J : Ideal (MvPolynomial (Fin n) ℂ)) (hJ : J ≠ ⊤) :
    ∃ x : Fin n → ℂ, ∀ q ∈ J, eval x q = 0 := by
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨x, fun q hq => ?_⟩
  have hqM : q ∈ M := hJM hq
  rw [hx] at hqM
  exact (mem_vanishingIdeal_singleton_iff x q).mp hqM

theorem zeroLocus_range {N K : ℕ} (p : Fin K → MvPolynomial (Fin N) ℂ) :
    zeroLocus ℂ (Ideal.span (Set.range p)) =
      {z : Fin N → ℂ | ∀ k, eval z (p k) = 0} := by
  rw [zeroLocus_span]
  ext z
  exact ⟨fun h k => h (p k) ⟨k, rfl⟩, by
    rintro h _ ⟨k, rfl⟩
    exact h k⟩

end OMA.Aux_mo_346414

theorem OMA.solution : type_of% @OMA.S_mo_346414.main := by
  open MvPolynomial OMA.Aux_mo_346414 in
  intro N K n p
  let I := Ideal.span (Set.range p)
  rw [← zeroLocus_range p]
  change (∃ Z : Fin N → MvPolynomial (Fin n) ℂ,
      zeroLocus ℂ I = Set.range (fun x : Fin n → ℂ => fun i => eval x (Z i))) ↔
    ∃ φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ,
      RingHom.ker φ = I.radical ∧
        ∀ J : Ideal (MvPolynomial (Fin N) ℂ), I ≤ J → J ≠ ⊤ → Ideal.map φ J ≠ ⊤
  constructor
  · rintro ⟨Z, hZ⟩
    let φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval Z
    have hφ (x : Fin n → ℂ) (q : MvPolynomial (Fin N) ℂ) :
        eval x (φ q) = eval (fun i => eval x (Z i)) q := by
      simpa only [φ, aeval_X] using eval_comp φ x q
    refine ⟨φ, ?_, ?_⟩
    · rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, hZ]
      ext q
      rw [RingHom.mem_ker, mem_vanishingIdeal_iff]
      constructor
      · intro h _ hz
        rcases hz with ⟨x, rfl⟩
        rw [aeval_eq_eval, ← hφ, h, map_zero]
      · intro h
        apply MvPolynomial.funext
        intro x
        rw [map_zero, hφ]
        exact h _ ⟨x, rfl⟩
    · intro J hIJ hJ
      obtain ⟨z, hz⟩ := exists_point J hJ
      have hzI : z ∈ zeroLocus ℂ I := fun q hq => hz q (hIJ hq)
      rw [hZ] at hzI
      obtain ⟨x, rfl⟩ := hzI
      let M : Ideal (MvPolynomial (Fin n) ℂ) := vanishingIdeal ℂ {x}
      have hJM : Ideal.map φ J ≤ M := Ideal.map_le_iff_le_comap.mpr (by
        intro q hq
        change φ q ∈ M
        exact (mem_vanishingIdeal_singleton_iff x (φ q)).mpr ((hφ x q).trans (hz q hq)))
      intro htop
      have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ Ideal.map φ J := by
        rw [htop]
        exact Submodule.mem_top
      have hzero := (mem_vanishingIdeal_singleton_iff x 1).mp (hJM h1)
      exact one_ne_zero (show (1 : ℂ) = 0 by simpa only [map_one] using hzero)
  · rintro ⟨φ, hker, hmap⟩
    use fun i => φ (X i)
    ext z
    constructor
    · intro hz
      let J : Ideal (MvPolynomial (Fin N) ℂ) := vanishingIdeal ℂ {z}
      have hIJ : I ≤ J := fun q hq =>
        (mem_vanishingIdeal_singleton_iff z q).mpr (hz q hq)
      have hJ : J ≠ ⊤ := (show J.IsMaximal from inferInstance).ne_top
      obtain ⟨x, hx⟩ := exists_point (Ideal.map φ J) (hmap J hIJ hJ)
      refine ⟨x, funext fun i => ?_⟩
      let q : MvPolynomial (Fin N) ℂ := X i - C (z i)
      have hq : q ∈ J := (mem_vanishingIdeal_singleton_iff z q).mpr (by
        simp [q, aeval_eq_eval])
      have hzero := hx (φ q) (Ideal.mem_map_of_mem φ hq)
      rw [eval_comp] at hzero
      simpa [q, sub_eq_zero] using hzero
    · rintro ⟨x, rfl⟩
      intro q hq
      have hqker : q ∈ RingHom.ker φ := hker.symm ▸ (Ideal.le_radical hq)
      rw [RingHom.mem_ker] at hqker
      rw [aeval_eq_eval, ← eval_comp φ x q, hqker, map_zero]
