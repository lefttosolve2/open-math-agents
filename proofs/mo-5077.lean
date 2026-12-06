import OMAStatements.S_mo_5077
import Mathlib.Tactic

/-!
# Disproof of mo-5077

Refutes `OMA.S_mo_5077.main` using the additive group `Multiplicative ℚ` (with the
subspace topology from `ℝ`, which is a totally disconnected topological group),
`n = 1`, and `ρ (Multiplicative.ofAdd q) = Matrix.GeneralLinearGroup.diagonal (fun _ => Units.mk0 (Complex.exp q) ...)`.
Since `ρ` is continuous and `ρ ⁻¹' {1} = {1}` is not open in `Multiplicative ℚ`
(as `1 / (m + 1) → 0` in `ℚ`), `ρ` is not continuous for the discrete topology.
-/

namespace OMA.Proof.mo_5077

open OMA.S_mo_5077

private noncomputable def rhoHom : Multiplicative ℚ →* GL (Fin 1) ℂ where
  toFun q :=
    ⟨Matrix.diagonal (fun _ => Complex.exp ((Multiplicative.toAdd q : ℚ) : ℂ)),
     Matrix.diagonal (fun _ => Complex.exp (-((Multiplicative.toAdd q : ℚ) : ℂ))),
     by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, ← Complex.exp_add],
     by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, ← Complex.exp_add]⟩
  map_one' := by
    ext i j
    fin_cases i; fin_cases j
    simp
  map_mul' a b := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, ← Complex.exp_add]

end OMA.Proof.mo_5077

open OMA.Proof.mo_5077 OMA.S_mo_5077 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_5077.main) := by
  intro hmain
  have hcast_cont : Continuous (fun q : Multiplicative ℚ => ((Multiplicative.toAdd q : ℚ) : ℝ)) := by
    have hq : Continuous (fun r : ℚ => (r : ℝ)) :=
      Isometry.continuous fun x y => by rw [edist_dist, edist_dist, Real.dist_eq, Rat.dist_eq]
    exact hq.comp continuous_toAdd
  have hcont : Continuous rhoHom := by
    rw [Units.continuous_iff]
    constructor
    · change Continuous (fun q : Multiplicative ℚ =>
          Matrix.diagonal (fun _ : Fin 1 => Complex.exp ((Multiplicative.toAdd q : ℚ) : ℂ)))
      refine continuous_matrix fun i j => ?_
      fin_cases i; fin_cases j
      have hc : Continuous (fun q : Multiplicative ℚ =>
          Complex.exp ((Multiplicative.toAdd q : ℚ) : ℂ)) := by
        have heq : (fun q : Multiplicative ℚ => Complex.exp ((Multiplicative.toAdd q : ℚ) : ℂ)) =
            fun q => Complex.exp (((Multiplicative.toAdd q : ℚ) : ℝ) : ℂ) := by
          ext q; congr 1
        rw [heq]
        exact Complex.continuous_exp.comp (Complex.continuous_ofReal.comp hcast_cont)
      simpa using hc
    · change Continuous (fun q : Multiplicative ℚ =>
          Matrix.diagonal (fun _ : Fin 1 => Complex.exp (-((Multiplicative.toAdd q : ℚ) : ℂ))))
      refine continuous_matrix fun i j => ?_
      fin_cases i; fin_cases j
      have hc : Continuous (fun q : Multiplicative ℚ =>
          Complex.exp (-((Multiplicative.toAdd q : ℚ) : ℂ))) := by
        have heq : (fun q : Multiplicative ℚ => Complex.exp (-((Multiplicative.toAdd q : ℚ) : ℂ))) =
            fun q => Complex.exp (-(((Multiplicative.toAdd q : ℚ) : ℝ) : ℂ)) := by
          ext q; congr 2
        rw [heq]
        exact Complex.continuous_exp.comp (Complex.continuous_ofReal.comp hcast_cont).neg
      simpa using hc
  have hopen : IsOpen (rhoHom ⁻¹' ({1} : Set (GL (Fin 1) ℂ))) :=
    hmain (Multiplicative ℚ) 1 rhoHom hcont {1}
  have hpre : rhoHom ⁻¹' ({1} : Set (GL (Fin 1) ℂ)) = {1} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hq
      have h00 := congrArg (fun M : GL (Fin 1) ℂ => ((M : Matrix (Fin 1) (Fin 1) ℂ) 0 0)) hq
      change Complex.exp ((Multiplicative.toAdd q : ℚ) : ℂ) = 1 at h00
      have hre := congrArg Complex.re h00
      have hexp : Complex.exp ((Multiplicative.toAdd q : ℚ) : ℂ) =
          (Real.exp ((Multiplicative.toAdd q : ℚ) : ℝ) : ℂ) := by
        have hcast : ((Multiplicative.toAdd q : ℚ) : ℂ) = (((Multiplicative.toAdd q : ℚ) : ℝ) : ℂ) := by
          norm_cast
        rw [hcast, ← Complex.ofReal_exp]
      rw [hexp, Complex.ofReal_re, Complex.one_re, Real.exp_eq_one_iff] at hre
      have hq0 : Multiplicative.toAdd q = 0 :=
        Rat.cast_injective (hre.trans (by norm_num : ((0 : ℚ) : ℝ) = 0).symm)
      exact Multiplicative.toAdd.injective hq0
    · rintro rfl
      exact rhoHom.map_one
  rw [hpre] at hopen
  have hopen0 : IsOpen ({0} : Set ℚ) := by
    have hpre0 : Multiplicative.ofAdd ⁻¹' ({1} : Set (Multiplicative ℚ)) = {0} := by
      ext q
      simp
    rw [← hpre0]
    exact hopen.preimage continuous_ofAdd
  have hnhds : ({0} : Set ℚ) ∈ nhds (0 : ℚ) := hopen0.mem_nhds rfl
  rw [Metric.mem_nhds_iff] at hnhds
  rcases hnhds with ⟨ε, hε, hball⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let q : ℚ := 1 / ((m : ℚ) + 1)
  have hdist : dist q (0 : ℚ) < ε := by
    rw [Rat.dist_eq]
    simp only [Rat.cast_zero, sub_zero]
    rw [abs_of_pos (by positivity)]
    simpa [q] using hm
  have hq0 : q = 0 := hball hdist
  have hpos : (0 : ℚ) < q := by positivity
  linarith
