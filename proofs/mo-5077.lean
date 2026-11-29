import OMAStatements.S_mo_5077
import Mathlib

/-!
The statement is false. Take `G = ℚ` (written multiplicatively) with its usual topology. It is a
totally disconnected topological group. Let `ρ q` be the scalar matrix `exp q` in `GL (Fin 1) ℂ`.
Then `ρ` is a continuous homomorphism, but `ρ ⁻¹' {1} = {0}`, and `{0}` is not open in `ℚ`:
every ball around `0` contains a nonzero rational `q`, and `exp q ≠ 1`.
-/

namespace OMA.P5077

instance : TotallyDisconnectedSpace (Multiplicative ℚ) :=
  inferInstanceAs (TotallyDisconnectedSpace ℚ)

/-- `q ↦ exp q` as a homomorphism into `ℂˣ`. -/
noncomputable def expHom : Multiplicative ℚ →* ℂˣ where
  toFun q := Units.mk0 (Complex.exp ((Multiplicative.toAdd q : ℚ) : ℂ)) (Complex.exp_ne_zero _)
  map_one' := by
    ext
    simp
  map_mul' a b := by
    ext
    simp [Complex.exp_add]

lemma expHom_continuous : Continuous expHom := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun q : ℚ => Complex.exp ((q : ℝ) : ℂ)
    fun_prop
  · show Continuous fun q : ℚ => (Complex.exp ((q : ℝ) : ℂ))⁻¹
    exact Continuous.inv₀ (by fun_prop) (fun _ => Complex.exp_ne_zero _)

/-- The representation: `q ↦ exp q` as a `1 × 1` scalar matrix. -/
noncomputable def ρ : Multiplicative ℚ →* GL (Fin 1) ℂ :=
  (Units.map (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom).comp expHom

lemma ρ_continuous : Continuous ρ := by
  have hs : Continuous (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom := by
    show Continuous fun z : ℂ => Matrix.scalar (Fin 1) z
    simp only [Matrix.scalar_apply]
    exact (continuous_pi fun _ => continuous_id).matrix_diagonal
  exact (Continuous.units_map _ hs).comp expHom_continuous

lemma ρ_eq_one (q : ℚ) (h : ρ (Multiplicative.ofAdd q) = 1) : q = 0 := by
  have h00 := congrArg (fun g : GL (Fin 1) ℂ => (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
  simp [ρ, expHom] at h00
  have h1 : ((Real.exp (q : ℝ) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_exp]
    push_cast
    exact h00
  have hr : Real.exp (q : ℝ) = 1 := by exact_mod_cast h1
  exact_mod_cast Real.exp_eq_one_iff _ |>.mp hr

end OMA.P5077

open OMA.P5077 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_5077.main) := by
  intro h
  have hopen := h (Multiplicative ℚ) 1 ρ ρ_continuous {1}
  have hopen' : IsOpen {x : ℚ | ρ (Multiplicative.ofAdd x) = 1} := hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen' 0 (by simp)
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hmem : q ∈ Metric.ball (0 : ℚ) ε := by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos (by exact_mod_cast hq0)]
    exact hqε
  have := ρ_eq_one q (hball hmem)
  rw [this] at hq0
  norm_num at hq0
