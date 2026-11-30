import OMAStatements.S_mo_423552
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
Proof of `OMA.S_mo_423552.main`.

Every critical point of the 4-point Coulomb energy `E(x) = ∑_{i < j} 1 / ‖xᵢ - xⱼ‖` on `(S¹)⁴`
is a square configuration.

Proof outline:
* Parametrize the four distinct points on `S¹` by angles in `[0, 2π)` and sort them via a
  permutation `σ : Equiv.Perm (Fin 4)` so that `0 ≤ ψ₀ < ψ₁ < ψ₂ < ψ₃ < 2π`.
* Differentiating `t ↦ E (Function.update x i (rotate t (x i)))` at `t = 0` shows that the
  tangential force exerted by a point at counterclockwise arc separation `θ ∈ (0, 2π)` is
  `force θ = cos (θ / 2) / (4 * sin (θ / 2) ^ 2)`.
* The function `force` satisfies `force π = 0`, `force (2π - θ) = -force θ`, and is strictly
  decreasing on `(0, 2π)` (proved directly by elementary trigonometry).
* Writing the four consecutive arc gaps as `α, β, γ, δ > 0` with `α + β + γ + δ = 2π`, the four
  equilibrium equations yield:
    `force δ - force α = force (α + β) = force γ - force β`
    `force α - force β = force (β + γ) = force δ - force γ`.
* If `force (α + β) > 0`, strict antitonicity forces `δ < α` and `γ < β`, whence
  `γ + δ < α + β`, so `α + β > π` and `force (α + β) < force π = 0`, a contradiction.
  The symmetric argument rules out `force (α + β) < 0`, so `force (α + β) = 0`, and identically
  `force (β + γ) = 0`.
* Hence `force α = force β = force γ = force δ`, and injectivity of `force` on `(0, 2π)` gives
  `α = β = γ = δ = π / 2`, so the four points form a square.
-/

namespace MO423552Proof

open OMA.S_mo_423552

private noncomputable def force (θ : ℝ) : ℝ :=
  Real.cos (θ / 2) / (4 * Real.sin (θ / 2) ^ 2)

private lemma force_pi : force Real.pi = 0 := by
  simp [force, Real.cos_pi_div_two]

private lemma force_two_pi_sub (θ : ℝ) : force (2 * Real.pi - θ) = -force θ := by
  unfold force
  have h1 : (2 * Real.pi - θ) / 2 = Real.pi - θ / 2 := by ring
  rw [h1, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

private lemma force_strictAntiOn : StrictAntiOn force (Set.Ioo 0 (2 * Real.pi)) := by
  intro u hu v hv huv
  unfold force
  set a := u / 2 with ha_def
  set b := v / 2 with hb_def
  have ha0 : 0 < a := by linarith [hu.1, ha_def]
  have haπ : a < Real.pi := by linarith [hu.2, ha_def]
  have hb0 : 0 < b := by linarith [hv.1, hb_def]
  have hbπ : b < Real.pi := by linarith [hv.2, hb_def]
  have hab : a < b := by linarith [ha_def, hb_def]
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 haπ
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 hbπ
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hcos : Real.cos b < Real.cos a :=
    Real.strictAntiOn_cos ⟨le_of_lt ha0, le_of_lt haπ⟩ ⟨le_of_lt hb0, le_of_lt hbπ⟩ hab
  rcases le_or_gt b (Real.pi / 2) with hb_le | hb_gt
  · have hsin : Real.sin a < Real.sin b :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], hb_le⟩ hab
    have hcb : 0 ≤ Real.cos b := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb_le⟩
    have hsin2 : Real.sin a ^ 2 < Real.sin b ^ 2 := by nlinarith
    have hca : 0 < Real.cos a := by linarith
    nlinarith
  · rcases lt_or_ge a (Real.pi / 2) with ha_lt | ha_ge
    · have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha_lt⟩
      have hcb : Real.cos b < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hb_gt (by linarith [Real.pi_pos])
      nlinarith [sq_pos_of_pos hsa, sq_pos_of_pos hsb]
    · have hsin : Real.sin b < Real.sin a := by
        have := Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩
          (show Real.pi - b < Real.pi - a by linarith)
        simpa [Real.sin_pi_sub] using this
      have hca : Real.cos a ≤ 0 := by
        have h1 : Real.cos (Real.pi - a) = -Real.cos a := Real.cos_pi_sub a
        have h2 : 0 ≤ Real.cos (Real.pi - a) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
        linarith
      have hsin2 : Real.sin b ^ 2 < Real.sin a ^ 2 := by nlinarith
      nlinarith

private lemma exists_angle_of_onUnitCircle (p : ℝ × ℝ) (hp : onUnitCircle p) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), p = (Real.cos θ, Real.sin θ) := by
  let z : ℂ := ⟨p.1, p.2⟩
  have hnormSq : Complex.normSq z = 1 := by
    simp only [Complex.normSq_apply, z, ← sq]
    exact hp
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, hnormSq, Real.sqrt_one]
  have hcos : Real.cos z.arg = p.1 := by
    have := Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm)
    simpa [z, hnorm] using this
  have hsin : Real.sin z.arg = p.2 := by
    have := Complex.sin_arg z
    simpa [z, hnorm] using this
  have harg_le : z.arg ≤ Real.pi := Complex.arg_le_pi z
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  by_cases hneg : z.arg < 0
  · refine ⟨z.arg + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin]
  · push Not at hneg
    refine ⟨z.arg, ⟨hneg, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [hcos, hsin]

private lemma rotate_cos_sin (t θ : ℝ) :
    rotate t (Real.cos θ, Real.sin θ) = (Real.cos (θ + t), Real.sin (θ + t)) := by
  unfold rotate
  ext <;> simp [Real.cos_add, Real.sin_add] <;> ring

private lemma euclidDist_sq_cos_sin (u v : ℝ) :
    (Real.cos u - Real.cos v) ^ 2 + (Real.sin u - Real.sin v) ^ 2 = 2 - 2 * Real.cos (u - v) := by
  have h1 : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
  have h2 : Real.cos v ^ 2 + Real.sin v ^ 2 = 1 := Real.cos_sq_add_sin_sq v
  rw [Real.cos_sub]
  nlinarith

private lemma euclidDist_symm (p q : ℝ × ℝ) : euclidDist p q = euclidDist q p := by
  unfold euclidDist
  congr 1
  ring

private lemma hasDerivAt_inv_euclidDist_rotate (u v : ℝ)
    (hne : (Real.cos u, Real.sin u) ≠ (Real.cos v, Real.sin v)) :
    HasDerivAt
      (fun t => (euclidDist (rotate t (Real.cos u, Real.sin u)) (Real.cos v, Real.sin v))⁻¹)
      (Real.sin (v - u) / (Real.sqrt (2 - 2 * Real.cos (u - v))) ^ 3) 0 := by
  have hpos : 0 < 2 - 2 * Real.cos (u - v) := by
    rw [← euclidDist_sq_cos_sin]
    by_contra h
    push Not at h
    have h1 : (Real.cos u - Real.cos v) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.cos u - Real.cos v), sq_nonneg (Real.sin u - Real.sin v)]
    have h2 : (Real.sin u - Real.sin v) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.cos u - Real.cos v), sq_nonneg (Real.sin u - Real.sin v)]
    have h1' : Real.cos u = Real.cos v := by nlinarith
    have h2' : Real.sin u = Real.sin v := by nlinarith
    exact hne (Prod.ext h1' h2')
  have hfun : (fun t => (euclidDist (rotate t (Real.cos u, Real.sin u)) (Real.cos v, Real.sin v))⁻¹) =
      (fun t => (Real.sqrt (2 - 2 * Real.cos ((u + t) - v)))⁻¹) := by
    funext t
    rw [rotate_cos_sin, euclidDist, euclidDist_sq_cos_sin]
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ => (u + t) - v) 1 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) u).fun_add (hasDerivAt_id (0 : ℝ))).fun_sub
      (hasDerivAt_const (0 : ℝ) v)
    simpa using h
  have hd2 : HasDerivAt (fun t : ℝ => Real.cos ((u + t) - v)) (-Real.sin (u - v)) 0 := by
    have h := hd1.cos
    simpa using h
  have hd3 : HasDerivAt (fun t : ℝ => 2 - 2 * Real.cos ((u + t) - v)) (2 * Real.sin (u - v)) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_sub (hd2.const_mul 2)
    simpa [mul_neg, neg_neg] using h
  have hsq_ne : (2 - 2 * Real.cos ((u + 0) - v)) ≠ 0 := by simpa using ne_of_gt hpos
  have hd4 : HasDerivAt (fun t : ℝ => Real.sqrt (2 - 2 * Real.cos ((u + t) - v)))
      ((2 * Real.sin (u - v)) / (2 * Real.sqrt (2 - 2 * Real.cos (u - v)))) 0 := by
    have h := hd3.sqrt hsq_ne
    simpa using h
  have hsqrt_pos : 0 < Real.sqrt (2 - 2 * Real.cos (u - v)) := Real.sqrt_pos.mpr hpos
  have hd5 := hd4.inv (by simpa using ne_of_gt hsqrt_pos)
  have hval : -(2 * Real.sin (u - v) / (2 * Real.sqrt (2 - 2 * Real.cos (u - v)))) /
      Real.sqrt (2 - 2 * Real.cos ((u + 0) - v)) ^ 2 =
      Real.sin (v - u) / (Real.sqrt (2 - 2 * Real.cos (u - v))) ^ 3 := by
    have hsin_neg : Real.sin (v - u) = -Real.sin (u - v) := by
      rw [← Real.sin_neg]
      congr 1; ring
    rw [hsin_neg, add_zero]
    have hne_s : Real.sqrt (2 - 2 * Real.cos (u - v)) ≠ 0 := ne_of_gt hsqrt_pos
    field_simp [hne_s]
  rw [← hval]
  exact hd5

private lemma deriv_term_eq_force (θ : ℝ) (h0 : 0 < θ) (h2π : θ < 2 * Real.pi) :
    Real.sin θ / (Real.sqrt (2 - 2 * Real.cos θ)) ^ 3 = force θ := by
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 2 - 2 * Real.cos θ = (2 * Real.sin (θ / 2)) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hsq := Real.cos_sq_add_sin_sq (θ / 2)
    nlinarith
  have hsqrt : Real.sqrt (2 - 2 * Real.cos θ) = 2 * Real.sin (θ / 2) := by
    rw [hcos, Real.sqrt_sq (by linarith)]
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    exact h
  rw [hsqrt, hsin, force]
  have hne : Real.sin (θ / 2) ≠ 0 := ne_of_gt hsin_pos
  field_simp [hne]
  ring

private lemma deriv_term_eq_neg_force (θ : ℝ) (h0 : 0 < θ) (h2π : θ < 2 * Real.pi) :
    Real.sin (-θ) / (Real.sqrt (2 - 2 * Real.cos θ)) ^ 3 = -force θ := by
  rw [Real.sin_neg, neg_div, deriv_term_eq_force θ h0 h2π]

private lemma energy_update_split (x : Fin 4 → ℝ × ℝ) (i : Fin 4) (p : ℝ × ℝ) :
    energy (Function.update x i p) =
      (∑ j ∈ Finset.univ.erase i, (euclidDist p (x j))⁻¹) +
      (∑ a : Fin 4, ∑ b : Fin 4,
        if a < b ∧ a ≠ i ∧ b ≠ i then (euclidDist (x a) (x b))⁻¹ else 0) := by
  unfold energy
  fin_cases i <;>
    simp only [Fin.sum_univ_four, Finset.sum_erase_eq_sub (Finset.mem_univ _)] <;>
    simp [Function.update, euclidDist_symm] <;> ring

private lemma sum_force_zero_at (x : Fin 4 → ℝ × ℝ) (φ : Fin 4 → ℝ)
    (hx_eq : ∀ i, x i = (Real.cos (φ i), Real.sin (φ i)))
    (hx_inj : Function.Injective x)
    (hcrit : ∀ i : Fin 4, HasDerivAt (fun t => energy (Function.update x i (rotate t (x i)))) 0 0)
    (i : Fin 4) :
    ∑ j ∈ Finset.univ.erase i,
      Real.sin (φ j - φ i) / (Real.sqrt (2 - 2 * Real.cos (φ i - φ j))) ^ 3 = 0 := by
  have hd_sum : HasDerivAt
      (fun t => ∑ j ∈ Finset.univ.erase i, (euclidDist (rotate t (x i)) (x j))⁻¹)
      (∑ j ∈ Finset.univ.erase i,
        Real.sin (φ j - φ i) / (Real.sqrt (2 - 2 * Real.cos (φ i - φ j))) ^ 3) 0 := by
    have hterm : ∀ j ∈ Finset.univ.erase i,
        HasDerivAt (fun t => (euclidDist (rotate t (x i)) (x j))⁻¹)
          (Real.sin (φ j - φ i) / (Real.sqrt (2 - 2 * Real.cos (φ i - φ j))) ^ 3) 0 := by
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [hx_eq i, hx_eq j]
      exact hasDerivAt_inv_euclidDist_rotate (φ i) (φ j)
        (by rw [← hx_eq i, ← hx_eq j]; exact fun h => hij (hx_inj h))
    simpa using HasDerivAt.fun_sum hterm
  have hd_full : HasDerivAt
      (fun t => energy (Function.update x i (rotate t (x i))))
      (∑ j ∈ Finset.univ.erase i,
        Real.sin (φ j - φ i) / (Real.sqrt (2 - 2 * Real.cos (φ i - φ j))) ^ 3) 0 := by
    have hsplit : (fun t => energy (Function.update x i (rotate t (x i)))) =
        (fun t => (∑ j ∈ Finset.univ.erase i, (euclidDist (rotate t (x i)) (x j))⁻¹) +
          (∑ a : Fin 4, ∑ b : Fin 4,
            if a < b ∧ a ≠ i ∧ b ≠ i then (euclidDist (x a) (x b))⁻¹ else 0)) := by
      funext t
      exact energy_update_split x i (rotate t (x i))
    rw [hsplit]
    have hadd := hd_sum.fun_add (hasDerivAt_const (0 : ℝ)
      (∑ a : Fin 4, ∑ b : Fin 4,
        if a < b ∧ a ≠ i ∧ b ≠ i then (euclidDist (x a) (x b))⁻¹ else 0))
    simpa only [add_zero] using hadd
  exact hd_full.unique (hcrit i)

end MO423552Proof

theorem OMA.solution : type_of% @OMA.S_mo_423552.main := by
  intro x ⟨hcirc, hinj, hcrit⟩
  have hang : ∀ i : Fin 4, ∃ θ ∈ Set.Ico 0 (2 * Real.pi), x i = (Real.cos θ, Real.sin θ) :=
    fun i => MO423552Proof.exists_angle_of_onUnitCircle (x i) (hcirc i)
  choose φ hφ_mem hx_eq using hang
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    apply hinj
    rw [hx_eq i, hx_eq j, hij]
  let σ : Equiv.Perm (Fin 4) := Tuple.sort φ
  let ψ : Fin 4 → ℝ := φ ∘ σ
  have hψ_strict : StrictMono ψ :=
    (Tuple.monotone_sort φ).strictMono_of_injective (hφ_inj.comp σ.injective)
  have h01 : ψ 0 < ψ 1 := hψ_strict (by decide : (0 : Fin 4) < 1)
  have h12 : ψ 1 < ψ 2 := hψ_strict (by decide : (1 : Fin 4) < 2)
  have h23 : ψ 2 < ψ 3 := hψ_strict (by decide : (2 : Fin 4) < 3)
  have hψ0_ge : 0 ≤ ψ 0 := (hφ_mem (σ 0)).1
  have hψ3_lt : ψ 3 < 2 * Real.pi := (hφ_mem (σ 3)).2
  set α := ψ 1 - ψ 0
  set β := ψ 2 - ψ 1
  set γ := ψ 3 - ψ 2
  set δ := 2 * Real.pi - (ψ 3 - ψ 0)
  have hα : 0 < α := by linarith
  have hβ : 0 < β := by linarith
  have hγ : 0 < γ := by linarith
  have hδ : 0 < δ := by linarith
  have hsum : α + β + γ + δ = 2 * Real.pi := by dsimp [α, β, γ, δ]; ring
  have heq_sum : ∀ k : Fin 4,
      ∑ l ∈ Finset.univ.erase k,
        Real.sin (ψ l - ψ k) / (Real.sqrt (2 - 2 * Real.cos (ψ k - ψ l))) ^ 3 = 0 := by
    intro k
    have h0 := MO423552Proof.sum_force_zero_at x φ hx_eq hinj hcrit (σ k)
    rw [← h0]
    refine Finset.sum_bij (fun l _ => σ l) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_erase] at hl ⊢
      exact ⟨fun h => hl.1 (σ.injective h), Finset.mem_univ _⟩
    · intro l₁ _ l₂ _ h; exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun h => hj.1 (by simpa using congrArg σ h), Finset.mem_univ _⟩
    · intro l _; rfl
  have hterm_pos : ∀ {a b : ℝ}, 0 < b - a → b - a < 2 * Real.pi →
      Real.sin (b - a) / (Real.sqrt (2 - 2 * Real.cos (a - b))) ^ 3 =
        MO423552Proof.force (b - a) := by
    intro a b h1 h2
    have hcos_eq : Real.cos (a - b) = Real.cos (b - a) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [hcos_eq]
    exact MO423552Proof.deriv_term_eq_force (b - a) h1 h2
  have hterm_neg : ∀ {a b : ℝ}, 0 < a - b → a - b < 2 * Real.pi →
      Real.sin (b - a) / (Real.sqrt (2 - 2 * Real.cos (a - b))) ^ 3 =
        -MO423552Proof.force (a - b) := by
    intro a b h1 h2
    have hsin_eq : Real.sin (b - a) = Real.sin (-(a - b)) := by congr 1; ring
    rw [hsin_eq]
    exact MO423552Proof.deriv_term_eq_neg_force (a - b) h1 h2
  have eq0 : MO423552Proof.force α + MO423552Proof.force (α + β) - MO423552Proof.force δ = 0 := by
    have h := heq_sum 0
    have h1 : ψ 1 - ψ 0 = α := rfl
    have h2 : ψ 2 - ψ 0 = α + β := by dsimp [α, β]; ring
    have h3 : ψ 3 - ψ 0 = 2 * Real.pi - δ := by dsimp [δ]; ring
    have h_erase : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    rw [h_erase] at h
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    rw [hterm_pos (by linarith) (by linarith), hterm_pos (by linarith) (by linarith),
        hterm_pos (by linarith) (by linarith)] at h
    rw [h1, h2, h3, MO423552Proof.force_two_pi_sub] at h
    linarith
  have eq1 : -MO423552Proof.force α + MO423552Proof.force β + MO423552Proof.force (β + γ) = 0 := by
    have h := heq_sum 1
    have h1 : ψ 1 - ψ 0 = α := rfl
    have h2 : ψ 2 - ψ 1 = β := rfl
    have h3 : ψ 3 - ψ 1 = β + γ := by dsimp [β, γ]; ring
    have h_erase : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
    rw [h_erase] at h
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    rw [hterm_neg (by linarith) (by linarith), hterm_pos (by linarith) (by linarith),
        hterm_pos (by linarith) (by linarith)] at h
    rw [h1, h2, h3] at h
    linarith
  have eq2 : -MO423552Proof.force (α + β) - MO423552Proof.force β + MO423552Proof.force γ = 0 := by
    have h := heq_sum 2
    have h1 : ψ 2 - ψ 0 = α + β := by dsimp [α, β]; ring
    have h2 : ψ 2 - ψ 1 = β := rfl
    have h3 : ψ 3 - ψ 2 = γ := rfl
    have h_erase : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
    rw [h_erase] at h
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    rw [hterm_neg (by linarith) (by linarith), hterm_neg (by linarith) (by linarith),
        hterm_pos (by linarith) (by linarith)] at h
    rw [h1, h2, h3] at h
    linarith
  have eq3 : MO423552Proof.force δ - MO423552Proof.force (β + γ) - MO423552Proof.force γ = 0 := by
    have h := heq_sum 3
    have h1 : ψ 3 - ψ 0 = 2 * Real.pi - δ := by dsimp [δ]; ring
    have h2 : ψ 3 - ψ 1 = β + γ := by dsimp [β, γ]; ring
    have h3 : ψ 3 - ψ 2 = γ := rfl
    have h_erase : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
    rw [h_erase] at h
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    rw [hterm_neg (by linarith) (by linarith), hterm_neg (by linarith) (by linarith),
        hterm_neg (by linarith) (by linarith)] at h
    rw [h1, h2, h3, MO423552Proof.force_two_pi_sub] at h
    linarith
  have hmem_Ioo : ∀ {t : ℝ}, 0 < t → t < 2 * Real.pi → t ∈ Set.Ioo 0 (2 * Real.pi) :=
    fun h1 h2 => ⟨h1, h2⟩
  have hα_mem := hmem_Ioo hα (by linarith)
  have hβ_mem := hmem_Ioo hβ (by linarith)
  have hγ_mem := hmem_Ioo hγ (by linarith)
  have hδ_mem := hmem_Ioo hδ (by linarith)
  have hαβ_mem := hmem_Ioo (by linarith : 0 < α + β) (by linarith)
  have hβγ_mem := hmem_Ioo (by linarith : 0 < β + γ) (by linarith)
  have hπ_mem := hmem_Ioo Real.pi_pos (by linarith [Real.pi_pos])
  have hA : MO423552Proof.force (α + β) = 0 := by
    rcases lt_trichotomy (MO423552Proof.force (α + β)) 0 with hlt | heq | hgt
    · have h1 : α < δ := by
        by_contra hle; push Not at hle
        have := MO423552Proof.force_strictAntiOn.antitoneOn hδ_mem hα_mem hle
        linarith
      have h2 : β < γ := by
        by_contra hle; push Not at hle
        have := MO423552Proof.force_strictAntiOn.antitoneOn hγ_mem hβ_mem hle
        linarith
      have hlt_pi : α + β < Real.pi := by linarith
      have := MO423552Proof.force_strictAntiOn hαβ_mem hπ_mem hlt_pi
      rw [MO423552Proof.force_pi] at this
      linarith
    · exact heq
    · have h1 : δ < α := by
        by_contra hle; push Not at hle
        have := MO423552Proof.force_strictAntiOn.antitoneOn hα_mem hδ_mem hle
        linarith
      have h2 : γ < β := by
        by_contra hle; push Not at hle
        have := MO423552Proof.force_strictAntiOn.antitoneOn hβ_mem hγ_mem hle
        linarith
      have hgt_pi : Real.pi < α + β := by linarith
      have := MO423552Proof.force_strictAntiOn hπ_mem hαβ_mem hgt_pi
      rw [MO423552Proof.force_pi] at this
      linarith
  have hB : MO423552Proof.force (β + γ) = 0 := by
    rcases lt_trichotomy (MO423552Proof.force (β + γ)) 0 with hlt | heq | hgt
    · have h1 : β < α := by
        by_contra hle; push Not at hle
        have := MO423552Proof.force_strictAntiOn.antitoneOn hα_mem hβ_mem hle
        linarith
      have h2 : γ < δ := by
        by_contra hle; push Not at hle
        have := MO423552Proof.force_strictAntiOn.antitoneOn hδ_mem hγ_mem hle
        linarith
      have hlt_pi : β + γ < Real.pi := by linarith
      have := MO423552Proof.force_strictAntiOn hβγ_mem hπ_mem hlt_pi
      rw [MO423552Proof.force_pi] at this
      linarith
    · exact heq
    · have h1 : α < β := by
        by_contra hle; push Not at hle
        have := MO423552Proof.force_strictAntiOn.antitoneOn hβ_mem hα_mem hle
        linarith
      have h2 : δ < γ := by
        by_contra hle; push Not at hle
        have := MO423552Proof.force_strictAntiOn.antitoneOn hγ_mem hδ_mem hle
        linarith
      have hgt_pi : Real.pi < β + γ := by linarith
      have := MO423552Proof.force_strictAntiOn hπ_mem hβγ_mem hgt_pi
      rw [MO423552Proof.force_pi] at this
      linarith
  have hfa_fb : MO423552Proof.force α = MO423552Proof.force β := by linarith
  have hfb_fg : MO423552Proof.force β = MO423552Proof.force γ := by linarith
  have hfg_fd : MO423552Proof.force γ = MO423552Proof.force δ := by linarith
  have hαβ : α = β := MO423552Proof.force_strictAntiOn.injOn hα_mem hβ_mem hfa_fb
  have hβγ : β = γ := MO423552Proof.force_strictAntiOn.injOn hβ_mem hγ_mem hfb_fg
  have hγδ : γ = δ := MO423552Proof.force_strictAntiOn.injOn hγ_mem hδ_mem hfg_fd
  have hα_val : α = Real.pi / 2 := by linarith
  have hβ_val : β = Real.pi / 2 := by linarith
  have hγ_val : γ = Real.pi / 2 := by linarith
  refine ⟨σ, ψ 0, fun k => ?_⟩
  rw [hx_eq (σ k)]
  have hψk : ψ k = ψ 0 + (k : ℕ) * (Real.pi / 2) := by
    fin_cases k
    · simp
    · simp; linarith
    · simp; linarith
    · simp; linarith
  show (Real.cos (ψ k), Real.sin (ψ k)) = _
  rw [hψk]
