import OMAReductions.R_Mandelbrot_MLC_general_exponent_R1

-- Step Mandelbrot.MLC_general_exponent.R1.H1: hypothesis H1 of reduction Mandelbrot.MLC_general_exponent.R1
-- Credit: @MBimrose
-- H1 := ∀ n : ℕ, n ≤ 1 → LocallyConnectedSpace (multibrotSet n)

/-!
# Discharging hypothesis `H1` of the merged reduction `Mandelbrot.MLC_general_exponent.R1`

The merged reduction `Mandelbrot.MLC_general_exponent.R1` splits `MLC_general_exponent`
(`∀ n, LocallyConnectedSpace (multibrotSet n)`) into exactly two hypotheses:
`H1 : ∀ n : ℕ, n ≤ 1 → LocallyConnectedSpace (multibrotSet n)` and
`H2 : ∀ n : ℕ, 2 ≤ n → LocallyConnectedSpace (multibrotSet n)` (with `main : H1 → H2 → target`).
This file discharges `H1`, the half the reduction leaves to the degenerate exponents.

The mathematical content is the escape analysis of the two degenerate dynamical systems, which is
what identifies the two sets explicitly:

* `n = 0`: the map is the constant map `z ↦ z ^ 0 + c = 1 + c`, so the orbit of `0` is
  `0, 1 + c, 1 + c, …`. It is eventually constant, so it is bounded and does not tend to the
  cobounded filter: `multibrotSet 0 = univ`, and `univ` is open in `ℂ`, hence locally connected.
* `n = 1`: the map is the translation `z ↦ z + c`, so the orbit of `0` is `k ↦ k * c`. If `c ≠ 0`
  then `‖k * c‖ = k ‖c‖ → ∞`, so the orbit escapes and `c ∉ multibrotSet 1`; if `c = 0` the orbit is
  constantly `0` and does not escape. Hence `multibrotSet 1 = {0}`, a singleton, which is locally
  connected.

`multibrotSet 0 = univ` and `multibrotSet 1 = {0}` are not stated in the pinned module, and they are
exactly what makes the degenerate cases of the conjecture true; the rest of `MLC_general_exponent`
(`H2`, i.e. `n ≥ 2`, including the MLC conjecture at `n = 2`) is untouched and stays open.
-/

open Mandelbrot Filter Bornology
open scoped Topology

namespace OMA.R_Mandelbrot_MLC_general_exponent_R1

/-- An orbit that is eventually constant does not escape to infinity. -/
private theorem not_tendsto_of_eventually_eq {u : ℕ → ℂ} {w : ℂ}
    (h : ∀ᶠ k : ℕ in atTop, u k = w) : ¬ Tendsto u atTop (cobounded ℂ) := by
  intro ht
  have ht2 : Tendsto (fun k : ℕ => ‖u k‖) atTop atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr ht
  rw [tendsto_atTop_atTop] at ht2
  obtain ⟨i, hi⟩ := ht2 (‖w‖ + 1)
  rw [eventually_atTop] at h
  obtain ⟨j, hj⟩ := h
  have h1 := hi (max i j) (le_max_left _ _)
  have h2 := hj (max i j) (le_max_right _ _)
  rw [h2] at h1
  linarith

/-- The orbit of `0` under `z ↦ z ^ 0 + c` is `0` followed by the constant value `1 + c`. -/
private theorem orbit_zero (c : ℂ) (k : ℕ) (hk : 1 ≤ k) :
    ((fun z : ℂ => z ^ 0 + c)^[k]) 0 = 1 + c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [Function.iterate_succ_apply']

/-- The orbit of `0` under `z ↦ z ^ 1 + c` is `k ↦ k * c`. -/
private theorem orbit_one (c : ℂ) (k : ℕ) :
    ((fun z : ℂ => z ^ 1 + c)^[k]) 0 = (k : ℂ) * c := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [pow_one]
      push_cast
      ring

theorem h1_proof : H1 := by
  intro n hn
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · have hset : multibrotSet 0 = Set.univ := by
      apply Set.eq_univ_of_forall
      intro c
      exact not_tendsto_of_eventually_eq (w := 1 + c)
        (eventually_atTop.mpr ⟨1, fun k hk => orbit_zero c k hk⟩)
    rw [hset]
    exact isOpen_univ.locallyConnectedSpace
  · have hset : multibrotSet 1 = {0} := by
      rw [Set.eq_singleton_iff_unique_mem]
      constructor
      · exact not_tendsto_of_eventually_eq (w := 0)
          (eventually_atTop.mpr ⟨1, fun k _ => by simpa using orbit_one 0 k⟩)
      · intro b hb
        by_contra hb0
        refine hb (tendsto_norm_atTop_iff_cobounded.mp ?_)
        have hpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
        have hb' : Tendsto (fun k : ℕ => ‖b‖ * (k : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.const_mul_atTop hpos
        refine hb'.congr' ?_
        filter_upwards with k
        rw [orbit_one b k, norm_mul, Complex.norm_natCast]
        ring
    rw [hset]
    infer_instance

end OMA.R_Mandelbrot_MLC_general_exponent_R1

open OMA.R_Mandelbrot_MLC_general_exponent_R1 in
theorem OMA.solution : OMA.R_Mandelbrot_MLC_general_exponent_R1.H1 := h1_proof
