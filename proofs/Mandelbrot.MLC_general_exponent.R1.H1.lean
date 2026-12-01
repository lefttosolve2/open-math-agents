import OMAReductions.R_Mandelbrot_MLC_general_exponent_R1
open Topology Set Filter Mandelbrot

private theorem orbit_zero (c : ℂ) : ¬ Tendsto (fun k : ℕ => (fun z : ℂ => z ^ 0 + c)^[k] 0) atTop (Bornology.cobounded ℂ) := by
  intro h
  have he : ∀ᶠ k : ℕ in atTop, (fun z : ℂ => z ^ 0 + c)^[k] 0 = 1 + c := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    cases k with
    | zero => omega
    | succ k => simp [Function.iterate_succ_apply']
  obtain ⟨k, hk⟩ := (he.and (h.eventually_ne_cobounded (1 + c))).exists
  exact hk.2 hk.1

private theorem multibrot_zero : multibrotSet 0 = Set.univ := by
  ext c
  simp only [multibrotSet, mem_setOf_eq, mem_univ, iff_true]
  exact orbit_zero c

private theorem orbit_one (c : ℂ) (k : ℕ) : (fun z : ℂ => z ^ 1 + c)^[k] 0 = (k : ℂ) * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    push_cast
    ring

private theorem multibrot_one : multibrotSet 1 = {0} := by
  ext c
  constructor
  · intro hc
    by_contra hn
    have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hn
    have hnorm : Tendsto (fun k : ℕ => ‖(k : ℂ) * c‖) atTop atTop := by
      simpa [norm_mul, norm_natCast] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos
    have ht : Tendsto (fun k : ℕ => (k : ℂ) * c) atTop (Bornology.cobounded ℂ) :=
      tendsto_norm_atTop_iff_cobounded.mp hnorm
    exact hc (by simpa only [orbit_one] using ht)
  · intro hc
    rw [mem_singleton_iff] at hc
    subst c
    intro h
    have hne := h.eventually_ne_cobounded (0 : ℂ)
    have he : ∀ᶠ k : ℕ in atTop, (fun z : ℂ => z ^ 1 + 0)^[k] 0 = 0 :=
      Filter.Eventually.of_forall (fun k => by simpa only [orbit_one, mul_zero])
    obtain ⟨k, hk⟩ := (he.and hne).exists
    exact hk.2 hk.1

theorem OMA.solution : OMA.R_Mandelbrot_MLC_general_exponent_R1.H1 := by
  intro n hn
  interval_cases n
  · rw [multibrot_zero]
    exact isOpen_univ.locallyConnectedSpace
  · rw [multibrot_one]
    haveI : Subsingleton ↥({0} : Set ℂ) := ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩
    infer_instance
