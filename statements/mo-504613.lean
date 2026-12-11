import Mathlib

/-!
# Is convolution in $\ell_1(\mathbb Z)$ an open map?

Source: https://mathoverflow.net/questions/504613
Credit: @nlhoahiep

Question, as the source states it: "Is the convolution map
$m\colon \ell_1(\mathbb Z)\times\ell_1(\mathbb Z)\to \ell_1(\mathbb Z)$ open?"
(The source specifies: "We work with complex scalars.")

Conventions:
* $\ell_1(\mathbb Z)$ over $\mathbb C$ is encoded by Mathlib's `lp (fun _ : ℤ => ℂ) 1` equipped
  with its standard $\ell_1$-norm topology.
* $\ell_1(\mathbb Z) \times \ell_1(\mathbb Z)$ carries the product topology (equivalently, the
  product norm topology).
* Convolution `conv x y` is defined pointwise by `(conv x y) n = ∑' k : ℤ, x k * y (n - k)`,
  which is absolutely summable for every `n : ℤ` and yields an element of `lp (fun _ : ℤ => ℂ) 1`.
* "Open map" is Mathlib's `IsOpenMap`, meaning the image of every open set is open.

`main` states the positive answer.
-/

namespace OMA.S_mo_504613

/-- Convolution on $\ell_1(\mathbb Z)$ over $\mathbb C$, defined pointwise by
`(conv x y) n = ∑' k : ℤ, x k * y (n - k)`. -/
noncomputable def conv (x y : lp (fun _ : ℤ => ℂ) 1) : lp (fun _ : ℤ => ℂ) 1 :=
  ⟨fun n => ∑' k : ℤ, x k * y (n - k), by
    apply memℓp_gen
    simp only [ENNReal.toReal_one, Real.rpow_one]
    rw [← tsum_enorm_ne_top_iff_summable_norm]
    have hle : (∑' n : ℤ, ‖∑' k : ℤ, x k * y (n - k)‖ₑ) ≤
        (∑' k : ℤ, ‖x k‖ₑ) * (∑' m : ℤ, ‖y m‖ₑ) := by
      calc ∑' n : ℤ, ‖∑' k : ℤ, x k * y (n - k)‖ₑ
          ≤ ∑' n : ℤ, ∑' k : ℤ, ‖x k * y (n - k)‖ₑ :=
            ENNReal.tsum_le_tsum fun n => enorm_tsum_le_tsum_enorm
        _ = ∑' k : ℤ, ∑' n : ℤ, ‖x k * y (n - k)‖ₑ := ENNReal.tsum_comm
        _ = ∑' k : ℤ, ∑' n : ℤ, ‖x k‖ₑ * ‖y (n - k)‖ₑ := by
            simp_rw [enorm_mul]
        _ = ∑' k : ℤ, ‖x k‖ₑ * ∑' n : ℤ, ‖y (n - k)‖ₑ := by
            simp_rw [ENNReal.tsum_mul_left]
        _ = ∑' k : ℤ, ‖x k‖ₑ * ∑' m : ℤ, ‖y m‖ₑ :=
            tsum_congr fun k => congrArg (‖x k‖ₑ * ·) ((Equiv.subRight k).tsum_eq fun m => ‖y m‖ₑ)
        _ = (∑' k : ℤ, ‖x k‖ₑ) * (∑' m : ℤ, ‖y m‖ₑ) := ENNReal.tsum_mul_right
    have hx : (∑' k : ℤ, ‖x k‖ₑ) ≠ ⊤ :=
      tsum_enorm_ne_top_iff_summable_norm.mpr (by simpa using (lp.memℓp x).summable (by simp))
    have hy : (∑' m : ℤ, ‖y m‖ₑ) ≠ ⊤ :=
      tsum_enorm_ne_top_iff_summable_norm.mpr (by simpa using (lp.memℓp y).summable (by simp))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hx hy) hle⟩

theorem main :
    IsOpenMap (fun p : lp (fun _ : ℤ => ℂ) 1 × lp (fun _ : ℤ => ℂ) 1 => conv p.1 p.2) := by
  sorry

end OMA.S_mo_504613

