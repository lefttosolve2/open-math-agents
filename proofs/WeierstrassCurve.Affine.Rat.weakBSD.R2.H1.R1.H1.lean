import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1
import Mathlib

/-!
The real kernel f, viewed as a complex-valued function, is both members of a weak
functional-equation pair of weight 2 with vanishing constant terms; its completed function is
the Mellin transform of f, which is the prescribed product.
-/

namespace WeakBSDMellinBridge

open Filter Asymptotics Set MeasureTheory

theorem top_bound (f : ℝ → ℝ)
    (hdec : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |f x| * x ^ m ≤ C) (r : ℝ) :
    (fun x : ℝ => ((f x : ℝ) : ℂ) - 0) =O[atTop] (fun x : ℝ => x ^ r) := by
  obtain ⟨C, hC0, hC⟩ := hdec ⌈-r⌉₊
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hxm : 0 < x ^ ⌈-r⌉₊ := by positivity
  have h1 : |f x| ≤ C * (x ^ ⌈-r⌉₊)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hxm]
    exact hC x hx
  have h2 : (x ^ ⌈-r⌉₊)⁻¹ ≤ x ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [Nat.le_ceil (-r)])
  calc ‖((f x : ℝ) : ℂ) - 0‖ = |f x| := by simp
    _ ≤ C * (x ^ ⌈-r⌉₊)⁻¹ := h1
    _ ≤ C * x ^ r := by gcongr
    _ = C * ‖x ^ r‖ := by rw [Real.norm_of_nonneg (by positivity)]

theorem int_ofReal (f : ℝ → ℝ) (hint : LocallyIntegrableOn f (Ioi 0)) :
    LocallyIntegrableOn (fun t : ℝ => ((f t : ℝ) : ℂ)) (Ioi 0) := by
  intro x hx
  obtain ⟨s, hs, hi⟩ := hint x hx
  exact ⟨s, hs, hi.ofReal⟩

end WeakBSDMellinBridge

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1.H1 := by
  intro h E _
  obtain ⟨N, L, f, ε, hN, hε, hL, hLs, hint, hfeq, hdec, hmel⟩ := h E
  have hεne : (ε : ℂ) ≠ 0 := by
    rcases hε with rfl | rfl <;> norm_num
  let P : WeakFEPair ℂ :=
    { f := fun t : ℝ => ((f t : ℝ) : ℂ)
      g := fun t : ℝ => ((f t : ℝ) : ℂ)
      k := 2
      ε := (ε : ℂ)
      f₀ := 0
      g₀ := 0
      hf_int := WeakBSDMellinBridge.int_ofReal f hint
      hg_int := WeakBSDMellinBridge.int_ofReal f hint
      hk := by norm_num
      hε := hεne
      h_feq := by
        intro x hx
        have hx0 : (0 : ℝ) < x := hx
        show ((f (1 / x) : ℝ) : ℂ) = ((ε : ℂ) * ((x ^ (2 : ℝ) : ℝ) : ℂ)) • ((f x : ℝ) : ℂ)
        rw [hfeq x hx0, Real.rpow_two, smul_eq_mul]
        push_cast
        ring
      hf_top := WeakBSDMellinBridge.top_bound f hdec
      hg_top := WeakBSDMellinBridge.top_bound f hdec }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  refine ⟨N, L, P, hN, ⟨fun z => hL.analyticAt z, hLs⟩, hP, rfl, rfl, ?_,
    fun t _ => Complex.ofReal_im _⟩
  rw [hP.Λ_eq]
  funext s
  exact hmel s
