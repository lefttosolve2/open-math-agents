import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OMA.Helpers

open Finset Real

/-- Reducing a progression-free subset of `range N` modulo `2N+1` keeps it progression-free. -/
theorem e142cyc_image_free {N : ℕ} (A : Finset ℕ) (hA : A ⊆ range N)
    (hfree : ThreeAPFree (A : Set ℕ)) :
    ThreeAPFree ((A.image (fun x : ℕ => (x : ZMod (2*N+1))) : Finset (ZMod (2*N+1))) :
      Set (ZMod (2*N+1))) := by
  intro x hx y hy z hz hxyz
  simp only [coe_image, Set.mem_image, mem_coe] at hx hy hz
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨c, hc, rfl⟩ := hz
  have ha' := mem_range.mp (hA ha)
  have hb' := mem_range.mp (hA hb)
  have hc' := mem_range.mp (hA hc)
  have h2 : ((a + c : ℕ) : ZMod (2*N+1)) = ((b + b : ℕ) : ZMod (2*N+1)) := by
    push_cast
    exact hxyz
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h2
  rw [hfree ha hb hc h2]

/-- The reduction modulo `2N+1` is injective on `range N`. -/
theorem e142cyc_card_image {N : ℕ} (A : Finset ℕ) (hA : A ⊆ range N) :
    (A.image (fun x : ℕ => (x : ZMod (2*N+1)))).card = A.card := by
  apply card_image_of_injOn
  intro x hx y hy hxy
  have hx' := mem_range.mp (hA hx)
  have hy' := mem_range.mp (hA hy)
  have h := hxy
  simp only at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h
  exact h

/-- Behrend's bound, raised to the eighth power, beats `N^7` up to an absolute constant. -/
theorem e142cyc_real (N r : ℕ) (hN : 0 < N)
    (hr : (N : ℝ) * exp (-4 * √(log N)) ≤ r) :
    (9:ℝ)^4 * (N:ℝ)^7 ≤ ((9:ℝ) * 3^64)^4 * (r:ℝ)^8 := by
  set s := √(log (N:ℝ)) with hs
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ log (N:ℝ) := Real.log_natCast_nonneg N
  have hs2 : s^2 = log (N:ℝ) := Real.sq_sqrt hlog
  have hNexp : (N:ℝ) = exp (s^2) := by rw [hs2, exp_log hNr]
  have h1 : exp (-256) ≤ (N:ℝ) * exp (-32 * s) := by
    rw [hNexp, ← exp_add]
    exact exp_le_exp.mpr (by nlinarith [sq_nonneg (s - 16)])
  have h2 : exp 256 ≤ (3:ℝ)^256 := by
    rw [show (256:ℝ) = ((256:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_three.le 256
  have h3 : 1 ≤ (3:ℝ)^256 * exp (-256) := by
    have : exp 256 * exp (-256) = 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (-256)]
  have h4 : 1 ≤ (3:ℝ)^256 * ((N:ℝ) * exp (-32 * s)) :=
    h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have he : exp (-4 * s) ^ 8 = exp (-32 * s) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have h5 : ((N:ℝ) * exp (-4 * s))^8 ≤ (r:ℝ)^8 :=
    pow_le_pow_left₀ (by positivity) hr 8
  have h6 : ((N:ℝ) * exp (-4 * s))^8 = (N:ℝ)^8 * exp (-32 * s) := by
    rw [mul_pow, he]
  calc (9:ℝ)^4 * (N:ℝ)^7 ≤ (9:ℝ)^4 * (N:ℝ)^7 * ((3:ℝ)^256 * ((N:ℝ) * exp (-32 * s))) := by
        have : (0:ℝ) ≤ (9:ℝ)^4 * (N:ℝ)^7 := by positivity
        nlinarith
    _ = ((9:ℝ) * 3^64)^4 * ((N:ℝ)^8 * exp (-32 * s)) := by ring
    _ = ((9:ℝ) * 3^64)^4 * ((N:ℝ) * exp (-4 * s))^8 := by rw [h6]
    _ ≤ ((9:ℝ) * 3^64)^4 * (r:ℝ)^8 := mul_le_mul_of_nonneg_left h5 (by positivity)

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1.H1 := by
  refine ⟨9 * 3^64, ?_⟩
  intro N a hN ha
  obtain ⟨A, hAr, hAc, hAf⟩ := rothNumberNat_spec N
  refine ⟨A.image (fun x : ℕ => (x : ZMod (2*N+1))), e142cyc_image_free A hAr hAf, ?_⟩
  rw [e142cyc_card_image A hAr, hAc]
  have hreal := e142cyc_real N (rothNumberNat N) hN Behrend.roth_lower_bound
  have hnat : 9^4 * N^7 ≤ (9 * 3^64)^4 * (rothNumberNat N)^8 := by
    exact_mod_cast hreal
  have h4 : (9*a*N)^4 ≤ ((9 * 3^64) * (rothNumberNat N)^2)^4 := by
    calc (9*a*N)^4 = 9^4 * a^4 * N^4 := by ring
      _ ≤ 9^4 * N^3 * N^4 := by gcongr
      _ = 9^4 * N^7 := by ring
      _ ≤ (9 * 3^64)^4 * (rothNumberNat N)^8 := hnat
      _ = ((9 * 3^64) * (rothNumberNat N)^2)^4 := by ring
  have h1 : 9*a*N ≤ (9 * 3^64) * (rothNumberNat N)^2 :=
    (Nat.pow_le_pow_iff_left (by norm_num)).mp h4
  calc a*(2*N+1)^2 ≤ a*(9*N^2) := by
        apply Nat.mul_le_mul_left
        nlinarith
    _ = N*(9*a*N) := by ring
    _ ≤ N*((9 * 3^64) * (rothNumberNat N)^2) := Nat.mul_le_mul_left _ h1
    _ = (9 * 3^64) * N * (rothNumberNat N)^2 := by ring
-- Re-run after the statement or reduction merged upstream.
