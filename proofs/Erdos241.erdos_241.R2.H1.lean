import OMAReductions.R_Erdos241_erdos_241_R2

-- Step Erdos241.erdos_241.R2.H1: hypothesis H1 of reduction Erdos241.erdos_241.R2
-- Credit: @MBimrose (bridge proof; the R1 lower-bound proof in this repository supplies the
-- cube-root bookkeeping pattern reused here)
-- H1 := (∀ k : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →       k ^ 3 * N ≤ (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ∧ (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (k + 2) ^ 3 * N) →     (fun N ↦ (Erdos241.f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))

/-!
# Step `Erdos241.erdos_241.R2.H1`: the bridge from the integer cube sandwich to `f ~ N^(1/3)`

`H1` of the merged reduction `Erdos241.erdos_241.R2` is the analytic bridge, not the open core:
assuming that for every `k` the integer sandwich

  `k^3 N ≤ (k+1)^3 f(N,3)^3 ≤ (k+2)^3 N`   (eventually in `N`)

holds, we must deduce `(fun N => f(N,3)) ~[atTop] (fun N => N^(1/3))`.

The argument: for `N` past the threshold of a given `k`, divide by `(k+1)^3 N` and take cube
roots (`pow_le_pow_iff_left₀`, all quantities nonnegative):

  `k/(k+1) · N^(1/3) ≤ f(N,3) ≤ (k+2)/(k+1) · N^(1/3)`,

that is `|f(N,3) - N^(1/3)| ≤ N^(1/3)/(k+1)`. Given `c > 0`, choose `k` with `1/(k+1) ≤ c`;
then eventually `|f(N,3) - N^(1/3)| ≤ c · N^(1/3)`, which is exactly `=o[atTop]`.
-/

open Filter Asymptotics

namespace Erdos241R2H1Bridge

/-- The real cube root `N ↦ N^(1/3)` of a natural number. -/
private noncomputable def cubeRoot (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)

private theorem cubeRoot_cubed (N : ℕ) : cubeRoot N ^ 3 = N := by
  unfold cubeRoot
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

private theorem cubeRoot_nonneg (N : ℕ) : 0 ≤ cubeRoot N :=
  Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- The cube sandwich forces `f(N,3)` to be within `N^(1/3)/(k+1)` of the real cube root. -/
private theorem abs_sub_le_of_sandwich (k N : ℕ)
    (hlo : k ^ 3 * N ≤ (k + 1) ^ 3 * Erdos241.f N 3 ^ 3)
    (hhi : (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (k + 2) ^ 3 * N) :
    |(Erdos241.f N 3 : ℝ) - cubeRoot N| ≤ (1 / ((k : ℝ) + 1)) * cubeRoot N := by
  set F : ℝ := (Erdos241.f N 3 : ℝ) with hF
  set G : ℝ := cubeRoot N with hG
  have hG3 : G ^ 3 = (N : ℝ) := cubeRoot_cubed N
  have hG0 : 0 ≤ G := cubeRoot_nonneg N
  have hF0 : 0 ≤ F := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk1' : ((k : ℝ) + 1) ≠ 0 := ne_of_gt hk1
  -- cast the two integer inequalities to `ℝ` and replace `N` by `G ^ 3`
  have hloR : (k : ℝ) ^ 3 * (N : ℝ) ≤ ((k : ℝ) + 1) ^ 3 * F ^ 3 := by
    rw [hF]; exact_mod_cast hlo
  have hhiR : ((k : ℝ) + 1) ^ 3 * F ^ 3 ≤ ((k : ℝ) + 2) ^ 3 * (N : ℝ) := by
    rw [hF]; exact_mod_cast hhi
  have hloG : (k : ℝ) ^ 3 * G ^ 3 ≤ ((k : ℝ) + 1) ^ 3 * F ^ 3 := by
    rw [hG3]; exact hloR
  have hhiG : ((k : ℝ) + 1) ^ 3 * F ^ 3 ≤ ((k : ℝ) + 2) ^ 3 * G ^ 3 := by
    rw [hG3]; exact hhiR
  -- upper bound: `F ≤ ((k+2)/(k+1)) G`
  have hupper : F ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) * G := by
    have hr0 : (0 : ℝ) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by positivity
    have hcube : (((k : ℝ) + 2) / ((k : ℝ) + 1) * G) ^ 3
        = ((k : ℝ) + 2) ^ 3 / ((k : ℝ) + 1) ^ 3 * G ^ 3 := by
      rw [mul_pow, div_pow]
    have hle : F ^ 3 ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1) * G) ^ 3 := by
      rw [hcube, div_mul_eq_mul_div,
        le_div_iff₀ (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 3)]
      linarith [hhiG]
    exact (pow_le_pow_iff_left₀ hF0 (mul_nonneg hr0 hG0)
      (by norm_num : (3 : ℕ) ≠ 0)).mp hle
  -- lower bound: `(k/(k+1)) G ≤ F`
  have hlower : (k : ℝ) / ((k : ℝ) + 1) * G ≤ F := by
    have hr0 : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
    have hcube : ((k : ℝ) / ((k : ℝ) + 1) * G) ^ 3
        = (k : ℝ) ^ 3 / ((k : ℝ) + 1) ^ 3 * G ^ 3 := by
      rw [mul_pow, div_pow]
    have hle : ((k : ℝ) / ((k : ℝ) + 1) * G) ^ 3 ≤ F ^ 3 := by
      rw [hcube, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 3)]
      linarith [hloG]
    exact (pow_le_pow_iff_left₀ (mul_nonneg hr0 hG0) hF0
      (by norm_num : (3 : ℕ) ≠ 0)).mp hle
  have hupper' : F - G ≤ (1 / ((k : ℝ) + 1)) * G := by
    have heq : ((k : ℝ) + 2) / ((k : ℝ) + 1) * G = G + (1 / ((k : ℝ) + 1)) * G := by
      field_simp
      ring
    linarith [hupper, heq]
  have hlower' : G - F ≤ (1 / ((k : ℝ) + 1)) * G := by
    have heq : (k : ℝ) / ((k : ℝ) + 1) * G = G - (1 / ((k : ℝ) + 1)) * G := by
      field_simp
      ring
    linarith [hlower, heq]
  rw [abs_le]
  constructor <;> linarith

end Erdos241R2H1Bridge

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R2.H1 := by
  intro h
  show (fun N : ℕ => (Erdos241.f N 3 : ℝ) - (N : ℝ) ^ ((1 : ℝ) / 3)) =o[atTop]
    (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- choose `k` large enough that `1/(k+1) ≤ c`, then use its threshold
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 / ((k : ℝ) + 1) ≤ c := by
    refine ⟨⌈c⁻¹⌉₊, ?_⟩
    have h1 : c⁻¹ ≤ ((⌈c⁻¹⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : c * c⁻¹ = 1 := by field_simp
    have h3 : c * c⁻¹ ≤ c * ((⌈c⁻¹⌉₊ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 hc.le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (⌈c⁻¹⌉₊ : ℝ) + 1)]
    nlinarith
  obtain ⟨M, hM⟩ := h k
  filter_upwards [eventually_ge_atTop M] with N hN
  obtain ⟨hlo, hhi⟩ := hM N hN
  have hkey := Erdos241R2H1Bridge.abs_sub_le_of_sandwich k N hlo hhi
  have hG0 : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hG0]
  calc |(Erdos241.f N 3 : ℝ) - (N : ℝ) ^ ((1 : ℝ) / 3)|
      ≤ (1 / ((k : ℝ) + 1)) * (N : ℝ) ^ ((1 : ℝ) / 3) := hkey
    _ ≤ c * (N : ℝ) ^ ((1 : ℝ) / 3) := by
        apply mul_le_mul_of_nonneg_right hk hG0
