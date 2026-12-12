import OMAStatements.S_mo_383477

/-!
Reduction for MathOverflow 383477. Credit: @SimonkingCat.

H1 concerns a single bounded operator at zero energy. Its rows determine the
potential via two-by-two minors. H2 is the discrete Green identity at a point
source. The assembly extends the column equations to all inputs and obtains the
resolvent at every complex energy from the zero spectral radius.
-/
open OMA.S_mo_383477
open scoped ENNReal
namespace OMA.R_mo_383477_R1

private theorem shifted_sub_energy (v : ℤ → ℂ) (z : ℂ) (u : H) (n : ℤ) :
    shifted v z u n = shifted v 0 u n - z * u n := by
  simp only [shifted, sub_zero]
  ring

private theorem zero_from_shift (v : ℤ → ℂ) (z : ℂ) {u y : H}
    (h : ∀ n, shifted v z u n = y n) :
    ∀ n, shifted v 0 u n = (y + z • u) n := by
  intro n
  have hn := h n
  rw [shifted_sub_energy v z u n] at hn
  change shifted v 0 u n = y n + z * u n
  exact sub_eq_iff_eq_add.mp hn

private theorem shift_from_zero (v : ℤ → ℂ) (z : ℂ) {u y : H}
    (h : ∀ n, shifted v 0 u n = y n) :
    ∀ n, shifted v z u n = (y - z • u) n := by
  intro n
  rw [shifted_sub_energy, h n]
  rfl

private theorem green_columns_iff_kernel_rows (G : (H →L[ℂ] H)) :
    let k (i j : ℤ) := G (lp.single 2 j (1 : ℂ)) i
    let b (i j : ℤ) := (lp.single 2 j (1 : ℂ) : H) i - k (i - 1) j - k (i + 1) j
    (∃ v : ℤ → ℂ, ∀ j i : ℤ, shifted v 0 (G (lp.single 2 j (1 : ℂ))) i =
      (lp.single 2 j (1 : ℂ) : H) i) ↔
    (∀ i j m : ℤ, b i j * k i m = b i m * k i j) ∧
      (∀ i : ℤ, (∀ j : ℤ, k i j = 0) → ∀ j : ℤ, b i j = 0) := by
  classical
  intro k b
  have row_equation (v : ℤ → ℂ) :
      (∀ j i : ℤ, shifted v 0 (G (lp.single 2 j (1 : ℂ))) i =
        (lp.single 2 j (1 : ℂ) : H) i) ↔
      ∀ i j : ℤ, b i j = v i * k i j := by
    constructor
    · intro h i j
      have he := h j i
      change k (i-1) j + (v i - 0) * k i j + k (i+1) j =
        (lp.single 2 j (1 : ℂ) : H) i at he
      change (lp.single 2 j (1 : ℂ) : H) i - k (i-1) j - k (i+1) j = v i * k i j
      linear_combination -he
    · intro h j i
      have he := h i j
      change (lp.single 2 j (1 : ℂ) : H) i - k (i-1) j - k (i+1) j = v i * k i j at he
      change k (i-1) j + (v i - 0) * k i j + k (i+1) j =
        (lp.single 2 j (1 : ℂ) : H) i
      linear_combination -he
  constructor
  · rintro ⟨v, hv⟩
    have h := (row_equation v).mp hv
    constructor
    · intro i j m
      rw [h i j, h i m]
      ring
    · intro i hi j
      rw [h i j, hi j, mul_zero]
  · rintro ⟨hmin, hzero⟩
    have row_scalar (i : ℤ) : ∃ c : ℂ, ∀ j : ℤ, b i j = c * k i j := by
      by_cases hk : ∀ j : ℤ, k i j = 0
      · exact ⟨0, fun j => by rw [hzero i hk j, zero_mul]⟩
      · push Not at hk
        obtain ⟨m, hm⟩ := hk
        refine ⟨b i m / k i m, fun j => ?_⟩
        rw [div_mul_eq_mul_div, eq_div_iff_mul_eq hm]
        exact hmin i j m
    choose v hv using row_scalar
    exact ⟨v, (row_equation v).mpr hv⟩

private theorem extend_green_columns (v : ℤ → ℂ) (G : (H →L[ℂ] H))
    (cols : ∀ m n : ℤ, shifted v 0 (G (lp.single 2 m (1 : ℂ))) n =
      (lp.single 2 m (1 : ℂ) : H) n) :
    ∀ (y : H) (n : ℤ), shifted v 0 (G y) n = y n := by
  let ev (n : ℤ) : H →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
  intro y n
  let row : H →L[ℂ] ℂ := (ev (n-1) + v n • ev n + ev (n+1)).comp G
  have row_apply (x : H) : row x = shifted v 0 (G x) n := by
    simp only [shifted, sub_zero]
    rfl
  have heq : row = ev n := by
    apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    intro m
    apply ContinuousLinearMap.ext
    intro c
    change row (lp.single 2 m c) = (lp.single 2 m c : H) n
    have hs : (lp.single 2 m c : H) = c • lp.single 2 m (1 : ℂ) := by
      simpa only [smul_eq_mul, mul_one] using lp.single_smul (E := fun _ : ℤ => ℂ) 2 m c (1 : ℂ)
    rw [hs, map_smul]
    change c * row (lp.single 2 m 1) = c * (lp.single 2 m (1 : ℂ) : H) n
    rw [row_apply, cols]
  exact (row_apply y).symm.trans (congrArg (fun F : H →L[ℂ] ℂ => F y) heq)

def H1 : Prop :=
  ∃ G : H →L[ℂ] H, spectralRadius ℂ G = 0 ∧
    let k (i j : ℤ) := G (lp.single 2 j (1 : ℂ)) i
    let b (i j : ℤ) := (lp.single 2 j (1 : ℂ) : H) i - k (i - 1) j - k (i + 1) j
    (∀ i j m : ℤ, b i j * k i m = b i m * k i j) ∧
      (∀ i : ℤ, (∀ j : ℤ, k i j = 0) → ∀ j : ℤ, b i j = 0)

def H2 : Prop :=
  ∀ (v : ℤ → ℂ) (m : ℤ) (u g : H),
    (∀ n, shifted v 0 u n = 0) →
    (∀ n, shifted v 0 g n = (lp.single 2 m (1 : ℂ) : H) n) →
    u m = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_383477.main := by
  rintro ⟨G, hρ, rows⟩ orthogonal
  obtain ⟨v, cols⟩ := (green_columns_iff_kernel_rows G).mpr rows
  have right := extend_green_columns v G cols
  have left (u y : H) (h : ∀ n, shifted v 0 u n = y n) : G y = u := by
    ext m
    have hk (n : ℤ) : shifted v 0 (G y - u) n = 0 := by
      have ha := right y n
      have hb := h n
      simp only [shifted, sub_zero] at ha hb ⊢
      change G y (n-1) - u (n-1) + v n * (G y n - u n) + (G y (n+1) - u (n+1)) = 0
      linear_combination ha - hb
    exact sub_eq_zero.mp (orthogonal v m (G y - u) _ hk (cols m))
  refine ⟨v, fun z => ?_⟩
  let A : H →L[ℂ] H := 1 - z • G
  have hu : IsUnit A := by
    apply spectrum.isUnit_one_sub_smul_of_lt_inv_radius
    simp [hρ]
  let e := ContinuousLinearEquiv.ofUnit hu.unit
  have act (x : H) : A x = x - z • G x := rfl
  have inv_left (x : H) : e.symm (A x) = x := e.symm_apply_apply x
  have inv_right (x : H) : A (e.symm x) = x := e.apply_symm_apply x
  refine ⟨G.comp e.symm.toContinuousLinearMap, ?_, ?_⟩
  · intro y n
    change shifted v z (G (e.symm y)) n = y n
    exact (shift_from_zero v z (right (e.symm y)) n).trans
      (congrArg (fun w : H => w n) (inv_right y))
  · intro u y h
    have hG : G (y + z • u) = u := left u _ (zero_from_shift v z h)
    have hA : A (y + z • u) = y := by rw [act, hG, add_sub_cancel_right]
    have hi : e.symm y = y + z • u :=
      (congrArg e.symm hA).symm.trans (inv_left (y + z • u))
    change G (e.symm y) = u
    rw [hi, hG]

end OMA.R_mo_383477_R1
