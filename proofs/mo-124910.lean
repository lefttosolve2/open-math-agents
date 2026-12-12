import OMAStatements.S_mo_124910
import Mathlib

namespace OMA.Sol124910
open OMA.S_mo_124910

theorem zero_left {n : ℕ} {P : (Fin n → ℚ) → (Fin n → ℚ) → ℚ} (hP : isBilinearNondegen P)
    (w : Fin n → ℚ) : P (fun _ => 0) w = 0 := by
  have := hP.2.2.1 0 (fun _ => 0) w
  simp only [zero_mul] at this
  linarith

theorem zero_right {n : ℕ} {P : (Fin n → ℚ) → (Fin n → ℚ) → ℚ} (hP : isBilinearNondegen P)
    (w : Fin n → ℚ) : P w (fun _ => 0) = 0 := by
  have := hP.2.2.2.1 0 w (fun _ => 0)
  simp only [zero_mul] at this
  linarith

theorem inj {n : ℕ} {P : (Fin n → ℚ) → (Fin n → ℚ) → ℚ} (hP : isBilinearNondegen P)
    (a b : Fin n → ℚ) (h : ∀ y, P a y = P b y) : a = b := by
  have hc := hP.2.2.2.2.1 (fun i => a i + (-1) * b i) (fun y => by
    rw [hP.1, hP.2.2.1, h y]; ring)
  funext i
  have := congrFun hc i
  linarith

theorem part1 (a b : ℕ)
      (PX : (Fin a → ℚ) → (Fin a → ℚ) → ℚ)
      (PY : (Fin b → ℚ) → (Fin b → ℚ) → ℚ)
      (fPull gPull : (Fin b → ℚ) → (Fin a → ℚ))
      (fPush hPush : (Fin a → ℚ) → (Fin b → ℚ))
      (deg : ℚ) (hX : isBilinearNondegen PX) (hY : isBilinearNondegen PY)
      (hD : isPoincareDual PX PY gPull fPush) :
      (isPoincareDual PX PY gPull hPush → ∀ x, fPush x = hPush x) ∧
      (isQLinear gPull → isQLinear fPush) ∧
      ((∀ u v, PX (fPull u) (gPull v) = deg * PY u v) →
        ∀ u, fPush (fPull u) = fun i => deg * u i) ∧
      ((∀ y, gPull y = fun _ => 0) → ∀ x, fPush x = fun _ => 0) := by
  refine ⟨fun hH x => inj hY _ _ (fun y => by rw [hD, hH]), fun hg => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u v
    apply inj hY
    intro y
    rw [hD, hX.1, hY.1, hD, hD]
  · intro c u
    apply inj hY
    intro y
    rw [hD, hX.2.2.1, hY.2.2.1, hD]
  · intro h u
    apply inj hY
    intro y
    rw [hD, h, hY.2.2.1]
  · intro h x
    apply inj hY
    intro y
    rw [hD, h, zero_right hX, zero_left hY]

theorem fp_mul (d : ℕ) (u v : Fin d → ℚ) :
    finProdQ d (fun i => u i * v i) = finProdQ d u * finProdQ d v := by
  induction d with
  | zero => simp [finProdQ]
  | succ d ih => simp only [finProdQ]; rw [ih]; ring

theorem fp_pow (d : ℕ) (u : Fin d → ℚ) (m : ℕ) :
    finProdQ d (fun i => (u i) ^ m) = (finProdQ d u) ^ m := by
  induction d with
  | zero => simp [finProdQ]
  | succ d ih => simp only [finProdQ]; rw [ih (fun i => u i.succ), mul_pow]

theorem fp_const (d : ℕ) (c : ℚ) : finProdQ d (fun _ => c) = c ^ d := by
  induction d with
  | zero => simp [finProdQ]
  | succ d ih => simp only [finProdQ]; rw [ih, pow_succ, mul_comm]

theorem fp_qpow (d : ℕ) (q : ℚ) (v : Fin d → ℕ) :
    finProdQ d (fun i => q ^ (v i)) = q ^ (finSumN d v) := by
  induction d with
  | zero => simp [finProdQ, finSumN]
  | succ d ih => simp only [finProdQ, finSumN]; rw [ih (fun i => v i.succ), pow_add]

theorem fs_const (d : ℕ) (k : ℤ) : finSumZ d (fun _ => k) = (d : ℤ) * k := by
  induction d with
  | zero => simp [finSumZ]
  | succ d ih => simp only [finSumZ]; rw [ih]; push_cast; ring

theorem fs_sub (d : ℕ) (f g : Fin d → ℤ) :
    finSumZ d f - finSumZ d g = finSumZ d (fun i => f i - g i) := by
  induction d with
  | zero => simp [finSumZ]
  | succ d ih =>
    simp only [finSumZ]
    rw [← ih (fun i => f i.succ) (fun i => g i.succ)]; ring

theorem fs_dvd (d : ℕ) (a : ℤ) (f : Fin d → ℤ) (h : ∀ i, a ∣ f i) : a ∣ finSumZ d f := by
  induction d with
  | zero => simp [finSumZ]
  | succ d ih =>
    simp only [finSumZ]
    exact dvd_add (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

end OMA.Sol124910

/-- Nondegeneracy makes the Poincaré-dual pushforward unique, hence linear, with
`f_* f^* = deg`; the 2×2 Weil pairing identities are `ring` (adjugate unique by testing on a
basis); `finProdQ`/`finSumZ` facts by induction; Tate systems are closed under sums and
integer multiples. -/
theorem OMA.solution : type_of% @OMA.S_mo_124910.main := by
  open OMA.S_mo_124910 OMA.Sol124910 in
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro M
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := M
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v; simp only [weilPairing, mat2Apply, mat2Det]; ring
    · intro u v; simp only [weilPairing, mat2Apply, mat2Dual]; ring
    · intro N hN
      obtain ⟨⟨p, q⟩, ⟨r, s⟩⟩ := N
      have h1 := hN (1, 0) (1, 0)
      have h2 := hN (1, 0) (0, 1)
      have h3 := hN (0, 1) (1, 0)
      have h4 := hN (0, 1) (0, 1)
      simp only [weilPairing, mat2Apply] at h1 h2 h3 h4
      simp only [mat2Dual, Prod.mk.injEq]
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · intro u; simp only [mat2Apply, mat2Dual, mat2Det, Prod.mk.injEq]; constructor <;> ring
    · intro u; simp only [mat2Apply, mat2Dual, mat2Det, Prod.mk.injEq]; constructor <;> ring
  · intro d
    refine ⟨fp_mul d, fp_pow d, ?_, fp_const d, fp_qpow d, fs_const d⟩
    intro u m h
    rw [← fp_pow, show (fun i => u i ^ m) = fun _ => (1 : ℚ) from funext h, fp_const, one_pow]
  · intro l d xs
    refine ⟨?_, ?_⟩
    · intro h n
      simp only
      rw [fs_sub]
      exact fs_dvd d _ _ (fun i => h i n)
    · intro y hy
      refine ⟨fun n => ?_, fun n => fs_const d (y n)⟩
      simp only
      rw [← mul_sub]
      exact Dvd.dvd.mul_left (hy n) _
