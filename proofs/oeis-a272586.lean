import OMAStatements.S_oeis_a272586
import Mathlib

namespace OMA.OeisA272586

open OMA.S_oeis_a272586 PowerSeries Finset

def stepUW (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  f x y || decide ((f (x + 1) y).toNat + (f (x - 1) y).toNat +
    (f x (y + 1)).toNat + (f x (y - 1)).toNat = 1)

def U : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | k + 1 => stepUW (U k)

lemma stepUW_congr' {f g : ℤ → ℤ → Bool} {x y u v : ℤ}
    (h0 : f x y = g u v) (h1 : f (x + 1) y = g (u + 1) v) (h2 : f (x - 1) y = g (u - 1) v)
    (h3 : f x (y + 1) = g u (v + 1)) (h4 : f x (y - 1) = g u (v - 1)) :
    stepUW f x y = stepUW g u v := by
  simp only [stepUW, h0, h1, h2, h3, h4]

lemma U_mono (k : ℕ) (x y : ℤ) (h : U k x y = true) : U (k + 1) x y = true := by
  simp only [U, stepUW, h, Bool.true_or]

lemma U_origin_true (k : ℕ) : U k 0 0 = true := by
  induction k with
  | zero => rfl
  | succ k ih => exact U_mono k 0 0 ih

lemma U_support (k : ℕ) : ∀ x y : ℤ, k < x.natAbs + y.natAbs → U k x y = false := by
  induction k with
  | zero =>
    intro x y h
    simp only [U]; apply decide_eq_false
    rintro ⟨rfl, rfl⟩; simp at h
  | succ k ih =>
    intro x y h
    simp only [U, stepUW]
    rw [ih x y (by omega), ih (x + 1) y (by omega), ih (x - 1) y (by omega),
      ih x (y + 1) (by omega), ih x (y - 1) (by omega)]
    rfl

lemma U_symm (k : ℕ) :
    (∀ x y : ℤ, U k (-x) y = U k x y) ∧
    (∀ x y : ℤ, U k x (-y) = U k x y) ∧
    (∀ x y : ℤ, U k y x = U k x y) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intro x y <;> simp [U] <;>
      (by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy])
  | succ k ih =>
    obtain ⟨ihx, ihy, ihs⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [U, stepUW]
      have h1 : U k (-x + 1) y = U k (x - 1) y := by rw [← ihx (x - 1) y]; congr 1; omega
      have h2 : U k (-x - 1) y = U k (x + 1) y := by rw [← ihx (x + 1) y]; congr 1; omega
      rw [ihx x y, h1, h2, ihx x (y + 1), ihx x (y - 1)]
      have hsum : (U k (x - 1) y).toNat + (U k (x + 1) y).toNat +
          (U k x (y + 1)).toNat + (U k x (y - 1)).toNat =
          (U k (x + 1) y).toNat + (U k (x - 1) y).toNat +
          (U k x (y + 1)).toNat + (U k x (y - 1)).toNat := by omega
      rw [hsum]
    · intro x y
      simp only [U, stepUW]
      have h3 : U k x (-y + 1) = U k x (y - 1) := by rw [← ihy x (y - 1)]; congr 1; omega
      have h4 : U k x (-y - 1) = U k x (y + 1) := by rw [← ihy x (y + 1)]; congr 1; omega
      rw [ihy x y, ihy (x + 1) y, ihy (x - 1) y, h3, h4]
      have hsum : (U k (x + 1) y).toNat + (U k (x - 1) y).toNat +
          (U k x (y - 1)).toNat + (U k x (y + 1)).toNat =
          (U k (x + 1) y).toNat + (U k (x - 1) y).toNat +
          (U k x (y + 1)).toNat + (U k x (y - 1)).toNat := by omega
      rw [hsum]
    · intro x y
      simp only [U, stepUW]
      rw [ihs x y, ihs x (y + 1), ihs x (y - 1), ihs (x + 1) y, ihs (x - 1) y]
      have hsum : (U k x (y + 1)).toNat + (U k x (y - 1)).toNat +
          (U k (x + 1) y).toNat + (U k (x - 1) y).toNat =
          (U k (x + 1) y).toNat + (U k (x - 1) y).toNat +
          (U k x (y + 1)).toNat + (U k x (y - 1)).toNat := by omega
      rw [hsum]

lemma U_diag_false (k : ℕ) : ∀ x y : ℤ, x ≠ 0 → x.natAbs = y.natAbs → U k x y = false := by
  induction k with
  | zero => intro x y hx _; simp [U, hx]
  | succ k ih =>
    intro x y hx hxy
    have ⟨_, hsy, hss⟩ := U_symm k
    have h0 : U k x y = false := ih x y hx hxy
    simp only [U, stepUW, h0, Bool.false_or]
    have hcases : y = x ∨ y = -x := by omega
    rcases hcases with hy | hy
    · rw [hy]
      have h1 : U k x (x + 1) = U k (x + 1) x := hss (x + 1) x
      have h2 : U k x (x - 1) = U k (x - 1) x := hss (x - 1) x
      rw [h1, h2]
      cases U k (x + 1) x <;> cases U k (x - 1) x <;> decide
    · rw [hy]
      have h1 : U k x (-x + 1) = U k (x - 1) (-x) := by
        rw [← hsy x (-x + 1), show -(-x + 1) = x - 1 by omega, ← hss x (x - 1), ← hsy (x - 1) x]
      have h2 : U k x (-x - 1) = U k (x + 1) (-x) := by
        rw [← hsy x (-x - 1), show -(-x - 1) = x + 1 by omega, ← hss x (x + 1), ← hsy (x + 1) x]
      rw [h1, h2]
      cases U k (x + 1) (-x) <;> cases U k (x - 1) (-x) <;> decide

lemma U_axis_true (k : ℕ) : ∀ x : ℤ, x.natAbs ≤ k → U k x 0 = true := by
  induction k with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this; rfl
  | succ k ih =>
    intro x hx
    by_cases hle : x.natAbs ≤ k
    · exact U_mono k x 0 (ih x hle)
    · have heq : x.natAbs = k + 1 := by omega
      simp only [U, stepUW]
      rcases Int.natAbs_eq_iff.mp heq with rfl | rfl
      · have h0 : U k ((k + 1 : ℕ) : ℤ) 0 = false := U_support k _ 0 (by omega)
        have h1 : U k (((k + 1 : ℕ) : ℤ) + 1) 0 = false := U_support k _ 0 (by omega)
        have h2 : U k (((k + 1 : ℕ) : ℤ) - 1) 0 = true := ih _ (by omega)
        have h3 : U k ((k + 1 : ℕ) : ℤ) 1 = false := U_support k _ 1 (by omega)
        have h4 : U k ((k + 1 : ℕ) : ℤ) (-1) = false := U_support k _ (-1) (by omega)
        simp only [zero_add, zero_sub]
        rw [h0, h1, h2, h3, h4]
        rfl
      · have h0 : U k (-((k + 1 : ℕ) : ℤ)) 0 = false := U_support k _ 0 (by omega)
        have h1 : U k (-((k + 1 : ℕ) : ℤ) + 1) 0 = true := ih _ (by omega)
        have h2 : U k (-((k + 1 : ℕ) : ℤ) - 1) 0 = false := U_support k _ 0 (by omega)
        have h3 : U k (-((k + 1 : ℕ) : ℤ)) 1 = false := U_support k _ 1 (by omega)
        have h4 : U k (-((k + 1 : ℕ) : ℤ)) (-1) = false := U_support k _ (-1) (by omega)
        simp only [zero_add, zero_sub]
        rw [h0, h1, h2, h3, h4]
        rfl


def Combine (M : ℕ) (g_in g_out : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  if x.natAbs + y.natAbs < M then g_in x y
  else if x.natAbs = y.natAbs then false
  else if y.natAbs < x.natAbs then
    if 0 < x then g_out (x - M) y else g_out (x + M) y
  else
    if 0 < y then g_out x (y - M) else g_out x (y + M)

lemma Combine_symm {M : ℕ} {g_in g_out : ℤ → ℤ → Bool}
    (hin : (∀ x y : ℤ, g_in (-x) y = g_in x y) ∧
           (∀ x y : ℤ, g_in x (-y) = g_in x y) ∧
           (∀ x y : ℤ, g_in y x = g_in x y))
    (hout : (∀ x y : ℤ, g_out (-x) y = g_out x y) ∧
            (∀ x y : ℤ, g_out x (-y) = g_out x y) ∧
            (∀ x y : ℤ, g_out y x = g_out x y)) :
    (∀ x y : ℤ, Combine M g_in g_out (-x) y = Combine M g_in g_out x y) ∧
    (∀ x y : ℤ, Combine M g_in g_out x (-y) = Combine M g_in g_out x y) ∧
    (∀ x y : ℤ, Combine M g_in g_out y x = Combine M g_in g_out x y) := by
  obtain ⟨hinx, hiny, hins⟩ := hin
  obtain ⟨houtx, houty, houts⟩ := hout
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [Combine, Int.natAbs_neg]
    by_cases hlt : x.natAbs + y.natAbs < M
    · simp only [if_pos hlt]; exact hinx x y
    · simp only [if_neg hlt]
      by_cases heq : x.natAbs = y.natAbs
      · simp only [if_pos heq]
      · simp only [if_neg heq]
        by_cases hylt : y.natAbs < x.natAbs
        · simp only [if_pos hylt]
          by_cases hx : 0 < x
          · simp only [if_pos hx, if_neg (by omega : ¬ (0 < -x))]
            rw [← houtx (x - M) y]; congr 1; omega
          · simp only [if_neg hx, if_pos (by omega : 0 < -x)]
            rw [← houtx (x + M) y]; congr 1; omega
        · simp only [if_neg hylt]
          by_cases hy : 0 < y
          · simp only [if_pos hy]; exact houtx x (y - M)
          · simp only [if_neg hy]; exact houtx x (y + M)
  · intro x y
    simp only [Combine, Int.natAbs_neg]
    by_cases hlt : x.natAbs + y.natAbs < M
    · simp only [if_pos hlt]; exact hiny x y
    · simp only [if_neg hlt]
      by_cases heq : x.natAbs = y.natAbs
      · simp only [if_pos heq]
      · simp only [if_neg heq]
        by_cases hylt : y.natAbs < x.natAbs
        · simp only [if_pos hylt]
          by_cases hx : 0 < x
          · simp only [if_pos hx]; exact houty (x - M) y
          · simp only [if_neg hx]; exact houty (x + M) y
        · simp only [if_neg hylt]
          by_cases hy : 0 < y
          · simp only [if_pos hy, if_neg (by omega : ¬ (0 < -y))]
            rw [← houty x (y - M)]; congr 1; omega
          · simp only [if_neg hy, if_pos (by omega : 0 < -y)]
            rw [← houty x (y + M)]; congr 1; omega
  · intro x y
    simp only [Combine]
    rw [add_comm y.natAbs x.natAbs]
    by_cases hlt : x.natAbs + y.natAbs < M
    · simp only [if_pos hlt]; exact hins x y
    · simp only [if_neg hlt]
      by_cases heq : x.natAbs = y.natAbs
      · simp only [heq, ↓reduceIte]
      · simp only [if_neg heq, if_neg (Ne.symm heq)]
        by_cases hylt : y.natAbs < x.natAbs
        · simp only [if_pos hylt, if_neg (by omega : ¬ (x.natAbs < y.natAbs))]
          by_cases hx : 0 < x
          · simp only [if_pos hx]; exact houts (x - M) y
          · simp only [if_neg hx]; exact houts (x + M) y
        · simp only [if_neg hylt, if_pos (by omega : x.natAbs < y.natAbs)]
          by_cases hy : 0 < y
          · simp only [if_pos hy]; exact houts x (y - M)
          · simp only [if_neg hy]; exact houts x (y + M)

lemma symm_reduce {f g : ℤ → ℤ → Bool}
    (hf : (∀ x y : ℤ, f (-x) y = f x y) ∧ (∀ x y : ℤ, f x (-y) = f x y) ∧ (∀ x y : ℤ, f y x = f x y))
    (hg : (∀ x y : ℤ, g (-x) y = g x y) ∧ (∀ x y : ℤ, g x (-y) = g x y) ∧ (∀ x y : ℤ, g y x = g x y))
    (hcone : ∀ x y : ℤ, 0 < x → y.natAbs < x.natAbs → f x y = g x y)
    (hdiag : ∀ x y : ℤ, x.natAbs = y.natAbs → f x y = g x y) :
    ∀ x y : ℤ, f x y = g x y := by
  intro x y
  by_cases hxy : x.natAbs = y.natAbs
  · exact hdiag x y hxy
  · by_cases hlt : y.natAbs < x.natAbs
    · by_cases hx : 0 < x
      · exact hcone x y hx hlt
      · rw [← hf.1 x y, ← hg.1 x y]
        exact hcone (-x) y (by omega) (by simp only [Int.natAbs_neg]; omega)
    · rw [← hf.2.2 x y, ← hg.2.2 x y]
      by_cases hy : 0 < y
      · exact hcone y x hy (by omega)
      · rw [← hf.1 y x, ← hg.1 y x]
        exact hcone (-y) x (by omega) (by simp only [Int.natAbs_neg]; omega)

lemma Combine_right_cone {M : ℕ} {g_in g_out : ℤ → ℤ → Bool} {x y : ℤ}
    (hge : M ≤ x.natAbs + y.natAbs) (hx : 0 < x) (hlt : y.natAbs < x.natAbs) :
    Combine M g_in g_out x y = g_out (x - M) y := by
  simp only [Combine, if_neg (by omega : ¬ (x.natAbs + y.natAbs < M)),
    if_neg (by omega : ¬ (x.natAbs = y.natAbs)), if_pos hlt, if_pos hx]

def nbrSum (f : ℤ → ℤ → Bool) (x y : ℤ) : ℕ :=
  (f (x + 1) y).toNat + (f (x - 1) y).toNat + (f x (y + 1)).toNat + (f x (y - 1)).toNat

lemma nbrSum_symm {f : ℤ → ℤ → Bool}
    (hf : (∀ x y : ℤ, f (-x) y = f x y) ∧ (∀ x y : ℤ, f x (-y) = f x y) ∧ (∀ x y : ℤ, f y x = f x y)) :
    (∀ x y : ℤ, nbrSum f (-x) y = nbrSum f x y) ∧
    (∀ x y : ℤ, nbrSum f x (-y) = nbrSum f x y) ∧
    (∀ x y : ℤ, nbrSum f y x = nbrSum f x y) := by
  obtain ⟨hx, hy, hs⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · intro x y; unfold nbrSum
    have h1 : f (-x + 1) y = f (x - 1) y := by rw [← hx (x - 1) y]; congr 1; omega
    have h2 : f (-x - 1) y = f (x + 1) y := by rw [← hx (x + 1) y]; congr 1; omega
    rw [h1, h2, hx, hx]; omega
  · intro x y; unfold nbrSum
    have h3 : f x (-y + 1) = f x (y - 1) := by rw [← hy x (y - 1)]; congr 1; omega
    have h4 : f x (-y - 1) = f x (y + 1) := by rw [← hy x (y + 1)]; congr 1; omega
    rw [hy, hy, h3, h4]; omega
  · intro x y; unfold nbrSum
    rw [hs x (y + 1), hs x (y - 1), hs (x + 1) y, hs (x - 1) y]; omega

lemma U_doubling_step {M : ℕ} (hM2 : 2 ≤ M)
    (hbdy : ∀ x y : ℤ, x.natAbs + y.natAbs = M - 1 → U (M - 1) x y = true)
    (hfrozen : ∀ x y : ℤ, x.natAbs + y.natAbs < M → U M x y = U (M - 1) x y) :
    ∀ r : ℕ, r < M → ∀ x y : ℤ, U (M + r) x y = Combine M (U (M - 1)) (U r) x y := by
  intro r
  induction r with
  | zero =>
    intro _
    have hcsymm := Combine_symm (M := M) (U_symm (M - 1)) (U_symm 0)
    apply symm_reduce (U_symm (M + 0)) hcsymm
    · intro x y hx hlt
      by_cases hin : x.natAbs + y.natAbs < M
      · simp only [add_zero, Combine, if_pos hin]; exact hfrozen x y hin
      · have hge : M ≤ x.natAbs + y.natAbs := by omega
        rw [add_zero, Combine_right_cone hge hx hlt]
        by_cases hbd : x.natAbs + y.natAbs = M
        · by_cases hy : y = 0
          · subst hy
            have hxM : x = M := by omega
            subst hxM
            rw [show (M : ℤ) - M = 0 by ring, U_origin_true 0]
            exact U_axis_true M M (by omega)
          · have hrhs : U 0 (x - M) y = false := U_diag_false 0 (x - M) y (by omega) (by omega)
            rw [hrhs]
            have hMsucc : M = (M - 1) + 1 := by omega
            rw [hMsucc]
            simp only [U, stepUW]
            have h0 : U (M - 1) x y = false := U_support (M - 1) x y (by omega)
            have hL : U (M - 1) (x - 1) y = true := hbdy (x - 1) y (by omega)
            by_cases hypos : 0 < y
            · have hD : U (M - 1) x (y - 1) = true := hbdy x (y - 1) (by omega)
              simp only [h0, hL, hD, Bool.false_or, Bool.toNat_true]
              apply decide_eq_false; omega
            · have hU : U (M - 1) x (y + 1) = true := hbdy x (y + 1) (by omega)
              simp only [h0, hL, hU, Bool.false_or, Bool.toNat_true]
              apply decide_eq_false; omega
        · rw [U_support M x y (by omega), U_support 0 (x - M) y (by omega)]
    · intro x y hxy
      by_cases hx0 : x = 0
      · subst hx0
        have hy0 : y = 0 := by omega
        subst hy0
        rw [U_origin_true]; simp only [Combine, Int.natAbs_zero, add_zero, if_pos (by omega : 0 < M)]
        exact (U_origin_true (M - 1)).symm
      · rw [U_diag_false (M + 0) x y hx0 hxy]
        by_cases hin : x.natAbs + y.natAbs < M
        · simp only [Combine, if_pos hin]; exact (U_diag_false (M - 1) x y hx0 hxy).symm
        · simp only [Combine, if_neg hin, if_pos hxy]
  | succ r ihr =>
    intro hrM
    have hcur := ihr (by omega)
    have hcsymm := Combine_symm (M := M) (U_symm (M - 1)) (U_symm (r + 1))
    apply symm_reduce (U_symm (M + (r + 1))) hcsymm
    · intro x y hx hlt
      by_cases hin : x.natAbs + y.natAbs < M
      · simp only [Combine, if_pos hin]
        by_cases hbd : x.natAbs + y.natAbs = M - 1
        · rw [hbdy x y hbd]
          have hprev : U (M + r) x y = true := by
            rw [hcur x y]; simp only [Combine, if_pos hin]; exact hbdy x y hbd
          exact U_mono (M + r) x y hprev
        · have hlt2 : x.natAbs + y.natAbs < M - 1 := by omega
          rw [show M + (r + 1) = (M + r) + 1 by omega]
          change stepUW (U (M + r)) x y = U (M - 1) x y
          have heq0 : U (M + r) x y = U (M - 1) x y := by rw [hcur]; simp [Combine, hin]
          have heq1 : U (M + r) (x + 1) y = U (M - 1) (x + 1) y := by
            rw [hcur]; simp only [Combine, if_pos (by omega : (x + 1).natAbs + y.natAbs < M)]
          have heq2 : U (M + r) (x - 1) y = U (M - 1) (x - 1) y := by
            rw [hcur]; simp only [Combine, if_pos (by omega : (x - 1).natAbs + y.natAbs < M)]
          have heq3 : U (M + r) x (y + 1) = U (M - 1) x (y + 1) := by
            rw [hcur]; simp only [Combine, if_pos (by omega : x.natAbs + (y + 1).natAbs < M)]
          have heq4 : U (M + r) x (y - 1) = U (M - 1) x (y - 1) := by
            rw [hcur]; simp only [Combine, if_pos (by omega : x.natAbs + (y - 1).natAbs < M)]
          rw [stepUW_congr' heq0 heq1 heq2 heq3 heq4]
          have hstep' : stepUW (U (M - 1)) x y = U M x y := by
            have hMsucc : (M - 1) + 1 = M := by omega
            change U ((M - 1) + 1) x y = U M x y
            rw [hMsucc]
          rw [hstep', hfrozen x y hin]
      · have hge : M ≤ x.natAbs + y.natAbs := by omega
        rw [Combine_right_cone hge hx hlt]
        by_cases hbd : x.natAbs + y.natAbs = M
        · by_cases hy : y = 0
          · subst hy
            have hxM : x = M := by omega
            subst hxM
            rw [show (M : ℤ) - M = 0 by ring, U_origin_true (r + 1)]
            exact U_axis_true (M + (r + 1)) M (by omega)
          · rw [U_diag_false (r + 1) (x - M) y (by omega) (by omega)]
            rw [show M + (r + 1) = (M + r) + 1 by omega]
            simp only [U, stepUW]
            have h0 : U (M + r) x y = false := by
              rw [hcur, Combine_right_cone hge hx hlt]
              exact U_diag_false r (x - M) y (by omega) (by omega)
            have hL : U (M + r) (x - 1) y = true := by
              rw [hcur]; simp only [Combine, if_pos (by omega : (x - 1).natAbs + y.natAbs < M)]
              exact hbdy (x - 1) y (by omega)
            by_cases hypos : 0 < y
            · have hD : U (M + r) x (y - 1) = true := by
                rw [hcur]; simp only [Combine, if_pos (by omega : x.natAbs + (y - 1).natAbs < M)]
                exact hbdy x (y - 1) (by omega)
              simp only [h0, hL, hD, Bool.false_or, Bool.toNat_true]
              apply decide_eq_false; omega
            · have hU : U (M + r) x (y + 1) = true := by
                rw [hcur]; simp only [Combine, if_pos (by omega : x.natAbs + (y + 1).natAbs < M)]
                exact hbdy x (y + 1) (by omega)
              simp only [h0, hL, hU, Bool.false_or, Bool.toNat_true]
              apply decide_eq_false; omega
        · have hgt : M < x.natAbs + y.natAbs := by omega
          rw [show M + (r + 1) = (M + r) + 1 by omega]
          change stepUW (U (M + r)) x y = stepUW (U r) (x - M) y
          have hnbr : ∀ u v : ℤ, M ≤ u.natAbs + v.natAbs → 0 < u → v.natAbs ≤ u.natAbs →
              U (M + r) u v = U r (u - M) v := by
            intro u v hge' hu hle'
            rw [hcur u v]
            rcases lt_or_eq_of_le hle' with hlt' | heq'
            · exact Combine_right_cone hge' hu hlt'
            · simp only [Combine, if_neg (by omega : ¬ (u.natAbs + v.natAbs < M)), if_pos heq'.symm]
              by_cases hsmall : 2 * u.natAbs = M
              · exact (U_diag_false r (u - M) v (by omega) (by omega)).symm
              · exact (U_support r (u - M) v (by omega)).symm
          have heq0 : U (M + r) x y = U r (x - M) y := hnbr x y hge hx (by omega)
          have heq1 : U (M + r) (x + 1) y = U r (x - M + 1) y := by
            rw [show x - M + 1 = (x + 1) - M by ring]
            exact hnbr (x + 1) y (by omega) (by omega) (by omega)
          have heq2 : U (M + r) (x - 1) y = U r (x - M - 1) y := by
            rw [show x - M - 1 = (x - 1) - M by ring]
            exact hnbr (x - 1) y (by omega) (by omega) (by omega)
          have heq3 : U (M + r) x (y + 1) = U r (x - M) (y + 1) :=
            hnbr x (y + 1) (by omega) hx (by omega)
          have heq4 : U (M + r) x (y - 1) = U r (x - M) (y - 1) :=
            hnbr x (y - 1) (by omega) hx (by omega)
          exact stepUW_congr' heq0 heq1 heq2 heq3 heq4
    · intro x y hxy
      by_cases hx0 : x = 0
      · subst hx0
        have hy0 : y = 0 := by omega
        subst hy0
        rw [U_origin_true]; simp only [Combine, Int.natAbs_zero, add_zero, if_pos (by omega : 0 < M)]
        exact (U_origin_true (M - 1)).symm
      · rw [U_diag_false (M + (r + 1)) x y hx0 hxy]
        by_cases hin : x.natAbs + y.natAbs < M
        · simp only [Combine, if_pos hin]; exact (U_diag_false (M - 1) x y hx0 hxy).symm
        · simp only [Combine, if_neg hin, if_pos hxy]

lemma U_master (m : ℕ) (hm : 1 ≤ m) :
    (∀ x y : ℤ, x.natAbs + y.natAbs = 2 ^ m - 1 → U (2 ^ m - 1) x y = true) ∧
    (∀ x y : ℤ, x.natAbs + y.natAbs < 2 ^ m → U (2 ^ m) x y = U (2 ^ m - 1) x y) ∧
    (∀ r : ℕ, r < 2 ^ m → ∀ x y : ℤ,
      U (2 ^ m + r) x y = Combine (2 ^ m) (U (2 ^ m - 1)) (U r) x y) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hbdy1 : ∀ x y : ℤ, x.natAbs + y.natAbs = 1 → U 1 x y = true := by
        intro x y h
        have hbox : ∀ u ∈ Finset.Icc (-1 : ℤ) 1, ∀ v ∈ Finset.Icc (-1 : ℤ) 1,
            u.natAbs + v.natAbs = 1 → U 1 u v = true := by decide
        exact hbox x (Finset.mem_Icc.mpr (by omega)) y (Finset.mem_Icc.mpr (by omega)) h
      have hfrz1 : ∀ x y : ℤ, x.natAbs + y.natAbs < 2 → U 2 x y = U 1 x y := by
        intro x y h
        have hbox : ∀ u ∈ Finset.Icc (-1 : ℤ) 1, ∀ v ∈ Finset.Icc (-1 : ℤ) 1,
            u.natAbs + v.natAbs < 2 → U 2 u v = U 1 u v := by decide
        exact hbox x (Finset.mem_Icc.mpr (by omega)) y (Finset.mem_Icc.mpr (by omega)) h
      refine ⟨hbdy1, hfrz1, U_doubling_step (M := 2) le_rfl hbdy1 hfrz1⟩
    | succ k =>
      obtain ⟨ih_bdy, ih_frz, ih_dbl⟩ := ih (by omega)
      set M : ℕ := 2 ^ (k + 1)
      have hM2 : 2 ≤ M := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ k + 1 by omega)
        simpa [M] using this
      have h2M : 2 ^ (k + 1 + 1) = 2 * M := by simp [M]; ring
      have h2Msub : 2 * M - 1 = M + (M - 1) := by omega
      have hcomb_top : ∀ x y : ℤ, U (2 * M - 1) x y = Combine M (U (M - 1)) (U (M - 1)) x y := by
        rw [h2Msub]; exact ih_dbl (M - 1) (by omega)
      have hbdy_next : ∀ x y : ℤ, x.natAbs + y.natAbs = 2 * M - 1 → U (2 * M - 1) x y = true := by
        intro x y hsum
        rw [hcomb_top x y]
        simp only [Combine, if_neg (by omega : ¬ (x.natAbs + y.natAbs < M)),
          if_neg (by omega : ¬ (x.natAbs = y.natAbs))]
        split_ifs with hylt hx hy
        · exact ih_bdy (x - M) y (by omega)
        · exact ih_bdy (x + M) y (by omega)
        · exact ih_bdy x (y - M) (by omega)
        · exact ih_bdy x (y + M) (by omega)
      have hfrz_next : ∀ x y : ℤ, x.natAbs + y.natAbs < 2 * M → U (2 * M) x y = U (2 * M - 1) x y := by
        intro x y hlt
        have hstep : U (2 * M) x y = stepUW (U (2 * M - 1)) x y := by
          rw [show 2 * M = (2 * M - 1) + 1 by omega]; rfl
        by_cases ht : U (2 * M - 1) x y = true
        · rw [ht, hstep]; simp [stepUW, ht]
        · have hf : U (2 * M - 1) x y = false := Bool.eq_false_iff.mpr ht
          rw [hf]
          have hnot_eq : ∀ u v : ℤ, u.natAbs + v.natAbs < 2 * M → U (2 * M - 1) u v = false →
              (0 < u → v.natAbs < u.natAbs → U (2 * M) u v = false) := by
            intro u v hlt' hfu hu hylt
            by_cases hin : u.natAbs + v.natAbs < M
            · have hlt2 : u.natAbs + v.natAbs < M - 1 := by
                by_contra hge
                have hbd : u.natAbs + v.natAbs = M - 1 := by omega
                rw [hcomb_top, Combine, if_pos hin, ih_bdy u v hbd] at hfu; cases hfu
              rw [show 2 * M = (2 * M - 1) + 1 by omega]
              change stepUW (U (2 * M - 1)) u v = false
              have heq0 : U (2 * M - 1) u v = U (M - 1) u v := by rw [hcomb_top]; simp [Combine, hin]
              have heq1 : U (2 * M - 1) (u + 1) v = U (M - 1) (u + 1) v := by
                rw [hcomb_top]; simp only [Combine, if_pos (by omega : (u + 1).natAbs + v.natAbs < M)]
              have heq2 : U (2 * M - 1) (u - 1) v = U (M - 1) (u - 1) v := by
                rw [hcomb_top]; simp only [Combine, if_pos (by omega : (u - 1).natAbs + v.natAbs < M)]
              have heq3 : U (2 * M - 1) u (v + 1) = U (M - 1) u (v + 1) := by
                rw [hcomb_top]; simp only [Combine, if_pos (by omega : u.natAbs + (v + 1).natAbs < M)]
              have heq4 : U (2 * M - 1) u (v - 1) = U (M - 1) u (v - 1) := by
                rw [hcomb_top]; simp only [Combine, if_pos (by omega : u.natAbs + (v - 1).natAbs < M)]
              rw [stepUW_congr' heq0 heq1 heq2 heq3 heq4]
              have hstep' : stepUW (U (M - 1)) u v = U M u v := by
                have hMsucc : (M - 1) + 1 = M := by omega
                change U ((M - 1) + 1) u v = U M u v
                rw [hMsucc]
              rw [hstep', ih_frz u v hin, ← heq0, hfu]
            · by_cases hbd : u.natAbs + v.natAbs = M
              · have hv : v ≠ 0 := by
                  intro hv0
                  subst hv0
                  have huM : u = M := by omega
                  subst huM
                  rw [hcomb_top, Combine_right_cone (by omega) (by omega) (by omega),
                    show (M : ℤ) - M = 0 by ring, U_origin_true] at hfu; cases hfu
                rw [show 2 * M = (2 * M - 1) + 1 by omega]
                simp only [U, stepUW, hfu, Bool.false_or]
                have hL : U (2 * M - 1) (u - 1) v = true := by
                  rw [hcomb_top]; simp only [Combine, if_pos (by omega : (u - 1).natAbs + v.natAbs < M)]
                  exact ih_bdy (u - 1) v (by omega)
                by_cases hvpos : 0 < v
                · have hD : U (2 * M - 1) u (v - 1) = true := by
                    rw [hcomb_top]; simp only [Combine, if_pos (by omega : u.natAbs + (v - 1).natAbs < M)]
                    exact ih_bdy u (v - 1) (by omega)
                  simp only [hL, hD, Bool.toNat_true]; apply decide_eq_false; omega
                · have hU : U (2 * M - 1) u (v + 1) = true := by
                    rw [hcomb_top]; simp only [Combine, if_pos (by omega : u.natAbs + (v + 1).natAbs < M)]
                    exact ih_bdy u (v + 1) (by omega)
                  simp only [hL, hU, Bool.toNat_true]; apply decide_eq_false; omega
              · have hgt : M < u.natAbs + v.natAbs := by omega
                have hlt_in : (u - M).natAbs + v.natAbs < M := by omega
                rw [show 2 * M = (2 * M - 1) + 1 by omega]
                change stepUW (U (2 * M - 1)) u v = false
                have hnbr : ∀ a b : ℤ, M ≤ a.natAbs + b.natAbs → 0 < a → b.natAbs ≤ a.natAbs →
                    U (2 * M - 1) a b = U (M - 1) (a - M) b := by
                  intro a b hge' ha hle'
                  rw [hcomb_top a b]
                  rcases lt_or_eq_of_le hle' with hlt'' | heq'
                  · exact Combine_right_cone hge' ha hlt''
                  · simp only [Combine, if_neg (by omega : ¬ (a.natAbs + b.natAbs < M)), if_pos heq'.symm]
                    by_cases hsmall : 2 * a.natAbs = M
                    · exact (U_diag_false (M - 1) (a - M) b (by omega) (by omega)).symm
                    · exact (U_support (M - 1) (a - M) b (by omega)).symm
                have heq0 : U (2 * M - 1) u v = U (M - 1) (u - M) v := hnbr u v (by omega) hu (by omega)
                have heq1 : U (2 * M - 1) (u + 1) v = U (M - 1) (u - M + 1) v := by
                  rw [show u - M + 1 = (u + 1) - M by ring]
                  exact hnbr (u + 1) v (by omega) (by omega) (by omega)
                have heq2 : U (2 * M - 1) (u - 1) v = U (M - 1) (u - M - 1) v := by
                  rw [show u - M - 1 = (u - 1) - M by ring]
                  exact hnbr (u - 1) v (by omega) (by omega) (by omega)
                have heq3 : U (2 * M - 1) u (v + 1) = U (M - 1) (u - M) (v + 1) :=
                  hnbr u (v + 1) (by omega) hu (by omega)
                have heq4 : U (2 * M - 1) u (v - 1) = U (M - 1) (u - M) (v - 1) :=
                  hnbr u (v - 1) (by omega) hu (by omega)
                rw [stepUW_congr' heq0 heq1 heq2 heq3 heq4]
                have hstep' : stepUW (U (M - 1)) (u - M) v = U M (u - M) v := by
                  have hMsucc : (M - 1) + 1 = M := by omega
                  change U ((M - 1) + 1) (u - M) v = U M (u - M) v
                  exact congrFun (congrFun (congrArg U hMsucc) (u - M)) v
                rw [hstep', ih_frz (u - M) v hlt_in, ← heq0, hfu]
          by_cases hxy : x.natAbs = y.natAbs
          · have hx0 : x ≠ 0 := by
              intro hx0
              subst hx0
              have hy0 : y = 0 := by omega
              subst hy0
              rw [U_origin_true] at hf
              cases hf
            exact U_diag_false (2 * M) x y hx0 hxy
          · by_cases hylt : y.natAbs < x.natAbs
            · by_cases hx : 0 < x
              · exact hnot_eq x y hlt hf hx hylt
              · rw [← (U_symm (2 * M)).1 x y]
                exact hnot_eq (-x) y (by simp only [Int.natAbs_neg]; exact hlt)
                  (by rw [(U_symm (2 * M - 1)).1]; exact hf) (by omega) (by simp only [Int.natAbs_neg]; exact hylt)
            · rw [← (U_symm (2 * M)).2.2 x y]
              by_cases hy : 0 < y
              · exact hnot_eq y x (by omega) (by rw [(U_symm (2 * M - 1)).2.2]; exact hf) hy (by omega)
              · rw [← (U_symm (2 * M)).1 y x]
                exact hnot_eq (-y) x (by simp only [Int.natAbs_neg]; omega)
                  (by rw [(U_symm (2 * M - 1)).1, (U_symm (2 * M - 1)).2.2]; exact hf)
                  (by omega) (by simp only [Int.natAbs_neg]; omega)
      rw [h2M]
      exact ⟨hbdy_next, hfrz_next, U_doubling_step (by omega) hbdy_next hfrz_next⟩
def UCount (g : ℤ → ℤ → Bool) (R : ℕ) : ℕ :=
  ∑ p ∈ (@Finset.Icc ℤ _ Int.instLocallyFiniteOrder (-(R : ℤ)) (R : ℤ)) ×ˢ
    (@Finset.Icc ℤ _ Int.instLocallyFiniteOrder (-(R : ℤ)) (R : ℤ)), (g p.1 p.2).toNat

lemma UCount_widen {g : ℤ → ℤ → Bool} {R1 R2 : ℕ} (hle : R1 ≤ R2)
    (hsupp : ∀ x y : ℤ, R1 < x.natAbs + y.natAbs → g x y = false) :
    UCount g R2 = UCount g R1 := by
  unfold UCount
  symm
  apply Finset.sum_subset
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  · intro p _ hnot
    simp only [Finset.mem_product, Finset.mem_Icc] at hnot
    rw [hsupp p.1 p.2 (by omega)]; rfl

lemma UCount_quadrant_decomp {M : ℕ} (hM : 1 ≤ M) {g : ℤ → ℤ → Bool}
    (hsymm : (∀ x y : ℤ, g (-x) y = g x y) ∧
             (∀ x y : ℤ, g x (-y) = g x y) ∧
             (∀ x y : ℤ, g y x = g x y))
    (h0 : g 0 0 = true)
    (hdiag : ∀ x y : ℤ, x ≠ 0 → x.natAbs = y.natAbs → g x y = false) :
    let S := Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ) ×ˢ
             Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ)
    let Q := ∑ p ∈ S.filter (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs), (g p.1 p.2).toNat
    UCount g (M - 1) = 1 + 4 * Q := by
  intro S Q
  have hQR : ∑ p ∈ S.filter (fun p => 0 < p.1 ∧ p.2.natAbs < p.1.natAbs), (g p.1 p.2).toNat = Q := by
    apply Finset.sum_bij (fun p _ => (-p.1, p.2))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hp ⊢
      refine ⟨⟨⟨by omega, by omega⟩, hp.1.2⟩, by omega, by simp only [Int.natAbs_neg]; exact hp.2.2⟩
    · intro p1 _ p2 _ heq; ext <;> simp_all
    · intro q hq
      refine ⟨(-q.1, q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hq ⊢
      refine ⟨⟨⟨by omega, by omega⟩, hq.1.2⟩, by omega, by simp only [Int.natAbs_neg]; exact hq.2.2⟩
    · intro p _; exact congrArg Bool.toNat (hsymm.1 p.1 p.2).symm
  have hQU : ∑ p ∈ S.filter (fun p => 0 < p.2 ∧ p.1.natAbs < p.2.natAbs), (g p.1 p.2).toNat = Q := by
    rw [← hQR]
    apply Finset.sum_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2⟩
    · intro p1 _ p2 _ heq; ext <;> simp_all
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1, hq.2.2⟩
    · intro p _; exact congrArg Bool.toNat (hsymm.2.2 p.1 p.2).symm
  have hQD : ∑ p ∈ S.filter (fun p => p.2 < 0 ∧ p.1.natAbs < p.2.natAbs), (g p.1 p.2).toNat = Q := by
    rw [← hQU]
    apply Finset.sum_bij (fun p _ => (p.1, -p.2))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hp ⊢
      refine ⟨⟨hp.1.1, ⟨by omega, by omega⟩⟩, by omega, by simp only [Int.natAbs_neg]; exact hp.2.2⟩
    · intro p1 _ p2 _ heq; ext <;> simp_all
    · intro q hq
      refine ⟨(q.1, -q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hq ⊢
      refine ⟨⟨hq.1.1, ⟨by omega, by omega⟩⟩, by omega, by simp only [Int.natAbs_neg]; exact hq.2.2⟩
    · intro p _; exact congrArg Bool.toNat (hsymm.2.1 p.1 p.2).symm
  have hdiag_sum : ∑ p ∈ S.filter (fun p => p.1.natAbs = p.2.natAbs), (g p.1 p.2).toNat = 1 := by
    have hmem0 : (0, 0) ∈ S.filter (fun p => p.1.natAbs = p.2.natAbs) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S, Int.natAbs_zero]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, trivial⟩
    rw [Finset.sum_eq_single (0, 0)]
    · simp [h0]
    · intro p hp hp0
      simp only [Finset.mem_filter] at hp
      have hne : p.1 ≠ 0 := by
        intro h1; apply hp0; ext
        · exact h1
        · have : p.2.natAbs = 0 := by rw [← hp.2, h1]; rfl
          exact Int.natAbs_eq_zero.mp this
      rw [hdiag p.1 p.2 hne hp.2]; rfl
    · intro h; exact absurd hmem0 h
  unfold UCount
  change ∑ p ∈ S, (g p.1 p.2).toNat = 1 + 4 * Q
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.1.natAbs = p.2.natAbs), hdiag_sum]
  have hrest : S.filter (fun p => ¬ p.1.natAbs = p.2.natAbs) =
      (S.filter (fun p => p.2.natAbs < p.1.natAbs)) ∪ (S.filter (fun p => p.1.natAbs < p.2.natAbs)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨h1, h2⟩; rcases lt_or_gt_of_ne h2 with hlt | hgt; exact Or.inr ⟨h1, hlt⟩; exact Or.inl ⟨h1, hgt⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  rw [hrest, Finset.sum_union (by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega)]
  have hLR : S.filter (fun p => p.2.natAbs < p.1.natAbs) =
      (S.filter (fun p => 0 < p.1 ∧ p.2.natAbs < p.1.natAbs)) ∪
      (S.filter (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨h1, h2⟩; by_cases hp : 0 < p.1; exact Or.inl ⟨h1, hp, h2⟩; exact Or.inr ⟨h1, by omega, h2⟩
    · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
  have hUD : S.filter (fun p => p.1.natAbs < p.2.natAbs) =
      (S.filter (fun p => 0 < p.2 ∧ p.1.natAbs < p.2.natAbs)) ∪
      (S.filter (fun p => p.2 < 0 ∧ p.1.natAbs < p.2.natAbs)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨h1, h2⟩; by_cases hp : 0 < p.2; exact Or.inl ⟨h1, hp, h2⟩; exact Or.inr ⟨h1, by omega, h2⟩
    · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
  rw [hLR, Finset.sum_union (by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega)]
  rw [hUD, Finset.sum_union (by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega)]
  rw [hQR, hQU, hQD]
  omega

lemma UCount_Combine {M : ℕ} (hM : 2 ≤ M) {g : ℤ → ℤ → Bool}
    (hsupp : ∀ x y : ℤ, M ≤ x.natAbs + y.natAbs → g x y = false)
    (hsymm : (∀ x y : ℤ, g (-x) y = g x y) ∧
             (∀ x y : ℤ, g x (-y) = g x y) ∧
             (∀ x y : ℤ, g y x = g x y))
    (h0 : g 0 0 = true)
    (hdiag : ∀ x y : ℤ, x ≠ 0 → x.natAbs = y.natAbs → g x y = false) :
    UCount (Combine M g g) (2 * M - 1) = 4 * UCount g (M - 1) + 1 := by
  set S1 := Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ) ×ˢ
            Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ)
  set S2 := Finset.Icc (-((2 * M - 1 : ℕ) : ℤ)) ((2 * M - 1 : ℕ) : ℤ) ×ˢ
            Finset.Icc (-((2 * M - 1 : ℕ) : ℤ)) ((2 * M - 1 : ℕ) : ℤ)
  set H := Combine M g g
  have hHsymm := Combine_symm (M := M) hsymm hsymm
  have hQ_eq := UCount_quadrant_decomp (M := M) (by omega) hsymm h0 hdiag
  set Q := ∑ p ∈ S1.filter (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs), (g p.1 p.2).toNat
  change UCount g (M - 1) = 1 + 4 * Q at hQ_eq
  have hsplit : UCount H (2 * M - 1) =
      (∑ p ∈ S2.filter (fun p => p.1.natAbs + p.2.natAbs < M), (H p.1 p.2).toNat) +
      (∑ p ∈ S2.filter (fun p => ¬ p.1.natAbs + p.2.natAbs < M), (H p.1 p.2).toNat) := by
    unfold UCount
    exact (Finset.sum_filter_add_sum_filter_not S2 (fun p => p.1.natAbs + p.2.natAbs < M) _).symm
  have hsum_in : ∑ p ∈ S2.filter (fun p => p.1.natAbs + p.2.natAbs < M), (H p.1 p.2).toNat =
      UCount g (M - 1) := by
    have hset : S2.filter (fun p => p.1.natAbs + p.2.natAbs < M) =
        S1.filter (fun p => p.1.natAbs + p.2.natAbs < M) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S1, S2]; omega
    rw [hset]
    have hcongr : ∑ p ∈ S1.filter (fun p => p.1.natAbs + p.2.natAbs < M), (H p.1 p.2).toNat =
        ∑ p ∈ S1.filter (fun p => p.1.natAbs + p.2.natAbs < M), (g p.1 p.2).toNat := by
      apply Finset.sum_congr rfl; intro p hp
      simp only [Finset.mem_filter] at hp
      simp only [H, Combine, if_pos hp.2]
    rw [hcongr]
    unfold UCount
    rw [← Finset.sum_filter_add_sum_filter_not S1 (fun p => p.1.natAbs + p.2.natAbs < M)]
    have hz : ∑ p ∈ S1.filter (fun p => ¬ p.1.natAbs + p.2.natAbs < M), (g p.1 p.2).toNat = 0 := by
      apply Finset.sum_eq_zero; intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hsupp p.1 p.2 (by omega)]; rfl
    omega
  set S2out := S2.filter (fun p => ¬ p.1.natAbs + p.2.natAbs < M)
  set C := ∑ p ∈ S2out.filter (fun p => 0 < p.1 ∧ p.2.natAbs < p.1.natAbs), (H p.1 p.2).toNat
  have hsum_out : ∑ p ∈ S2out, (H p.1 p.2).toNat = 4 * C := by
    have hdiag0 : ∑ p ∈ S2out.filter (fun p => p.1.natAbs = p.2.natAbs), (H p.1 p.2).toNat = 0 := by
      apply Finset.sum_eq_zero; intro p hp
      simp only [Finset.mem_filter, S2out] at hp
      simp only [H, Combine, if_neg hp.1.2, if_pos hp.2]; rfl
    have hCL : ∑ p ∈ S2out.filter (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs), (H p.1 p.2).toNat = C := by
      apply Finset.sum_bij (fun p _ => (-p.1, p.2))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S2out, S2] at hp ⊢
        refine ⟨⟨⟨⟨by omega, by omega⟩, hp.1.1.2⟩, by simp only [Int.natAbs_neg]; exact hp.1.2⟩,
          by omega, by simp only [Int.natAbs_neg]; exact hp.2.2⟩
      · intro p1 _ p2 _ heq; ext <;> simp_all
      · intro q hq
        refine ⟨(-q.1, q.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S2out, S2] at hq ⊢
        refine ⟨⟨⟨⟨by omega, by omega⟩, hq.1.1.2⟩, by simp only [Int.natAbs_neg]; exact hq.1.2⟩,
          by omega, by simp only [Int.natAbs_neg]; exact hq.2.2⟩
      · intro p _; exact congrArg Bool.toNat (hHsymm.1 p.1 p.2).symm
    have hCU : ∑ p ∈ S2out.filter (fun p => 0 < p.2 ∧ p.1.natAbs < p.2.natAbs), (H p.1 p.2).toNat = C := by
      apply Finset.sum_bij (fun p _ => (p.2, p.1))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S2out, S2] at hp ⊢
        refine ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by omega⟩, hp.2.1, hp.2.2⟩
      · intro p1 _ p2 _ heq; ext <;> simp_all
      · intro q hq
        refine ⟨(q.2, q.1), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S2out, S2] at hq ⊢
        refine ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, by omega⟩, hq.2.1, hq.2.2⟩
      · intro p _; exact congrArg Bool.toNat (hHsymm.2.2 p.1 p.2).symm
    have hCD : ∑ p ∈ S2out.filter (fun p => p.2 < 0 ∧ p.1.natAbs < p.2.natAbs), (H p.1 p.2).toNat = C := by
      rw [← hCU]
      apply Finset.sum_bij (fun p _ => (p.1, -p.2))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S2out, S2] at hp ⊢
        refine ⟨⟨⟨hp.1.1.1, ⟨by omega, by omega⟩⟩, by simp only [Int.natAbs_neg]; exact hp.1.2⟩,
          by omega, by simp only [Int.natAbs_neg]; exact hp.2.2⟩
      · intro p1 _ p2 _ heq; ext <;> simp_all
      · intro q hq
        refine ⟨(q.1, -q.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S2out, S2] at hq ⊢
        refine ⟨⟨⟨hq.1.1.1, ⟨by omega, by omega⟩⟩, by simp only [Int.natAbs_neg]; exact hq.1.2⟩,
          by omega, by simp only [Int.natAbs_neg]; exact hq.2.2⟩
      · intro p _; exact congrArg Bool.toNat (hHsymm.2.1 p.1 p.2).symm
    rw [← Finset.sum_filter_add_sum_filter_not S2out (fun p => p.1.natAbs = p.2.natAbs), hdiag0, zero_add]
    have hrest : S2out.filter (fun p => ¬ p.1.natAbs = p.2.natAbs) =
        (S2out.filter (fun p => p.2.natAbs < p.1.natAbs)) ∪ (S2out.filter (fun p => p.1.natAbs < p.2.natAbs)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨h1, h2⟩; rcases lt_or_gt_of_ne h2 with hlt | hgt; exact Or.inr ⟨h1, hlt⟩; exact Or.inl ⟨h1, hgt⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
    rw [hrest, Finset.sum_union (by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega)]
    have hLR : S2out.filter (fun p => p.2.natAbs < p.1.natAbs) =
        (S2out.filter (fun p => 0 < p.1 ∧ p.2.natAbs < p.1.natAbs)) ∪
        (S2out.filter (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨h1, h2⟩; by_cases hp : 0 < p.1; exact Or.inl ⟨h1, hp, h2⟩; exact Or.inr ⟨h1, by omega, h2⟩
      · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
    have hUD : S2out.filter (fun p => p.1.natAbs < p.2.natAbs) =
        (S2out.filter (fun p => 0 < p.2 ∧ p.1.natAbs < p.2.natAbs)) ∪
        (S2out.filter (fun p => p.2 < 0 ∧ p.1.natAbs < p.2.natAbs)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨h1, h2⟩; by_cases hp : 0 < p.2; exact Or.inl ⟨h1, hp, h2⟩; exact Or.inr ⟨h1, by omega, h2⟩
      · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
    rw [hLR, Finset.sum_union (by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega)]
    rw [hUD, Finset.sum_union (by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega)]
    rw [hCL, hCU, hCD]
    omega
  have hCQ : C + Q = UCount g (M - 1) := by
    have hS1_split : UCount g (M - 1) =
        Q + ∑ p ∈ S1.filter (fun p => ¬ (p.1 < 0 ∧ p.2.natAbs < p.1.natAbs)), (g p.1 p.2).toNat := by
      unfold UCount
      exact (Finset.sum_filter_add_sum_filter_not S1 (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs) _).symm
    have hC_eq : C = ∑ p ∈ S1.filter (fun p => ¬ (p.1 < 0 ∧ p.2.natAbs < p.1.natAbs)), (g p.1 p.2).toNat := by
      set R1 := S2out.filter (fun p => 0 < p.1 ∧ p.2.natAbs < p.1.natAbs)
      set R2 := S1.filter (fun p => ¬ (p.1 < 0 ∧ p.2.natAbs < p.1.natAbs))
      change ∑ p ∈ R1, (H p.1 p.2).toNat = ∑ p ∈ R2, (g p.1 p.2).toNat
      rw [← Finset.sum_filter_add_sum_filter_not R1 (fun p => (p.1 - (M : ℤ)).natAbs + p.2.natAbs < M)]
      rw [← Finset.sum_filter_add_sum_filter_not R2 (fun p => p.1.natAbs + p.2.natAbs < M)]
      have hz1 : ∑ p ∈ R1.filter (fun p => ¬ (p.1 - (M : ℤ)).natAbs + p.2.natAbs < M), (H p.1 p.2).toNat = 0 := by
        apply Finset.sum_eq_zero; intro p hp
        simp only [Finset.mem_filter, R1, S2out] at hp
        dsimp only [H]
        rw [Combine_right_cone (M := M) (by omega) hp.1.2.1 hp.1.2.2, hsupp (p.1 - M) p.2 (by omega)]; rfl
      have hz2 : ∑ p ∈ R2.filter (fun p => ¬ p.1.natAbs + p.2.natAbs < M), (g p.1 p.2).toNat = 0 := by
        apply Finset.sum_eq_zero; intro p hp
        simp only [Finset.mem_filter] at hp
        rw [hsupp p.1 p.2 (by omega)]; rfl
      rw [hz1, hz2, add_zero, add_zero]
      apply Finset.sum_bij (fun p _ => (p.1 - (M : ℤ), p.2))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, R1, R2, S1, S2out, S2] at hp ⊢
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, hp.2⟩
      · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
      · intro q hq
        refine ⟨(q.1 + (M : ℤ), q.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, R1, R2, S1, S2out, S2] at hq ⊢
        refine ⟨⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      · intro p hp
        simp only [Finset.mem_filter, R1, S2out] at hp
        exact congrArg Bool.toNat (@Combine_right_cone M g g p.1 p.2 (by omega) hp.1.2.1 hp.1.2.2)
    omega
  rw [hsplit, hsum_in, hsum_out]
  omega

lemma UCount_pow2 (m : ℕ) : 3 * UCount (U (2 ^ m - 1)) (2 ^ m - 1) + 1 = 4 ^ (m + 1) := by
  induction m with
  | zero =>
    have h0 : UCount (U 0) 0 = 1 := by unfold UCount; rw [Finset.sum_product]; decide
    simp [h0]
  | succ m ih =>
    cases m with
    | zero =>
      have h1 : UCount (U 1) 1 = 5 := by unfold UCount; rw [Finset.sum_product]; decide
      simp [h1]
    | succ k =>
      set M : ℕ := 2 ^ (k + 1)
      have hM2 : 2 ≤ M := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ k + 1 by omega)
        simpa [M] using this
      have h2M : 2 ^ (k + 1 + 1) = 2 * M := by simp [M]; ring
      have hfn : U (2 * M - 1) = Combine M (U (M - 1)) (U (M - 1)) := by
        funext x y
        rw [show 2 * M - 1 = M + (M - 1) by omega]
        exact (U_master (k + 1) (by omega)).2.2 (M - 1) (by omega) x y
      have hstep : UCount (U (2 * M - 1)) (2 * M - 1) = 4 * UCount (U (M - 1)) (M - 1) + 1 := by
        rw [hfn]
        exact UCount_Combine hM2
          (fun x y hge => U_support (M - 1) x y (by omega))
          (U_symm (M - 1)) (U_origin_true (M - 1)) (U_diag_false (M - 1))
      rw [h2M, hstep]
      have hpow4 : 4 ^ (k + 1 + 1 + 1) = 4 * 4 ^ (k + 1 + 1) := by rw [pow_succ]; ring
      omega

abbrev Sym (f : ℤ → ℤ → Bool) : Prop :=
  (∀ x y : ℤ, f (-x) y = f x y) ∧ (∀ x y : ℤ, f x (-y) = f x y) ∧ (∀ x y : ℤ, f y x = f x y)

def rule (c n1 n2 n3 n4 : Bool) : Bool :=
  (507 : ℕ).testBit (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat))

lemma cell_succ (t : ℕ) (x y : ℤ) : cell 507 (t + 1) x y =
    rule (cell 507 t x y) (cell 507 t (x + 1) y) (cell 507 t (x - 1) y)
      (cell 507 t x (y + 1)) (cell 507 t x (y - 1)) := rfl

lemma rule_not (c n1 n2 n3 n4 : Bool) :
    rule (!c) (!n1) (!n2) (!n3) (!n4) =
      (if c then decide (n1.toNat + n2.toNat + n3.toNat + n4.toNat ≠ 3)
        else (n1 || n2 || n3 || n4)) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> rfl

lemma rule_false (n1 n2 n3 n4 : Bool) :
    rule false n1 n2 n3 n4 = !decide (n1.toNat + n2.toNat + n3.toNat + n4.toNat = 1) := by
  cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> rfl

lemma rule_or (n1 n2 n3 n4 : Bool) :
    rule (n1 || n2 || n3 || n4) n1 n2 n3 n4 = !(n1 && n2 && n3 && n4) := by
  cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> rfl

lemma block_ne_one (A B C D : Bool) :
    (!decide ((A || B).toNat + (C || D).toNat + (A || C).toNat + (B || D).toNat = 1)) = !false := by
  cases A <;> cases B <;> cases C <;> cases D <;> rfl

lemma sum_ne3 (n1 n2 n3 n4 : Bool) (h12 : ¬(n1 = true ∧ n2 = true))
    (h34 : ¬(n3 = true ∧ n4 = true)) :
    decide (n1.toNat + n2.toNat + n3.toNat + n4.toNat ≠ 3) = true := by
  revert h12 h34
  cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> simp

def Vn (f : ℤ → ℤ → Bool) (m n : ℕ) : Bool :=
  decide (m = 0 ∧ n = 0) ||
  (decide (m % 2 = 1 ∧ n % 2 = 0 ∧ n < m) && f (((m + 1) / 2 : ℕ) : ℤ) ((n / 2 : ℕ) : ℤ)) ||
  (decide (m % 2 = 0 ∧ n % 2 = 1 ∧ m < n) && f ((m / 2 : ℕ) : ℤ) (((n + 1) / 2 : ℕ) : ℤ))

def V (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool := Vn f x.natAbs y.natAbs

def W (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  V f x y || V f (x + 1) y || V f (x - 1) y || V f x (y + 1) || V f x (y - 1)

lemma f_abs {f : ℤ → ℤ → Bool} (hf : Sym f) (a b : ℤ) :
    f (a.natAbs : ℤ) (b.natAbs : ℤ) = f a b := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a <;>
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg b <;> simp [hf.1, hf.2.1]

lemma V_spec (f : ℤ → ℤ → Bool) (x y : ℤ) : V f x y = true ↔
    (x = 0 ∧ y = 0) ∨
    (x % 2 = 1 ∧ y % 2 = 0 ∧ y.natAbs < x.natAbs ∧
      f (((x.natAbs + 1) / 2 : ℕ) : ℤ) ((y.natAbs / 2 : ℕ) : ℤ) = true) ∨
    (x % 2 = 0 ∧ y % 2 = 1 ∧ x.natAbs < y.natAbs ∧
      f ((x.natAbs / 2 : ℕ) : ℤ) (((y.natAbs + 1) / 2 : ℕ) : ℤ) = true) := by
  have hx : x.natAbs % 2 = 1 ↔ x % 2 = 1 := by omega
  have hx0 : x.natAbs % 2 = 0 ↔ x % 2 = 0 := by omega
  have hy : y.natAbs % 2 = 1 ↔ y % 2 = 1 := by omega
  have hy0 : y.natAbs % 2 = 0 ↔ y % 2 = 0 := by omega
  simp only [V, Vn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hx, hx0, hy, hy0,
    Int.natAbs_eq_zero, and_assoc, or_assoc]

lemma V_false (f : ℤ → ℤ → Bool) (x y : ℤ)
    (h : ¬((x = 0 ∧ y = 0) ∨ (x % 2 = 1 ∧ y % 2 = 0 ∧ y.natAbs < x.natAbs) ∨
      (x % 2 = 0 ∧ y % 2 = 1 ∧ x.natAbs < y.natAbs))) : V f x y = false := by
  by_contra hv
  rw [Bool.not_eq_false] at hv
  apply h
  rcases (V_spec f x y).1 hv with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h1.1, h1.2.1, h1.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨h1.1, h1.2.1, h1.2.2.1⟩)

lemma V_shape (f : ℤ → ℤ → Bool) (x y : ℤ) (hv : V f x y = true) :
    (x = 0 ∧ y = 0) ∨ (x % 2 = 1 ∧ y % 2 = 0 ∧ y.natAbs < x.natAbs) ∨
      (x % 2 = 0 ∧ y % 2 = 1 ∧ x.natAbs < y.natAbs) := by
  rcases (V_spec f x y).1 hv with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h1.1, h1.2.1, h1.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨h1.1, h1.2.1, h1.2.2.1⟩)

lemma V_even (f : ℤ → ℤ → Bool) (x y : ℤ) (h : (x + y) % 2 = 0) :
    V f x y = decide (x = 0 ∧ y = 0) := by
  by_cases h0 : x = 0 ∧ y = 0
  · rw [decide_eq_true h0]; exact (V_spec f x y).2 (Or.inl h0)
  · rw [decide_eq_false h0]; exact V_false f x y (by omega)

lemma V_oe {f : ℤ → ℤ → Bool} (hf : Sym f) (x y a b : ℤ)
    (hx : x.natAbs + 1 = 2 * a.natAbs) (hy : y = 2 * b) :
    V f x y = (decide (b.natAbs < a.natAbs) && f a b) := by
  have e1 : (x.natAbs + 1) / 2 = a.natAbs := by omega
  have e2 : y.natAbs / 2 = b.natAbs := by omega
  have p1 : x.natAbs % 2 = 1 := by omega
  have p2 : y.natAbs % 2 = 0 := by omega
  have p3 : (y.natAbs < x.natAbs) ↔ b.natAbs < a.natAbs := by omega
  have p4 : ¬ (x.natAbs = 0 ∧ y.natAbs = 0) := by omega
  unfold V Vn
  rw [e1, e2, f_abs hf]
  simp [p1, p2, p3]
  intro h1 h2
  exfalso
  omega

lemma V_eo {f : ℤ → ℤ → Bool} (hf : Sym f) (x y a b : ℤ)
    (hx : x = 2 * a) (hy : y.natAbs + 1 = 2 * b.natAbs) :
    V f x y = (decide (a.natAbs < b.natAbs) && f a b) := by
  have e1 : (y.natAbs + 1) / 2 = b.natAbs := by omega
  have e2 : x.natAbs / 2 = a.natAbs := by omega
  have p1 : y.natAbs % 2 = 1 := by omega
  have p2 : x.natAbs % 2 = 0 := by omega
  have p3 : (x.natAbs < y.natAbs) ↔ a.natAbs < b.natAbs := by omega
  have p4 : ¬ (x.natAbs = 0 ∧ y.natAbs = 0) := by omega
  unfold V Vn
  rw [e1, e2, f_abs hf]
  simp [p1, p2, p3]
  intro h1 h2
  exfalso
  omega

lemma V_unit {f : ℤ → ℤ → Bool} (h10 : f 1 0 = true) (hf : Sym f) (x y : ℤ)
    (h : x.natAbs + y.natAbs = 1) : V f x y = true := by
  rcases (by omega : (x.natAbs = 1 ∧ y = 0) ∨ (x = 0 ∧ y.natAbs = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [V_oe hf x y 1 0 (by omega) (by omega)]; simp [h10]
  · rw [V_eo hf x y 0 1 (by omega) (by omega)]; simp [hf.2.2 1 0, h10]

lemma V_sym {f : ℤ → ℤ → Bool} (hf : Sym f) : Sym (V f) := by
  refine ⟨fun x y => by simp [V], fun x y => by simp [V], fun x y => ?_⟩
  have e1 := hf.2.2 ((y.natAbs / 2 : ℕ) : ℤ) (((x.natAbs + 1) / 2 : ℕ) : ℤ)
  have e2 := hf.2.2 (((y.natAbs + 1) / 2 : ℕ) : ℤ) ((x.natAbs / 2 : ℕ) : ℤ)
  rw [Bool.eq_iff_iff, V_spec, V_spec, e1, e2]
  tauto

lemma W_sym {f : ℤ → ℤ → Bool} (hf : Sym f) : Sym (W f) := by
  obtain ⟨h1, h2, h3⟩ := V_sym hf
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · unfold W
    rw [show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring]
    simp only [h1]
    cases V f x y <;> cases V f (x + 1) y <;> cases V f (x - 1) y <;> simp
  · unfold W
    rw [show -y + 1 = -(y - 1) by ring, show -y - 1 = -(y + 1) by ring]
    simp only [h2]
    cases V f x y <;> cases V f x (y + 1) <;> cases V f x (y - 1) <;> simp
  · unfold W
    rw [h3 x y, h3 x (y + 1), h3 x (y - 1), h3 (x + 1) y, h3 (x - 1) y]
    cases V f x y <;> cases V f (x + 1) y <;> cases V f (x - 1) y <;>
      cases V f x (y + 1) <;> cases V f x (y - 1) <;> rfl

lemma V_mono {f g : ℤ → ℤ → Bool} (hfg : ∀ a b : ℤ, f a b = true → g a b = true) (x y : ℤ)
    (h : V f x y = true) : V g x y = true := by
  rw [V_spec] at h ⊢
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, hfg _ _ h.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1, hfg _ _ h.2.2.2⟩)

lemma V_supp {f : ℤ → ℤ → Bool} {R : ℕ} (hR : 1 ≤ R)
    (hs : ∀ a b : ℤ, R < a.natAbs + b.natAbs → f a b = false) (x y : ℤ)
    (h : 2 * R ≤ x.natAbs + y.natAbs) : V f x y = false := by
  by_contra hv
  rw [Bool.not_eq_false] at hv
  rcases (V_spec f x y).1 hv with h1 | h1 | h1
  · omega
  · have := hs _ _ (by omega : R < (((x.natAbs + 1) / 2 : ℕ) : ℤ).natAbs +
      ((y.natAbs / 2 : ℕ) : ℤ).natAbs)
    rw [this] at h1; exact Bool.noConfusion h1.2.2.2
  · have := hs _ _ (by omega : R < ((x.natAbs / 2 : ℕ) : ℤ).natAbs +
      (((y.natAbs + 1) / 2 : ℕ) : ℤ).natAbs)
    rw [this] at h1; exact Bool.noConfusion h1.2.2.2

lemma step_even {f : ℤ → ℤ → Bool} (hf : Sym f) (h10 : f 1 0 = true) (x y : ℤ) :
    rule (!V f x y) (!V f (x + 1) y) (!V f (x - 1) y) (!V f x (y + 1)) (!V f x (y - 1)) =
      W f x y := by
  rw [rule_not]
  cases hv : V f x y
  · simp [W, hv]
  · have hW : W f x y = true := by simp [W, hv]
    rw [hW, if_pos rfl]
    rcases (V_shape f x y hv) with h0 | h0 | h0
    · obtain ⟨rfl, rfl⟩ := h0
      rw [V_unit h10 hf (0 + 1) 0 (by omega), V_unit h10 hf (0 - 1) 0 (by omega),
        V_unit h10 hf 0 (0 + 1) (by omega), V_unit h10 hf 0 (0 - 1) (by omega)]
      rfl
    · apply sum_ne3
      · rintro ⟨ha, hb⟩
        rw [V_even f (x + 1) y (by omega), decide_eq_true_eq] at ha
        rw [V_even f (x - 1) y (by omega), decide_eq_true_eq] at hb
        omega
      · rintro ⟨ha, hb⟩
        rw [V_even f x (y + 1) (by omega), decide_eq_true_eq] at ha
        rw [V_even f x (y - 1) (by omega), decide_eq_true_eq] at hb
        omega
    · apply sum_ne3
      · rintro ⟨ha, hb⟩
        rw [V_even f (x + 1) y (by omega), decide_eq_true_eq] at ha
        rw [V_even f (x - 1) y (by omega), decide_eq_true_eq] at hb
        omega
      · rintro ⟨ha, hb⟩
        rw [V_even f x (y + 1) (by omega), decide_eq_true_eq] at ha
        rw [V_even f x (y - 1) (by omega), decide_eq_true_eq] at hb
        omega

lemma W_odd {f : ℤ → ℤ → Bool} (hf : Sym f) (h10 : f 1 0 = true) (x y : ℤ)
    (h : (x + y) % 2 = 1) : W f x y = V f x y := by
  cases hv : V f x y
  · have key : ∀ x' y' : ℤ, (x' + y') % 2 = 0 → (x - x').natAbs + (y - y').natAbs = 1 →
        V f x' y' = false := by
      intro x' y' hp hd
      rw [V_even f x' y' hp]
      apply decide_eq_false
      rintro ⟨rfl, rfl⟩
      rw [V_unit h10 hf x y (by omega)] at hv
      exact Bool.noConfusion hv
    unfold W
    rw [hv, key (x + 1) y (by omega) (by omega), key (x - 1) y (by omega) (by omega),
      key x (y + 1) (by omega) (by omega), key x (y - 1) (by omega) (by omega)]
    rfl
  · unfold W
    rw [hv]
    simp

lemma W_of_nbr (f : ℤ → ℤ → Bool) (x y : ℤ) (h : V f x y = true) :
    W f (x + 1) y = true ∧ W f (x - 1) y = true ∧ W f x (y + 1) = true ∧
      W f x (y - 1) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [W, add_sub_cancel_right, sub_add_cancel, h, Bool.or_true, Bool.true_or]

lemma not_all_four (f : ℤ → ℤ → Bool) (x y : ℤ) (hp : (x + y) % 2 = 0)
    (h0 : ¬(x = 0 ∧ y = 0)) :
    (V f (x + 1) y && V f (x - 1) y && V f x (y + 1) && V f x (y - 1)) = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  have s1 := V_shape f _ _ h1
  have s2 := V_shape f _ _ h2
  have s3 := V_shape f _ _ h3
  have s4 := V_shape f _ _ h4
  rcases (by omega : (x % 2 = 0 ∧ y % 2 = 0) ∨ (x % 2 = 1 ∧ y % 2 = 1)) with hh | hh
  · have a1 : y.natAbs < (x + 1).natAbs := by omega
    have a2 : y.natAbs < (x - 1).natAbs := by omega
    have a3 : x.natAbs < (y + 1).natAbs := by omega
    have a4 : x.natAbs < (y - 1).natAbs := by omega
    omega
  · have a1 : (x + 1).natAbs < y.natAbs := by omega
    have a2 : (x - 1).natAbs < y.natAbs := by omega
    have a3 : (y + 1).natAbs < x.natAbs := by omega
    have a4 : (y - 1).natAbs < x.natAbs := by omega
    omega

lemma symm_reduce8 {F G : ℤ → ℤ → Bool} (hF : Sym F) (hG : Sym G)
    (h : ∀ x y : ℤ, 0 ≤ y → y ≤ x → F x y = G x y) : ∀ x y : ℤ, F x y = G x y := by
  have hq : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → F x y = G x y := by
    intro x y hx hy
    by_cases hxy : y ≤ x
    · exact h x y hy hxy
    · rw [hF.2.2 y x, hG.2.2 y x]; exact h y x hx (by omega)
  have hh : ∀ x y : ℤ, 0 ≤ y → F x y = G x y := by
    intro x y hy
    by_cases hx : 0 ≤ x
    · exact hq x y hx hy
    · rw [← hF.1 x y, ← hG.1 x y]; exact hq (-x) y (by omega) hy
  intro x y
  by_cases hy : 0 ≤ y
  · exact hh x y hy
  · rw [← hF.2.1 x y, ← hG.2.1 x y]; exact hh x (-y) (by omega)

lemma rule_nbr_sym {w : ℤ → ℤ → Bool} (h : Sym w) :
    Sym (fun x y => rule (w x y) (w (x + 1) y) (w (x - 1) y) (w x (y + 1)) (w x (y - 1))) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · show rule (w (-x) y) (w (-x + 1) y) (w (-x - 1) y) (w (-x) (y + 1)) (w (-x) (y - 1)) =
      rule (w x y) (w (x + 1) y) (w (x - 1) y) (w x (y + 1)) (w x (y - 1))
    rw [show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring]
    simp only [h1]
    unfold rule
    congr 1
    omega
  · show rule (w x (-y)) (w (x + 1) (-y)) (w (x - 1) (-y)) (w x (-y + 1)) (w x (-y - 1)) =
      rule (w x y) (w (x + 1) y) (w (x - 1) y) (w x (y + 1)) (w x (y - 1))
    rw [show -y + 1 = -(y - 1) by ring, show -y - 1 = -(y + 1) by ring]
    simp only [h2]
    unfold rule
    congr 1
    omega
  · show rule (w y x) (w (y + 1) x) (w (y - 1) x) (w y (x + 1)) (w y (x - 1)) =
      rule (w x y) (w (x + 1) y) (w (x - 1) y) (w x (y + 1)) (w x (y - 1))
    rw [h3 x y, h3 x (y + 1), h3 x (y - 1), h3 (x + 1) y, h3 (x - 1) y]
    unfold rule
    congr 1
    omega

lemma step_odd {f : ℤ → ℤ → Bool} (hf : Sym f) (h10 : f 1 0 = true)
    (hd : ∀ x y : ℤ, x ≠ 0 → x.natAbs = y.natAbs → f x y = false)
    (g : ℤ → ℤ → Bool) (hg : Sym g)
    (hgf : ∀ x y : ℤ, g x y = (f x y || decide ((f (x + 1) y).toNat + (f (x - 1) y).toNat +
      (f x (y + 1)).toNat + (f x (y - 1)).toNat = 1))) :
    ∀ x y : ℤ, rule (W f x y) (W f (x + 1) y) (W f (x - 1) y) (W f x (y + 1)) (W f x (y - 1)) =
      !V g x y := by
  have hF := rule_nbr_sym (W_sym hf)
  have hG : Sym (fun x y => !V g x y) := by
    obtain ⟨h1, h2, h3⟩ := V_sym hg
    exact ⟨fun x y => by show (!V g (-x) y) = !V g x y; rw [h1],
      fun x y => by show (!V g x (-y)) = !V g x y; rw [h2],
      fun x y => by show (!V g y x) = !V g x y; rw [h3]⟩
  refine symm_reduce8 hF hG ?_
  intro x y hy hyx
  show rule (W f x y) (W f (x + 1) y) (W f (x - 1) y) (W f x (y + 1)) (W f x (y - 1)) = !V g x y
  by_cases hp : (x + y) % 2 = 0
  · rw [W_odd hf h10 (x + 1) y (by omega), W_odd hf h10 (x - 1) y (by omega),
      W_odd hf h10 x (y + 1) (by omega), W_odd hf h10 x (y - 1) (by omega)]
    rw [V_even g x y hp]
    have hW : W f x y = (decide (x = 0 ∧ y = 0) || V f (x + 1) y || V f (x - 1) y ||
        V f x (y + 1) || V f x (y - 1)) := by
      unfold W; rw [V_even f x y hp]
    rw [hW]
    by_cases h0 : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h0
      rw [V_unit h10 hf (0 + 1) 0 (by omega), V_unit h10 hf (0 - 1) 0 (by omega),
        V_unit h10 hf 0 (0 + 1) (by omega), V_unit h10 hf 0 (0 - 1) (by omega)]
      rfl
    · rw [decide_eq_false h0, Bool.false_or, rule_or, not_all_four f x y hp h0]
  · rw [W_odd hf h10 x y (by omega)]
    cases hv : V f x y
    · rw [rule_false]
      rcases (by omega : (x % 2 = 1 ∧ y % 2 = 0) ∨ (x % 2 = 0 ∧ y % 2 = 1)) with
        ⟨px, py⟩ | ⟨px, py⟩
      · obtain ⟨a, ha⟩ : ∃ a : ℤ, x = 2 * a - 1 := ⟨(x + 1) / 2, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b : ℤ, y = 2 * b := ⟨y / 2, by omega⟩
        have hb0 : 0 ≤ b := by omega
        have hba : b < a := by omega
        have hfab : f a b = false := by
          have h := V_oe hf x y a b (by omega) hb
          rw [hv, decide_eq_true (by omega : b.natAbs < a.natAbs), Bool.true_and] at h
          exact h.symm
        have ha2 : 2 ≤ a := by
          by_contra hc
          have h1 : a = 1 ∧ b = 0 := by omega
          rw [h1.1, h1.2, h10] at hfab
          exact Bool.noConfusion hfab
        have c1 : V f (x + 1) y = false := V_false f _ _ (by omega)
        have c2 : V f (x - 1) y = false := V_false f _ _ (by omega)
        have c3 : V f x (y + 1) = false := V_false f _ _ (by omega)
        have c4 : V f x (y - 1) = false := V_false f _ _ (by omega)
        have d1 : V f (x + 1) (y + 1) = false := V_false f _ _ (by omega)
        have d2 : V f (x + 1) (y - 1) = false := V_false f _ _ (by omega)
        have d4 : V f (x - 1) (y - 1) = false := V_false f _ _ (by omega)
        have d3 : V f (x - 1) (y + 1) = false := by
          rw [V_eo hf (x - 1) (y + 1) (a - 1) (b + 1) (by omega) (by omega)]
          by_cases hbb : b + 1 = a
          · rw [hbb, hf.2.2 a (a - 1), show a - 1 = b by omega, hfab, Bool.and_false]
          · rw [decide_eq_false (by omega : ¬ ((a - 1).natAbs < (b + 1).natAbs)), Bool.false_and]
        have e1 : V f (x + 1 + 1) y = f (a + 1) b := by
          rw [V_oe hf (x + 1 + 1) y (a + 1) b (by omega) hb,
            decide_eq_true (by omega : b.natAbs < (a + 1).natAbs), Bool.true_and]
        have e2 : V f (x - 1 - 1) y = f (a - 1) b := by
          rw [V_oe hf (x - 1 - 1) y (a - 1) b (by omega) hb]
          by_cases hbb : b = a - 1
          · rw [hbb, hd (a - 1) (a - 1) (by omega) rfl, Bool.and_false]
          · rw [decide_eq_true (by omega : b.natAbs < (a - 1).natAbs), Bool.true_and]
        have e3 : V f x (y + 1 + 1) = f a (b + 1) := by
          rw [V_oe hf x (y + 1 + 1) a (b + 1) (by omega) (by omega)]
          by_cases hbb : b + 1 = a
          · rw [hbb, hd a a (by omega) rfl, Bool.and_false]
          · rw [decide_eq_true (by omega : (b + 1).natAbs < a.natAbs), Bool.true_and]
        have e4 : V f x (y - 1 - 1) = f a (b - 1) := by
          rw [V_oe hf x (y - 1 - 1) a (b - 1) (by omega) (by omega),
            decide_eq_true (by omega : (b - 1).natAbs < a.natAbs), Bool.true_and]
        have w1 : W f (x + 1) y = f (a + 1) b := by
          simp only [W, add_sub_cancel_right, hv, c1, d1, d2, e1, Bool.false_or, Bool.or_false]
        have w2 : W f (x - 1) y = f (a - 1) b := by
          simp only [W, sub_add_cancel, hv, c2, d3, d4, e2, Bool.false_or, Bool.or_false]
        have w3 : W f x (y + 1) = f a (b + 1) := by
          simp only [W, add_sub_cancel_right, hv, c3, d1, d3, e3, Bool.false_or, Bool.or_false]
        have w4 : W f x (y - 1) = f a (b - 1) := by
          simp only [W, sub_add_cancel, hv, c4, d2, d4, e4, Bool.false_or, Bool.or_false]
        rw [w1, w2, w3, w4, V_oe hg x y a b (by omega) hb,
          decide_eq_true (by omega : b.natAbs < a.natAbs), Bool.true_and, hgf a b, hfab,
          Bool.false_or]
      · obtain ⟨c, hc⟩ : ∃ c : ℤ, x = 2 * c := ⟨x / 2, by omega⟩
        obtain ⟨d, hdd⟩ : ∃ d : ℤ, y = 2 * d + 1 := ⟨(y - 1) / 2, by omega⟩
        have hd0 : 0 ≤ d := by omega
        have hdc : d < c := by omega
        have hg0 : V g x y = false := V_false g _ _ (by omega)
        have c1 : V f (x + 1) y = false := V_false f _ _ (by omega)
        have c2 : V f (x - 1) y = false := V_false f _ _ (by omega)
        have c3 : V f x (y + 1) = false := V_false f _ _ (by omega)
        have c4 : V f x (y - 1) = false := V_false f _ _ (by omega)
        have e1 : V f (x + 1 + 1) y = false := V_false f _ _ (by omega)
        have e4 : V f x (y - 1 - 1) = false := V_false f _ _ (by omega)
        have d1 : V f (x + 1) (y + 1) = f (c + 1) (d + 1) := by
          rw [V_oe hf (x + 1) (y + 1) (c + 1) (d + 1) (by omega) (by omega),
            decide_eq_true (by omega : (d + 1).natAbs < (c + 1).natAbs), Bool.true_and]
        have d2 : V f (x + 1) (y - 1) = f (c + 1) d := by
          rw [V_oe hf (x + 1) (y - 1) (c + 1) d (by omega) (by omega),
            decide_eq_true (by omega : d.natAbs < (c + 1).natAbs), Bool.true_and]
        have d3 : V f (x - 1) (y + 1) = f c (d + 1) := by
          rw [V_oe hf (x - 1) (y + 1) c (d + 1) (by omega) (by omega)]
          by_cases hbb : d + 1 = c
          · rw [hbb, hd c c (by omega) rfl, Bool.and_false]
          · rw [decide_eq_true (by omega : (d + 1).natAbs < c.natAbs), Bool.true_and]
        have d4 : V f (x - 1) (y - 1) = f c d := by
          rw [V_oe hf (x - 1) (y - 1) c d (by omega) (by omega),
            decide_eq_true (by omega : d.natAbs < c.natAbs), Bool.true_and]
        have e2 : V f (x - 1 - 1) y = true → f c d = true := by
          intro h
          rw [V_eo hf (x - 1 - 1) y (c - 1) (d + 1) (by omega) (by omega)] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨h1, h2⟩ := h
          have e : d + 1 = c := by omega
          rw [e, hf.2.2 c (c - 1)] at h2
          rw [show d = c - 1 by omega]
          exact h2
        have e3 : V f x (y + 1 + 1) = true → f (c + 1) (d + 1) = true := by
          intro h
          rw [V_eo hf x (y + 1 + 1) c (d + 1 + 1) hc (by omega)] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨h1, h2⟩ := h
          have e : d + 1 = c := by omega
          rw [e, hf.2.2 (c + 1) c] at h2
          rw [e]
          exact h2
        have w1 : W f (x + 1) y = (f (c + 1) (d + 1) || f (c + 1) d) := by
          simp only [W, add_sub_cancel_right, hv, c1, d1, d2, e1, Bool.false_or, Bool.or_false]
        have w4 : W f x (y - 1) = (f (c + 1) d || f c d) := by
          simp only [W, sub_add_cancel, hv, c4, d2, d4, e4, Bool.false_or, Bool.or_false]
        have w2 : W f (x - 1) y = (f c (d + 1) || f c d) := by
          simp only [W, sub_add_cancel, hv, c2, d3, d4, Bool.false_or, Bool.or_false]
          cases hE : V f (x - 1 - 1) y
          · rfl
          · rw [e2 hE]; simp
        have w3 : W f x (y + 1) = (f (c + 1) (d + 1) || f c (d + 1)) := by
          simp only [W, add_sub_cancel_right, hv, c3, d1, d3, Bool.false_or, Bool.or_false]
          cases hE : V f x (y + 1 + 1)
          · simp
          · rw [e3 hE]; simp
        rw [w1, w2, w3, w4, hg0]
        exact block_ne_one _ _ _ _
    · have hw := W_of_nbr f x y hv
      rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
      have hg1 : V g x y = true := V_mono (fun a b h => by rw [hgf, h]; rfl) x y hv
      rw [hg1]
      rfl

lemma cell1 (x y : ℤ) : cell 507 1 x y = !decide (x.natAbs + y.natAbs = 1) := by
  by_cases hb : x.natAbs ≤ 2 ∧ y.natAbs ≤ 2
  · have h1 : -2 ≤ x := by omega
    have h2 : x ≤ 2 := by omega
    have h3 : -2 ≤ y := by omega
    have h4 : y ≤ 2 := by omega
    clear hb
    interval_cases x <;> interval_cases y <;> decide +kernel
  · have a0 : ¬(x = 0 ∧ y = 0) := by omega
    have a1 : ¬(x + 1 = 0 ∧ y = 0) := by omega
    have a2 : ¬(x - 1 = 0 ∧ y = 0) := by omega
    have a3 : ¬(x = 0 ∧ y + 1 = 0) := by omega
    have a4 : ¬(x = 0 ∧ y - 1 = 0) := by omega
    have a5 : ¬(x.natAbs + y.natAbs = 1) := by omega
    show rule (decide (x = 0 ∧ y = 0)) (decide (x + 1 = 0 ∧ y = 0)) (decide (x - 1 = 0 ∧ y = 0))
      (decide (x = 0 ∧ y + 1 = 0)) (decide (x = 0 ∧ y - 1 = 0)) = _
    rw [decide_eq_false a0, decide_eq_false a1, decide_eq_false a2, decide_eq_false a3,
      decide_eq_false a4, decide_eq_false a5]
    rfl

lemma cell2 (x y : ℤ) : cell 507 2 x y = W (U 1) x y := by
  by_cases hb : x.natAbs ≤ 3 ∧ y.natAbs ≤ 3
  · have h1 : -3 ≤ x := by omega
    have h2 : x ≤ 3 := by omega
    have h3 : -3 ≤ y := by omega
    have h4 : y ≤ 3 := by omega
    clear hb
    interval_cases x <;> interval_cases y <;> decide +kernel
  · have e : ∀ x' y' : ℤ, (x - x').natAbs + (y - y').natAbs ≤ 1 →
        cell 507 1 x' y' = true := by
      intro x' y' h
      rw [cell1, decide_eq_false (by omega : ¬(x'.natAbs + y'.natAbs = 1))]
      rfl
    have v : ∀ x' y' : ℤ, (x - x').natAbs + (y - y').natAbs ≤ 1 →
        V (U 1) x' y' = false := by
      intro x' y' h
      exact V_supp (R := 1) le_rfl (fun a b hab => U_support 1 a b hab) x' y' (by omega)
    show cell 507 (1 + 1) x y = _
    rw [cell_succ, e x y (by omega), e (x + 1) y (by omega), e (x - 1) y (by omega),
      e x (y + 1) (by omega), e x (y - 1) (by omega)]
    unfold W
    rw [v x y (by omega), v (x + 1) y (by omega), v (x - 1) y (by omega),
      v x (y + 1) (by omega), v x (y - 1) (by omega)]
    rfl

lemma U_one_zero (j : ℕ) (hj : 1 ≤ j) : U j 1 0 = true :=
  U_axis_true j 1 (by simpa using hj)

lemma U_step (j : ℕ) (x y : ℤ) : U (j + 1) x y = (U j x y ||
    decide ((U j (x + 1) y).toNat + (U j (x - 1) y).toNat + (U j x (y + 1)).toNat +
      (U j x (y - 1)).toNat = 1)) := rfl

lemma odd_of_even (j : ℕ) (hj : 1 ≤ j) (t : ℕ)
    (h : ∀ x y : ℤ, cell 507 t x y = W (U j) x y) :
    ∀ x y : ℤ, cell 507 (t + 1) x y = !V (U (j + 1)) x y := by
  intro x y
  rw [cell_succ, h x y, h (x + 1) y, h (x - 1) y, h x (y + 1), h x (y - 1)]
  exact step_odd (U_symm j) (U_one_zero j hj) (U_diag_false j) (U (j + 1)) (U_symm (j + 1))
    (U_step j) x y

lemma even_of_odd (j : ℕ) (hj : 1 ≤ j) (t : ℕ)
    (h : ∀ x y : ℤ, cell 507 t x y = !V (U j) x y) :
    ∀ x y : ℤ, cell 507 (t + 1) x y = W (U j) x y := by
  intro x y
  rw [cell_succ, h x y, h (x + 1) y, h (x - 1) y, h x (y + 1), h x (y - 1)]
  exact step_even (U_symm j) (U_one_zero j hj) x y

lemma main_inv (j : ℕ) : (∀ x y : ℤ, cell 507 (2 * j + 2) x y = W (U (j + 1)) x y) ∧
    (∀ x y : ℤ, cell 507 (2 * j + 3) x y = !V (U (j + 2)) x y) := by
  induction j with
  | zero => exact ⟨cell2, odd_of_even 1 le_rfl 2 cell2⟩
  | succ j ih =>
    have he : ∀ x y : ℤ, cell 507 (2 * (j + 1) + 2) x y = W (U (j + 1 + 1)) x y := by
      intro x y
      rw [show 2 * (j + 1) + 2 = (2 * j + 3) + 1 by ring]
      exact even_of_odd (j + 2) (by omega) (2 * j + 3) ih.2 x y
    refine ⟨he, fun x y => ?_⟩
    rw [show 2 * (j + 1) + 3 = (2 * (j + 1) + 2) + 1 by ring]
    exact odd_of_even (j + 2) (by omega) (2 * (j + 1) + 2) he x y

lemma onCount_odd (t : ℕ) (g : ℤ → ℤ → Bool) (hc : ∀ x y : ℤ, cell 507 t x y = !g x y) :
    onCount 507 t + UCount g t = (2 * t + 1) ^ 2 := by
  unfold onCount UCount
  rw [← Finset.sum_product']
  have hbij : ∑ p ∈ Finset.range (2 * t + 1) ×ˢ Finset.range (2 * t + 1),
      (if cell 507 t ((p.1 : ℤ) - (t : ℤ)) ((p.2 : ℤ) - (t : ℤ)) then 1 else 0) =
      ∑ q ∈ Finset.Icc (-(t : ℤ)) (t : ℤ) ×ˢ Finset.Icc (-(t : ℤ)) (t : ℤ),
      (!(g q.1 q.2)).toNat := by
    apply Finset.sum_bij (fun p _ => ((p.1 : ℤ) - (t : ℤ), (p.2 : ℤ) - (t : ℤ)))
    · intro p hp; simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega
    · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_Icc] at hq
      refine ⟨((q.1 + (t : ℤ)).toNat, (q.2 + (t : ℤ)).toNat), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]; omega
      · ext <;> simp <;> omega
    · intro p _
      rw [hc]
      cases g ((p.1 : ℤ) - (t : ℤ)) ((p.2 : ℤ) - (t : ℤ)) <;> rfl
  rw [hbij, ← Finset.sum_add_distrib]
  have hone : ∀ q ∈ Finset.Icc (-(t : ℤ)) (t : ℤ) ×ˢ Finset.Icc (-(t : ℤ)) (t : ℤ),
      (!(g q.1 q.2)).toNat + (g q.1 q.2).toNat = 1 := by
    intro q _; cases g q.1 q.2 <;> rfl
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product]
  have hcard : (Finset.Icc (-(t : ℤ)) (t : ℤ)).card = 2 * t + 1 := by
    rw [Int.card_Icc]; omega
  rw [hcard, sq]

lemma UCount_V {f : ℤ → ℤ → Bool} (hf : Sym f) (h00 : f 0 0 = true)
    (hd : ∀ x y : ℤ, x ≠ 0 → x.natAbs = y.natAbs → f x y = false) (R : ℕ) (hR : 1 ≤ R) :
    UCount (V f) (2 * R - 1) = UCount f R := by
  have hV := UCount_quadrant_decomp (M := 2 * R) (by omega) (V_sym hf)
    ((V_spec f 0 0).2 (Or.inl ⟨rfl, rfl⟩))
    (fun x y hx hxy => V_false f x y (by omega))
  have hU := UCount_quadrant_decomp (M := R + 1) (by omega) hf h00 hd
  simp only [Nat.add_sub_cancel] at hU
  dsimp only at hV
  rw [hV, hU]
  congr 2
  symm
  apply Finset.sum_bij_ne_zero (fun p _ _ => (2 * p.1 + 1, 2 * p.2))
  · intro p hp _
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  · intro p1 _ _ p2 _ _ heq
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  · intro q hq hne
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    have hv : V f q.1 q.2 = true := by
      cases h : V f q.1 q.2
      · rw [h] at hne; exact absurd rfl hne
      · rfl
    rcases (V_spec f q.1 q.2).1 hv with h1 | h1 | h1
    · omega
    · have hfa := h1.2.2.2
      have e1 : (((q.1.natAbs + 1) / 2 : ℕ) : ℤ) = (((q.1 - 1) / 2).natAbs : ℤ) := by omega
      have e2 : ((q.2.natAbs / 2 : ℕ) : ℤ) = ((q.2 / 2).natAbs : ℤ) := by omega
      rw [e1, e2, f_abs hf] at hfa
      refine ⟨((q.1 - 1) / 2, q.2 / 2), ?_, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
      · show (f ((q.1 - 1) / 2) (q.2 / 2)).toNat ≠ 0
        rw [hfa]; decide
      · ext <;> simp <;> omega
    · omega
  · intro p hp _
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    show (f p.1 p.2).toNat = (V f (2 * p.1 + 1) (2 * p.2)).toNat
    rw [V_oe hf (2 * p.1 + 1) (2 * p.2) p.1 p.2 (by omega) rfl,
      decide_eq_true (by omega : p.2.natAbs < p.1.natAbs), Bool.true_and]

lemma tip_sum (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ) (hc : c ∈ s) :
    ∑ p ∈ s, (if p = c then 1 else 0) = 1 := by
  rw [Finset.sum_ite_eq' s c (fun _ => 1), if_pos hc]

lemma U_pow_tip (m : ℕ) (hm : 1 ≤ m) :
    UCount (U (2 ^ m)) (2 ^ m) = UCount (U (2 ^ m - 1)) (2 ^ m - 1) + 4 := by
  obtain ⟨_, _, hmast⟩ := U_master m hm
  have hM : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  generalize 2 ^ m = M at hmast hM ⊢
  have hU : ∀ x y : ℤ, U M x y = (U (M - 1) x y ||
      decide ((x.natAbs = M ∧ y = 0) ∨ (x = 0 ∧ y.natAbs = M))) := by
    intro x y
    have h := hmast 0 (by omega) x y
    rw [Nat.add_zero] at h
    rw [h]
    unfold Combine
    by_cases h1 : x.natAbs + y.natAbs < M
    · rw [if_pos h1, decide_eq_false
        (by omega : ¬((x.natAbs = M ∧ y = 0) ∨ (x = 0 ∧ y.natAbs = M))), Bool.or_false]
    · rw [if_neg h1, U_support (M - 1) x y (by omega), Bool.false_or]
      by_cases h2 : x.natAbs = y.natAbs
      · rw [if_pos h2, decide_eq_false
          (by omega : ¬((x.natAbs = M ∧ y = 0) ∨ (x = 0 ∧ y.natAbs = M)))]
      · rw [if_neg h2]
        by_cases h3 : y.natAbs < x.natAbs
        · rw [if_pos h3]
          by_cases h4 : 0 < x
          · rw [if_pos h4]
            show decide (x - (M : ℤ) = 0 ∧ y = 0) = _
            exact decide_eq_decide.2 (by omega)
          · rw [if_neg h4]
            show decide (x + (M : ℤ) = 0 ∧ y = 0) = _
            exact decide_eq_decide.2 (by omega)
        · rw [if_neg h3]
          by_cases h4 : 0 < y
          · rw [if_pos h4]
            show decide (x = 0 ∧ y - (M : ℤ) = 0) = _
            exact decide_eq_decide.2 (by omega)
          · rw [if_neg h4]
            show decide (x = 0 ∧ y + (M : ℤ) = 0) = _
            exact decide_eq_decide.2 (by omega)
  have key : ∀ a b : ℤ, (decide ((a.natAbs = M ∧ b = 0) ∨ (a = 0 ∧ b.natAbs = M))).toNat =
      (if (a, b) = ((M : ℤ), (0 : ℤ)) then 1 else 0) +
      (if (a, b) = (-(M : ℤ), (0 : ℤ)) then 1 else 0) +
      (if (a, b) = ((0 : ℤ), (M : ℤ)) then 1 else 0) +
      (if (a, b) = ((0 : ℤ), -(M : ℤ)) then 1 else 0) := by
    intro a b
    simp only [Prod.mk.injEq]
    by_cases ht : (a.natAbs = M ∧ b = 0) ∨ (a = 0 ∧ b.natAbs = M)
    · rw [decide_eq_true ht]; split_ifs <;> first | rfl | omega
    · rw [decide_eq_false ht]; split_ifs <;> first | rfl | omega
  have hsplit : ∀ p : ℤ × ℤ, (U M p.1 p.2).toNat = (U (M - 1) p.1 p.2).toNat +
      ((if p = ((M : ℤ), (0 : ℤ)) then 1 else 0) +
      (if p = (-(M : ℤ), (0 : ℤ)) then 1 else 0) +
      (if p = ((0 : ℤ), (M : ℤ)) then 1 else 0) +
      (if p = ((0 : ℤ), -(M : ℤ)) then 1 else 0)) := by
    rintro ⟨a, b⟩
    show (U M a b).toNat = (U (M - 1) a b).toNat + _
    rw [hU, ← key a b]
    cases hu : U (M - 1) a b
    · simp
    · have hn : ¬ (M - 1 < a.natAbs + b.natAbs) := by
        intro h
        rw [U_support (M - 1) a b h] at hu
        exact Bool.noConfusion hu
      rw [decide_eq_false (by omega : ¬((a.natAbs = M ∧ b = 0) ∨ (a = 0 ∧ b.natAbs = M)))]
      rfl
  have e1 : UCount (U M) M = UCount (U (M - 1)) M + 4 := by
    unfold UCount
    rw [Finset.sum_congr rfl (fun p _ => hsplit p), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      tip_sum, tip_sum, tip_sum, tip_sum]
    all_goals (simp only [Finset.mem_product, Finset.mem_Icc]; omega)
  rw [e1, UCount_widen (R1 := M - 1) (R2 := M) (by omega)
    (fun x y h => U_support (M - 1) x y h)]

lemma a_closed (m : ℕ) :
    (a (m + 2) : ℚ) = (11 * (4 : ℚ) ^ (m + 2) - 12 * (2 : ℚ) ^ (m + 2) - 8) / 3 := by
  have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h21 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have h22 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  obtain ⟨j, hj2⟩ : ∃ j : ℕ, j + 2 = 2 ^ (m + 1) := ⟨2 ^ (m + 1) - 2, by omega⟩
  have ht : 2 ^ (m + 2) - 1 = 2 * j + 3 := by omega
  have h1 := onCount_odd (2 * j + 3) (V (U (j + 2))) (main_inv j).2
  have h2 := UCount_V (U_symm (j + 2)) (U_origin_true (j + 2)) (U_diag_false (j + 2)) (j + 2)
    (by omega)
  rw [show 2 * (j + 2) - 1 = 2 * j + 3 by omega] at h2
  rw [hj2] at h1 h2
  have h3 := U_pow_tip (m + 1) (by omega)
  have h4 := UCount_pow2 (m + 1)
  rw [h2, h3] at h1
  have h44 : (4 : ℕ) ^ (m + 1 + 1) = 16 * (2 ^ m) ^ 2 := by
    have e : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [e, ← pow_mul]; ring
  rw [h44] at h4
  have hK : 2 * (2 * j + 3) + 1 + 1 = 8 * 2 ^ m := by omega
  unfold a
  rw [ht]
  generalize UCount (U (2 ^ (m + 1) - 1)) (2 ^ (m + 1) - 1) = cnt at h1 h4
  generalize onCount 507 (2 * j + 3) = N at h1 ⊢
  have hK' : ((2 * (2 * j + 3) + 1 : ℕ) : ℚ) = 8 * (2 : ℚ) ^ m - 1 := by
    have h : ((2 * (2 * j + 3) + 1 + 1 : ℕ) : ℚ) = ((8 * 2 ^ m : ℕ) : ℚ) := by rw [hK]
    push_cast at h ⊢
    linarith
  have q1 : (N : ℚ) + ((cnt : ℚ) + 4) = (8 * (2 : ℚ) ^ m - 1) ^ 2 := by
    have h : ((N + (cnt + 4) : ℕ) : ℚ) = (((2 * (2 * j + 3) + 1) ^ 2 : ℕ) : ℚ) := by rw [h1]
    rw [Nat.cast_pow, hK'] at h
    push_cast at h
    linarith
  have q4 : 3 * (cnt : ℚ) + 1 = 16 * ((2 : ℚ) ^ m) ^ 2 := by exact_mod_cast h4
  have p4 : (4 : ℚ) ^ (m + 2) = 16 * ((2 : ℚ) ^ m) ^ 2 := by
    have e : (4 : ℚ) = 2 ^ 2 := by norm_num
    rw [e, ← pow_mul]; ring
  have p2 : (2 : ℚ) ^ (m + 2) = 4 * (2 : ℚ) ^ m := by ring
  rw [p4, p2]
  push_cast
  have q5 : (N : ℚ) = (8 * (2 : ℚ) ^ m - 1) ^ 2 - cnt - 4 := by linarith
  have q6 : (cnt : ℚ) = (16 * ((2 : ℚ) ^ m) ^ 2 - 1) / 3 := by linarith
  rw [q5, q6]
  ring

lemma a_zero : a 0 = 1 := by unfold a onCount; decide

lemma a_one : a 1 = 5 := by unfold a onCount; decide

lemma a_rec (k : ℕ) :
    (a (k + 5) : ℚ) = 7 * a (k + 4) - 14 * a (k + 3) + 8 * a (k + 2) := by
  have h5 : (a (k + 5) : ℚ) = (11 * (4 : ℚ) ^ (k + 5) - 12 * (2 : ℚ) ^ (k + 5) - 8) / 3 :=
    a_closed (k + 3)
  have h4 : (a (k + 4) : ℚ) = (11 * (4 : ℚ) ^ (k + 4) - 12 * (2 : ℚ) ^ (k + 4) - 8) / 3 :=
    a_closed (k + 2)
  have h3 : (a (k + 3) : ℚ) = (11 * (4 : ℚ) ^ (k + 3) - 12 * (2 : ℚ) ^ (k + 3) - 8) / 3 :=
    a_closed (k + 1)
  have h2 : (a (k + 2) : ℚ) = (11 * (4 : ℚ) ^ (k + 2) - 12 * (2 : ℚ) ^ (k + 2) - 8) / 3 :=
    a_closed k
  rw [h5, h4, h3, h2]
  ring

lemma gf_eq :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : PowerSeries ℚ) =
      1 - 2 * X + 19 * X ^ 2 - 18 * X ^ 3 - 8 * X ^ 4 := by
  set P : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hfac : ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : PowerSeries ℚ) =
      1 - 7 * X + 14 * X ^ 2 - 8 * X ^ 3 := by ring
  rw [hfac]
  have hexp : P * (1 - 7 * X + 14 * X ^ 2 - 8 * X ^ 3) =
      P - C (7 : ℚ) * (P * X ^ 1) + C (14 : ℚ) * (P * X ^ 2) - C (8 : ℚ) * (P * X ^ 3) := by
    have h7 : C (7 : ℚ) = (7 : PowerSeries ℚ) := map_ofNat C 7
    have h14 : C (14 : ℚ) = (14 : PowerSeries ℚ) := map_ofNat C 14
    have h8 : C (8 : ℚ) = (8 : PowerSeries ℚ) := map_ofNat C 8
    rw [h7, h14, h8]; ring
  rw [hexp]
  have hrhs : (1 - 2 * X + 19 * X ^ 2 - 18 * X ^ 3 - 8 * X ^ 4 : PowerSeries ℚ) =
      1 - C (2 : ℚ) * X ^ 1 + C (19 : ℚ) * X ^ 2 - C (18 : ℚ) * X ^ 3 - C (8 : ℚ) * X ^ 4 := by
    have h2 : C (2 : ℚ) = (2 : PowerSeries ℚ) := map_ofNat C 2
    have h19 : C (19 : ℚ) = (19 : PowerSeries ℚ) := map_ofNat C 19
    have h18 : C (18 : ℚ) = (18 : PowerSeries ℚ) := map_ofNat C 18
    have h8 : C (8 : ℚ) = (8 : PowerSeries ℚ) := map_ofNat C 8
    rw [h2, h19, h18, h8, pow_one]
  rw [hrhs]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_one, PowerSeries.coeff_X_pow, PowerSeries.coeff_C, PowerSeries.coeff_mk, P]
  have ha0 : (a 0 : ℚ) = 1 := by rw [a_zero]; norm_num
  have ha1 : (a 1 : ℚ) = 5 := by rw [a_one]; norm_num
  have ha2 : (a 2 : ℚ) = 40 := by have h := a_closed 0; norm_num at h; exact h
  have ha3 : (a 3 : ℚ) = 200 := by have h := a_closed 1; norm_num at h; exact h
  have ha4 : (a 4 : ℚ) = 872 := by have h := a_closed 2; norm_num at h; exact h
  match n with
  | 0 => simp [ha0]
  | 1 => simp [ha1, ha0]; norm_num
  | 2 => simp [ha2, ha1, ha0]; norm_num
  | 3 => simp [ha3, ha2, ha1, ha0]; norm_num
  | 4 => simp [ha4, ha3, ha2, ha1]; norm_num
  | n + 5 =>
    have h := a_rec n
    have e1 : n + 5 - 1 = n + 4 := rfl
    have e2 : n + 5 - 2 = n + 3 := rfl
    have e3 : n + 5 - 3 = n + 2 := rfl
    simp [e1, e2, e3]
    linarith

end OMA.OeisA272586

theorem OMA.solution : type_of% @OMA.S_oeis_a272586.main := by
  refine ⟨?_, ?_, OMA.OeisA272586.gf_eq⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    exact OMA.OeisA272586.a_closed m
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 5 := ⟨n - 5, by omega⟩
    exact OMA.OeisA272586.a_rec k
