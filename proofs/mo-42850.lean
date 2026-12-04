import OMAStatements.S_mo_42850
import Mathlib

namespace OMA.X_mo_42850
open OMA.S_mo_42850

def A : Plane := !₂[0, 10]
def Lp : Plane := !₂[-1, 0]
def Rp : Plane := !₂[1, 0]
def B : Plane := !₂[0, 0]

def left : Fin 3 → Plane := ![A, Lp, B]
def right : Fin 3 → Plane := ![A, Rp, B]

theorem dist2 (a b c d : ℝ) : dist (!₂[a, b] : Plane) !₂[c, d] = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem fits_iff (p : Fin 3 → Plane) (h : fits left right p) :
    ∃ x : ℝ, p 0 = A ∧ p 1 = !₂[x, 0] ∧ p 2 = B := by
  obtain ⟨s0, -, h0⟩ := h 0
  obtain ⟨s1, -, h1⟩ := h 1
  obtain ⟨s2, -, h2⟩ := h 2
  refine ⟨2 * s1 - 1, ?_, ?_, ?_⟩
  · rw [h0]; simp only [left, right, Matrix.cons_val_zero]; rw [← add_smul]; simp
  · rw [h1]; simp only [left, right, Matrix.cons_val_one, Lp, Rp]
    ext i; fin_cases i <;> simp <;> ring
  · rw [h2]; simp only [left, right]
    have : (![A, Lp, B] : Fin 3 → Plane) 2 = B := rfl
    have h' : (![A, Rp, B] : Fin 3 → Plane) 2 = B := rfl
    rw [this, h', ← add_smul]; simp

theorem e0 (p : Fin 3 → Plane) (x : ℝ) (h0 : p 0 = A) (h1 : p 1 = !₂[x, 0]) :
    edgeLength p 0 = Real.sqrt (x ^ 2 + 100) := by
  simp only [edgeLength]
  have a : p (Fin.castSucc (0 : Fin 2)) = A := h0
  have b : p (Fin.succ (0 : Fin 2)) = !₂[x, 0] := h1
  rw [a, b, A, dist2]; congr 1; ring

theorem e1 (p : Fin 3 → Plane) (x : ℝ) (h1 : p 1 = !₂[x, 0]) (h2 : p 2 = B) :
    edgeLength p 1 = |x| := by
  simp only [edgeLength]
  have a : p (Fin.castSucc (1 : Fin 2)) = !₂[x, 0] := h1
  have b : p (Fin.succ (1 : Fin 2)) = B := h2
  rw [a, b, B, dist2]
  rw [show (x - 0) ^ 2 + (0 - 0 : ℝ) ^ 2 = x ^ 2 by ring, Real.sqrt_sq_eq_abs]

def p0 : Fin 3 → Plane := ![A, B, B]

theorem p0_fits : fits left right p0 := by
  intro i
  fin_cases i
  · exact ⟨0, ⟨le_refl _, zero_le_one⟩, by simp [p0, left, right]⟩
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [p0, left, right, Matrix.cons_val_one, Matrix.cons_val_zero, B, Lp, Rp]
    ext i; fin_cases i <;> simp <;> norm_num
  · refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
    show B = (1 - 0) • B + (0 : ℝ) • B
    simp

theorem sqrt_ge (x : ℝ) : 10 ≤ Real.sqrt (x ^ 2 + 100) := by
  rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by nlinarith)

end OMA.X_mo_42850

open OMA.S_mo_42850 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42850.main) := by
  intro h
  have hd : ∀ i : Fin 3, i ≠ 0 → i ≠ Fin.last 2 → OMA.X_mo_42850.left i ≠ OMA.X_mo_42850.right i := by
    intro i h0 h2
    fin_cases i
    · exact absurd rfl h0
    · intro heq
      have := congrArg (fun v : Plane => v 0) heq
      simp [OMA.X_mo_42850.left, OMA.X_mo_42850.right, OMA.X_mo_42850.Lp, OMA.X_mo_42850.Rp] at this
      norm_num at this
    · exact absurd rfl h2
  have key := (h 2 (by norm_num) OMA.X_mo_42850.left OMA.X_mo_42850.right hd).1
  have huniq : ∃! q, minimax OMA.X_mo_42850.left OMA.X_mo_42850.right q := by
    refine ⟨(OMA.X_mo_42850.p0, 10), ⟨⟨OMA.X_mo_42850.p0_fits, ?_⟩, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · show edgeLength OMA.X_mo_42850.p0 0 ≤ 10
        rw [OMA.X_mo_42850.e0 OMA.X_mo_42850.p0 0 rfl (by simp [OMA.X_mo_42850.p0, OMA.X_mo_42850.B])]
        rw [show (0 : ℝ) ^ 2 + 100 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      · show edgeLength OMA.X_mo_42850.p0 1 ≤ 10
        rw [OMA.X_mo_42850.e1 OMA.X_mo_42850.p0 0 (by simp [OMA.X_mo_42850.p0, OMA.X_mo_42850.B]) rfl]; norm_num
    · rintro p t ⟨hf, hb⟩
      obtain ⟨x, h0, h1, -⟩ := OMA.X_mo_42850.fits_iff p hf
      have := hb 0
      rw [OMA.X_mo_42850.e0 p x h0 h1] at this
      exact le_trans (OMA.X_mo_42850.sqrt_ge x) this
    · rintro ⟨p, t⟩ ⟨⟨hf, hb⟩, hmin⟩
      have ht1 : t ≤ 10 := by
        apply hmin OMA.X_mo_42850.p0 10
        refine ⟨OMA.X_mo_42850.p0_fits, ?_⟩
        intro i
        fin_cases i
        · show edgeLength OMA.X_mo_42850.p0 0 ≤ 10
          rw [OMA.X_mo_42850.e0 OMA.X_mo_42850.p0 0 rfl (by simp [OMA.X_mo_42850.p0, OMA.X_mo_42850.B])]
          rw [show (0 : ℝ) ^ 2 + 100 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        · show edgeLength OMA.X_mo_42850.p0 1 ≤ 10
          rw [OMA.X_mo_42850.e1 OMA.X_mo_42850.p0 0 (by simp [OMA.X_mo_42850.p0, OMA.X_mo_42850.B]) rfl]; norm_num
      obtain ⟨x, h0, h1, h2⟩ := OMA.X_mo_42850.fits_iff p hf
      have hb0 := hb 0
      rw [OMA.X_mo_42850.e0 p x h0 h1] at hb0
      have ht2 : 10 ≤ t := le_trans (OMA.X_mo_42850.sqrt_ge x) hb0
      have hx : x = 0 := by
        have h3 : Real.sqrt (x ^ 2 + 100) ≤ Real.sqrt (10 ^ 2) := by
          rw [Real.sqrt_sq (by norm_num)]; linarith
        have h4 := (Real.sqrt_le_sqrt_iff (by positivity)).1 h3
        nlinarith
      have ht : t = 10 := le_antisymm ht1 ht2
      subst hx; subst ht
      refine Prod.ext ?_ rfl
      funext i
      fin_cases i
      · show p 0 = OMA.X_mo_42850.p0 0
        exact h0
      · show p 1 = OMA.X_mo_42850.p0 1
        rw [h1]; rfl
      · show p 2 = OMA.X_mo_42850.p0 2
        exact h2
  obtain ⟨p, t, hf, heq, -⟩ := key huniq
  obtain ⟨x, h0, h1, h2⟩ := OMA.X_mo_42850.fits_iff p hf
  have a := heq 0
  have b := heq 1
  rw [OMA.X_mo_42850.e0 p x h0 h1] at a
  rw [OMA.X_mo_42850.e1 p x h1 h2] at b
  have c : Real.sqrt (x ^ 2 + 100) = Real.sqrt (x ^ 2) := by rw [a, ← b, Real.sqrt_sq_eq_abs]
  have d : (Real.sqrt (x ^ 2 + 100)) ^ 2 = (Real.sqrt (x ^ 2)) ^ 2 := by rw [c]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at d
  linarith
