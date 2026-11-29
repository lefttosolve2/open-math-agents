import OMAStatements.S_mo_500240

-- Problem: farthest pairs and the smallest enclosing circle (MathOverflow 500240)
-- Upstream: statements/mo-500240.lean (declaration OMA.S_mo_500240.main)
-- Credit: @marcusbuffett
-- Disproof: S = {A, B, C, D} with A = (0, 5), B = (4, -3), C = (-4, -3), D = (0, -4).
-- The circle of radius 5 about the origin is the smallest enclosing circle: the origin is the
-- convex combination (6 A + 5 B + 5 C) / 16, so for any centre c,
-- 6 |cA|^2 + 5 |cB|^2 + 5 |cC|^2 = 16 |c|^2 + 400 >= 400 and some point is at distance >= 5.
-- The only farthest pair is {A, D} (distance 9; the other squared distances are at most 80),
-- and D lies strictly inside the circle.

namespace OMA.P500240

open OMA.S_mo_500240

abbrev P2 := EuclideanSpace ℝ (Fin 2)

theorem dist_sq (x y : P2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

theorem dist_eq_of_sq (x y : P2) (d : ℝ) (hd : 0 ≤ d)
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = d ^ 2) : dist x y = d := by
  have h2 := dist_sq x y
  rw [h] at h2
  have h0 := dist_nonneg (x := x) (y := y)
  nlinarith [sq_nonneg (dist x y - d), sq_nonneg (dist x y + d)]

noncomputable def A : P2 := !₂[0, 5]
noncomputable def B : P2 := !₂[4, -3]
noncomputable def C : P2 := !₂[-4, -3]
noncomputable def D : P2 := !₂[0, -4]
noncomputable def O : P2 := !₂[0, 0]

noncomputable def S : Finset P2 := {A, B, C, D}

@[simp] theorem A0 : A 0 = 0 := rfl
@[simp] theorem A1 : A 1 = 5 := rfl
@[simp] theorem B0 : B 0 = 4 := rfl
@[simp] theorem B1 : B 1 = -3 := rfl
@[simp] theorem C0 : C 0 = -4 := rfl
@[simp] theorem C1 : C 1 = -3 := rfl
@[simp] theorem D0 : D 0 = 0 := rfl
@[simp] theorem D1 : D 1 = -4 := rfl
@[simp] theorem O0 : O 0 = 0 := rfl
@[simp] theorem O1 : O 1 = 0 := rfl

theorem enclosing : IsSmallestEnclosingCircle S O 5 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    have key : ∀ x : P2, (x 0 - O 0) ^ 2 + (x 1 - O 1) ^ 2 ≤ 25 → dist x O ≤ 5 := by
      intro x hx
      have h := dist_sq x O
      have h0 := dist_nonneg (x := x) (y := O)
      nlinarith
    rcases hx with rfl | rfl | rfl | rfl <;> apply key <;> simp <;> norm_num
  · intro c r h
    have hA := h A (by simp [S])
    have hB := h B (by simp [S])
    have hC := h C (by simp [S])
    have nA := dist_nonneg (x := A) (y := c)
    have nB := dist_nonneg (x := B) (y := c)
    have nC := dist_nonneg (x := C) (y := c)
    by_contra hr
    rw [not_le] at hr
    have qA : dist A c ^ 2 < 25 := by
      have := lt_of_le_of_lt hA hr
      nlinarith
    have qB : dist B c ^ 2 < 25 := by
      have := lt_of_le_of_lt hB hr
      nlinarith
    have qC : dist C c ^ 2 < 25 := by
      have := lt_of_le_of_lt hC hr
      nlinarith
    have e : 6 * dist A c ^ 2 + 5 * dist B c ^ 2 + 5 * dist C c ^ 2 =
        16 * (c 0 ^ 2 + c 1 ^ 2) + 400 := by
      rw [dist_sq, dist_sq, dist_sq]
      simp only [A0, A1, B0, B1, C0, C1]
      ring
    linarith [sq_nonneg (c 0), sq_nonneg (c 1)]

end OMA.P500240

open OMA.P500240 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500240.main) := by
  intro h
  obtain ⟨p, hp, q, hq, hmax, hpc, hqc⟩ := h S ⟨A, by simp [S]⟩ O 5 enclosing
  have hAD := hmax A (by simp [S]) D (by simp [S])
  have dAD : dist A D = 9 := dist_eq_of_sq A D 9 (by norm_num) (by norm_num)
  rw [dAD] at hAD
  have dD : dist D O = 4 := dist_eq_of_sq D O 4 (by norm_num) (by norm_num)
  have notD : ∀ x : EuclideanSpace ℝ (Fin 2), dist x O = 5 → x ≠ D := by
    rintro x hx rfl
    rw [dD] at hx
    norm_num at hx
  have hp' := notD p hpc
  have hq' := notD q hqc
  have spq := dist_sq p q
  have npq := dist_nonneg (x := p) (y := q)
  have small : (p 0 - q 0) ^ 2 + (q 1 - p 1) ^ 2 ≤ 80 := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hp' | exact absurd rfl hq' | norm_num
  nlinarith
