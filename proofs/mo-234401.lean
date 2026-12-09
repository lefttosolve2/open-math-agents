import OMAStatements.S_mo_234401

open OMA.S_mo_234401
open scoped Matrix

namespace OMA.P_mo_234401

abbrev V3 := Fin 3 → ℝ
abbrev M3 := Fin 3 → Fin 3 → ℝ

def cr (u v : V3) : V3 := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
def dt (u v : V3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def mv (A : M3) (v : V3) : V3 := fun i => A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2

theorem cr0 (u v : V3) : cr u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
theorem cr1 (u v : V3) : cr u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
theorem cr2 (u v : V3) : cr u v 2 = u 0 * v 1 - u 1 * v 0 := rfl
theorem mv_apply (A : M3) (v : V3) (i : Fin 3) :
    mv A v i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 := rfl

theorem v3_ext {u v : V3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem dt_self_ne {w : V3} (h : w ≠ 0) : dt w w ≠ 0 := by
  intro h0
  unfold dt at h0
  apply h
  have a0 : w 0 * w 0 = 0 := by
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]
  have a1 : w 1 * w 1 = 0 := by
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]
  have a2 : w 2 * w 2 = 0 := by
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]
  exact v3_ext (by simpa using mul_self_eq_zero.mp a0) (by simpa using mul_self_eq_zero.mp a1)
    (by simpa using mul_self_eq_zero.mp a2)

theorem sym_dt (A : M3) (hA : ∀ i j, A i j = A j i) (p q : V3) :
    dt p (mv A q) = dt q (mv A p) := by
  simp only [dt, mv_apply]
  rw [hA 1 0, hA 2 0, hA 2 1]
  ring

theorem dt_cr_l (u v : V3) : dt (cr u v) u = 0 := by
  simp only [dt, cr0, cr1, cr2]
  ring

theorem dt_cr_r (u v : V3) : dt (cr u v) v = 0 := by
  simp only [dt, cr0, cr1, cr2]
  ring

theorem dt_zero_r (u : V3) : dt u 0 = 0 := by
  simp [dt]

/-- A vector orthogonal to the three vectors of a basis vanishes. -/
theorem basis_zero (b0 b1 b2 w : V3) (hdet : dt b0 (cr b1 b2) ≠ 0) (h0 : dt b0 w = 0)
    (h1 : dt b1 w = 0) (h2 : dt b2 w = 0) : w = 0 := by
  have e0 : dt b0 (cr b1 b2) * w 0 =
      cr b1 b2 0 * dt b0 w + cr b2 b0 0 * dt b1 w + cr b0 b1 0 * dt b2 w := by
    simp only [dt, cr0, cr1, cr2]
    ring
  have e1 : dt b0 (cr b1 b2) * w 1 =
      cr b1 b2 1 * dt b0 w + cr b2 b0 1 * dt b1 w + cr b0 b1 1 * dt b2 w := by
    simp only [dt, cr0, cr1, cr2]
    ring
  have e2 : dt b0 (cr b1 b2) * w 2 =
      cr b1 b2 2 * dt b0 w + cr b2 b0 2 * dt b1 w + cr b0 b1 2 * dt b2 w := by
    simp only [dt, cr0, cr1, cr2]
    ring
  rw [h0, h1, h2] at e0 e1 e2
  simp only [mul_zero, add_zero] at e0 e1 e2
  exact v3_ext (by simpa using (mul_eq_zero.mp e0).resolve_left hdet)
    (by simpa using (mul_eq_zero.mp e1).resolve_left hdet)
    (by simpa using (mul_eq_zero.mp e2).resolve_left hdet)

/-- If `v ≠ 0` is orthogonal to `a`, `b`, `c`, then the triple product of `a, b, c` vanishes. -/
theorem trip_zero (a b c v : V3) (hv : v ≠ 0) (ha : dt a v = 0) (hb : dt b v = 0)
    (hc : dt c v = 0) : dt (cr a b) c = 0 := by
  by_contra h
  apply hv
  refine basis_zero a b c v ?_ ha hb hc
  have : dt a (cr b c) = dt (cr a b) c := by
    simp only [dt, cr0, cr1, cr2]
    ring
  rw [this]
  exact h

/-- The cross product vanishes: then `(w·w) z = (w·z) w`. -/
theorem par_of_cr (w z : V3) (h : cr w z = 0) (k : Fin 3) :
    dt w w * z k = dt w z * w k := by
  have h0 : cr w z 0 = 0 := by rw [h]; rfl
  have h1 : cr w z 1 = 0 := by rw [h]; rfl
  have h2 : cr w z 2 = 0 := by rw [h]; rfl
  rw [cr0] at h0
  rw [cr1] at h1
  rw [cr2] at h2
  fin_cases k
  · show dt w w * z 0 = dt w z * w 0
    simp only [dt]
    linear_combination w 2 * h1 - w 1 * h2
  · show dt w w * z 1 = dt w z * w 1
    simp only [dt]
    linear_combination w 0 * h2 - w 2 * h0
  · show dt w w * z 2 = dt w z * w 2
    simp only [dt]
    linear_combination w 1 * h0 - w 0 * h1

theorem caseII_alg (b1 c1 e1 f1 g1 b2 c2 e2 f2 g2 p q r : ℝ)
    (hF : ∀ x, dt (cr (mv ![![0, b1, c1], ![b1, e1, f1], ![c1, f1, g1]] x)
      (mv ![![0, b2, c2], ![b2, e2, f2], ![c2, f2, g2]] x))
      (mv ![![0, 0, 0], ![0, p, q], ![0, q, r]] x) = 0)
    (hΔ : b1 * c2 - b2 * c1 ≠ 0) : p = 0 ∧ q = 0 ∧ r = 0 := by
  have h1 := hF ![1, 1, 0]
  have h2 := hF ![0, 1, 0]
  have h3 := hF ![1, 0, 1]
  have h4 := hF ![0, 0, 1]
  have h5 := hF ![1, 1, 1]
  have h6 := hF ![0, 1, 1]
  simp only [dt, cr, mv, Matrix.cons_val] at h1 h2 h3 h4 h5 h6
  have ep : (b1 * c2 - b2 * c1) * p = 0 := by linear_combination h2 - h1
  have er : (b1 * c2 - b2 * c1) * r = 0 := by linear_combination h4 - h3
  have es : (b1 * c2 - b2 * c1) * (p + 2 * q + r) = 0 := by linear_combination h6 - h5
  have hp := (mul_eq_zero.mp ep).resolve_left hΔ
  have hr := (mul_eq_zero.mp er).resolve_left hΔ
  have hs := (mul_eq_zero.mp es).resolve_left hΔ
  refine ⟨hp, ?_, hr⟩
  linarith

theorem caseI_alg (a1 c1 e1 f1 g1 a2 c2 e2 f2 g2 p q r : ℝ)
    (hF : ∀ x, dt (cr (mv ![![a1, 0, c1], ![0, e1, f1], ![c1, f1, g1]] x)
      (mv ![![a2, 0, c2], ![0, e2, f2], ![c2, f2, g2]] x))
      (mv ![![0, 0, 0], ![0, p, q], ![0, q, r]] x) = 0)
    (hΔ : a1 * c2 - a2 * c1 ≠ 0) (hne : ¬ (p = 0 ∧ q = 0 ∧ r = 0)) :
    e1 = 0 ∧ f1 = 0 ∧ e2 = 0 ∧ f2 = 0 ∧ p = 0 ∧ q = 0 := by
  have h1 := hF ![1, 1, 0]
  have h2 := hF ![-1, 1, 0]
  have h3 := hF ![1, 0, 1]
  have h4 := hF ![-1, 0, 1]
  have h5 := hF ![0, 0, 1]
  simp only [dt, cr, mv, Matrix.cons_val] at h1 h2 h3 h4 h5
  have ep : (a1 * c2 - a2 * c1) * p = 0 := by linear_combination (-1/2 : ℝ) * (h1 + h2)
  have eq' : (a1 * c2 - a2 * c1) * q = 0 := by linear_combination (-1/2 : ℝ) * (h3 + h4 - 2 * h5)
  have hp := (mul_eq_zero.mp ep).resolve_left hΔ
  have hq := (mul_eq_zero.mp eq').resolve_left hΔ
  subst hp hq
  have hr : r ≠ 0 := fun h => hne ⟨rfl, rfl, h⟩
  have k1 := hF ![0, 0, 1]
  have k2 := hF ![1, 0, 1]
  have k3 := hF ![0, 1, 1]
  have k4 := hF ![1, 1, 1]
  simp only [dt, cr, mv, Matrix.cons_val] at k1 k2 k3 k4
  have g00 : r * (c1 * f2 - f1 * c2) = 0 := by linear_combination k1
  have g10 : r * (a1 * f2 - f1 * a2) = 0 := by linear_combination k2 - k1
  have g01 : r * (c1 * e2 - e1 * c2) = 0 := by linear_combination k3 - k1
  have g11 : r * (a1 * e2 - e1 * a2) = 0 := by linear_combination k4 - k2 - k3 + k1
  have m00 := (mul_eq_zero.mp g00).resolve_left hr
  have m10 := (mul_eq_zero.mp g10).resolve_left hr
  have m01 := (mul_eq_zero.mp g01).resolve_left hr
  have m11 := (mul_eq_zero.mp g11).resolve_left hr
  have he1 : (a1 * c2 - a2 * c1) * e1 = 0 := by linear_combination c1 * m11 - a1 * m01
  have he2 : (a1 * c2 - a2 * c1) * e2 = 0 := by linear_combination c2 * m11 - a2 * m01
  have hf1 : (a1 * c2 - a2 * c1) * f1 = 0 := by linear_combination c1 * m10 - a1 * m00
  have hf2 : (a1 * c2 - a2 * c1) * f2 = 0 := by linear_combination c2 * m10 - a2 * m00
  exact ⟨(mul_eq_zero.mp he1).resolve_left hΔ, (mul_eq_zero.mp hf1).resolve_left hΔ,
    (mul_eq_zero.mp he2).resolve_left hΔ, (mul_eq_zero.mp hf2).resolve_left hΔ, rfl, rfl⟩


theorem all_ij {P : Fin 3 → Fin 3 → Prop} (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2) (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) :
    ∀ i j, P i j := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

theorem m3_ext {M N : M3} (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2) (h20 : M 2 0 = N 2 0)
    (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N := by
  funext i j
  exact all_ij (P := fun i j => M i j = N i j) h00 h01 h02 h10 h11 h12 h20 h21 h22 i j

def G (b : Fin 3 → V3) (A : M3) : M3 := fun i j => dt (b i) (mv A (b j))

def comb (b : Fin 3 → V3) (x : V3) : V3 := fun k => x 0 * b 0 k + x 1 * b 1 k + x 2 * b 2 k

theorem mv_G (b : Fin 3 → V3) (A : M3) (x : V3) :
    mv (G b A) x = fun i => dt (b i) (mv A (comb b x)) := by
  funext i
  simp only [mv_apply, G, dt, comb]
  ring

theorem trip_change (b : Fin 3 → V3) (a a' a'' : V3) :
    dt (cr (fun i => dt (b i) a) (fun i => dt (b i) a')) (fun i => dt (b i) a'') =
      dt (b 0) (cr (b 1) (b 2)) * dt (cr a a') a'' := by
  simp only [dt, cr0, cr1, cr2]
  ring

theorem hF_change (A B C : M3) (b : Fin 3 → V3)
    (hF : ∀ y, dt (cr (mv A y) (mv B y)) (mv C y) = 0) (x : V3) :
    dt (cr (mv (G b A) x) (mv (G b B) x)) (mv (G b C) x) = 0 := by
  rw [mv_G, mv_G, mv_G, trip_change, hF, mul_zero]

theorem G_sym (b : Fin 3 → V3) (A : M3) (hA : ∀ i j, A i j = A j i) (i j : Fin 3) :
    G b A i j = G b A j i := sym_dt A hA (b i) (b j)

theorem G_zero (b : Fin 3 → V3) (hdet : dt (b 0) (cr (b 1) (b 2)) ≠ 0) (C : M3)
    (h : ∀ i j, G b C i j = 0) : ∀ i j, C i j = 0 := by
  have hcol : ∀ j, mv C (b j) = 0 := fun j =>
    basis_zero (b 0) (b 1) (b 2) _ hdet (h 0 j) (h 1 j) (h 2 j)
  intro i j
  have hrow : C i = 0 := by
    refine basis_zero (b 0) (b 1) (b 2) _ hdet ?_ ?_ ?_
    · have := congrFun (hcol 0) i
      rw [mv_apply, Pi.zero_apply] at this
      simp only [dt]
      linear_combination this
    · have := congrFun (hcol 1) i
      rw [mv_apply, Pi.zero_apply] at this
      simp only [dt]
      linear_combination this
    · have := congrFun (hcol 2) i
      rw [mv_apply, Pi.zero_apply] at this
      simp only [dt]
      linear_combination this
  rw [hrow, Pi.zero_apply]

theorem dt_zero_l (u : V3) : dt 0 u = 0 := by
  simp [dt]

theorem dt_comm (u v : V3) : dt u v = dt v u := by
  simp only [dt]
  ring

theorem caseI (A B C : M3) (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (hC : ∀ i j, C i j = C j i) (x0 : V3)
    (hF : ∀ y, dt (cr (mv A y) (mv B y)) (mv C y) = 0) (hCx : mv C x0 = 0)
    (hCne : ¬ ∀ i j, C i j = 0) (hn : cr x0 (cr (mv A x0) (mv B x0)) ≠ 0) :
    ∃ l : V3, l ≠ 0 ∧ mv A l = 0 ∧ mv B l = 0 ∧ mv C l = 0 := by
  let b : Fin 3 → V3 := ![x0, cr (mv A x0) (mv B x0), cr x0 (cr (mv A x0) (mv B x0))]
  have hdet : dt (b 0) (cr (b 1) (b 2)) ≠ 0 := by
    have : dt (b 0) (cr (b 1) (b 2)) =
        dt (cr x0 (cr (mv A x0) (mv B x0))) (cr x0 (cr (mv A x0) (mv B x0))) := by
      show dt x0 (cr (cr (mv A x0) (mv B x0)) (cr x0 (cr (mv A x0) (mv B x0)))) =
        dt (cr x0 (cr (mv A x0) (mv B x0))) (cr x0 (cr (mv A x0) (mv B x0)))
      generalize cr (mv A x0) (mv B x0) = d
      simp only [dt, cr0, cr1, cr2]
      ring
    rw [this]
    exact dt_self_ne hn
  have hF' := hF_change A B C b hF
  have hA10 : G b A 1 0 = 0 := dt_cr_l (mv A x0) (mv B x0)
  have hB10 : G b B 1 0 = 0 := dt_cr_r (mv A x0) (mv B x0)
  have hA01 : G b A 0 1 = 0 := by rw [G_sym b A hA]; exact hA10
  have hB01 : G b B 0 1 = 0 := by rw [G_sym b B hB]; exact hB10
  have hC0 : ∀ i, G b C i 0 = 0 := fun i => by
    show dt (b i) (mv C x0) = 0
    rw [hCx]
    exact dt_zero_r _
  have hC0' : ∀ i, G b C 0 i = 0 := fun i => by rw [G_sym b C hC]; exact hC0 i
  have hΔ : G b A 0 0 * G b B 2 0 - G b B 0 0 * G b A 2 0 ≠ 0 := by
    have : G b A 0 0 * G b B 2 0 - G b B 0 0 * G b A 2 0 =
        -dt (cr x0 (cr (mv A x0) (mv B x0))) (cr x0 (cr (mv A x0) (mv B x0))) := by
      show dt x0 (mv A x0) * dt (cr x0 (cr (mv A x0) (mv B x0))) (mv B x0) -
          dt x0 (mv B x0) * dt (cr x0 (cr (mv A x0) (mv B x0))) (mv A x0) =
        -dt (cr x0 (cr (mv A x0) (mv B x0))) (cr x0 (cr (mv A x0) (mv B x0)))
      generalize mv A x0 = u
      generalize mv B x0 = v
      simp only [dt, cr0, cr1, cr2]
      ring
    rw [this]
    exact neg_ne_zero.mpr (dt_self_ne hn)
  have eA : (![![G b A 0 0, 0, G b A 2 0], ![0, G b A 1 1, G b A 2 1],
      ![G b A 2 0, G b A 2 1, G b A 2 2]] : M3) = G b A :=
    m3_ext rfl hA01.symm (G_sym b A hA 2 0) hA10.symm rfl (G_sym b A hA 2 1) rfl rfl rfl
  have eB : (![![G b B 0 0, 0, G b B 2 0], ![0, G b B 1 1, G b B 2 1],
      ![G b B 2 0, G b B 2 1, G b B 2 2]] : M3) = G b B :=
    m3_ext rfl hB01.symm (G_sym b B hB 2 0) hB10.symm rfl (G_sym b B hB 2 1) rfl rfl rfl
  have eC : (![![0, 0, 0], ![0, G b C 1 1, G b C 2 1],
      ![0, G b C 2 1, G b C 2 2]] : M3) = G b C :=
    m3_ext (hC0 0).symm (hC0' 1).symm (hC0' 2).symm (hC0 1).symm rfl (G_sym b C hC 2 1)
      (hC0 2).symm rfl rfl
  have key := caseI_alg (G b A 0 0) (G b A 2 0) (G b A 1 1) (G b A 2 1) (G b A 2 2)
    (G b B 0 0) (G b B 2 0) (G b B 1 1) (G b B 2 1) (G b B 2 2)
    (G b C 1 1) (G b C 2 1) (G b C 2 2) (fun x => by rw [eA, eB, eC]; exact hF' x) hΔ
    (by
      rintro ⟨h1, h2, h3⟩
      apply hCne
      apply G_zero b hdet C
      exact all_ij (P := fun i j => G b C i j = 0) (hC0 0) (hC0' 1) (hC0' 2) (hC0 1) h1
        (by rw [G_sym b C hC]; exact h2) (hC0 2) h2 h3)
  obtain ⟨he1, hf1, he2, hf2, hp, hq⟩ := key
  refine ⟨cr (mv A x0) (mv B x0), ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hn
    rw [h0]
    exact v3_ext (by simp [cr0]) (by simp [cr1]) (by simp [cr2])
  · exact basis_zero (b 0) (b 1) (b 2) _ hdet hA01 he1 hf1
  · exact basis_zero (b 0) (b 1) (b 2) _ hdet hB01 he2 hf2
  · exact basis_zero (b 0) (b 1) (b 2) _ hdet (hC0' 1) hp hq

theorem caseII (A B C : M3) (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (hC : ∀ i j, C i j = C j i) (x0 : V3)
    (hF : ∀ y, dt (cr (mv A y) (mv B y)) (mv C y) = 0) (hCx : mv C x0 = 0)
    (hCne : ¬ ∀ i j, C i j = 0) (hd0 : cr (mv A x0) (mv B x0) ≠ 0)
    (hn : cr x0 (cr (mv A x0) (mv B x0)) = 0) : False := by
  have hx0 : x0 ≠ 0 := by
    intro h
    apply hd0
    rw [h]
    exact v3_ext (by simp [cr0, mv_apply]) (by simp [cr1, mv_apply]) (by simp [cr2, mv_apply])
  have hdet0 : dt x0 (cr (mv A x0) (mv B x0)) ≠ 0 := by
    have lag : dt x0 (cr (mv A x0) (mv B x0)) * dt x0 (cr (mv A x0) (mv B x0)) +
        dt (cr x0 (cr (mv A x0) (mv B x0))) (cr x0 (cr (mv A x0) (mv B x0))) =
        dt x0 x0 * dt (cr (mv A x0) (mv B x0)) (cr (mv A x0) (mv B x0)) := by
      generalize cr (mv A x0) (mv B x0) = d
      simp only [dt, cr0, cr1, cr2]
      ring
    rw [hn, dt_zero_l, add_zero] at lag
    intro h0
    rw [h0, mul_zero] at lag
    exact mul_ne_zero (dt_self_ne hx0) (dt_self_ne hd0) lag.symm
  have hxw : ∀ w : V3, dt (cr (mv A x0) (mv B x0)) w = 0 → dt x0 w = 0 := by
    intro w hw
    have bc : dt x0 x0 * dt (cr (mv A x0) (mv B x0)) w - dt x0 w * dt (cr (mv A x0) (mv B x0)) x0 =
        dt (cr x0 (cr (mv A x0) (mv B x0))) (cr x0 w) := by
      generalize cr (mv A x0) (mv B x0) = d
      simp only [dt, cr0, cr1, cr2]
      ring
    rw [hn, dt_zero_l, hw, mul_zero, zero_sub, neg_eq_zero, dt_comm _ x0] at bc
    exact (mul_eq_zero.mp bc).resolve_right hdet0
  let b : Fin 3 → V3 := ![x0, mv A x0, mv B x0]
  have hdet : dt (b 0) (cr (b 1) (b 2)) ≠ 0 := hdet0
  have hF' := hF_change A B C b hF
  have hA00 : G b A 0 0 = 0 := hxw (mv A x0) (dt_cr_l _ _)
  have hB00 : G b B 0 0 = 0 := hxw (mv B x0) (dt_cr_r _ _)
  have hC0 : ∀ i, G b C i 0 = 0 := fun i => by
    show dt (b i) (mv C x0) = 0
    rw [hCx]
    exact dt_zero_r _
  have hC0' : ∀ i, G b C 0 i = 0 := fun i => by rw [G_sym b C hC]; exact hC0 i
  have hΔ : G b A 1 0 * G b B 2 0 - G b B 1 0 * G b A 2 0 ≠ 0 := by
    have : G b A 1 0 * G b B 2 0 - G b B 1 0 * G b A 2 0 =
        dt (cr (mv A x0) (mv B x0)) (cr (mv A x0) (mv B x0)) := by
      show dt (mv A x0) (mv A x0) * dt (mv B x0) (mv B x0) -
          dt (mv A x0) (mv B x0) * dt (mv B x0) (mv A x0) =
        dt (cr (mv A x0) (mv B x0)) (cr (mv A x0) (mv B x0))
      generalize mv A x0 = u
      generalize mv B x0 = v
      simp only [dt, cr0, cr1, cr2]
      ring
    rw [this]
    exact dt_self_ne hd0
  have eA : (![![0, G b A 1 0, G b A 2 0], ![G b A 1 0, G b A 1 1, G b A 2 1],
      ![G b A 2 0, G b A 2 1, G b A 2 2]] : M3) = G b A :=
    m3_ext hA00.symm (G_sym b A hA 1 0) (G_sym b A hA 2 0) rfl rfl (G_sym b A hA 2 1) rfl rfl rfl
  have eB : (![![0, G b B 1 0, G b B 2 0], ![G b B 1 0, G b B 1 1, G b B 2 1],
      ![G b B 2 0, G b B 2 1, G b B 2 2]] : M3) = G b B :=
    m3_ext hB00.symm (G_sym b B hB 1 0) (G_sym b B hB 2 0) rfl rfl (G_sym b B hB 2 1) rfl rfl rfl
  have eC : (![![0, 0, 0], ![0, G b C 1 1, G b C 2 1],
      ![0, G b C 2 1, G b C 2 2]] : M3) = G b C :=
    m3_ext (hC0 0).symm (hC0' 1).symm (hC0' 2).symm (hC0 1).symm rfl (G_sym b C hC 2 1)
      (hC0 2).symm rfl rfl
  obtain ⟨h1, h2, h3⟩ := caseII_alg (G b A 1 0) (G b A 2 0) (G b A 1 1) (G b A 2 1) (G b A 2 2)
    (G b B 1 0) (G b B 2 0) (G b B 1 1) (G b B 2 1) (G b B 2 2)
    (G b C 1 1) (G b C 2 1) (G b C 2 2) (fun x => by rw [eA, eB, eC]; exact hF' x) hΔ
  apply hCne
  apply G_zero b hdet C
  exact all_ij (P := fun i j => G b C i j = 0) (hC0 0) (hC0' 1) (hC0' 2) (hC0 1) h1
    (by rw [G_sym b C hC]; exact h2) (hC0 2) h2 h3

theorem mv_add (A : M3) (x y : V3) : mv A (x + y) = mv A x + mv A y := by
  funext k
  simp only [mv_apply, Pi.add_apply]
  ring

theorem cr_add_l (a a' b : V3) : cr (a + a') b = cr a b + cr a' b := by
  refine v3_ext ?_ ?_ ?_
  · simp only [cr0, Pi.add_apply]
    ring
  · simp only [cr1, Pi.add_apply]
    ring
  · simp only [cr2, Pi.add_apply]
    ring

theorem cr_sub_smul (a b : V3) (t : ℝ) : cr a (fun k => b k - t * a k) = cr a b := by
  refine v3_ext ?_ ?_ ?_
  · simp only [cr0]
    ring
  · simp only [cr1]
    ring
  · simp only [cr2]
    ring

/-- Two symmetric matrices with `A x ∥ B x` for every `x` are linearly dependent. -/
theorem pair_dep (A B : M3) (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (h : ∀ x, cr (mv A x) (mv B x) = 0) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i j, a * A i j + b * B i j = 0 := by
  by_cases hA0 : ∀ i j, A i j = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, fun i j => by rw [hA0 i j]; ring⟩
  have hu : ∃ u : V3, dt u (mv A u) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hA0
    have q1 := hcon ![1, 0, 0]
    have q2 := hcon ![0, 1, 0]
    have q3 := hcon ![0, 0, 1]
    have q4 := hcon ![1, 1, 0]
    have q5 := hcon ![0, 1, 1]
    have q6 := hcon ![1, 0, 1]
    simp only [dt, mv_apply, Matrix.cons_val] at q1 q2 q3 q4 q5 q6
    have s01 := hA 0 1
    have s02 := hA 0 2
    have s12 := hA 1 2
    have e00 : A 0 0 = 0 := by linarith
    have e11 : A 1 1 = 0 := by linarith
    have e22 : A 2 2 = 0 := by linarith
    have e01 : A 0 1 = 0 := by linarith
    have e02 : A 0 2 = 0 := by linarith
    have e12 : A 1 2 = 0 := by linarith
    have e10 : A 1 0 = 0 := by linarith
    have e20 : A 2 0 = 0 := by linarith
    have e21 : A 2 1 = 0 := by linarith
    exact all_ij (P := fun i j => A i j = 0) e00 e01 e02 e10 e11 e12 e20 e21 e22
  obtain ⟨u, hu⟩ := hu
  have hw0 : mv A u ≠ 0 := by
    intro h0
    apply hu
    rw [h0]
    exact dt_zero_r u
  have hww := dt_self_ne hw0
  let lam : ℝ := dt (mv A u) (mv B u) / dt (mv A u) (mv A u)
  let B' : M3 := fun i j => B i j - lam * A i j
  have hB'sym : ∀ i j, B' i j = B' j i := fun i j => by
    show B i j - lam * A i j = B j i - lam * A j i
    rw [hA i j, hB i j]
  have hB' : ∀ x, mv B' x = fun k => mv B x k - lam * mv A x k := fun x => by
    funext k
    simp only [mv_apply, B']
    ring
  have hBu : mv B' u = 0 := by
    rw [hB']
    funext k
    have pk := par_of_cr (mv A u) (mv B u) (h u) k
    have e : lam * mv A u k = mv B u k := by
      show dt (mv A u) (mv B u) / dt (mv A u) (mv A u) * mv A u k = mv B u k
      rw [div_mul_eq_mul_div, div_eq_iff hww]
      linear_combination -pk
    simp only [Pi.zero_apply]
    linarith
  have hcr' : ∀ x, cr (mv A x) (mv B' x) = 0 := fun x => by
    rw [hB', cr_sub_smul]
    exact h x
  have hzero : ∀ y, mv B' y = 0 := by
    intro y
    have h1 := hcr' (u + y)
    rw [mv_add, mv_add, hBu, zero_add, cr_add_l, hcr' y, add_zero] at h1
    have p := par_of_cr (mv A u) (mv B' y) h1
    have ex : dt u (mv B' y) = u 0 * mv B' y 0 + u 1 * mv B' y 1 + u 2 * mv B' y 2 := rfl
    have ey : dt u (mv A u) = u 0 * mv A u 0 + u 1 * mv A u 1 + u 2 * mv A u 2 := rfl
    have hsum : dt (mv A u) (mv A u) * dt u (mv B' y) =
        dt (mv A u) (mv B' y) * dt u (mv A u) := by
      linear_combination dt (mv A u) (mv A u) * ex - dt (mv A u) (mv B' y) * ey +
        u 0 * p 0 + u 1 * p 1 + u 2 * p 2
    have hsym0 : dt u (mv B' y) = 0 := by
      rw [sym_dt B' hB'sym u y, hBu]
      exact dt_zero_r y
    rw [hsym0, mul_zero] at hsum
    have hz : dt (mv A u) (mv B' y) = 0 := (mul_eq_zero.mp hsum.symm).resolve_right hu
    refine v3_ext ?_ ?_ ?_
    · have := p 0
      rw [hz, zero_mul] at this
      simpa using (mul_eq_zero.mp this).resolve_left hww
    · have := p 1
      rw [hz, zero_mul] at this
      simpa using (mul_eq_zero.mp this).resolve_left hww
    · have := p 2
      rw [hz, zero_mul] at this
      simpa using (mul_eq_zero.mp this).resolve_left hww
  refine ⟨lam, -1, Or.inr (by norm_num), ?_⟩
  intro i j
  have hcol : ∀ j : Fin 3, ∀ i, B' i j = 0 := by
    intro j
    have e0 := hzero ![1, 0, 0]
    have e1 := hzero ![0, 1, 0]
    have e2 := hzero ![0, 0, 1]
    intro i
    have a0 := congrFun e0 i
    have a1 := congrFun e1 i
    have a2 := congrFun e2 i
    simp only [mv_apply, Matrix.cons_val, Pi.zero_apply, mul_one, mul_zero, add_zero,
      zero_add] at a0 a1 a2
    fin_cases j
    · exact a0
    · exact a1
    · exact a2
  have := hcol j i
  show lam * A i j + -1 * B i j = 0
  have hh : B i j - lam * A i j = 0 := this
  linarith

/-- The core lemma: three linearly independent symmetric `3 × 3` matrices `S₁, S₂, S₃` with
`det [S₁x, S₂x, S₃x] = 0` for every `x` have a common nonzero kernel vector. -/
theorem core (S1 S2 S3 : M3) (h1 : ∀ i j, S1 i j = S1 j i) (h2 : ∀ i j, S2 i j = S2 j i)
    (h3 : ∀ i j, S3 i j = S3 j i)
    (hind : ∀ a b c : ℝ, (∀ i j, a * S1 i j + b * S2 i j + c * S3 i j = 0) →
      a = 0 ∧ b = 0 ∧ c = 0)
    (hF : ∀ x, dt (cr (mv S1 x) (mv S2 x)) (mv S3 x) = 0) :
    ∃ l : V3, l ≠ 0 ∧ mv S1 l = 0 ∧ mv S2 l = 0 ∧ mv S3 l = 0 := by
  have hx : ∃ x0, cr (mv S1 x0) (mv S2 x0) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    obtain ⟨a, b, hab, hab'⟩ := pair_dep S1 S2 h1 h2 hcon
    have := hind a b 0 (fun i j => by rw [zero_mul, add_zero]; exact hab' i j)
    rcases hab with h | h
    · exact h this.1
    · exact h this.2.1
  obtain ⟨x0, hd⟩ := hx
  have hdd := dt_self_ne hd
  have hdw : dt (cr (mv S1 x0) (mv S2 x0)) (mv S3 x0) = 0 := hF x0
  let α : ℝ := dt (cr (mv S3 x0) (mv S2 x0)) (cr (mv S1 x0) (mv S2 x0)) /
    dt (cr (mv S1 x0) (mv S2 x0)) (cr (mv S1 x0) (mv S2 x0))
  let β : ℝ := dt (cr (mv S1 x0) (mv S3 x0)) (cr (mv S1 x0) (mv S2 x0)) /
    dt (cr (mv S1 x0) (mv S2 x0)) (cr (mv S1 x0) (mv S2 x0))
  let C : M3 := fun i j => S3 i j - α * S1 i j - β * S2 i j
  have hCsym : ∀ i j, C i j = C j i := fun i j => by
    show S3 i j - α * S1 i j - β * S2 i j = S3 j i - α * S1 j i - β * S2 j i
    rw [h1 i j, h2 i j, h3 i j]
  have hmvC : ∀ x k, mv C x k = mv S3 x k - α * mv S1 x k - β * mv S2 x k := fun x k => by
    simp only [mv_apply, C]
    ring
  have hrec : ∀ k, dt (cr (mv S1 x0) (mv S2 x0)) (cr (mv S1 x0) (mv S2 x0)) * mv S3 x0 k =
      dt (cr (mv S3 x0) (mv S2 x0)) (cr (mv S1 x0) (mv S2 x0)) * mv S1 x0 k +
      dt (cr (mv S1 x0) (mv S3 x0)) (cr (mv S1 x0) (mv S2 x0)) * mv S2 x0 k +
      dt (mv S3 x0) (cr (mv S1 x0) (mv S2 x0)) * cr (mv S1 x0) (mv S2 x0) k := by
    generalize mv S1 x0 = u
    generalize mv S2 x0 = v
    generalize mv S3 x0 = w
    intro k
    fin_cases k
    · show _ * w 0 = _ * u 0 + _ * v 0 + _ * cr u v 0
      simp only [dt, cr0, cr1, cr2]
      ring
    · show _ * w 1 = _ * u 1 + _ * v 1 + _ * cr u v 1
      simp only [dt, cr0, cr1, cr2]
      ring
    · show _ * w 2 = _ * u 2 + _ * v 2 + _ * cr u v 2
      simp only [dt, cr0, cr1, cr2]
      ring
  have hCx : mv C x0 = 0 := by
    funext k
    rw [hmvC, Pi.zero_apply]
    have e := hrec k
    rw [dt_comm (mv S3 x0), hdw, zero_mul, add_zero] at e
    have e2 : α * mv S1 x0 k + β * mv S2 x0 k = mv S3 x0 k := by
      show dt (cr (mv S3 x0) (mv S2 x0)) (cr (mv S1 x0) (mv S2 x0)) /
          dt (cr (mv S1 x0) (mv S2 x0)) (cr (mv S1 x0) (mv S2 x0)) * mv S1 x0 k +
        dt (cr (mv S1 x0) (mv S3 x0)) (cr (mv S1 x0) (mv S2 x0)) /
          dt (cr (mv S1 x0) (mv S2 x0)) (cr (mv S1 x0) (mv S2 x0)) * mv S2 x0 k = mv S3 x0 k
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdd]
      linear_combination -e
    linarith
  have hCne : ¬ ∀ i j, C i j = 0 := by
    intro hc
    have := hind (-α) (-β) 1 (fun i j => by
      have := hc i j
      simp only [C] at this
      linarith)
    exact one_ne_zero this.2.2
  have hFC : ∀ x, dt (cr (mv S1 x) (mv S2 x)) (mv C x) = 0 := by
    intro x
    have e : dt (cr (mv S1 x) (mv S2 x)) (mv C x) =
        dt (cr (mv S1 x) (mv S2 x)) (mv S3 x) - α * dt (cr (mv S1 x) (mv S2 x)) (mv S1 x) -
          β * dt (cr (mv S1 x) (mv S2 x)) (mv S2 x) := by
      simp only [dt, hmvC]
      ring
    rw [e, hF x, dt_cr_l, dt_cr_r]
    ring
  by_cases hn : cr x0 (cr (mv S1 x0) (mv S2 x0)) = 0
  · exact (caseII S1 S2 C h1 h2 hCsym x0 hFC hCx hCne hd hn).elim
  · obtain ⟨l, hl, hl1, hl2, hlC⟩ := caseI S1 S2 C h1 h2 hCsym x0 hFC hCx hCne hn
    refine ⟨l, hl, hl1, hl2, ?_⟩
    funext k
    have e := congrFun hlC k
    rw [hmvC] at e
    have a := congrFun hl1 k
    have b := congrFun hl2 k
    simp only [Pi.zero_apply] at e a b ⊢
    rw [a, b] at e
    linarith

theorem jac_apply (p v : Fin 3 → ℝ) :
    jacobian p *ᵥ v = ![2 * p 0 * v 0, 2 * p 1 * v 1, 2 * p 2 * v 2, p 1 * v 0 + p 0 * v 1,
      p 2 * v 1 + p 1 * v 2, p 2 * v 0 + p 0 * v 2] := by
  funext m
  fin_cases m <;>
    simp [jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem jac_symm (p v : Fin 3 → ℝ) : jacobian p *ᵥ v = jacobian v *ᵥ p := by
  rw [jac_apply, jac_apply]
  funext m
  fin_cases m <;> simp <;> ring

theorem jac_inj (p v : Fin 3 → ℝ) (hp : p ≠ 0) (h : jacobian p *ᵥ v = 0) : v = 0 := by
  rw [jac_apply] at h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  simp only [Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4 e5
  have hp' : p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    exact hp (v3_ext (by simp [hc.1]) (by simp [hc.2.1]) (by simp [hc.2.2]))
  rcases hp' with h0 | h1 | h2
  · have a0 : v 0 = 0 := (mul_eq_zero.mp (by linear_combination e0 / 2 : p 0 * v 0 = 0)).resolve_left h0
    have a1 : v 1 = 0 := (mul_eq_zero.mp (by linear_combination e3 - p 1 * a0 : p 0 * v 1 = 0)).resolve_left h0
    have a2 : v 2 = 0 := (mul_eq_zero.mp (by linear_combination e5 - p 2 * a0 : p 0 * v 2 = 0)).resolve_left h0
    exact v3_ext (by simp [a0]) (by simp [a1]) (by simp [a2])
  · have a1 : v 1 = 0 := (mul_eq_zero.mp (by linear_combination e1 / 2 : p 1 * v 1 = 0)).resolve_left h1
    have a0 : v 0 = 0 := (mul_eq_zero.mp (by linear_combination e3 - p 0 * a1 : p 1 * v 0 = 0)).resolve_left h1
    have a2 : v 2 = 0 := (mul_eq_zero.mp (by linear_combination e4 - p 2 * a1 : p 1 * v 2 = 0)).resolve_left h1
    exact v3_ext (by simp [a0]) (by simp [a1]) (by simp [a2])
  · have a2 : v 2 = 0 := (mul_eq_zero.mp (by linear_combination e2 / 2 : p 2 * v 2 = 0)).resolve_left h2
    have a1 : v 1 = 0 := (mul_eq_zero.mp (by linear_combination e4 - p 1 * a2 : p 2 * v 1 = 0)).resolve_left h2
    have a0 : v 0 = 0 := (mul_eq_zero.mp (by linear_combination e5 - p 0 * a2 : p 2 * v 0 = 0)).resolve_left h2
    exact v3_ext (by simp [a0]) (by simp [a1]) (by simp [a2])

theorem finrank_T (l : Fin 3 → ℝ) (hl : l ≠ 0) : Module.finrank ℝ (tangentPlane l) = 3 := by
  unfold tangentPlane
  rw [LinearMap.finrank_range_of_inj]
  · simp
  · intro v w hvw
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hvw
    have : jacobian l *ᵥ (v - w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    exact sub_eq_zero.mp (jac_inj l _ hl this)

/-- The symmetric matrix attached to a linear functional on `ℝ⁶`, given by its values `f`
on the standard basis vectors. -/
def symOf (f : Fin 6 → ℝ) : M3 :=
  ![![2 * f 0, f 3, f 5], ![f 3, 2 * f 1, f 4], ![f 5, f 4, 2 * f 2]]

theorem symOf_sym (f : Fin 6 → ℝ) : ∀ i j, symOf f i j = symOf f j i :=
  all_ij (P := fun i j => symOf f i j = symOf f j i) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem phi_jac (φ : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (p v : Fin 3 → ℝ) (i : Fin 3) :
    φ (jacobian p *ᵥ v) i = dt p (mv (symOf (fun m => LinearMap.toMatrix' φ i m)) v) := by
  rw [← LinearMap.toMatrix'_mulVec φ (jacobian p *ᵥ v), jac_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.cons_val, dt, mv_apply,
    symOf]
  ring

end OMA.P_mo_234401

open OMA.P_mo_234401 in
theorem OMA.solution : type_of% @OMA.S_mo_234401.main := by
  intro W hW
  constructor
  · intro hdeg
    obtain ⟨φ, hker, hsurj⟩ : ∃ φ : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
        (∀ y, φ y = 0 ↔ y ∈ W) ∧ Function.Surjective φ := by
      have hq : Module.finrank ℝ ((Fin 6 → ℝ) ⧸ W) = 3 := by
        have := Submodule.finrank_quotient_add_finrank W
        rw [hW, Module.finrank_fin_fun] at this
        omega
      obtain ⟨e⟩ : Nonempty (((Fin 6 → ℝ) ⧸ W) ≃ₗ[ℝ] (Fin 3 → ℝ)) :=
        ⟨LinearEquiv.ofFinrankEq _ _ (by rw [hq, Module.finrank_fin_fun])⟩
      refine ⟨e.toLinearMap ∘ₗ W.mkQ, fun y => ?_, ?_⟩
      · simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      · exact e.surjective.comp (Submodule.mkQ_surjective W)
    obtain ⟨f, hf⟩ : ∃ f : Fin 3 → Fin 6 → ℝ, ∀ i, f i = fun m => LinearMap.toMatrix' φ i m :=
      ⟨fun i m => LinearMap.toMatrix' φ i m, fun _ => rfl⟩
    have hphi : ∀ p v i, φ (jacobian p *ᵥ v) i = dt p (mv (symOf (f i)) v) := by
      intro p v i
      rw [hf i]
      exact phi_jac φ p v i
    have hS : ∀ i, ∀ a b, symOf (f i) a b = symOf (f i) b a := fun i => symOf_sym (f i)
    have hφf : ∀ y i, φ y i = f i 0 * y 0 + f i 1 * y 1 + f i 2 * y 2 + f i 3 * y 3 +
        f i 4 * y 4 + f i 5 * y 5 := by
      intro y i
      rw [← LinearMap.toMatrix'_mulVec φ y, hf i]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    have hind : ∀ a b c : ℝ, (∀ i j, a * symOf (f 0) i j + b * symOf (f 1) i j +
        c * symOf (f 2) i j = 0) → a = 0 ∧ b = 0 ∧ c = 0 := by
      intro a b c h
      obtain ⟨y, hy⟩ := hsurj ![a, b, c]
      have hsq : a * a + b * b + c * c = 0 := by
        have m0 := h 0 0
        have m1 := h 1 1
        have m2 := h 2 2
        have m3 := h 0 1
        have m4 := h 1 2
        have m5 := h 0 2
        simp only [symOf, Matrix.cons_val] at m0 m1 m2 m3 m4 m5
        have y0 := hφf y 0
        have y1 := hφf y 1
        have y2 := hφf y 2
        rw [hy] at y0 y1 y2
        simp only [Matrix.cons_val] at y0 y1 y2
        linear_combination a * y0 + b * y1 + c * y2 + (y 0 / 2) * m0 + (y 1 / 2) * m1 +
          (y 2 / 2) * m2 + y 3 * m3 + y 4 * m4 + y 5 * m5
      have ha : a * a = 0 :=
        le_antisymm (by linarith [mul_self_nonneg b, mul_self_nonneg c]) (mul_self_nonneg a)
      have hb : b * b = 0 :=
        le_antisymm (by linarith [mul_self_nonneg a, mul_self_nonneg c]) (mul_self_nonneg b)
      have hc : c * c = 0 :=
        le_antisymm (by linarith [mul_self_nonneg a, mul_self_nonneg b]) (mul_self_nonneg c)
      exact ⟨mul_self_eq_zero.mp ha, mul_self_eq_zero.mp hb, mul_self_eq_zero.mp hc⟩
    have hF : ∀ x, dt (cr (mv (symOf (f 0)) x) (mv (symOf (f 1)) x)) (mv (symOf (f 2)) x) = 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx
        simp [dt, cr, mv_apply]
      · have hne := hdeg x hx
        rw [Submodule.ne_bot_iff] at hne
        obtain ⟨y, hy, hy0⟩ := hne
        rw [Submodule.mem_inf] at hy
        obtain ⟨hyW, hyT⟩ := hy
        rw [tangentPlane, LinearMap.mem_range] at hyT
        obtain ⟨v, rfl⟩ := hyT
        rw [Matrix.mulVecLin_apply] at hyW hy0
        have hv : v ≠ 0 := by
          rintro rfl
          apply hy0
          simp
        have hφ : φ (jacobian x *ᵥ v) = 0 := (hker _).mpr hyW
        have hi : ∀ i, dt (mv (symOf (f i)) x) v = 0 := fun i => by
          have h1 : φ (jacobian x *ᵥ v) i = 0 := by simp [hφ]
          rw [hphi] at h1
          rw [dt_comm, ← sym_dt (symOf (f i)) (hS i)]
          exact h1
        exact trip_zero _ _ _ v hv (hi 0) (hi 1) (hi 2)
    obtain ⟨l, hl, hl0, hl1, hl2⟩ :=
      core (symOf (f 0)) (symOf (f 1)) (symOf (f 2)) (hS 0) (hS 1) (hS 2) hind hF
    have hlall : ∀ i, mv (symOf (f i)) l = 0 := by
      intro i
      fin_cases i
      · exact hl0
      · exact hl1
      · exact hl2
    refine ⟨l, hl, ?_⟩
    have hle : tangentPlane l ≤ W := by
      intro y hy
      rw [tangentPlane, LinearMap.mem_range] at hy
      obtain ⟨v, rfl⟩ := hy
      rw [← hker]
      funext i
      rw [Matrix.mulVecLin_apply, hphi, sym_dt (symOf (f i)) (hS i), hlall i, dt_zero_r,
        Pi.zero_apply]
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_T l hl, hW])).symm
  · rintro ⟨l, hl, rfl⟩ p hp
    rw [Submodule.ne_bot_iff]
    refine ⟨jacobian l *ᵥ p, Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · show jacobian l *ᵥ p ∈ LinearMap.range (Matrix.mulVecLin (jacobian l))
      exact LinearMap.mem_range.mpr ⟨p, rfl⟩
    · show jacobian l *ᵥ p ∈ LinearMap.range (Matrix.mulVecLin (jacobian p))
      rw [jac_symm]
      exact LinearMap.mem_range.mpr ⟨l, rfl⟩
    · intro h
      exact hp (jac_inj l p hl h)
