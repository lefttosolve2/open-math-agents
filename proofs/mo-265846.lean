import OMAStatements.S_mo_265846
import Mathlib
open OMA.S_mo_265846

namespace OMA.P_mo_265846

private def coordinates (r : ℝ) (x : Vector4) : Vector4 :=
  ![r * (x 0 - x 1), r * (x 1 + x 2 + x 3),
    r ^ 3 * (x 2 - x 0 - x 3), r ^ 3 * (x 2 - x 0 + x 3)]

private noncomputable def q0 (r : ℝ) : Vector4 →ₗ[ℝ] Vector4 where
  toFun := coordinates r
  map_add' x y := by
    funext i
    fin_cases i <;> simp [coordinates, Pi.add_apply] <;> ring
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [coordinates, Pi.smul_apply] <;> ring

private theorem q1 {r : ℝ} (hr : r ^ 4 = 1 / 2) (x y : Vector4) :
    pairing (coordinates r x) (coordinates r y) = pairing x y := by
  calc
    _ = (2 * r ^ 4) * pairing x y := by
      simp [coordinates, pairing]
      ring
    _ = _ := by rw [hr]; ring

private theorem q2 {r : ℝ} (hr : r ^ 4 = 1 / 2) :
    Function.Injective (q0 r) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change coordinates r x = 0 at hx
  have ht (y : Vector4) : pairing x y = 0 := by
    rw [← q1 hr x y, hx]
    simp [pairing]
  have h0 := ht ![0, 0, 1, 0]
  have h1 := ht ![0, 0, 0, 1]
  have h2 := ht ![1, 0, 0, 0]
  have h3 := ht ![0, 1, 0, 0]
  simp [pairing] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp [Pi.zero_apply] <;> assumption

private noncomputable def q3 {r : ℝ} (hr : r ^ 4 = 1 / 2) :
    Vector4 ≃ₗ[ℝ] Vector4 :=
  LinearEquiv.ofBijective (q0 r)
    ⟨q2 hr,
      LinearMap.injective_iff_surjective.mp (q2 hr)⟩

private def q4 (z : Fin 4 → ℤ) : Vector4 := fun i => (z i : ℝ)

private def q5 (z : Fin 4 → ℤ) : ℤ :=
  (z 0 - z 1) ^ 2 + (z 2 - z 0) ^ 2 + (z 3) ^ 2 + (z 1 + z 2 + z 3) ^ 2

private theorem q6 {r : ℝ} (hr : r ^ 4 = 1 / 2)
    (z : Fin 4 → ℤ) :
    squaredLength (coordinates r (q4 z)) = r ^ 2 * (q5 z : ℝ) := by
  push_cast [q5]
  simp [coordinates, squaredLength, q4, Fin.sum_univ_four]
  linear_combination
    (2 * r ^ 2 * (((z 2 : ℝ) - (z 0 : ℝ)) ^ 2 + (z 3 : ℝ) ^ 2)) * hr

private theorem q7 (a b c d : ℤ)
    (heven : (a + b + c + d) % 2 = 0)
    (hnonzero : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  have hmod : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 2 = 0 := by
    apply Int.even_iff.mp
    simpa [parity_simps] using Int.even_iff.mpr heven
  have hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rcases hnonzero with h | h | h | h <;>
      linarith [sq_pos_of_ne_zero h, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  omega

private theorem q8 {z : Fin 4 → ℤ} (hz : z ≠ 0) :
    2 ≤ q5 z := by
  unfold q5
  rw [← neg_sq (z 3)]
  apply q7
  · omega
  · by_contra! h
    obtain ⟨ha, hb, hc, hd⟩ := h
    apply hz
    funext i
    fin_cases i <;> simp <;> omega

private theorem q9 {r : ℝ} (hpos : 0 < r)
    (hr : r ^ 4 = 1 / 2) (z : Fin 4 → ℤ) (hz : q5 z = 2) :
    IsMinimal (q3 hr) (q3 hr (q4 z)) := by
  have hs (w : Fin 4 → ℤ) :
      squaredLength (q3 hr (q4 w)) = r ^ 2 * (q5 w : ℝ) :=
    q6 hr w
  refine ⟨⟨z, rfl⟩, ?_, ?_⟩
  · have hlen : 0 < squaredLength (q3 hr (q4 z)) := by
      rw [hs z, hz]
      positivity
    intro h
    simpa [h, squaredLength] using hlen
  · rintro _ ⟨w, rfl⟩ hw
    change q3 hr (q4 w) ≠ 0 at hw
    change squaredLength (q3 hr (q4 z)) ≤
      squaredLength (q3 hr (q4 w))
    have hw' : w ≠ 0 := by
      intro h
      have hzero : q4 (0 : Fin 4 → ℤ) = 0 := by funext i; simp [q4]
      exact hw (by rw [h, hzero, map_zero])
    have hl : (2 : ℝ) ≤ (q5 w : ℝ) := by
      exact_mod_cast q8 hw'
    rw [hs z, hs w, hz]
    exact mul_le_mul_of_nonneg_left (by simpa using hl) (sq_nonneg r)

private def qa (b : ℤ) : Fin 3 → Fin 4 → ℤ :=
  ![![0, 1, -1, 0], ![0, 0, -b, 1], ![1, 0, 0, 0]]

private theorem qb (b : ℤ) :
    LinearIndependent ℝ (fun i => q4 (qa b i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h3 := congrFun hc 3
  simp [Fin.sum_univ_three, q4, qa, Pi.smul_apply] at h0 h1 h3
  fin_cases i <;> assumption

private theorem qc (b : ℤ) (hb : b = 0 ∨ b = 1) :
    HasPairingPattern (b : ℝ) := by
  let r : ℝ := Real.sqrt (Real.sqrt (1 / 2))
  have hpos : 0 < r := by dsimp [r]; positivity
  have hr : r ^ 4 = 1 / 2 := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = 1 / 2 := by
        dsimp [r]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  let A := q3 hr
  have hA : IsSymplectic A := fun x y => q1 hr x y
  refine ⟨A, hA, (fun i => A (q4 (qa b i))), ?_, ?_, ?_, ?_, ?_⟩
  · exact (qb b).map' A.toLinearMap (LinearMap.ker_eq_bot.mpr A.injective)
  · intro i
    apply q9 hpos hr
    rcases hb with rfl | rfl <;> fin_cases i <;> decide
  · rw [hA]
    norm_num [pairing, q4, qa, Matrix.cons_val_two, Matrix.cons_val_three]
  · rw [hA]
    norm_num [pairing, q4, qa, Matrix.cons_val_two, Matrix.cons_val_three]
  · rw [hA]
    norm_num [pairing, q4, qa, Matrix.cons_val_two, Matrix.cons_val_three]

end OMA.P_mo_265846

open OMA.P_mo_265846

theorem OMA.solution : type_of% @OMA.S_mo_265846.main := by
  exact ⟨by simpa using qc 0 (Or.inl rfl), by simpa using qc 1 (Or.inr rfl)⟩
