import OMAStatements.S_mo_438502
import Mathlib

namespace OMA.S_mo_438502

open Matrix

/-- image of s1 -/
def T1 : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

/-- image of s2 -/
def T2 : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; -1, 1], by simp [det_fin_two]⟩

lemma T1c : (T1 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl

lemma T2c : (T2 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := rfl

lemma rho_rel : ∀ r ∈ rels, FreeGroup.lift (fun i : Fin 2 => if i = 0 then T1 else T2) r = 1 := by
  intro r hr
  simp only [rels, Set.mem_singleton_iff] at hr
  subst hr
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  show T1 * T2 * T1 * (T2 * T1 * T2)⁻¹ = 1
  rw [mul_inv_eq_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T1c, T2c, mul_apply, Fin.sum_univ_two]

/-- the representation to SL(2, Z) -/
def rho : B3 →* Matrix.SpecialLinearGroup (Fin 2) ℤ := PresentedGroup.toGroup rho_rel

lemma eps_rel : ∀ r ∈ rels,
    FreeGroup.lift (fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
  intro r hr
  simp only [rels, Set.mem_singleton_iff] at hr
  subst hr
  simp

/-- the exponent sum, multiplicatively -/
def eps : B3 →* Multiplicative ℤ := PresentedGroup.toGroup eps_rel

/-- the exponent sum -/
def e (x : B3) : ℤ := Multiplicative.toAdd (eps x)

lemma rho_s1 : rho s1 = T1 := by
  simp [rho, s1, PresentedGroup.toGroup.of]

lemma rho_s2 : rho s2 = T2 := by
  simp [rho, s2, PresentedGroup.toGroup.of]

lemma e_s1 : e s1 = 1 := by
  simp [e, eps, s1, PresentedGroup.toGroup.of]

lemma e_s2 : e s2 = 1 := by
  simp [e, eps, s2, PresentedGroup.toGroup.of]

lemma e_mul (x y : B3) : e (x * y) = e x + e y := by simp [e]

lemma e_inv (x : B3) : e x⁻¹ = - e x := by simp [e]

lemma e_one : e 1 = 0 := by simp [e]

/-- image of the braid b -/
def bb : Matrix.SpecialLinearGroup (Fin 2) ℤ := T1 * T2⁻¹ * T1 * T2⁻¹ * T1

lemma bbc : (bb : Matrix (Fin 2) (Fin 2) ℤ) = !![5, 8; 3, 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bb, T1c, T2c, mul_apply, Fin.sum_univ_two, adjugate_fin_two]

lemma bbic : ((bb⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
    = !![5, -8; -3, 5] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, bbc, adjugate_fin_two_of]

lemma trace_conj (G A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    trace ((G * A * G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
      = trace (A : Matrix (Fin 2) (Fin 2) ℤ) := by
  calc trace ((G * A * G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
      = trace (((G * A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
          * ((G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) := by
        rw [Matrix.SpecialLinearGroup.coe_mul]
    _ = trace (((G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
          * ((G * A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) :=
        trace_mul_comm _ _
    _ = trace ((G⁻¹ * (G * A) : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
        simp only [Matrix.SpecialLinearGroup.coe_mul]
    _ = trace (A : Matrix (Fin 2) (Fin 2) ℤ) := by rw [inv_mul_cancel_left]

lemma det_eq (G : Matrix.SpecialLinearGroup (Fin 2) ℤ) : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
  have h := G.det_coe
  rw [det_fin_two] at h
  exact h

lemma F1 (G : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    trace (((G * T1 * G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
      * !![5, 8; 3, 5]) = 10 + 3 * (G 0 0) ^ 2 - 8 * (G 1 0) ^ 2 := by
  have hd := det_eq G
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, T1c, adjugate_fin_two,
    trace_fin_two, mul_apply, Fin.sum_univ_two]
  simp
  linear_combination 10 * hd

lemma F2 (G : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    trace (((G * T1⁻¹ * G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
      * !![5, 8; 3, 5]) = 10 - 3 * (G 0 0) ^ 2 + 8 * (G 1 0) ^ 2 := by
  have hd := det_eq G
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, T1c, adjugate_fin_two,
    trace_fin_two, mul_apply, Fin.sum_univ_two]
  simp
  linear_combination 10 * hd

lemma F3 (G : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    trace (((G * T1 * G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
      * !![5, -8; -3, 5]) = 10 - 3 * (G 0 0) ^ 2 + 8 * (G 1 0) ^ 2 := by
  have hd := det_eq G
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, T1c, adjugate_fin_two,
    trace_fin_two, mul_apply, Fin.sum_univ_two]
  simp
  linear_combination 10 * hd

lemma F4 (G : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    trace (((G * T1⁻¹ * G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
      * !![5, -8; -3, 5]) = 10 + 3 * (G 0 0) ^ 2 - 8 * (G 1 0) ^ 2 := by
  have hd := det_eq G
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, T1c, adjugate_fin_two,
    trace_fin_two, mul_apply, Fin.sum_univ_two]
  simp
  linear_combination 10 * hd

lemma N7 (p r : ℤ) : 3 * p ^ 2 - 8 * r ^ 2 ≠ 7 := by
  intro h
  have h2 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h2
  have key : ∀ x y : ZMod 8, 3 * x ^ 2 - 8 * y ^ 2 ≠ 7 := by decide
  exact key _ _ h2

lemma N8 (p r : ℤ) : 3 * p ^ 2 - 8 * r ^ 2 ≠ 8 := by
  intro h
  have h2 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h2
  have key : ∀ x y : ZMod 3, 3 * x ^ 2 - 8 * y ^ 2 ≠ 8 := by decide
  exact key _ _ h2

lemma N9 (G : Matrix.SpecialLinearGroup (Fin 2) ℤ) : 3 * (G 0 0) ^ 2 - 8 * (G 1 0) ^ 2 ≠ -9 := by
  intro h
  have hd := det_eq G
  have hr : (3 : ℤ) ∣ G 1 0 := by
    have h1 : (3 : ℤ) ∣ 8 * (G 1 0 * G 1 0) := ⟨G 0 0 * G 0 0 + 3, by linarith⟩
    have h2 : (3 : ℤ) ∣ G 1 0 * G 1 0 :=
      IsCoprime.dvd_of_dvd_mul_left (by norm_num : IsCoprime (3 : ℤ) 8) h1
    exact (Int.prime_three.dvd_or_dvd h2).elim id id
  obtain ⟨k, hk⟩ := hr
  have hp : (3 : ℤ) ∣ G 0 0 := by
    have h2 : (3 : ℤ) ∣ G 0 0 * G 0 0 := ⟨8 * k * k - 1, by rw [hk] at h; linarith⟩
    exact (Int.prime_three.dvd_or_dvd h2).elim id id
  have h3 : (3 : ℤ) ∣ 1 := by
    rw [← hd]
    exact dvd_sub (Dvd.dvd.mul_right hp _) (Dvd.dvd.mul_left ⟨k, hk⟩ _)
  norm_num at h3

lemma routeA (G1 A1 G2 A2 : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hr : G1 * A1 * G1⁻¹ * bb = G2 * A2 * G2⁻¹) :
    trace (((G1 * A1 * G1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * !![5, 8; 3, 5]) = trace (A2 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [← bbc, ← Matrix.SpecialLinearGroup.coe_mul, hr, trace_conj]

lemma routeB (G1 A1 G2 A2 : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hr : G1 * A1 * G1⁻¹ * bb = G2 * A2 * G2⁻¹) :
    trace (((G2 * A2 * G2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * !![5, -8; -3, 5]) = trace (A1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hr2 := eq_mul_inv_of_mul_eq hr
  rw [← bbic, ← Matrix.SpecialLinearGroup.coe_mul, ← hr2, trace_conj]

lemma tr_a : trace ((T1 * T2 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, T1c, T2c, trace_fin_two]

lemma tr_b : trace ((T1 * T2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = 3 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, T1c, T2c,
    trace_fin_two, adjugate_fin_two]

lemma tr_c : trace ((T1⁻¹ * T2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, T1c, T2c,
    trace_fin_two, adjugate_fin_two]

lemma tr_one : trace ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = 2 := by
  simp

lemma tr_T1 : trace ((T1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = 2 := by
  simp [T1c, trace_fin_two]

theorem main_proof : ¬ ∃ c : B3, TrivialClosure c ∧
    TrivialClosure (c * (s1 * s2⁻¹ * s1 * s2⁻¹ * s1)) := by
  rintro ⟨c, ⟨g1, a1, ha1, hc⟩, ⟨g2, a2, ha2, hcb⟩⟩
  subst hc
  have he := congrArg e hcb
  have hr := congrArg rho hcb
  have hb : rho (s1 * s2⁻¹ * s1 * s2⁻¹ * s1) = bb := by
    simp only [map_mul, map_inv, rho_s1, rho_s2, bb]
  rw [map_mul, hb] at hr
  simp only [map_mul, map_inv] at hr
  rcases ha1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ha2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [e_mul, e_inv, e_one, e_s1, e_s2] at he <;>
    first
      | omega
      | skip
  · -- a1 = 1, a2 = s1
    rw [map_one, rho_s1] at hr
    have key := routeA _ _ _ _ hr
    rw [mul_one, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul, tr_T1] at key
    simp [trace_fin_two] at key
  · -- a1 = s1, a2 = s1 * s2
    rw [rho_s1, map_mul, rho_s1, rho_s2] at hr
    have key := routeA _ _ _ _ hr
    rw [F1, tr_a] at key
    exact N9 (rho g1) (by linarith)
  · -- a1 = s1⁻¹, a2 = 1
    rw [map_inv, rho_s1, map_one] at hr
    have key := routeA _ _ _ _ hr
    rw [F2, tr_one] at key
    exact N8 (rho g1 0 0) (rho g1 1 0) (by linarith)
  · -- a1 = s1⁻¹, a2 = s1 * s2⁻¹
    rw [map_inv, rho_s1, map_mul, map_inv, rho_s1, rho_s2] at hr
    have key := routeA _ _ _ _ hr
    rw [F2, tr_b] at key
    exact N7 (rho g1 0 0) (rho g1 1 0) (by linarith)
  · -- a1 = s1⁻¹ * s2⁻¹, a2 = s1⁻¹
    rw [map_mul, map_inv, map_inv, rho_s1, rho_s2] at hr
    have key := routeB _ _ _ _ hr
    rw [F4, tr_c] at key
    exact N9 (rho g2) (by linarith)
  · -- a1 = s1 * s2⁻¹, a2 = s1
    rw [map_mul, map_inv, rho_s1, rho_s2] at hr
    have key := routeB _ _ _ _ hr
    rw [F3, tr_b] at key
    exact N7 (rho g2 0 0) (rho g2 1 0) (by linarith)

end OMA.S_mo_438502

theorem OMA.solution : type_of% @OMA.S_mo_438502.main := OMA.S_mo_438502.main_proof
