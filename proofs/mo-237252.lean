import OMAStatements.S_mo_237252
import Mathlib

namespace OMA.Aux_mo_237252
open OMA.S_mo_237252

lemma band {m : ℕ} (P T : Matrix (Fin m) (Fin m) ℚ) (hP : IsUpperUnitriangular P)
    (hT : IsUpperUnitriangular T) (h : P * T = T * T * P) : T = 1 := by
  obtain ⟨X, rfl⟩ : ∃ X, T = X + 1 := ⟨T - 1, by simp⟩
  have hP0 : ∀ i j : Fin m, j < i → P i j = 0 := fun i j hij => by
    have := hP i j hij.le; simpa [hij.ne'] using this
  have hPd : ∀ i, P i i = 1 := fun i => by simpa using hP i i le_rfl
  have hX0 : ∀ i j : Fin m, j ≤ i → X i j = 0 := fun i j hij => by
    have := hT i j hij
    simp only [Matrix.add_apply, Matrix.one_apply] at this
    split_ifs at this <;> linarith
  have hrel : P * X = X * P + X * P + X * X * P := by
    have h2 : P * (X + 1) = (X + 1) * (X + 1) * P := h
    simp only [mul_add, add_mul, mul_one, one_mul] at h2
    have key : P * X + P = X * P + X * P + X * X * P + P := by rw [h2]; abel
    exact add_right_cancel key
  have C : ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin m, (j : ℕ) < i + k → X i j = 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro i j hij; exact hX0 i j (by omega)
    | succ k hk ih =>
      intro i j hij
      by_cases hlt : (j : ℕ) < i + k
      · exact ih i j hlt
      have hj : (j : ℕ) = i + k := by omega
      have e1 : (P * X) i j = X i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [hPd]; simp
        · intro a _ ha
          rcases lt_or_gt_of_ne ha with h1 | h1
          · rw [hP0 i a h1]; simp
          · rw [ih a j (by have : (i : ℕ) < a := h1; omega)]; simp
        · simp
      have e2 : (X * P) i j = X i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [hPd]; simp
        · intro b _ hb
          rcases lt_or_gt_of_ne hb with h1 | h1
          · rw [ih i b (by have : (b : ℕ) < j := h1; omega)]; simp
          · rw [hP0 b j h1]; simp
        · simp
      have e3 : (X * X * P) i j = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro c _
        rcases le_or_gt c j with h1 | h1
        · have : (X * X) i c = 0 := by
            rw [Matrix.mul_apply]
            apply Finset.sum_eq_zero
            intro b _
            by_cases hb : (b : ℕ) < i + k
            · rw [ih i b hb]; simp
            · rw [ih b c (by have : (c : ℕ) ≤ j := h1; omega)]; simp
          rw [this]; simp
        · rw [hP0 c j h1]; simp
      have := congrFun (congrFun hrel i) j
      simp only [Matrix.add_apply] at this
      rw [e1, e2, e3] at this
      linarith
  ext i j
  have := C (m + 1) (by omega) i j (by omega)
  simpa using this

def mat (k : ℤ) (b : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![(2:ℚ)^k, b, 0, 0; 0, 1, 0, 0; 0, 0, 1, (k:ℚ); 0, 0, 0, 1]

lemma mat_mul (k k' : ℤ) (b b' : ℚ) :
    mat k b * mat k' b' = mat (k + k') ((2:ℚ)^k * b' + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_four, zpow_add₀] <;> ring

lemma mat_one (k : ℤ) (b : ℚ) (hk : k = 0) (hb : b = 0) : mat k b = 1 := by
  subst hk; subst hb
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

def mk (k : ℤ) (b : ℚ) : GL (Fin 4) ℚ :=
  ⟨mat k b, mat (-k) (-(2:ℚ)^(-k) * b),
    by rw [mat_mul]; exact mat_one _ _ (by simp) (by rw [zpow_neg]; field_simp; ring),
    by rw [mat_mul]; exact mat_one _ _ (by simp) (by ring)⟩

lemma mk_mul (k k' : ℤ) (b b' : ℚ) :
    mk k b * mk k' b' = mk (k + k') ((2:ℚ)^k * b' + b) :=
  Units.ext (mat_mul k k' b b')

lemma mk_one (k : ℤ) (b : ℚ) (hk : k = 0) (hb : b = 0) : mk k b = 1 :=
  Units.ext (mat_one k b hk hb)

def G : Subgroup (GL (Fin 4) ℚ) where
  carrier := {M | ∃ (k : ℤ) (b : ℚ), M = mk k b}
  mul_mem' := by
    rintro _ _ ⟨k, b, rfl⟩ ⟨k', b', rfl⟩
    exact ⟨k + k', _, mk_mul k k' b b'⟩
  one_mem' := ⟨0, 0, (mk_one 0 0 rfl rfl).symm⟩
  inv_mem' := by
    rintro _ ⟨k, b, rfl⟩
    refine ⟨-k, -(2:ℚ)^(-k) * b, inv_eq_of_mul_eq_one_right ?_⟩
    rw [mk_mul]; exact mk_one _ _ (by simp) (by rw [zpow_neg]; field_simp; ring)

def lo (x : ℚ) : GL (Fin 4) ℚ :=
  ⟨!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, x; 0, 0, 0, 1],
   !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, -x; 0, 0, 0, 1],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]⟩

lemma lo_mul (x y : ℚ) : lo x * lo y = lo (x + y) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lo, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma mk_23 (k : ℤ) (b : ℚ) : (mk k b : Matrix (Fin 4) (Fin 4) ℚ) 2 3 = k := by
  simp [mk, mat]

def rho : G →* GL (Fin 4) ℚ :=
  MonoidHom.mk' (fun M => lo ((M : GL (Fin 4) ℚ) 2 3)) (by
    rintro ⟨_, k, b, rfl⟩ ⟨_, k', b', rfl⟩
    show lo ((mk k b * mk k' b' : GL (Fin 4) ℚ).1 2 3) = lo ((mk k b).1 2 3) * lo ((mk k' b').1 2 3)
    rw [lo_mul, mk_mul, mk_23, mk_23, mk_23]
    simp)

lemma unip_quot : IsUnip ℚ (G ⧸ rho.ker) := by
  refine ⟨4, QuotientGroup.kerLift rho, QuotientGroup.kerLift_injective rho, ?_⟩
  intro q
  refine QuotientGroup.induction_on q (fun M => ?_)
  show IsUpperUnitriangular ((lo ((M : GL (Fin 4) ℚ) 2 3) : GL (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [lo] at hij ⊢

lemma unip_N : IsUnip ℚ rho.ker := by
  refine ⟨4, G.subtype.comp rho.ker.subtype, Subtype.val_injective.comp Subtype.val_injective, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨k, b, hk⟩ := M.2
  have h1 : lo ((M : GL (Fin 4) ℚ) 2 3) = 1 := hM
  rw [hk, mk_23] at h1
  have h2 := congrArg (fun x : GL (Fin 4) ℚ => (x : Matrix (Fin 4) (Fin 4) ℚ) 2 3) h1
  simp [lo] at h2
  subst h2
  show IsUpperUnitriangular ((M : GL (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ)
  rw [hk]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [mk, mat] at hij ⊢

lemma not_unip : ¬ IsUnip ℚ G := by
  rintro ⟨m, f, hf, hu⟩
  let g : G := ⟨mk 1 0, 1, 0, rfl⟩
  let t : G := ⟨mk 0 1, 0, 1, rfl⟩
  have hrel : g * t = t * t * g := by
    apply Subtype.ext
    show mk 1 0 * mk 0 1 = mk 0 1 * mk 0 1 * mk 1 0
    rw [mk_mul, mk_mul, mk_mul]
    congr 1 <;> norm_num
  have ht : t ≠ 1 := by
    intro h
    have := congrArg (fun x : G => ((x : GL (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ) 0 1) h
    simp [t, mk, mat] at this
  have hrelf : ((f g : GL (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ) * (f t : Matrix (Fin m) (Fin m) ℚ)
      = (f t : Matrix (Fin m) (Fin m) ℚ) * (f t : Matrix (Fin m) (Fin m) ℚ) * (f g : Matrix (Fin m) (Fin m) ℚ) := by
    have := congrArg (fun x => ((f x : GL (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ)) hrel
    simpa [map_mul] using this
  have h3 := band _ _ (hu g) (hu t) hrelf
  exact ht (hf (by rw [map_one]; exact Units.ext h3))

end OMA.Aux_mo_237252

open OMA.Aux_mo_237252 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237252.main) := by
  intro H
  exact not_unip (H ℚ 4 le_rfl G rho.ker unip_N unip_quot)
