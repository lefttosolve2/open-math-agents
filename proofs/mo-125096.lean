import OMAStatements.S_mo_125096

open Finset Module

namespace OMA.X_mo_125096

private noncomputable def shear (n : ℕ) : (Fin (n+2) → ℝ) ≃ₗ[ℝ] (Fin (n+2) → ℝ) where
  toFun v i := if i = 0 then v i + v 1 / 2 else v i
  invFun v i := if i = 0 then v i - v 1 / 2 else v i
  left_inv v := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  right_inv v := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  map_add' v w := by
    funext i
    by_cases hi : i = 0 <;> simp [hi, Pi.add_apply] <;> ring
  map_smul' a v := by
    funext i
    by_cases hi : i = 0 <;> simp [hi, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem large (n : ℕ) :
    ∃ (b : Basis (Fin (n+2)) ℝ (Fin (n+2) → ℝ)) (w : ℝ),
      w < ((n+2 : ℕ) : ℝ) ∧ (∀ i j, 0 ≤ b i j ∧ b i j ≤ 1) ∧
        ∀ v : Fin (n+2) → ℝ, (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
          ∑ i : Fin (n+2), |b.repr v i| ≤ w := by
  let b := (Pi.basisFun ℝ (Fin (n+2))).map (shear n)
  refine ⟨b, (n : ℝ) + 3/2, by push_cast; linarith, ?_, ?_⟩
  · intro i j
    let e : Fin (n+2) → ℝ := Pi.single i 1
    have hs (k : Fin (n+2)) : e k = if k = i then 1 else 0 := by
      simp [e, Pi.single_apply]
    have he : b i j = if j = 0 then e j + e 1 / 2 else e j := by
      rw [show b i = shear n e by simp [b, Basis.map_apply, Pi.basisFun_apply, e]]
      rfl
    rw [he, hs, hs]
    have hne : (1 : Fin (n+2)) ≠ 0 := by
      intro h
      have hval := congrArg (fun i : Fin (n+2) => i.val) h
      simpa [Fin.val_one] using hval
    split_ifs <;> norm_num <;> aesop
  · intro v hv
    have hr (i : Fin (n+2)) : b.repr v i = if i=0 then v i - v 1 /2 else v i := by
      simp only [b, Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr]
      rfl
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hr, hr]
    simp only [Fin.succ_ne_zero, if_false]
    have h0 := hv 0
    have h1 := hv 1
    have hfirst : |v 0 - v 1 / 2| + |v 1| ≤ 3/2 := by
      rw [abs_of_nonneg h1.1]
      apply (le_sub_iff_add_le).mp
      apply abs_le.mpr
      constructor <;> linarith
    have htail : (∑ i : Fin n, |b.repr v i.succ.succ|) ≤ n := by
      calc
        _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          rw [hr, if_neg (Fin.succ_ne_zero _), abs_of_nonneg (hv _).1]
          exact (hv _).2
        _ = _ := by simp
    change |v 0 - v 1 / 2| + (|v 1| + ∑ i : Fin n, |b.repr v i.succ.succ|) ≤ _
    linarith

end OMA.X_mo_125096

open OMA.X_mo_125096

theorem OMA.solution : type_of% @OMA.S_mo_125096.main := by
  intro d hd
  constructor
  · intro h
    obtain ⟨n, rfl⟩ : ∃ n, d = n+2 := ⟨d-2, by omega⟩
    exact large n
  · rintro ⟨b,w,hw,hb,hh⟩
    by_contra! h
    have hd1 : d = 1 := by omega
    subst d
    let v : Fin 1 → ℝ := fun _ => 1
    have hp : b.repr v 0 * b 0 0 = 1 := by
      have he := congrFun (b.sum_repr v) 0
      simpa [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, v] using he
    have ha : |b.repr v 0| ≤ w := by
      have hv : ∀ j : Fin 1, 0 ≤ v j ∧ v j ≤ 1 := fun _ => by norm_num [v]
      simpa [Fin.sum_univ_one] using hh v hv
    have hx : 1 ≤ |b.repr v 0| := by
      have he := congrArg abs hp
      rw [abs_mul, abs_of_nonneg (hb 0 0).1, abs_one] at he
      have hy : |b.repr v 0| * b 0 0 ≤ |b.repr v 0| := by
        simpa using mul_le_mul_of_nonneg_left (hb 0 0).2 (abs_nonneg (b.repr v 0))
      linarith
    norm_num at hw
    linarith
