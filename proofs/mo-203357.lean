import OMAStatements.S_mo_203357
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_203357.main := by
  intro K _ _ n
  constructor
  · rintro ⟨H, hH⟩
    by_contra hlt
    push_neg at hlt
    have h0 : ∀ j, H 0 j ≠ 0 := by
      intro j
      have := hH 1 (by norm_num) ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩
      intro hj; apply this; rw [Matrix.det_unique]; exact hj
    obtain ⟨j, k, hjk, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j => H 1 j / H 0 j) (by simpa using hlt)
    have hinj : Function.Injective ![j, k] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
    have := hH 2 (by norm_num) ⟨![j, k], hinj⟩
    apply this
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Function.Embedding.coeFn_mk]
    have e0 : (Fin.castLE (by norm_num : 2 ≤ 20) 0 : Fin 20) = 0 := rfl
    have e1 : (Fin.castLE (by norm_num : 2 ≤ 20) 1 : Fin 20) = 1 := rfl
    simp only [e0, e1, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_eq_div_iff (h0 j) (h0 k)] at heq
    linear_combination -heq
  · intro hn
    let x : Fin n → K := fun j => (Fintype.equivFin K).symm (Fin.castLE hn j)
    have hx : Function.Injective x :=
      (Fintype.equivFin K).symm.injective.comp (Fin.castLE_injective hn)
    refine ⟨Matrix.of fun i j => x j ^ (i : ℕ), fun d hd c => ?_⟩
    have : (Matrix.of fun (i : Fin 20) (j : Fin n) => x j ^ (i : ℕ)).submatrix (Fin.castLE hd) c =
        (Matrix.vandermonde (fun j => x (c j))).transpose := by
      ext i j; simp [Matrix.vandermonde_apply]
    rw [this, Matrix.det_transpose, Ne, ← Ne, Matrix.det_vandermonde_ne_zero_iff]
    exact hx.comp c.injective
