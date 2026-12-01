import OMAStatements.S_mo_203357
import Mathlib

namespace MO203357

/-- Over a finite field, a matrix with at least two rows and the property of the question has
at most as many columns as the field has elements: the first entry of every column is nonzero
(case d = 1), and two distinct columns with the same ratio of second to first entry would give a
singular 2 x 2 matrix (case d = 2), so the ratio is an injective map from the columns to F. -/
theorem bound {F : Type*} [Field F] [Finite F] {m N : ℕ} (hm : 2 ≤ m)
    (H : Matrix (Fin m) (Fin N) F) (hH : OMA.S_mo_203357.HasProperty H) :
    N ≤ Nat.card F := by
  have h0 : ∀ j : Fin N, H ⟨0, by omega⟩ j ≠ 0 := by
    intro j
    have := hH 1 (by omega) (fun _ => j) (fun a b _ => Subsingleton.elim a b)
    simpa [Matrix.det_unique, Fin.castLE] using this
  by_contra hlt
  push Not at hlt
  have : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F < Fintype.card (Fin N) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hlt
  obtain ⟨j, k, hjk, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j => H ⟨1, by omega⟩ j / H ⟨0, by omega⟩ j) hc
  have hinj : Function.Injective ![j, k] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have := hH 2 hm ![j, k] hinj
  apply this
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hj := h0 j
  have hk := h0 k
  rw [div_eq_div_iff hj hk] at he
  have e0 : (Fin.castLE hm (0 : Fin 2)) = ⟨0, by omega⟩ := rfl
  have e1 : (Fin.castLE hm (1 : Fin 2)) = ⟨1, by omega⟩ := rfl
  rw [e0, e1]
  linear_combination -he

end MO203357

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203357.main) := by
  rintro ⟨m, hm, N, hN, H, hH⟩
  have h := MO203357.bound hm H hH
  rw [GaloisField.card 2 8 (by norm_num)] at h
  omega
