import OMAStatements.S_oeis_a250878
import Mathlib

open OMA.S_oeis_a250878 PowerSeries

namespace P250878

abbrev Col := Fin 2 → Fin 4

def ok (c d : Col) : Prop := Blk (c 0) (d 0) (c 1) (d 1)

instance (c d : Col) : Decidable (ok c d) := by unfold ok Blk; infer_instance

def V (m : ℕ) (f : Fin (m + 1) → Col) : Prop := ∀ j : Fin m, ok (f j.castSucc) (f j.succ)

instance (m : ℕ) (f : Fin (m + 1) → Col) : Decidable (V m f) := by unfold V; infer_instance

def e (n : ℕ) : {x : Fin 2 → Fin (n + 1) → Fin 4 // Good n x} ≃ {y : Fin (n + 1) → Col // V n y} :=
  Equiv.subtypeEquiv (Equiv.piComm _) (fun x => by
    constructor
    · intro h j
      exact h 0 j
    · intro h i j
      fin_cases i
      exact h j)

theorem card_eq (n : ℕ) : a n = ∑ f : Fin (n + 1) → Col, if V n f then 1 else 0 := by
  rw [a, Nat.card_congr (e n), Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

theorem V_cons (m : ℕ) (r : Col) (y : Fin (m + 1) → Col) :
    V (m + 1) (Fin.cons r y : Fin (m + 2) → Col) ↔ ok r (y 0) ∧ V m y := by
  unfold V
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

theorem sum_cons {n : ℕ} (F : (Fin (n + 1) → Col) → ℕ) :
    ∑ f, F f = ∑ x : Col, ∑ g : Fin n → Col, F (Fin.cons x g) := by
  rw [← (Fin.consEquiv (fun _ => Col)).sum_comp, Fintype.sum_prod_type]
  rfl

def H (m : ℕ) (r : Col) : ℕ :=
  ∑ y : Fin m → Col, if V m (Fin.cons r y : Fin (m + 1) → Col) then 1 else 0

theorem H_succ (m : ℕ) (r : Col) :
    H (m + 1) r = ∑ s, if ok r s then H m s else 0 := by
  rw [H, sum_cons]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : ok r s
  · rw [if_pos hs, H]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [V_cons, Fin.cons_zero, hs, true_and]
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [V_cons, Fin.cons_zero, hs]

theorem H0 (r : Col) : H 0 r = 1 := by
  rw [H, Fintype.sum_unique, if_pos]
  intro i
  exact i.elim0

theorem sumC (g : Col → ℕ) : ∑ s, g s = g ![0, 0] + g ![0, 1] + g ![0, 2] + g ![0, 3] + g ![1, 0] + g ![1, 1] + g ![1, 2] + g ![1, 3] + g ![2, 0] + g ![2, 1] + g ![2, 2] + g ![2, 3] + g ![3, 0] + g ![3, 1] + g ![3, 2] + g ![3, 3] := by
  have e : ∀ a b : Fin 4, (piFinTwoEquiv fun _ => Fin 4).symm (a, b) = ![a, b] := by
    intro a b; funext i; fin_cases i <;> rfl
  rw [← (piFinTwoEquiv fun _ => Fin 4).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, e]
  ring

theorem Hs (m : ℕ) :
    H (m + 1) ![0, 0] = H m ![0, 0] + H m ![0, 1] + H m ![0, 2] + H m ![0, 3] + H m ![1, 1] + H m ![1, 2] + H m ![1, 3] + H m ![2, 2] + H m ![2, 3] + H m ![3, 3] ∧
    H (m + 1) ![0, 1] = H m ![0, 1] + H m ![0, 2] + H m ![0, 3] + H m ![1, 2] + H m ![1, 3] + H m ![2, 3] ∧
    H (m + 1) ![0, 2] = H m ![0, 2] + H m ![0, 3] + H m ![1, 3] ∧
    H (m + 1) ![0, 3] = H m ![0, 3] ∧
    H (m + 1) ![1, 0] = H m ![0, 1] + H m ![0, 2] + H m ![0, 3] + H m ![1, 0] + H m ![1, 1] + H m ![1, 2] + H m ![1, 3] + H m ![2, 1] + H m ![2, 2] + H m ![2, 3] + H m ![3, 2] + H m ![3, 3] ∧
    H (m + 1) ![1, 1] = H m ![0, 2] + H m ![0, 3] + H m ![1, 1] + H m ![1, 2] + H m ![1, 3] + H m ![2, 2] + H m ![2, 3] + H m ![3, 3] ∧
    H (m + 1) ![1, 2] = H m ![0, 3] + H m ![1, 2] + H m ![1, 3] + H m ![2, 3] ∧
    H (m + 1) ![1, 3] = H m ![1, 3] ∧
    H (m + 1) ![2, 0] = H m ![0, 2] + H m ![0, 3] + H m ![1, 1] + H m ![1, 2] + H m ![1, 3] + H m ![2, 0] + H m ![2, 1] + H m ![2, 2] + H m ![2, 3] + H m ![3, 1] + H m ![3, 2] + H m ![3, 3] ∧
    H (m + 1) ![2, 1] = H m ![0, 3] + H m ![1, 2] + H m ![1, 3] + H m ![2, 1] + H m ![2, 2] + H m ![2, 3] + H m ![3, 2] + H m ![3, 3] ∧
    H (m + 1) ![2, 2] = H m ![1, 3] + H m ![2, 2] + H m ![2, 3] + H m ![3, 3] ∧
    H (m + 1) ![2, 3] = H m ![2, 3] ∧
    H (m + 1) ![3, 0] = H m ![0, 3] + H m ![1, 2] + H m ![1, 3] + H m ![2, 1] + H m ![2, 2] + H m ![2, 3] + H m ![3, 0] + H m ![3, 1] + H m ![3, 2] + H m ![3, 3] ∧
    H (m + 1) ![3, 1] = H m ![1, 3] + H m ![2, 2] + H m ![2, 3] + H m ![3, 1] + H m ![3, 2] + H m ![3, 3] ∧
    H (m + 1) ![3, 2] = H m ![2, 3] + H m ![3, 2] + H m ![3, 3] ∧
    H (m + 1) ![3, 3] = H m ![3, 3] := by
  simp [H_succ, sumC, ok, Blk]

theorem Hf (m : ℕ) :
    (H m ![0, 0] : ℚ) = (1 : ℚ) + (10 / 3 : ℚ) * (m : ℚ) ^ 1 + (7 / 2 : ℚ) * (m : ℚ) ^ 2 + (13 / 6 : ℚ) * (m : ℚ) ^ 3 ∧
    (H m ![0, 1] : ℚ) = (1 : ℚ) + (5 / 2 : ℚ) * (m : ℚ) ^ 1 + (5 / 2 : ℚ) * (m : ℚ) ^ 2 ∧
    (H m ![0, 2] : ℚ) = (1 : ℚ) + (2 : ℚ) * (m : ℚ) ^ 1 ∧
    (H m ![0, 3] : ℚ) = (1 : ℚ) ∧
    (H m ![1, 0] : ℚ) = (1 : ℚ) + (7 / 2 : ℚ) * (m : ℚ) ^ 1 + (4 : ℚ) * (m : ℚ) ^ 2 + (7 / 2 : ℚ) * (m : ℚ) ^ 3 ∧
    (H m ![1, 1] : ℚ) = (1 : ℚ) + (3 : ℚ) * (m : ℚ) ^ 1 + (4 : ℚ) * (m : ℚ) ^ 2 ∧
    (H m ![1, 2] : ℚ) = (1 : ℚ) + (3 : ℚ) * (m : ℚ) ^ 1 ∧
    (H m ![1, 3] : ℚ) = (1 : ℚ) ∧
    (H m ![2, 0] : ℚ) = (1 : ℚ) + (7 / 2 : ℚ) * (m : ℚ) ^ 1 + (4 : ℚ) * (m : ℚ) ^ 2 + (7 / 2 : ℚ) * (m : ℚ) ^ 3 ∧
    (H m ![2, 1] : ℚ) = (1 : ℚ) + (3 : ℚ) * (m : ℚ) ^ 1 + (4 : ℚ) * (m : ℚ) ^ 2 ∧
    (H m ![2, 2] : ℚ) = (1 : ℚ) + (3 : ℚ) * (m : ℚ) ^ 1 ∧
    (H m ![2, 3] : ℚ) = (1 : ℚ) ∧
    (H m ![3, 0] : ℚ) = (1 : ℚ) + (10 / 3 : ℚ) * (m : ℚ) ^ 1 + (7 / 2 : ℚ) * (m : ℚ) ^ 2 + (13 / 6 : ℚ) * (m : ℚ) ^ 3 ∧
    (H m ![3, 1] : ℚ) = (1 : ℚ) + (5 / 2 : ℚ) * (m : ℚ) ^ 1 + (5 / 2 : ℚ) * (m : ℚ) ^ 2 ∧
    (H m ![3, 2] : ℚ) = (1 : ℚ) + (2 : ℚ) * (m : ℚ) ^ 1 ∧
    (H m ![3, 3] : ℚ) = (1 : ℚ) := by
  induction m with
  | zero => simp only [H0]; norm_num
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := ih
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ := Hs m
    rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]
    push_cast
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem aS (n : ℕ) : a n = H n ![0, 0] + H n ![0, 1] + H n ![0, 2] + H n ![0, 3] + H n ![1, 0] + H n ![1, 1] + H n ![1, 2] + H n ![1, 3] + H n ![2, 0] + H n ![2, 1] + H n ![2, 2] + H n ![2, 3] + H n ![3, 0] + H n ![3, 1] + H n ![3, 2] + H n ![3, 3] := by
  rw [card_eq, sum_cons, sumC]
  rfl

theorem aval (n : ℕ) : (a n : ℚ) = (34 * (n : ℚ) ^ 3 + 84 * (n : ℚ) ^ 2 + 104 * (n : ℚ) + 48) / 3 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := Hf n
  rw [aS]
  push_cast
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  ring

end P250878

open P250878 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250878.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := aval 1
    norm_num at h
    exact_mod_cast h
  · have h := aval 2
    norm_num at h
    exact_mod_cast h
  · have h := aval 3
    norm_num at h
    exact_mod_cast h
  · have h := aval 4
    norm_num at h
    exact_mod_cast h
  · intro n _
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp only [aval]
    push_cast
    ring
  · intro n _
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [aval]
    ring
