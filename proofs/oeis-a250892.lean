import OMAStatements.S_oeis_a250892
import Mathlib

open OMA.S_oeis_a250892 PowerSeries

namespace P250892

abbrev Col := Fin 3 → Fin 3

def ok (r r' : Col) : Prop := ∀ j : Fin 2, Blk (r j.castSucc) (r j.succ) (r' j.castSucc) (r' j.succ)

instance (c d : Col) : Decidable (ok c d) := by unfold ok Blk; infer_instance

def V (m : ℕ) (f : Fin (m + 1) → Col) : Prop := ∀ j : Fin m, ok (f j.castSucc) (f j.succ)

instance (m : ℕ) (f : Fin (m + 1) → Col) : Decidable (V m f) := by unfold V; infer_instance

def e (n : ℕ) : {x : Fin (n + 1) → Fin 3 → Fin 3 // ∀ i : Fin n, ∀ j : Fin 2,
      Blk (x i.castSucc j.castSucc) (x i.castSucc j.succ) (x i.succ j.castSucc) (x i.succ j.succ)} ≃
    {y : Fin (n + 1) → Col // V n y} :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun x => Iff.rfl)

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

def eC : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 where
  toFun f := (f 0, f 1, f 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

theorem eCs (p : Fin 3 × Fin 3 × Fin 3) : eC.symm p = ![p.1, p.2.1, p.2.2] := rfl

theorem sumC (g : Col → ℕ) : ∑ s, g s = g ![0, 0, 0] + g ![0, 0, 1] + g ![0, 0, 2] + g ![0, 1, 0] + g ![0, 1, 1] + g ![0, 1, 2] + g ![0, 2, 0] + g ![0, 2, 1] + g ![0, 2, 2] + g ![1, 0, 0] + g ![1, 0, 1] + g ![1, 0, 2] + g ![1, 1, 0] + g ![1, 1, 1] + g ![1, 1, 2] + g ![1, 2, 0] + g ![1, 2, 1] + g ![1, 2, 2] + g ![2, 0, 0] + g ![2, 0, 1] + g ![2, 0, 2] + g ![2, 1, 0] + g ![2, 1, 1] + g ![2, 1, 2] + g ![2, 2, 0] + g ![2, 2, 1] + g ![2, 2, 2] := by
  rw [← eC.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, eCs]
  ring

set_option maxHeartbeats 4000000 in
theorem Hs (m : ℕ) :
    H (m + 1) ![0, 0, 0] = H m ![0, 0, 0] + H m ![0, 0, 1] + H m ![0, 0, 2] + H m ![0, 1, 1] + H m ![0, 1, 2] + H m ![0, 2, 2] + H m ![1, 1, 1] + H m ![1, 1, 2] + H m ![1, 2, 2] + H m ![2, 2, 2] ∧
    H (m + 1) ![0, 0, 1] = H m ![0, 0, 1] + H m ![0, 0, 2] + H m ![0, 1, 2] + H m ![1, 1, 2] ∧
    H (m + 1) ![0, 0, 2] = H m ![0, 0, 2] ∧
    H (m + 1) ![0, 1, 0] = H m ![0, 1, 0] + H m ![0, 1, 1] + H m ![0, 1, 2] + H m ![0, 2, 1] + H m ![0, 2, 2] + H m ![1, 2, 1] + H m ![1, 2, 2] ∧
    H (m + 1) ![0, 1, 1] = H m ![0, 1, 1] + H m ![0, 1, 2] + H m ![0, 2, 2] + H m ![1, 2, 2] ∧
    H (m + 1) ![0, 1, 2] = H m ![0, 1, 2] ∧
    H (m + 1) ![0, 2, 0] = H m ![0, 2, 0] + H m ![0, 2, 1] + H m ![0, 2, 2] ∧
    H (m + 1) ![0, 2, 1] = H m ![0, 2, 1] + H m ![0, 2, 2] ∧
    H (m + 1) ![0, 2, 2] = H m ![0, 2, 2] ∧
    H (m + 1) ![1, 0, 0] = H m ![0, 1, 1] + H m ![0, 1, 2] + H m ![0, 2, 2] + H m ![1, 0, 0] + H m ![1, 0, 1] + H m ![1, 0, 2] + H m ![1, 1, 1] + H m ![1, 1, 2] + H m ![1, 2, 2] + H m ![2, 1, 1] + H m ![2, 1, 2] + H m ![2, 2, 2] ∧
    H (m + 1) ![1, 0, 1] = H m ![0, 1, 2] + H m ![1, 0, 1] + H m ![1, 0, 2] + H m ![1, 1, 2] + H m ![2, 1, 2] ∧
    H (m + 1) ![1, 0, 2] = H m ![1, 0, 2] ∧
    H (m + 1) ![1, 1, 0] = H m ![0, 0, 1] + H m ![0, 0, 2] + H m ![0, 2, 1] + H m ![0, 2, 2] + H m ![1, 1, 0] + H m ![1, 1, 1] + H m ![1, 1, 2] + H m ![1, 2, 1] + H m ![1, 2, 2] + H m ![2, 2, 1] + H m ![2, 2, 2] ∧
    H (m + 1) ![1, 1, 1] = H m ![0, 0, 0] + H m ![0, 0, 2] + H m ![0, 2, 2] + H m ![1, 1, 1] + H m ![1, 1, 2] + H m ![1, 2, 2] + H m ![2, 2, 2] ∧
    H (m + 1) ![1, 1, 2] = H m ![0, 0, 1] + H m ![1, 1, 2] ∧
    H (m + 1) ![1, 2, 0] = H m ![0, 1, 1] + H m ![0, 1, 2] + H m ![1, 2, 0] + H m ![1, 2, 1] + H m ![1, 2, 2] ∧
    H (m + 1) ![1, 2, 1] = H m ![0, 1, 0] + H m ![0, 1, 2] + H m ![1, 2, 1] + H m ![1, 2, 2] ∧
    H (m + 1) ![1, 2, 2] = H m ![0, 1, 1] + H m ![1, 2, 2] ∧
    H (m + 1) ![2, 0, 0] = H m ![0, 2, 2] + H m ![1, 1, 1] + H m ![1, 1, 2] + H m ![1, 2, 2] + H m ![2, 0, 0] + H m ![2, 0, 1] + H m ![2, 0, 2] + H m ![2, 1, 1] + H m ![2, 1, 2] + H m ![2, 2, 2] ∧
    H (m + 1) ![2, 0, 1] = H m ![1, 1, 2] + H m ![2, 0, 1] + H m ![2, 0, 2] + H m ![2, 1, 2] ∧
    H (m + 1) ![2, 0, 2] = H m ![2, 0, 2] ∧
    H (m + 1) ![2, 1, 0] = H m ![1, 0, 1] + H m ![1, 0, 2] + H m ![1, 2, 1] + H m ![1, 2, 2] + H m ![2, 1, 0] + H m ![2, 1, 1] + H m ![2, 1, 2] + H m ![2, 2, 1] + H m ![2, 2, 2] ∧
    H (m + 1) ![2, 1, 1] = H m ![1, 0, 0] + H m ![1, 0, 2] + H m ![1, 2, 2] + H m ![2, 1, 1] + H m ![2, 1, 2] + H m ![2, 2, 2] ∧
    H (m + 1) ![2, 1, 2] = H m ![1, 0, 1] + H m ![2, 1, 2] ∧
    H (m + 1) ![2, 2, 0] = H m ![0, 0, 2] + H m ![1, 1, 1] + H m ![1, 1, 2] + H m ![2, 2, 0] + H m ![2, 2, 1] + H m ![2, 2, 2] ∧
    H (m + 1) ![2, 2, 1] = H m ![1, 1, 0] + H m ![1, 1, 2] + H m ![2, 2, 1] + H m ![2, 2, 2] ∧
    H (m + 1) ![2, 2, 2] = H m ![0, 0, 0] + H m ![1, 1, 1] + H m ![2, 2, 2] := by
  simp [H_succ, sumC, ok, Blk]

theorem B1 :
    H 1 ![0, 0, 0] = 10 ∧
    H 1 ![0, 0, 1] = 4 ∧
    H 1 ![0, 0, 2] = 1 ∧
    H 1 ![0, 1, 0] = 7 ∧
    H 1 ![0, 1, 1] = 4 ∧
    H 1 ![0, 1, 2] = 1 ∧
    H 1 ![0, 2, 0] = 3 ∧
    H 1 ![0, 2, 1] = 2 ∧
    H 1 ![0, 2, 2] = 1 ∧
    H 1 ![1, 0, 0] = 12 ∧
    H 1 ![1, 0, 1] = 5 ∧
    H 1 ![1, 0, 2] = 1 ∧
    H 1 ![1, 1, 0] = 11 ∧
    H 1 ![1, 1, 1] = 7 ∧
    H 1 ![1, 1, 2] = 2 ∧
    H 1 ![1, 2, 0] = 5 ∧
    H 1 ![1, 2, 1] = 4 ∧
    H 1 ![1, 2, 2] = 2 ∧
    H 1 ![2, 0, 0] = 10 ∧
    H 1 ![2, 0, 1] = 4 ∧
    H 1 ![2, 0, 2] = 1 ∧
    H 1 ![2, 1, 0] = 9 ∧
    H 1 ![2, 1, 1] = 6 ∧
    H 1 ![2, 1, 2] = 2 ∧
    H 1 ![2, 2, 0] = 6 ∧
    H 1 ![2, 2, 1] = 4 ∧
    H 1 ![2, 2, 2] = 3 := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26⟩ := Hs 0
  
  simp only [Nat.reduceAdd, zero_add] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26
  simp only [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, H0]
  norm_num

theorem B2 :
    H 2 ![0, 0, 0] = 35 ∧
    H 2 ![0, 0, 1] = 8 ∧
    H 2 ![0, 0, 2] = 1 ∧
    H 2 ![0, 1, 0] = 21 ∧
    H 2 ![0, 1, 1] = 8 ∧
    H 2 ![0, 1, 2] = 1 ∧
    H 2 ![0, 2, 0] = 6 ∧
    H 2 ![0, 2, 1] = 3 ∧
    H 2 ![0, 2, 2] = 1 ∧
    H 2 ![1, 0, 0] = 46 ∧
    H 2 ![1, 0, 1] = 11 ∧
    H 2 ![1, 0, 2] = 1 ∧
    H 2 ![1, 1, 0] = 41 ∧
    H 2 ![1, 1, 1] = 26 ∧
    H 2 ![1, 1, 2] = 6 ∧
    H 2 ![1, 2, 0] = 16 ∧
    H 2 ![1, 2, 1] = 14 ∧
    H 2 ![1, 2, 2] = 6 ∧
    H 2 ![2, 0, 0] = 38 ∧
    H 2 ![2, 0, 1] = 9 ∧
    H 2 ![2, 0, 2] = 1 ∧
    H 2 ![2, 1, 0] = 36 ∧
    H 2 ![2, 1, 1] = 26 ∧
    H 2 ![2, 1, 2] = 7 ∧
    H 2 ![2, 2, 0] = 23 ∧
    H 2 ![2, 2, 1] = 20 ∧
    H 2 ![2, 2, 2] = 20 := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26⟩ := Hs 1
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26⟩ := B1
  simp only [Nat.reduceAdd] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26
  simp only [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26]
  norm_num

theorem B3 :
    H 3 ![0, 0, 0] = 112 ∧
    H 3 ![0, 0, 1] = 16 ∧
    H 3 ![0, 0, 2] = 1 ∧
    H 3 ![0, 1, 0] = 54 ∧
    H 3 ![0, 1, 1] = 16 ∧
    H 3 ![0, 1, 2] = 1 ∧
    H 3 ![0, 2, 0] = 10 ∧
    H 3 ![0, 2, 1] = 4 ∧
    H 3 ![0, 2, 2] = 1 ∧
    H 3 ![1, 0, 0] = 159 ∧
    H 3 ![1, 0, 1] = 26 ∧
    H 3 ![1, 0, 2] = 1 ∧
    H 3 ![1, 1, 0] = 146 ∧
    H 3 ![1, 1, 1] = 95 ∧
    H 3 ![1, 1, 2] = 14 ∧
    H 3 ![1, 2, 0] = 45 ∧
    H 3 ![1, 2, 1] = 42 ∧
    H 3 ![1, 2, 2] = 14 ∧
    H 3 ![2, 0, 0] = 140 ∧
    H 3 ![2, 0, 1] = 23 ∧
    H 3 ![2, 0, 2] = 1 ∧
    H 3 ![2, 1, 0] = 141 ∧
    H 3 ![2, 1, 1] = 106 ∧
    H 3 ![2, 1, 2] = 18 ∧
    H 3 ![2, 2, 0] = 96 ∧
    H 3 ![2, 2, 1] = 87 ∧
    H 3 ![2, 2, 2] = 81 := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26⟩ := Hs 2
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26⟩ := B2
  simp only [Nat.reduceAdd] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26
  simp only [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26]
  norm_num

theorem Hf (m : ℕ) (hm : 3 ≤ m) :
    (H m ![0, 0, 0] : ℚ) = (1 / 2 : ℚ) + (-2 : ℚ) * (2 : ℚ) ^ m + (85 / 18 : ℚ) * (3 : ℚ) ^ m ∧
    (H m ![0, 0, 1] : ℚ) = (2 : ℚ) * (2 : ℚ) ^ m ∧
    (H m ![0, 0, 2] : ℚ) = (1 : ℚ) ∧
    (H m ![0, 1, 0] : ℚ) = (9 / 4 : ℚ) * (2 : ℚ) ^ m + (3 / 2 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m ∧
    (H m ![0, 1, 1] : ℚ) = (2 : ℚ) * (2 : ℚ) ^ m ∧
    (H m ![0, 1, 2] : ℚ) = (1 : ℚ) ∧
    (H m ![0, 2, 0] : ℚ) = (1 : ℚ) + (3 / 2 : ℚ) * (m : ℚ) ^ 1 + (1 / 2 : ℚ) * (m : ℚ) ^ 2 ∧
    (H m ![0, 2, 1] : ℚ) = (1 : ℚ) + (1 : ℚ) * (m : ℚ) ^ 1 ∧
    (H m ![0, 2, 2] : ℚ) = (1 : ℚ) ∧
    (H m ![1, 0, 0] : ℚ) = (-1 / 2 : ℚ) + (-73 / 16 : ℚ) * (2 : ℚ) ^ m + (-5 / 4 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m + (3 / 16 : ℚ) * (m : ℚ) ^ 2 * (2 : ℚ) ^ m + (425 / 54 : ℚ) * (3 : ℚ) ^ m ∧
    (H m ![1, 0, 1] : ℚ) = (7 / 4 : ℚ) * (2 : ℚ) ^ m + (1 / 2 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m ∧
    (H m ![1, 0, 2] : ℚ) = (1 : ℚ) ∧
    (H m ![1, 1, 0] : ℚ) = (1 / 2 : ℚ) + (-89 / 16 : ℚ) * (2 : ℚ) ^ m + (-3 / 2 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m + (3 / 16 : ℚ) * (m : ℚ) ^ 2 * (2 : ℚ) ^ m + (425 / 54 : ℚ) * (3 : ℚ) ^ m ∧
    (H m ![1, 1, 1] : ℚ) = (-1 / 2 : ℚ) + (-4 : ℚ) * (2 : ℚ) ^ m + (85 / 18 : ℚ) * (3 : ℚ) ^ m ∧
    (H m ![1, 1, 2] : ℚ) = (-2 : ℚ) + (2 : ℚ) * (2 : ℚ) ^ m ∧
    (H m ![1, 2, 0] : ℚ) = (-3 / 2 : ℚ) * (m : ℚ) ^ 1 + (-1 / 2 : ℚ) * (m : ℚ) ^ 2 + (9 / 4 : ℚ) * (2 : ℚ) ^ m + (3 / 2 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m ∧
    (H m ![1, 2, 1] : ℚ) = (-1 : ℚ) + (-1 : ℚ) * (m : ℚ) ^ 1 + (5 / 4 : ℚ) * (2 : ℚ) ^ m + (3 / 2 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m ∧
    (H m ![1, 2, 2] : ℚ) = (-2 : ℚ) + (2 : ℚ) * (2 : ℚ) ^ m ∧
    (H m ![2, 0, 0] : ℚ) = (5 / 2 : ℚ) + (-1 / 2 : ℚ) * (m : ℚ) ^ 1 + (-1 / 2 : ℚ) * (m : ℚ) ^ 2 + (-105 / 16 : ℚ) * (2 : ℚ) ^ m + (-5 / 4 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m + (3 / 16 : ℚ) * (m : ℚ) ^ 2 * (2 : ℚ) ^ m + (425 / 54 : ℚ) * (3 : ℚ) ^ m ∧
    (H m ![2, 0, 1] : ℚ) = (-1 : ℚ) * (m : ℚ) ^ 1 + (7 / 4 : ℚ) * (2 : ℚ) ^ m + (1 / 2 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m ∧
    (H m ![2, 0, 2] : ℚ) = (1 : ℚ) ∧
    (H m ![2, 1, 0] : ℚ) = (-13 / 4 : ℚ) + (1 : ℚ) * (m : ℚ) ^ 1 + (-1 / 2 : ℚ) * (m : ℚ) ^ 2 + (-49 / 8 : ℚ) * (2 : ℚ) ^ m + (-11 / 4 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m + (3 / 8 : ℚ) * (m : ℚ) ^ 2 * (2 : ℚ) ^ m + (935 / 108 : ℚ) * (3 : ℚ) ^ m ∧
    (H m ![2, 1, 1] : ℚ) = (-83 / 16 : ℚ) * (2 : ℚ) ^ m + (-3 / 2 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m + (3 / 16 : ℚ) * (m : ℚ) ^ 2 * (2 : ℚ) ^ m + (170 / 27 : ℚ) * (3 : ℚ) ^ m ∧
    (H m ![2, 1, 2] : ℚ) = (3 / 4 : ℚ) * (2 : ℚ) ^ m + (1 / 2 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m ∧
    (H m ![2, 2, 0] : ℚ) = (3 / 2 : ℚ) + (1 : ℚ) * (m : ℚ) ^ 1 + (-125 / 16 : ℚ) * (2 : ℚ) ^ m + (-3 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m + (3 / 16 : ℚ) * (m : ℚ) ^ 2 * (2 : ℚ) ^ m + (425 / 54 : ℚ) * (3 : ℚ) ^ m ∧
    (H m ![2, 2, 1] : ℚ) = (1 : ℚ) + (-87 / 16 : ℚ) * (2 : ℚ) ^ m + (-9 / 4 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m + (3 / 16 : ℚ) * (m : ℚ) ^ 2 * (2 : ℚ) ^ m + (170 / 27 : ℚ) * (3 : ℚ) ^ m ∧
    (H m ![2, 2, 2] : ℚ) = (3 / 2 : ℚ) + (-6 : ℚ) * (2 : ℚ) ^ m + (85 / 18 : ℚ) * (3 : ℚ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26⟩ := B3
    rw [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26]
    norm_num
  | succ m hm ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := ih
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26⟩ := Hs m
    rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26]
    push_cast
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem aS (n : ℕ) : a n = H n ![0, 0, 0] + H n ![0, 0, 1] + H n ![0, 0, 2] + H n ![0, 1, 0] + H n ![0, 1, 1] + H n ![0, 1, 2] + H n ![0, 2, 0] + H n ![0, 2, 1] + H n ![0, 2, 2] + H n ![1, 0, 0] + H n ![1, 0, 1] + H n ![1, 0, 2] + H n ![1, 1, 0] + H n ![1, 1, 1] + H n ![1, 1, 2] + H n ![1, 2, 0] + H n ![1, 2, 1] + H n ![1, 2, 2] + H n ![2, 0, 0] + H n ![2, 0, 1] + H n ![2, 0, 2] + H n ![2, 1, 0] + H n ![2, 1, 1] + H n ![2, 1, 2] + H n ![2, 2, 0] + H n ![2, 2, 1] + H n ![2, 2, 2] := by
  rw [card_eq, sum_cons, sumC]
  rfl

theorem aval (n : ℕ) (hn : 3 ≤ n) : (a n : ℚ) = (567 - 3807 * 2 ^ n + 7225 * 3 ^ n - 54 * (-1 + 15 * 2 ^ n) * (n : ℚ) + 54 * (-2 + 3 * 2 ^ n) * (n : ℚ) ^ 2) / 108 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := Hf n hn
  rw [aS]
  push_cast
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26]
  ring

theorem a0 : (a 0 : ℚ) = 27 := by
  rw [aS]; simp only [H0]; norm_num

theorem a1 : (a 1 : ℚ) = 127 := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26⟩ := B1
  rw [aS]; simp only [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26]; norm_num

theorem a2 : (a 2 : ℚ) = 431 := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26⟩ := B2
  rw [aS]; simp only [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26]; norm_num

end P250892

open P250892 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250892.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    rw [show k + 10 - 1 = k + 9 by omega, show k + 10 - 2 = k + 8 by omega, show k + 10 - 3 = k + 7 by omega, show k + 10 - 4 = k + 6 by omega, show k + 10 - 5 = k + 5 by omega, show k + 10 - 6 = k + 4 by omega, show k + 10 - 7 = k + 3 by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp only [aval _ (show 3 ≤ k + 10 by omega), aval _ (show 3 ≤ k + 9 by omega), aval _ (show 3 ≤ k + 8 by omega), aval _ (show 3 ≤ k + 7 by omega), aval _ (show 3 ≤ k + 6 by omega), aval _ (show 3 ≤ k + 5 by omega), aval _ (show 3 ≤ k + 4 by omega), aval _ (show 3 ≤ k + 3 by omega)]
    push_cast
    ring
  · have hm : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X) ^ 3 * (1 - 3 * PowerSeries.X)) = PowerSeries.X * (127 - 1093 * PowerSeries.X + 3898 * PowerSeries.X ^ 2 - 7364 * PowerSeries.X ^ 3 + 7674 * PowerSeries.X ^ 4 - 3984 * PowerSeries.X ^ 5 + 498 * PowerSeries.X ^ 6 + 328 * PowerSeries.X ^ 7 - 88 * PowerSeries.X ^ 8) := by
      have hq : ∀ F : PowerSeries ℚ, F * ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X) ^ 3 * (1 - 3 * PowerSeries.X)) = F - C (12 : ℚ) * (F * X ^ 1) + C (60 : ℚ) * (F * X ^ 2) - C (162 : ℚ) * (F * X ^ 3) + C (255 : ℚ) * (F * X ^ 4) - C (234 : ℚ) * (F * X ^ 5) + C (116 : ℚ) * (F * X ^ 6) - C (24 : ℚ) * (F * X ^ 7) := by
        intro F; simp only [map_ofNat, map_one, pow_one, map_neg]; ring
      have hr : (PowerSeries.X * (127 - 1093 * PowerSeries.X + 3898 * PowerSeries.X ^ 2 - 7364 * PowerSeries.X ^ 3 + 7674 * PowerSeries.X ^ 4 - 3984 * PowerSeries.X ^ 5 + 498 * PowerSeries.X ^ 6 + 328 * PowerSeries.X ^ 7 - 88 * PowerSeries.X ^ 8) : PowerSeries ℚ) = C (127 : ℚ) * X ^ 1 - C (1093 : ℚ) * X ^ 2 + C (3898 : ℚ) * X ^ 3 - C (7364 : ℚ) * X ^ 4 + C (7674 : ℚ) * X ^ 5 - C (3984 : ℚ) * X ^ 6 + C (498 : ℚ) * X ^ 7 + C (328 : ℚ) * X ^ 8 - C (88 : ℚ) * X ^ 9 := by
        simp only [map_ofNat, map_one, pow_one, map_neg]; ring
      rw [hq, hr]
      ext n
      simp only [map_add, map_sub, map_neg, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_C, coeff_X_pow, coeff_one]
      by_cases hn : n < 10
      · interval_cases n <;> simp [a0, a1, a2, aval] <;> norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show 1 ≤ m + 10 by omega, show 2 ≤ m + 10 by omega, show 3 ≤ m + 10 by omega, show 4 ≤ m + 10 by omega, show 5 ≤ m + 10 by omega, show 6 ≤ m + 10 by omega, show 7 ≤ m + 10 by omega, show m + 10 ≠ 0 by omega, show m + 10 ≠ 1 by omega, show m + 10 ≠ 2 by omega, show m + 10 ≠ 3 by omega, show m + 10 ≠ 4 by omega, show m + 10 ≠ 5 by omega, show m + 10 ≠ 6 by omega, show m + 10 ≠ 7 by omega, show m + 10 ≠ 8 by omega, show m + 10 ≠ 9 by omega, show m + 10 ≠ 0 by omega, show m + 9 ≠ 0 by omega, show m + 8 ≠ 0 by omega, show m + 7 ≠ 0 by omega, show m + 6 ≠ 0 by omega, show m + 5 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 3 ≠ 0 by omega, if_true, if_false, aval _ (show 3 ≤ m + 3 by omega), aval _ (show 3 ≤ m + 4 by omega), aval _ (show 3 ≤ m + 5 by omega), aval _ (show 3 ≤ m + 6 by omega), aval _ (show 3 ≤ m + 7 by omega), aval _ (show 3 ≤ m + 8 by omega), aval _ (show 3 ≤ m + 9 by omega), aval _ (show 3 ≤ m + 10 by omega)]
        push_cast
        ring
    have hd : constantCoeff ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X) ^ 3 * (1 - 3 * PowerSeries.X) : PowerSeries ℚ) ≠ 0 := by simp
    rw [G, ← hm, mul_assoc, PowerSeries.mul_inv_cancel _ hd, mul_one]
  · intro n hn
    rw [aval n (by omega)]
