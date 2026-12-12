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
  have okOf (r r' : Col) (h : ok r r' := by decide) : ok r r' := h
  have notOk (r r' : Col) (h : ¬ ok r r' := by decide) : ¬ ok r r' := h
  have k0 := okOf ![0, 0, 0] ![0, 0, 0]
  have k1 := okOf ![0, 0, 0] ![0, 0, 1]
  have k2 := okOf ![0, 0, 0] ![0, 0, 2]
  have k3 := notOk ![0, 0, 0] ![0, 1, 0]
  have k4 := okOf ![0, 0, 0] ![0, 1, 1]
  have k5 := okOf ![0, 0, 0] ![0, 1, 2]
  have k6 := notOk ![0, 0, 0] ![0, 2, 0]
  have k7 := notOk ![0, 0, 0] ![0, 2, 1]
  have k8 := okOf ![0, 0, 0] ![0, 2, 2]
  have k9 := notOk ![0, 0, 0] ![1, 0, 0]
  have k10 := notOk ![0, 0, 0] ![1, 0, 1]
  have k11 := notOk ![0, 0, 0] ![1, 0, 2]
  have k12 := notOk ![0, 0, 0] ![1, 1, 0]
  have k13 := okOf ![0, 0, 0] ![1, 1, 1]
  have k14 := okOf ![0, 0, 0] ![1, 1, 2]
  have k15 := notOk ![0, 0, 0] ![1, 2, 0]
  have k16 := notOk ![0, 0, 0] ![1, 2, 1]
  have k17 := okOf ![0, 0, 0] ![1, 2, 2]
  have k18 := notOk ![0, 0, 0] ![2, 0, 0]
  have k19 := notOk ![0, 0, 0] ![2, 0, 1]
  have k20 := notOk ![0, 0, 0] ![2, 0, 2]
  have k21 := notOk ![0, 0, 0] ![2, 1, 0]
  have k22 := notOk ![0, 0, 0] ![2, 1, 1]
  have k23 := notOk ![0, 0, 0] ![2, 1, 2]
  have k24 := notOk ![0, 0, 0] ![2, 2, 0]
  have k25 := notOk ![0, 0, 0] ![2, 2, 1]
  have k26 := okOf ![0, 0, 0] ![2, 2, 2]
  have k27 := notOk ![0, 0, 1] ![0, 0, 0]
  have k28 := okOf ![0, 0, 1] ![0, 0, 1]
  have k29 := okOf ![0, 0, 1] ![0, 0, 2]
  have k30 := notOk ![0, 0, 1] ![0, 1, 0]
  have k31 := notOk ![0, 0, 1] ![0, 1, 1]
  have k32 := okOf ![0, 0, 1] ![0, 1, 2]
  have k33 := notOk ![0, 0, 1] ![0, 2, 0]
  have k34 := notOk ![0, 0, 1] ![0, 2, 1]
  have k35 := notOk ![0, 0, 1] ![0, 2, 2]
  have k36 := notOk ![0, 0, 1] ![1, 0, 0]
  have k37 := notOk ![0, 0, 1] ![1, 0, 1]
  have k38 := notOk ![0, 0, 1] ![1, 0, 2]
  have k39 := notOk ![0, 0, 1] ![1, 1, 0]
  have k40 := notOk ![0, 0, 1] ![1, 1, 1]
  have k41 := okOf ![0, 0, 1] ![1, 1, 2]
  have k42 := notOk ![0, 0, 1] ![1, 2, 0]
  have k43 := notOk ![0, 0, 1] ![1, 2, 1]
  have k44 := notOk ![0, 0, 1] ![1, 2, 2]
  have k45 := notOk ![0, 0, 1] ![2, 0, 0]
  have k46 := notOk ![0, 0, 1] ![2, 0, 1]
  have k47 := notOk ![0, 0, 1] ![2, 0, 2]
  have k48 := notOk ![0, 0, 1] ![2, 1, 0]
  have k49 := notOk ![0, 0, 1] ![2, 1, 1]
  have k50 := notOk ![0, 0, 1] ![2, 1, 2]
  have k51 := notOk ![0, 0, 1] ![2, 2, 0]
  have k52 := notOk ![0, 0, 1] ![2, 2, 1]
  have k53 := notOk ![0, 0, 1] ![2, 2, 2]
  have k54 := notOk ![0, 0, 2] ![0, 0, 0]
  have k55 := notOk ![0, 0, 2] ![0, 0, 1]
  have k56 := okOf ![0, 0, 2] ![0, 0, 2]
  have k57 := notOk ![0, 0, 2] ![0, 1, 0]
  have k58 := notOk ![0, 0, 2] ![0, 1, 1]
  have k59 := notOk ![0, 0, 2] ![0, 1, 2]
  have k60 := notOk ![0, 0, 2] ![0, 2, 0]
  have k61 := notOk ![0, 0, 2] ![0, 2, 1]
  have k62 := notOk ![0, 0, 2] ![0, 2, 2]
  have k63 := notOk ![0, 0, 2] ![1, 0, 0]
  have k64 := notOk ![0, 0, 2] ![1, 0, 1]
  have k65 := notOk ![0, 0, 2] ![1, 0, 2]
  have k66 := notOk ![0, 0, 2] ![1, 1, 0]
  have k67 := notOk ![0, 0, 2] ![1, 1, 1]
  have k68 := notOk ![0, 0, 2] ![1, 1, 2]
  have k69 := notOk ![0, 0, 2] ![1, 2, 0]
  have k70 := notOk ![0, 0, 2] ![1, 2, 1]
  have k71 := notOk ![0, 0, 2] ![1, 2, 2]
  have k72 := notOk ![0, 0, 2] ![2, 0, 0]
  have k73 := notOk ![0, 0, 2] ![2, 0, 1]
  have k74 := notOk ![0, 0, 2] ![2, 0, 2]
  have k75 := notOk ![0, 0, 2] ![2, 1, 0]
  have k76 := notOk ![0, 0, 2] ![2, 1, 1]
  have k77 := notOk ![0, 0, 2] ![2, 1, 2]
  have k78 := notOk ![0, 0, 2] ![2, 2, 0]
  have k79 := notOk ![0, 0, 2] ![2, 2, 1]
  have k80 := notOk ![0, 0, 2] ![2, 2, 2]
  have k81 := notOk ![0, 1, 0] ![0, 0, 0]
  have k82 := notOk ![0, 1, 0] ![0, 0, 1]
  have k83 := notOk ![0, 1, 0] ![0, 0, 2]
  have k84 := okOf ![0, 1, 0] ![0, 1, 0]
  have k85 := okOf ![0, 1, 0] ![0, 1, 1]
  have k86 := okOf ![0, 1, 0] ![0, 1, 2]
  have k87 := notOk ![0, 1, 0] ![0, 2, 0]
  have k88 := okOf ![0, 1, 0] ![0, 2, 1]
  have k89 := okOf ![0, 1, 0] ![0, 2, 2]
  have k90 := notOk ![0, 1, 0] ![1, 0, 0]
  have k91 := notOk ![0, 1, 0] ![1, 0, 1]
  have k92 := notOk ![0, 1, 0] ![1, 0, 2]
  have k93 := notOk ![0, 1, 0] ![1, 1, 0]
  have k94 := notOk ![0, 1, 0] ![1, 1, 1]
  have k95 := notOk ![0, 1, 0] ![1, 1, 2]
  have k96 := notOk ![0, 1, 0] ![1, 2, 0]
  have k97 := okOf ![0, 1, 0] ![1, 2, 1]
  have k98 := okOf ![0, 1, 0] ![1, 2, 2]
  have k99 := notOk ![0, 1, 0] ![2, 0, 0]
  have k100 := notOk ![0, 1, 0] ![2, 0, 1]
  have k101 := notOk ![0, 1, 0] ![2, 0, 2]
  have k102 := notOk ![0, 1, 0] ![2, 1, 0]
  have k103 := notOk ![0, 1, 0] ![2, 1, 1]
  have k104 := notOk ![0, 1, 0] ![2, 1, 2]
  have k105 := notOk ![0, 1, 0] ![2, 2, 0]
  have k106 := notOk ![0, 1, 0] ![2, 2, 1]
  have k107 := notOk ![0, 1, 0] ![2, 2, 2]
  have k108 := notOk ![0, 1, 1] ![0, 0, 0]
  have k109 := notOk ![0, 1, 1] ![0, 0, 1]
  have k110 := notOk ![0, 1, 1] ![0, 0, 2]
  have k111 := notOk ![0, 1, 1] ![0, 1, 0]
  have k112 := okOf ![0, 1, 1] ![0, 1, 1]
  have k113 := okOf ![0, 1, 1] ![0, 1, 2]
  have k114 := notOk ![0, 1, 1] ![0, 2, 0]
  have k115 := notOk ![0, 1, 1] ![0, 2, 1]
  have k116 := okOf ![0, 1, 1] ![0, 2, 2]
  have k117 := notOk ![0, 1, 1] ![1, 0, 0]
  have k118 := notOk ![0, 1, 1] ![1, 0, 1]
  have k119 := notOk ![0, 1, 1] ![1, 0, 2]
  have k120 := notOk ![0, 1, 1] ![1, 1, 0]
  have k121 := notOk ![0, 1, 1] ![1, 1, 1]
  have k122 := notOk ![0, 1, 1] ![1, 1, 2]
  have k123 := notOk ![0, 1, 1] ![1, 2, 0]
  have k124 := notOk ![0, 1, 1] ![1, 2, 1]
  have k125 := okOf ![0, 1, 1] ![1, 2, 2]
  have k126 := notOk ![0, 1, 1] ![2, 0, 0]
  have k127 := notOk ![0, 1, 1] ![2, 0, 1]
  have k128 := notOk ![0, 1, 1] ![2, 0, 2]
  have k129 := notOk ![0, 1, 1] ![2, 1, 0]
  have k130 := notOk ![0, 1, 1] ![2, 1, 1]
  have k131 := notOk ![0, 1, 1] ![2, 1, 2]
  have k132 := notOk ![0, 1, 1] ![2, 2, 0]
  have k133 := notOk ![0, 1, 1] ![2, 2, 1]
  have k134 := notOk ![0, 1, 1] ![2, 2, 2]
  have k135 := notOk ![0, 1, 2] ![0, 0, 0]
  have k136 := notOk ![0, 1, 2] ![0, 0, 1]
  have k137 := notOk ![0, 1, 2] ![0, 0, 2]
  have k138 := notOk ![0, 1, 2] ![0, 1, 0]
  have k139 := notOk ![0, 1, 2] ![0, 1, 1]
  have k140 := okOf ![0, 1, 2] ![0, 1, 2]
  have k141 := notOk ![0, 1, 2] ![0, 2, 0]
  have k142 := notOk ![0, 1, 2] ![0, 2, 1]
  have k143 := notOk ![0, 1, 2] ![0, 2, 2]
  have k144 := notOk ![0, 1, 2] ![1, 0, 0]
  have k145 := notOk ![0, 1, 2] ![1, 0, 1]
  have k146 := notOk ![0, 1, 2] ![1, 0, 2]
  have k147 := notOk ![0, 1, 2] ![1, 1, 0]
  have k148 := notOk ![0, 1, 2] ![1, 1, 1]
  have k149 := notOk ![0, 1, 2] ![1, 1, 2]
  have k150 := notOk ![0, 1, 2] ![1, 2, 0]
  have k151 := notOk ![0, 1, 2] ![1, 2, 1]
  have k152 := notOk ![0, 1, 2] ![1, 2, 2]
  have k153 := notOk ![0, 1, 2] ![2, 0, 0]
  have k154 := notOk ![0, 1, 2] ![2, 0, 1]
  have k155 := notOk ![0, 1, 2] ![2, 0, 2]
  have k156 := notOk ![0, 1, 2] ![2, 1, 0]
  have k157 := notOk ![0, 1, 2] ![2, 1, 1]
  have k158 := notOk ![0, 1, 2] ![2, 1, 2]
  have k159 := notOk ![0, 1, 2] ![2, 2, 0]
  have k160 := notOk ![0, 1, 2] ![2, 2, 1]
  have k161 := notOk ![0, 1, 2] ![2, 2, 2]
  have k162 := notOk ![0, 2, 0] ![0, 0, 0]
  have k163 := notOk ![0, 2, 0] ![0, 0, 1]
  have k164 := notOk ![0, 2, 0] ![0, 0, 2]
  have k165 := notOk ![0, 2, 0] ![0, 1, 0]
  have k166 := notOk ![0, 2, 0] ![0, 1, 1]
  have k167 := notOk ![0, 2, 0] ![0, 1, 2]
  have k168 := okOf ![0, 2, 0] ![0, 2, 0]
  have k169 := okOf ![0, 2, 0] ![0, 2, 1]
  have k170 := okOf ![0, 2, 0] ![0, 2, 2]
  have k171 := notOk ![0, 2, 0] ![1, 0, 0]
  have k172 := notOk ![0, 2, 0] ![1, 0, 1]
  have k173 := notOk ![0, 2, 0] ![1, 0, 2]
  have k174 := notOk ![0, 2, 0] ![1, 1, 0]
  have k175 := notOk ![0, 2, 0] ![1, 1, 1]
  have k176 := notOk ![0, 2, 0] ![1, 1, 2]
  have k177 := notOk ![0, 2, 0] ![1, 2, 0]
  have k178 := notOk ![0, 2, 0] ![1, 2, 1]
  have k179 := notOk ![0, 2, 0] ![1, 2, 2]
  have k180 := notOk ![0, 2, 0] ![2, 0, 0]
  have k181 := notOk ![0, 2, 0] ![2, 0, 1]
  have k182 := notOk ![0, 2, 0] ![2, 0, 2]
  have k183 := notOk ![0, 2, 0] ![2, 1, 0]
  have k184 := notOk ![0, 2, 0] ![2, 1, 1]
  have k185 := notOk ![0, 2, 0] ![2, 1, 2]
  have k186 := notOk ![0, 2, 0] ![2, 2, 0]
  have k187 := notOk ![0, 2, 0] ![2, 2, 1]
  have k188 := notOk ![0, 2, 0] ![2, 2, 2]
  have k189 := notOk ![0, 2, 1] ![0, 0, 0]
  have k190 := notOk ![0, 2, 1] ![0, 0, 1]
  have k191 := notOk ![0, 2, 1] ![0, 0, 2]
  have k192 := notOk ![0, 2, 1] ![0, 1, 0]
  have k193 := notOk ![0, 2, 1] ![0, 1, 1]
  have k194 := notOk ![0, 2, 1] ![0, 1, 2]
  have k195 := notOk ![0, 2, 1] ![0, 2, 0]
  have k196 := okOf ![0, 2, 1] ![0, 2, 1]
  have k197 := okOf ![0, 2, 1] ![0, 2, 2]
  have k198 := notOk ![0, 2, 1] ![1, 0, 0]
  have k199 := notOk ![0, 2, 1] ![1, 0, 1]
  have k200 := notOk ![0, 2, 1] ![1, 0, 2]
  have k201 := notOk ![0, 2, 1] ![1, 1, 0]
  have k202 := notOk ![0, 2, 1] ![1, 1, 1]
  have k203 := notOk ![0, 2, 1] ![1, 1, 2]
  have k204 := notOk ![0, 2, 1] ![1, 2, 0]
  have k205 := notOk ![0, 2, 1] ![1, 2, 1]
  have k206 := notOk ![0, 2, 1] ![1, 2, 2]
  have k207 := notOk ![0, 2, 1] ![2, 0, 0]
  have k208 := notOk ![0, 2, 1] ![2, 0, 1]
  have k209 := notOk ![0, 2, 1] ![2, 0, 2]
  have k210 := notOk ![0, 2, 1] ![2, 1, 0]
  have k211 := notOk ![0, 2, 1] ![2, 1, 1]
  have k212 := notOk ![0, 2, 1] ![2, 1, 2]
  have k213 := notOk ![0, 2, 1] ![2, 2, 0]
  have k214 := notOk ![0, 2, 1] ![2, 2, 1]
  have k215 := notOk ![0, 2, 1] ![2, 2, 2]
  have k216 := notOk ![0, 2, 2] ![0, 0, 0]
  have k217 := notOk ![0, 2, 2] ![0, 0, 1]
  have k218 := notOk ![0, 2, 2] ![0, 0, 2]
  have k219 := notOk ![0, 2, 2] ![0, 1, 0]
  have k220 := notOk ![0, 2, 2] ![0, 1, 1]
  have k221 := notOk ![0, 2, 2] ![0, 1, 2]
  have k222 := notOk ![0, 2, 2] ![0, 2, 0]
  have k223 := notOk ![0, 2, 2] ![0, 2, 1]
  have k224 := okOf ![0, 2, 2] ![0, 2, 2]
  have k225 := notOk ![0, 2, 2] ![1, 0, 0]
  have k226 := notOk ![0, 2, 2] ![1, 0, 1]
  have k227 := notOk ![0, 2, 2] ![1, 0, 2]
  have k228 := notOk ![0, 2, 2] ![1, 1, 0]
  have k229 := notOk ![0, 2, 2] ![1, 1, 1]
  have k230 := notOk ![0, 2, 2] ![1, 1, 2]
  have k231 := notOk ![0, 2, 2] ![1, 2, 0]
  have k232 := notOk ![0, 2, 2] ![1, 2, 1]
  have k233 := notOk ![0, 2, 2] ![1, 2, 2]
  have k234 := notOk ![0, 2, 2] ![2, 0, 0]
  have k235 := notOk ![0, 2, 2] ![2, 0, 1]
  have k236 := notOk ![0, 2, 2] ![2, 0, 2]
  have k237 := notOk ![0, 2, 2] ![2, 1, 0]
  have k238 := notOk ![0, 2, 2] ![2, 1, 1]
  have k239 := notOk ![0, 2, 2] ![2, 1, 2]
  have k240 := notOk ![0, 2, 2] ![2, 2, 0]
  have k241 := notOk ![0, 2, 2] ![2, 2, 1]
  have k242 := notOk ![0, 2, 2] ![2, 2, 2]
  have k243 := notOk ![1, 0, 0] ![0, 0, 0]
  have k244 := notOk ![1, 0, 0] ![0, 0, 1]
  have k245 := notOk ![1, 0, 0] ![0, 0, 2]
  have k246 := notOk ![1, 0, 0] ![0, 1, 0]
  have k247 := okOf ![1, 0, 0] ![0, 1, 1]
  have k248 := okOf ![1, 0, 0] ![0, 1, 2]
  have k249 := notOk ![1, 0, 0] ![0, 2, 0]
  have k250 := notOk ![1, 0, 0] ![0, 2, 1]
  have k251 := okOf ![1, 0, 0] ![0, 2, 2]
  have k252 := okOf ![1, 0, 0] ![1, 0, 0]
  have k253 := okOf ![1, 0, 0] ![1, 0, 1]
  have k254 := okOf ![1, 0, 0] ![1, 0, 2]
  have k255 := notOk ![1, 0, 0] ![1, 1, 0]
  have k256 := okOf ![1, 0, 0] ![1, 1, 1]
  have k257 := okOf ![1, 0, 0] ![1, 1, 2]
  have k258 := notOk ![1, 0, 0] ![1, 2, 0]
  have k259 := notOk ![1, 0, 0] ![1, 2, 1]
  have k260 := okOf ![1, 0, 0] ![1, 2, 2]
  have k261 := notOk ![1, 0, 0] ![2, 0, 0]
  have k262 := notOk ![1, 0, 0] ![2, 0, 1]
  have k263 := notOk ![1, 0, 0] ![2, 0, 2]
  have k264 := notOk ![1, 0, 0] ![2, 1, 0]
  have k265 := okOf ![1, 0, 0] ![2, 1, 1]
  have k266 := okOf ![1, 0, 0] ![2, 1, 2]
  have k267 := notOk ![1, 0, 0] ![2, 2, 0]
  have k268 := notOk ![1, 0, 0] ![2, 2, 1]
  have k269 := okOf ![1, 0, 0] ![2, 2, 2]
  have k270 := notOk ![1, 0, 1] ![0, 0, 0]
  have k271 := notOk ![1, 0, 1] ![0, 0, 1]
  have k272 := notOk ![1, 0, 1] ![0, 0, 2]
  have k273 := notOk ![1, 0, 1] ![0, 1, 0]
  have k274 := notOk ![1, 0, 1] ![0, 1, 1]
  have k275 := okOf ![1, 0, 1] ![0, 1, 2]
  have k276 := notOk ![1, 0, 1] ![0, 2, 0]
  have k277 := notOk ![1, 0, 1] ![0, 2, 1]
  have k278 := notOk ![1, 0, 1] ![0, 2, 2]
  have k279 := notOk ![1, 0, 1] ![1, 0, 0]
  have k280 := okOf ![1, 0, 1] ![1, 0, 1]
  have k281 := okOf ![1, 0, 1] ![1, 0, 2]
  have k282 := notOk ![1, 0, 1] ![1, 1, 0]
  have k283 := notOk ![1, 0, 1] ![1, 1, 1]
  have k284 := okOf ![1, 0, 1] ![1, 1, 2]
  have k285 := notOk ![1, 0, 1] ![1, 2, 0]
  have k286 := notOk ![1, 0, 1] ![1, 2, 1]
  have k287 := notOk ![1, 0, 1] ![1, 2, 2]
  have k288 := notOk ![1, 0, 1] ![2, 0, 0]
  have k289 := notOk ![1, 0, 1] ![2, 0, 1]
  have k290 := notOk ![1, 0, 1] ![2, 0, 2]
  have k291 := notOk ![1, 0, 1] ![2, 1, 0]
  have k292 := notOk ![1, 0, 1] ![2, 1, 1]
  have k293 := okOf ![1, 0, 1] ![2, 1, 2]
  have k294 := notOk ![1, 0, 1] ![2, 2, 0]
  have k295 := notOk ![1, 0, 1] ![2, 2, 1]
  have k296 := notOk ![1, 0, 1] ![2, 2, 2]
  have k297 := notOk ![1, 0, 2] ![0, 0, 0]
  have k298 := notOk ![1, 0, 2] ![0, 0, 1]
  have k299 := notOk ![1, 0, 2] ![0, 0, 2]
  have k300 := notOk ![1, 0, 2] ![0, 1, 0]
  have k301 := notOk ![1, 0, 2] ![0, 1, 1]
  have k302 := notOk ![1, 0, 2] ![0, 1, 2]
  have k303 := notOk ![1, 0, 2] ![0, 2, 0]
  have k304 := notOk ![1, 0, 2] ![0, 2, 1]
  have k305 := notOk ![1, 0, 2] ![0, 2, 2]
  have k306 := notOk ![1, 0, 2] ![1, 0, 0]
  have k307 := notOk ![1, 0, 2] ![1, 0, 1]
  have k308 := okOf ![1, 0, 2] ![1, 0, 2]
  have k309 := notOk ![1, 0, 2] ![1, 1, 0]
  have k310 := notOk ![1, 0, 2] ![1, 1, 1]
  have k311 := notOk ![1, 0, 2] ![1, 1, 2]
  have k312 := notOk ![1, 0, 2] ![1, 2, 0]
  have k313 := notOk ![1, 0, 2] ![1, 2, 1]
  have k314 := notOk ![1, 0, 2] ![1, 2, 2]
  have k315 := notOk ![1, 0, 2] ![2, 0, 0]
  have k316 := notOk ![1, 0, 2] ![2, 0, 1]
  have k317 := notOk ![1, 0, 2] ![2, 0, 2]
  have k318 := notOk ![1, 0, 2] ![2, 1, 0]
  have k319 := notOk ![1, 0, 2] ![2, 1, 1]
  have k320 := notOk ![1, 0, 2] ![2, 1, 2]
  have k321 := notOk ![1, 0, 2] ![2, 2, 0]
  have k322 := notOk ![1, 0, 2] ![2, 2, 1]
  have k323 := notOk ![1, 0, 2] ![2, 2, 2]
  have k324 := notOk ![1, 1, 0] ![0, 0, 0]
  have k325 := okOf ![1, 1, 0] ![0, 0, 1]
  have k326 := okOf ![1, 1, 0] ![0, 0, 2]
  have k327 := notOk ![1, 1, 0] ![0, 1, 0]
  have k328 := notOk ![1, 1, 0] ![0, 1, 1]
  have k329 := notOk ![1, 1, 0] ![0, 1, 2]
  have k330 := notOk ![1, 1, 0] ![0, 2, 0]
  have k331 := okOf ![1, 1, 0] ![0, 2, 1]
  have k332 := okOf ![1, 1, 0] ![0, 2, 2]
  have k333 := notOk ![1, 1, 0] ![1, 0, 0]
  have k334 := notOk ![1, 1, 0] ![1, 0, 1]
  have k335 := notOk ![1, 1, 0] ![1, 0, 2]
  have k336 := okOf ![1, 1, 0] ![1, 1, 0]
  have k337 := okOf ![1, 1, 0] ![1, 1, 1]
  have k338 := okOf ![1, 1, 0] ![1, 1, 2]
  have k339 := notOk ![1, 1, 0] ![1, 2, 0]
  have k340 := okOf ![1, 1, 0] ![1, 2, 1]
  have k341 := okOf ![1, 1, 0] ![1, 2, 2]
  have k342 := notOk ![1, 1, 0] ![2, 0, 0]
  have k343 := notOk ![1, 1, 0] ![2, 0, 1]
  have k344 := notOk ![1, 1, 0] ![2, 0, 2]
  have k345 := notOk ![1, 1, 0] ![2, 1, 0]
  have k346 := notOk ![1, 1, 0] ![2, 1, 1]
  have k347 := notOk ![1, 1, 0] ![2, 1, 2]
  have k348 := notOk ![1, 1, 0] ![2, 2, 0]
  have k349 := okOf ![1, 1, 0] ![2, 2, 1]
  have k350 := okOf ![1, 1, 0] ![2, 2, 2]
  have k351 := okOf ![1, 1, 1] ![0, 0, 0]
  have k352 := notOk ![1, 1, 1] ![0, 0, 1]
  have k353 := okOf ![1, 1, 1] ![0, 0, 2]
  have k354 := notOk ![1, 1, 1] ![0, 1, 0]
  have k355 := notOk ![1, 1, 1] ![0, 1, 1]
  have k356 := notOk ![1, 1, 1] ![0, 1, 2]
  have k357 := notOk ![1, 1, 1] ![0, 2, 0]
  have k358 := notOk ![1, 1, 1] ![0, 2, 1]
  have k359 := okOf ![1, 1, 1] ![0, 2, 2]
  have k360 := notOk ![1, 1, 1] ![1, 0, 0]
  have k361 := notOk ![1, 1, 1] ![1, 0, 1]
  have k362 := notOk ![1, 1, 1] ![1, 0, 2]
  have k363 := notOk ![1, 1, 1] ![1, 1, 0]
  have k364 := okOf ![1, 1, 1] ![1, 1, 1]
  have k365 := okOf ![1, 1, 1] ![1, 1, 2]
  have k366 := notOk ![1, 1, 1] ![1, 2, 0]
  have k367 := notOk ![1, 1, 1] ![1, 2, 1]
  have k368 := okOf ![1, 1, 1] ![1, 2, 2]
  have k369 := notOk ![1, 1, 1] ![2, 0, 0]
  have k370 := notOk ![1, 1, 1] ![2, 0, 1]
  have k371 := notOk ![1, 1, 1] ![2, 0, 2]
  have k372 := notOk ![1, 1, 1] ![2, 1, 0]
  have k373 := notOk ![1, 1, 1] ![2, 1, 1]
  have k374 := notOk ![1, 1, 1] ![2, 1, 2]
  have k375 := notOk ![1, 1, 1] ![2, 2, 0]
  have k376 := notOk ![1, 1, 1] ![2, 2, 1]
  have k377 := okOf ![1, 1, 1] ![2, 2, 2]
  have k378 := notOk ![1, 1, 2] ![0, 0, 0]
  have k379 := okOf ![1, 1, 2] ![0, 0, 1]
  have k380 := notOk ![1, 1, 2] ![0, 0, 2]
  have k381 := notOk ![1, 1, 2] ![0, 1, 0]
  have k382 := notOk ![1, 1, 2] ![0, 1, 1]
  have k383 := notOk ![1, 1, 2] ![0, 1, 2]
  have k384 := notOk ![1, 1, 2] ![0, 2, 0]
  have k385 := notOk ![1, 1, 2] ![0, 2, 1]
  have k386 := notOk ![1, 1, 2] ![0, 2, 2]
  have k387 := notOk ![1, 1, 2] ![1, 0, 0]
  have k388 := notOk ![1, 1, 2] ![1, 0, 1]
  have k389 := notOk ![1, 1, 2] ![1, 0, 2]
  have k390 := notOk ![1, 1, 2] ![1, 1, 0]
  have k391 := notOk ![1, 1, 2] ![1, 1, 1]
  have k392 := okOf ![1, 1, 2] ![1, 1, 2]
  have k393 := notOk ![1, 1, 2] ![1, 2, 0]
  have k394 := notOk ![1, 1, 2] ![1, 2, 1]
  have k395 := notOk ![1, 1, 2] ![1, 2, 2]
  have k396 := notOk ![1, 1, 2] ![2, 0, 0]
  have k397 := notOk ![1, 1, 2] ![2, 0, 1]
  have k398 := notOk ![1, 1, 2] ![2, 0, 2]
  have k399 := notOk ![1, 1, 2] ![2, 1, 0]
  have k400 := notOk ![1, 1, 2] ![2, 1, 1]
  have k401 := notOk ![1, 1, 2] ![2, 1, 2]
  have k402 := notOk ![1, 1, 2] ![2, 2, 0]
  have k403 := notOk ![1, 1, 2] ![2, 2, 1]
  have k404 := notOk ![1, 1, 2] ![2, 2, 2]
  have k405 := notOk ![1, 2, 0] ![0, 0, 0]
  have k406 := notOk ![1, 2, 0] ![0, 0, 1]
  have k407 := notOk ![1, 2, 0] ![0, 0, 2]
  have k408 := notOk ![1, 2, 0] ![0, 1, 0]
  have k409 := okOf ![1, 2, 0] ![0, 1, 1]
  have k410 := okOf ![1, 2, 0] ![0, 1, 2]
  have k411 := notOk ![1, 2, 0] ![0, 2, 0]
  have k412 := notOk ![1, 2, 0] ![0, 2, 1]
  have k413 := notOk ![1, 2, 0] ![0, 2, 2]
  have k414 := notOk ![1, 2, 0] ![1, 0, 0]
  have k415 := notOk ![1, 2, 0] ![1, 0, 1]
  have k416 := notOk ![1, 2, 0] ![1, 0, 2]
  have k417 := notOk ![1, 2, 0] ![1, 1, 0]
  have k418 := notOk ![1, 2, 0] ![1, 1, 1]
  have k419 := notOk ![1, 2, 0] ![1, 1, 2]
  have k420 := okOf ![1, 2, 0] ![1, 2, 0]
  have k421 := okOf ![1, 2, 0] ![1, 2, 1]
  have k422 := okOf ![1, 2, 0] ![1, 2, 2]
  have k423 := notOk ![1, 2, 0] ![2, 0, 0]
  have k424 := notOk ![1, 2, 0] ![2, 0, 1]
  have k425 := notOk ![1, 2, 0] ![2, 0, 2]
  have k426 := notOk ![1, 2, 0] ![2, 1, 0]
  have k427 := notOk ![1, 2, 0] ![2, 1, 1]
  have k428 := notOk ![1, 2, 0] ![2, 1, 2]
  have k429 := notOk ![1, 2, 0] ![2, 2, 0]
  have k430 := notOk ![1, 2, 0] ![2, 2, 1]
  have k431 := notOk ![1, 2, 0] ![2, 2, 2]
  have k432 := notOk ![1, 2, 1] ![0, 0, 0]
  have k433 := notOk ![1, 2, 1] ![0, 0, 1]
  have k434 := notOk ![1, 2, 1] ![0, 0, 2]
  have k435 := okOf ![1, 2, 1] ![0, 1, 0]
  have k436 := notOk ![1, 2, 1] ![0, 1, 1]
  have k437 := okOf ![1, 2, 1] ![0, 1, 2]
  have k438 := notOk ![1, 2, 1] ![0, 2, 0]
  have k439 := notOk ![1, 2, 1] ![0, 2, 1]
  have k440 := notOk ![1, 2, 1] ![0, 2, 2]
  have k441 := notOk ![1, 2, 1] ![1, 0, 0]
  have k442 := notOk ![1, 2, 1] ![1, 0, 1]
  have k443 := notOk ![1, 2, 1] ![1, 0, 2]
  have k444 := notOk ![1, 2, 1] ![1, 1, 0]
  have k445 := notOk ![1, 2, 1] ![1, 1, 1]
  have k446 := notOk ![1, 2, 1] ![1, 1, 2]
  have k447 := notOk ![1, 2, 1] ![1, 2, 0]
  have k448 := okOf ![1, 2, 1] ![1, 2, 1]
  have k449 := okOf ![1, 2, 1] ![1, 2, 2]
  have k450 := notOk ![1, 2, 1] ![2, 0, 0]
  have k451 := notOk ![1, 2, 1] ![2, 0, 1]
  have k452 := notOk ![1, 2, 1] ![2, 0, 2]
  have k453 := notOk ![1, 2, 1] ![2, 1, 0]
  have k454 := notOk ![1, 2, 1] ![2, 1, 1]
  have k455 := notOk ![1, 2, 1] ![2, 1, 2]
  have k456 := notOk ![1, 2, 1] ![2, 2, 0]
  have k457 := notOk ![1, 2, 1] ![2, 2, 1]
  have k458 := notOk ![1, 2, 1] ![2, 2, 2]
  have k459 := notOk ![1, 2, 2] ![0, 0, 0]
  have k460 := notOk ![1, 2, 2] ![0, 0, 1]
  have k461 := notOk ![1, 2, 2] ![0, 0, 2]
  have k462 := notOk ![1, 2, 2] ![0, 1, 0]
  have k463 := okOf ![1, 2, 2] ![0, 1, 1]
  have k464 := notOk ![1, 2, 2] ![0, 1, 2]
  have k465 := notOk ![1, 2, 2] ![0, 2, 0]
  have k466 := notOk ![1, 2, 2] ![0, 2, 1]
  have k467 := notOk ![1, 2, 2] ![0, 2, 2]
  have k468 := notOk ![1, 2, 2] ![1, 0, 0]
  have k469 := notOk ![1, 2, 2] ![1, 0, 1]
  have k470 := notOk ![1, 2, 2] ![1, 0, 2]
  have k471 := notOk ![1, 2, 2] ![1, 1, 0]
  have k472 := notOk ![1, 2, 2] ![1, 1, 1]
  have k473 := notOk ![1, 2, 2] ![1, 1, 2]
  have k474 := notOk ![1, 2, 2] ![1, 2, 0]
  have k475 := notOk ![1, 2, 2] ![1, 2, 1]
  have k476 := okOf ![1, 2, 2] ![1, 2, 2]
  have k477 := notOk ![1, 2, 2] ![2, 0, 0]
  have k478 := notOk ![1, 2, 2] ![2, 0, 1]
  have k479 := notOk ![1, 2, 2] ![2, 0, 2]
  have k480 := notOk ![1, 2, 2] ![2, 1, 0]
  have k481 := notOk ![1, 2, 2] ![2, 1, 1]
  have k482 := notOk ![1, 2, 2] ![2, 1, 2]
  have k483 := notOk ![1, 2, 2] ![2, 2, 0]
  have k484 := notOk ![1, 2, 2] ![2, 2, 1]
  have k485 := notOk ![1, 2, 2] ![2, 2, 2]
  have k486 := notOk ![2, 0, 0] ![0, 0, 0]
  have k487 := notOk ![2, 0, 0] ![0, 0, 1]
  have k488 := notOk ![2, 0, 0] ![0, 0, 2]
  have k489 := notOk ![2, 0, 0] ![0, 1, 0]
  have k490 := notOk ![2, 0, 0] ![0, 1, 1]
  have k491 := notOk ![2, 0, 0] ![0, 1, 2]
  have k492 := notOk ![2, 0, 0] ![0, 2, 0]
  have k493 := notOk ![2, 0, 0] ![0, 2, 1]
  have k494 := okOf ![2, 0, 0] ![0, 2, 2]
  have k495 := notOk ![2, 0, 0] ![1, 0, 0]
  have k496 := notOk ![2, 0, 0] ![1, 0, 1]
  have k497 := notOk ![2, 0, 0] ![1, 0, 2]
  have k498 := notOk ![2, 0, 0] ![1, 1, 0]
  have k499 := okOf ![2, 0, 0] ![1, 1, 1]
  have k500 := okOf ![2, 0, 0] ![1, 1, 2]
  have k501 := notOk ![2, 0, 0] ![1, 2, 0]
  have k502 := notOk ![2, 0, 0] ![1, 2, 1]
  have k503 := okOf ![2, 0, 0] ![1, 2, 2]
  have k504 := okOf ![2, 0, 0] ![2, 0, 0]
  have k505 := okOf ![2, 0, 0] ![2, 0, 1]
  have k506 := okOf ![2, 0, 0] ![2, 0, 2]
  have k507 := notOk ![2, 0, 0] ![2, 1, 0]
  have k508 := okOf ![2, 0, 0] ![2, 1, 1]
  have k509 := okOf ![2, 0, 0] ![2, 1, 2]
  have k510 := notOk ![2, 0, 0] ![2, 2, 0]
  have k511 := notOk ![2, 0, 0] ![2, 2, 1]
  have k512 := okOf ![2, 0, 0] ![2, 2, 2]
  have k513 := notOk ![2, 0, 1] ![0, 0, 0]
  have k514 := notOk ![2, 0, 1] ![0, 0, 1]
  have k515 := notOk ![2, 0, 1] ![0, 0, 2]
  have k516 := notOk ![2, 0, 1] ![0, 1, 0]
  have k517 := notOk ![2, 0, 1] ![0, 1, 1]
  have k518 := notOk ![2, 0, 1] ![0, 1, 2]
  have k519 := notOk ![2, 0, 1] ![0, 2, 0]
  have k520 := notOk ![2, 0, 1] ![0, 2, 1]
  have k521 := notOk ![2, 0, 1] ![0, 2, 2]
  have k522 := notOk ![2, 0, 1] ![1, 0, 0]
  have k523 := notOk ![2, 0, 1] ![1, 0, 1]
  have k524 := notOk ![2, 0, 1] ![1, 0, 2]
  have k525 := notOk ![2, 0, 1] ![1, 1, 0]
  have k526 := notOk ![2, 0, 1] ![1, 1, 1]
  have k527 := okOf ![2, 0, 1] ![1, 1, 2]
  have k528 := notOk ![2, 0, 1] ![1, 2, 0]
  have k529 := notOk ![2, 0, 1] ![1, 2, 1]
  have k530 := notOk ![2, 0, 1] ![1, 2, 2]
  have k531 := notOk ![2, 0, 1] ![2, 0, 0]
  have k532 := okOf ![2, 0, 1] ![2, 0, 1]
  have k533 := okOf ![2, 0, 1] ![2, 0, 2]
  have k534 := notOk ![2, 0, 1] ![2, 1, 0]
  have k535 := notOk ![2, 0, 1] ![2, 1, 1]
  have k536 := okOf ![2, 0, 1] ![2, 1, 2]
  have k537 := notOk ![2, 0, 1] ![2, 2, 0]
  have k538 := notOk ![2, 0, 1] ![2, 2, 1]
  have k539 := notOk ![2, 0, 1] ![2, 2, 2]
  have k540 := notOk ![2, 0, 2] ![0, 0, 0]
  have k541 := notOk ![2, 0, 2] ![0, 0, 1]
  have k542 := notOk ![2, 0, 2] ![0, 0, 2]
  have k543 := notOk ![2, 0, 2] ![0, 1, 0]
  have k544 := notOk ![2, 0, 2] ![0, 1, 1]
  have k545 := notOk ![2, 0, 2] ![0, 1, 2]
  have k546 := notOk ![2, 0, 2] ![0, 2, 0]
  have k547 := notOk ![2, 0, 2] ![0, 2, 1]
  have k548 := notOk ![2, 0, 2] ![0, 2, 2]
  have k549 := notOk ![2, 0, 2] ![1, 0, 0]
  have k550 := notOk ![2, 0, 2] ![1, 0, 1]
  have k551 := notOk ![2, 0, 2] ![1, 0, 2]
  have k552 := notOk ![2, 0, 2] ![1, 1, 0]
  have k553 := notOk ![2, 0, 2] ![1, 1, 1]
  have k554 := notOk ![2, 0, 2] ![1, 1, 2]
  have k555 := notOk ![2, 0, 2] ![1, 2, 0]
  have k556 := notOk ![2, 0, 2] ![1, 2, 1]
  have k557 := notOk ![2, 0, 2] ![1, 2, 2]
  have k558 := notOk ![2, 0, 2] ![2, 0, 0]
  have k559 := notOk ![2, 0, 2] ![2, 0, 1]
  have k560 := okOf ![2, 0, 2] ![2, 0, 2]
  have k561 := notOk ![2, 0, 2] ![2, 1, 0]
  have k562 := notOk ![2, 0, 2] ![2, 1, 1]
  have k563 := notOk ![2, 0, 2] ![2, 1, 2]
  have k564 := notOk ![2, 0, 2] ![2, 2, 0]
  have k565 := notOk ![2, 0, 2] ![2, 2, 1]
  have k566 := notOk ![2, 0, 2] ![2, 2, 2]
  have k567 := notOk ![2, 1, 0] ![0, 0, 0]
  have k568 := notOk ![2, 1, 0] ![0, 0, 1]
  have k569 := notOk ![2, 1, 0] ![0, 0, 2]
  have k570 := notOk ![2, 1, 0] ![0, 1, 0]
  have k571 := notOk ![2, 1, 0] ![0, 1, 1]
  have k572 := notOk ![2, 1, 0] ![0, 1, 2]
  have k573 := notOk ![2, 1, 0] ![0, 2, 0]
  have k574 := notOk ![2, 1, 0] ![0, 2, 1]
  have k575 := notOk ![2, 1, 0] ![0, 2, 2]
  have k576 := notOk ![2, 1, 0] ![1, 0, 0]
  have k577 := okOf ![2, 1, 0] ![1, 0, 1]
  have k578 := okOf ![2, 1, 0] ![1, 0, 2]
  have k579 := notOk ![2, 1, 0] ![1, 1, 0]
  have k580 := notOk ![2, 1, 0] ![1, 1, 1]
  have k581 := notOk ![2, 1, 0] ![1, 1, 2]
  have k582 := notOk ![2, 1, 0] ![1, 2, 0]
  have k583 := okOf ![2, 1, 0] ![1, 2, 1]
  have k584 := okOf ![2, 1, 0] ![1, 2, 2]
  have k585 := notOk ![2, 1, 0] ![2, 0, 0]
  have k586 := notOk ![2, 1, 0] ![2, 0, 1]
  have k587 := notOk ![2, 1, 0] ![2, 0, 2]
  have k588 := okOf ![2, 1, 0] ![2, 1, 0]
  have k589 := okOf ![2, 1, 0] ![2, 1, 1]
  have k590 := okOf ![2, 1, 0] ![2, 1, 2]
  have k591 := notOk ![2, 1, 0] ![2, 2, 0]
  have k592 := okOf ![2, 1, 0] ![2, 2, 1]
  have k593 := okOf ![2, 1, 0] ![2, 2, 2]
  have k594 := notOk ![2, 1, 1] ![0, 0, 0]
  have k595 := notOk ![2, 1, 1] ![0, 0, 1]
  have k596 := notOk ![2, 1, 1] ![0, 0, 2]
  have k597 := notOk ![2, 1, 1] ![0, 1, 0]
  have k598 := notOk ![2, 1, 1] ![0, 1, 1]
  have k599 := notOk ![2, 1, 1] ![0, 1, 2]
  have k600 := notOk ![2, 1, 1] ![0, 2, 0]
  have k601 := notOk ![2, 1, 1] ![0, 2, 1]
  have k602 := notOk ![2, 1, 1] ![0, 2, 2]
  have k603 := okOf ![2, 1, 1] ![1, 0, 0]
  have k604 := notOk ![2, 1, 1] ![1, 0, 1]
  have k605 := okOf ![2, 1, 1] ![1, 0, 2]
  have k606 := notOk ![2, 1, 1] ![1, 1, 0]
  have k607 := notOk ![2, 1, 1] ![1, 1, 1]
  have k608 := notOk ![2, 1, 1] ![1, 1, 2]
  have k609 := notOk ![2, 1, 1] ![1, 2, 0]
  have k610 := notOk ![2, 1, 1] ![1, 2, 1]
  have k611 := okOf ![2, 1, 1] ![1, 2, 2]
  have k612 := notOk ![2, 1, 1] ![2, 0, 0]
  have k613 := notOk ![2, 1, 1] ![2, 0, 1]
  have k614 := notOk ![2, 1, 1] ![2, 0, 2]
  have k615 := notOk ![2, 1, 1] ![2, 1, 0]
  have k616 := okOf ![2, 1, 1] ![2, 1, 1]
  have k617 := okOf ![2, 1, 1] ![2, 1, 2]
  have k618 := notOk ![2, 1, 1] ![2, 2, 0]
  have k619 := notOk ![2, 1, 1] ![2, 2, 1]
  have k620 := okOf ![2, 1, 1] ![2, 2, 2]
  have k621 := notOk ![2, 1, 2] ![0, 0, 0]
  have k622 := notOk ![2, 1, 2] ![0, 0, 1]
  have k623 := notOk ![2, 1, 2] ![0, 0, 2]
  have k624 := notOk ![2, 1, 2] ![0, 1, 0]
  have k625 := notOk ![2, 1, 2] ![0, 1, 1]
  have k626 := notOk ![2, 1, 2] ![0, 1, 2]
  have k627 := notOk ![2, 1, 2] ![0, 2, 0]
  have k628 := notOk ![2, 1, 2] ![0, 2, 1]
  have k629 := notOk ![2, 1, 2] ![0, 2, 2]
  have k630 := notOk ![2, 1, 2] ![1, 0, 0]
  have k631 := okOf ![2, 1, 2] ![1, 0, 1]
  have k632 := notOk ![2, 1, 2] ![1, 0, 2]
  have k633 := notOk ![2, 1, 2] ![1, 1, 0]
  have k634 := notOk ![2, 1, 2] ![1, 1, 1]
  have k635 := notOk ![2, 1, 2] ![1, 1, 2]
  have k636 := notOk ![2, 1, 2] ![1, 2, 0]
  have k637 := notOk ![2, 1, 2] ![1, 2, 1]
  have k638 := notOk ![2, 1, 2] ![1, 2, 2]
  have k639 := notOk ![2, 1, 2] ![2, 0, 0]
  have k640 := notOk ![2, 1, 2] ![2, 0, 1]
  have k641 := notOk ![2, 1, 2] ![2, 0, 2]
  have k642 := notOk ![2, 1, 2] ![2, 1, 0]
  have k643 := notOk ![2, 1, 2] ![2, 1, 1]
  have k644 := okOf ![2, 1, 2] ![2, 1, 2]
  have k645 := notOk ![2, 1, 2] ![2, 2, 0]
  have k646 := notOk ![2, 1, 2] ![2, 2, 1]
  have k647 := notOk ![2, 1, 2] ![2, 2, 2]
  have k648 := notOk ![2, 2, 0] ![0, 0, 0]
  have k649 := notOk ![2, 2, 0] ![0, 0, 1]
  have k650 := okOf ![2, 2, 0] ![0, 0, 2]
  have k651 := notOk ![2, 2, 0] ![0, 1, 0]
  have k652 := notOk ![2, 2, 0] ![0, 1, 1]
  have k653 := notOk ![2, 2, 0] ![0, 1, 2]
  have k654 := notOk ![2, 2, 0] ![0, 2, 0]
  have k655 := notOk ![2, 2, 0] ![0, 2, 1]
  have k656 := notOk ![2, 2, 0] ![0, 2, 2]
  have k657 := notOk ![2, 2, 0] ![1, 0, 0]
  have k658 := notOk ![2, 2, 0] ![1, 0, 1]
  have k659 := notOk ![2, 2, 0] ![1, 0, 2]
  have k660 := notOk ![2, 2, 0] ![1, 1, 0]
  have k661 := okOf ![2, 2, 0] ![1, 1, 1]
  have k662 := okOf ![2, 2, 0] ![1, 1, 2]
  have k663 := notOk ![2, 2, 0] ![1, 2, 0]
  have k664 := notOk ![2, 2, 0] ![1, 2, 1]
  have k665 := notOk ![2, 2, 0] ![1, 2, 2]
  have k666 := notOk ![2, 2, 0] ![2, 0, 0]
  have k667 := notOk ![2, 2, 0] ![2, 0, 1]
  have k668 := notOk ![2, 2, 0] ![2, 0, 2]
  have k669 := notOk ![2, 2, 0] ![2, 1, 0]
  have k670 := notOk ![2, 2, 0] ![2, 1, 1]
  have k671 := notOk ![2, 2, 0] ![2, 1, 2]
  have k672 := okOf ![2, 2, 0] ![2, 2, 0]
  have k673 := okOf ![2, 2, 0] ![2, 2, 1]
  have k674 := okOf ![2, 2, 0] ![2, 2, 2]
  have k675 := notOk ![2, 2, 1] ![0, 0, 0]
  have k676 := notOk ![2, 2, 1] ![0, 0, 1]
  have k677 := notOk ![2, 2, 1] ![0, 0, 2]
  have k678 := notOk ![2, 2, 1] ![0, 1, 0]
  have k679 := notOk ![2, 2, 1] ![0, 1, 1]
  have k680 := notOk ![2, 2, 1] ![0, 1, 2]
  have k681 := notOk ![2, 2, 1] ![0, 2, 0]
  have k682 := notOk ![2, 2, 1] ![0, 2, 1]
  have k683 := notOk ![2, 2, 1] ![0, 2, 2]
  have k684 := notOk ![2, 2, 1] ![1, 0, 0]
  have k685 := notOk ![2, 2, 1] ![1, 0, 1]
  have k686 := notOk ![2, 2, 1] ![1, 0, 2]
  have k687 := okOf ![2, 2, 1] ![1, 1, 0]
  have k688 := notOk ![2, 2, 1] ![1, 1, 1]
  have k689 := okOf ![2, 2, 1] ![1, 1, 2]
  have k690 := notOk ![2, 2, 1] ![1, 2, 0]
  have k691 := notOk ![2, 2, 1] ![1, 2, 1]
  have k692 := notOk ![2, 2, 1] ![1, 2, 2]
  have k693 := notOk ![2, 2, 1] ![2, 0, 0]
  have k694 := notOk ![2, 2, 1] ![2, 0, 1]
  have k695 := notOk ![2, 2, 1] ![2, 0, 2]
  have k696 := notOk ![2, 2, 1] ![2, 1, 0]
  have k697 := notOk ![2, 2, 1] ![2, 1, 1]
  have k698 := notOk ![2, 2, 1] ![2, 1, 2]
  have k699 := notOk ![2, 2, 1] ![2, 2, 0]
  have k700 := okOf ![2, 2, 1] ![2, 2, 1]
  have k701 := okOf ![2, 2, 1] ![2, 2, 2]
  have k702 := okOf ![2, 2, 2] ![0, 0, 0]
  have k703 := notOk ![2, 2, 2] ![0, 0, 1]
  have k704 := notOk ![2, 2, 2] ![0, 0, 2]
  have k705 := notOk ![2, 2, 2] ![0, 1, 0]
  have k706 := notOk ![2, 2, 2] ![0, 1, 1]
  have k707 := notOk ![2, 2, 2] ![0, 1, 2]
  have k708 := notOk ![2, 2, 2] ![0, 2, 0]
  have k709 := notOk ![2, 2, 2] ![0, 2, 1]
  have k710 := notOk ![2, 2, 2] ![0, 2, 2]
  have k711 := notOk ![2, 2, 2] ![1, 0, 0]
  have k712 := notOk ![2, 2, 2] ![1, 0, 1]
  have k713 := notOk ![2, 2, 2] ![1, 0, 2]
  have k714 := notOk ![2, 2, 2] ![1, 1, 0]
  have k715 := okOf ![2, 2, 2] ![1, 1, 1]
  have k716 := notOk ![2, 2, 2] ![1, 1, 2]
  have k717 := notOk ![2, 2, 2] ![1, 2, 0]
  have k718 := notOk ![2, 2, 2] ![1, 2, 1]
  have k719 := notOk ![2, 2, 2] ![1, 2, 2]
  have k720 := notOk ![2, 2, 2] ![2, 0, 0]
  have k721 := notOk ![2, 2, 2] ![2, 0, 1]
  have k722 := notOk ![2, 2, 2] ![2, 0, 2]
  have k723 := notOk ![2, 2, 2] ![2, 1, 0]
  have k724 := notOk ![2, 2, 2] ![2, 1, 1]
  have k725 := notOk ![2, 2, 2] ![2, 1, 2]
  have k726 := notOk ![2, 2, 2] ![2, 2, 0]
  have k727 := notOk ![2, 2, 2] ![2, 2, 1]
  have k728 := okOf ![2, 2, 2] ![2, 2, 2]
  simp only [H_succ, sumC, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39, k40, k41, k42, k43, k44, k45, k46, k47, k48, k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59, k60, k61, k62, k63, k64, k65, k66, k67, k68, k69, k70, k71, k72, k73, k74, k75, k76, k77, k78, k79, k80, k81, k82, k83, k84, k85, k86, k87, k88, k89, k90, k91, k92, k93, k94, k95, k96, k97, k98, k99, k100, k101, k102, k103, k104, k105, k106, k107, k108, k109, k110, k111, k112, k113, k114, k115, k116, k117, k118, k119, k120, k121, k122, k123, k124, k125, k126, k127, k128, k129, k130, k131, k132, k133, k134, k135, k136, k137, k138, k139, k140, k141, k142, k143, k144, k145, k146, k147, k148, k149, k150, k151, k152, k153, k154, k155, k156, k157, k158, k159, k160, k161, k162, k163, k164, k165, k166, k167, k168, k169, k170, k171, k172, k173, k174, k175, k176, k177, k178, k179, k180, k181, k182, k183, k184, k185, k186, k187, k188, k189, k190, k191, k192, k193, k194, k195, k196, k197, k198, k199, k200, k201, k202, k203, k204, k205, k206, k207, k208, k209, k210, k211, k212, k213, k214, k215, k216, k217, k218, k219, k220, k221, k222, k223, k224, k225, k226, k227, k228, k229, k230, k231, k232, k233, k234, k235, k236, k237, k238, k239, k240, k241, k242, k243, k244, k245, k246, k247, k248, k249, k250, k251, k252, k253, k254, k255, k256, k257, k258, k259, k260, k261, k262, k263, k264, k265, k266, k267, k268, k269, k270, k271, k272, k273, k274, k275, k276, k277, k278, k279, k280, k281, k282, k283, k284, k285, k286, k287, k288, k289, k290, k291, k292, k293, k294, k295, k296, k297, k298, k299, k300, k301, k302, k303, k304, k305, k306, k307, k308, k309, k310, k311, k312, k313, k314, k315, k316, k317, k318, k319, k320, k321, k322, k323, k324, k325, k326, k327, k328, k329, k330, k331, k332, k333, k334, k335, k336, k337, k338, k339, k340, k341, k342, k343, k344, k345, k346, k347, k348, k349, k350, k351, k352, k353, k354, k355, k356, k357, k358, k359, k360, k361, k362, k363, k364, k365, k366, k367, k368, k369, k370, k371, k372, k373, k374, k375, k376, k377, k378, k379, k380, k381, k382, k383, k384, k385, k386, k387, k388, k389, k390, k391, k392, k393, k394, k395, k396, k397, k398, k399, k400, k401, k402, k403, k404, k405, k406, k407, k408, k409, k410, k411, k412, k413, k414, k415, k416, k417, k418, k419, k420, k421, k422, k423, k424, k425, k426, k427, k428, k429, k430, k431, k432, k433, k434, k435, k436, k437, k438, k439, k440, k441, k442, k443, k444, k445, k446, k447, k448, k449, k450, k451, k452, k453, k454, k455, k456, k457, k458, k459, k460, k461, k462, k463, k464, k465, k466, k467, k468, k469, k470, k471, k472, k473, k474, k475, k476, k477, k478, k479, k480, k481, k482, k483, k484, k485, k486, k487, k488, k489, k490, k491, k492, k493, k494, k495, k496, k497, k498, k499, k500, k501, k502, k503, k504, k505, k506, k507, k508, k509, k510, k511, k512, k513, k514, k515, k516, k517, k518, k519, k520, k521, k522, k523, k524, k525, k526, k527, k528, k529, k530, k531, k532, k533, k534, k535, k536, k537, k538, k539, k540, k541, k542, k543, k544, k545, k546, k547, k548, k549, k550, k551, k552, k553, k554, k555, k556, k557, k558, k559, k560, k561, k562, k563, k564, k565, k566, k567, k568, k569, k570, k571, k572, k573, k574, k575, k576, k577, k578, k579, k580, k581, k582, k583, k584, k585, k586, k587, k588, k589, k590, k591, k592, k593, k594, k595, k596, k597, k598, k599, k600, k601, k602, k603, k604, k605, k606, k607, k608, k609, k610, k611, k612, k613, k614, k615, k616, k617, k618, k619, k620, k621, k622, k623, k624, k625, k626, k627, k628, k629, k630, k631, k632, k633, k634, k635, k636, k637, k638, k639, k640, k641, k642, k643, k644, k645, k646, k647, k648, k649, k650, k651, k652, k653, k654, k655, k656, k657, k658, k659, k660, k661, k662, k663, k664, k665, k666, k667, k668, k669, k670, k671, k672, k673, k674, k675, k676, k677, k678, k679, k680, k681, k682, k683, k684, k685, k686, k687, k688, k689, k690, k691, k692, k693, k694, k695, k696, k697, k698, k699, k700, k701, k702, k703, k704, k705, k706, k707, k708, k709, k710, k711, k712, k713, k714, k715, k716, k717, k718, k719, k720, k721, k722, k723, k724, k725, k726, k727, k728, if_true, if_false, add_zero, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> trivial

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
