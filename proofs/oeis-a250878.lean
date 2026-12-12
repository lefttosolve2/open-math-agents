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
  have okOf (r r' : Col) (h : ok r r' := by decide) : ok r r' := h
  have notOk (r r' : Col) (h : ¬ ok r r' := by decide) : ¬ ok r r' := h
  have k0 := okOf ![0, 0] ![0, 0]
  have k1 := okOf ![0, 0] ![0, 1]
  have k2 := okOf ![0, 0] ![0, 2]
  have k3 := okOf ![0, 0] ![0, 3]
  have k4 := notOk ![0, 0] ![1, 0]
  have k5 := okOf ![0, 0] ![1, 1]
  have k6 := okOf ![0, 0] ![1, 2]
  have k7 := okOf ![0, 0] ![1, 3]
  have k8 := notOk ![0, 0] ![2, 0]
  have k9 := notOk ![0, 0] ![2, 1]
  have k10 := okOf ![0, 0] ![2, 2]
  have k11 := okOf ![0, 0] ![2, 3]
  have k12 := notOk ![0, 0] ![3, 0]
  have k13 := notOk ![0, 0] ![3, 1]
  have k14 := notOk ![0, 0] ![3, 2]
  have k15 := okOf ![0, 0] ![3, 3]
  have k16 := notOk ![0, 1] ![0, 0]
  have k17 := okOf ![0, 1] ![0, 1]
  have k18 := okOf ![0, 1] ![0, 2]
  have k19 := okOf ![0, 1] ![0, 3]
  have k20 := notOk ![0, 1] ![1, 0]
  have k21 := notOk ![0, 1] ![1, 1]
  have k22 := okOf ![0, 1] ![1, 2]
  have k23 := okOf ![0, 1] ![1, 3]
  have k24 := notOk ![0, 1] ![2, 0]
  have k25 := notOk ![0, 1] ![2, 1]
  have k26 := notOk ![0, 1] ![2, 2]
  have k27 := okOf ![0, 1] ![2, 3]
  have k28 := notOk ![0, 1] ![3, 0]
  have k29 := notOk ![0, 1] ![3, 1]
  have k30 := notOk ![0, 1] ![3, 2]
  have k31 := notOk ![0, 1] ![3, 3]
  have k32 := notOk ![0, 2] ![0, 0]
  have k33 := notOk ![0, 2] ![0, 1]
  have k34 := okOf ![0, 2] ![0, 2]
  have k35 := okOf ![0, 2] ![0, 3]
  have k36 := notOk ![0, 2] ![1, 0]
  have k37 := notOk ![0, 2] ![1, 1]
  have k38 := notOk ![0, 2] ![1, 2]
  have k39 := okOf ![0, 2] ![1, 3]
  have k40 := notOk ![0, 2] ![2, 0]
  have k41 := notOk ![0, 2] ![2, 1]
  have k42 := notOk ![0, 2] ![2, 2]
  have k43 := notOk ![0, 2] ![2, 3]
  have k44 := notOk ![0, 2] ![3, 0]
  have k45 := notOk ![0, 2] ![3, 1]
  have k46 := notOk ![0, 2] ![3, 2]
  have k47 := notOk ![0, 2] ![3, 3]
  have k48 := notOk ![0, 3] ![0, 0]
  have k49 := notOk ![0, 3] ![0, 1]
  have k50 := notOk ![0, 3] ![0, 2]
  have k51 := okOf ![0, 3] ![0, 3]
  have k52 := notOk ![0, 3] ![1, 0]
  have k53 := notOk ![0, 3] ![1, 1]
  have k54 := notOk ![0, 3] ![1, 2]
  have k55 := notOk ![0, 3] ![1, 3]
  have k56 := notOk ![0, 3] ![2, 0]
  have k57 := notOk ![0, 3] ![2, 1]
  have k58 := notOk ![0, 3] ![2, 2]
  have k59 := notOk ![0, 3] ![2, 3]
  have k60 := notOk ![0, 3] ![3, 0]
  have k61 := notOk ![0, 3] ![3, 1]
  have k62 := notOk ![0, 3] ![3, 2]
  have k63 := notOk ![0, 3] ![3, 3]
  have k64 := notOk ![1, 0] ![0, 0]
  have k65 := okOf ![1, 0] ![0, 1]
  have k66 := okOf ![1, 0] ![0, 2]
  have k67 := okOf ![1, 0] ![0, 3]
  have k68 := okOf ![1, 0] ![1, 0]
  have k69 := okOf ![1, 0] ![1, 1]
  have k70 := okOf ![1, 0] ![1, 2]
  have k71 := okOf ![1, 0] ![1, 3]
  have k72 := notOk ![1, 0] ![2, 0]
  have k73 := okOf ![1, 0] ![2, 1]
  have k74 := okOf ![1, 0] ![2, 2]
  have k75 := okOf ![1, 0] ![2, 3]
  have k76 := notOk ![1, 0] ![3, 0]
  have k77 := notOk ![1, 0] ![3, 1]
  have k78 := okOf ![1, 0] ![3, 2]
  have k79 := okOf ![1, 0] ![3, 3]
  have k80 := notOk ![1, 1] ![0, 0]
  have k81 := notOk ![1, 1] ![0, 1]
  have k82 := okOf ![1, 1] ![0, 2]
  have k83 := okOf ![1, 1] ![0, 3]
  have k84 := notOk ![1, 1] ![1, 0]
  have k85 := okOf ![1, 1] ![1, 1]
  have k86 := okOf ![1, 1] ![1, 2]
  have k87 := okOf ![1, 1] ![1, 3]
  have k88 := notOk ![1, 1] ![2, 0]
  have k89 := notOk ![1, 1] ![2, 1]
  have k90 := okOf ![1, 1] ![2, 2]
  have k91 := okOf ![1, 1] ![2, 3]
  have k92 := notOk ![1, 1] ![3, 0]
  have k93 := notOk ![1, 1] ![3, 1]
  have k94 := notOk ![1, 1] ![3, 2]
  have k95 := okOf ![1, 1] ![3, 3]
  have k96 := notOk ![1, 2] ![0, 0]
  have k97 := notOk ![1, 2] ![0, 1]
  have k98 := notOk ![1, 2] ![0, 2]
  have k99 := okOf ![1, 2] ![0, 3]
  have k100 := notOk ![1, 2] ![1, 0]
  have k101 := notOk ![1, 2] ![1, 1]
  have k102 := okOf ![1, 2] ![1, 2]
  have k103 := okOf ![1, 2] ![1, 3]
  have k104 := notOk ![1, 2] ![2, 0]
  have k105 := notOk ![1, 2] ![2, 1]
  have k106 := notOk ![1, 2] ![2, 2]
  have k107 := okOf ![1, 2] ![2, 3]
  have k108 := notOk ![1, 2] ![3, 0]
  have k109 := notOk ![1, 2] ![3, 1]
  have k110 := notOk ![1, 2] ![3, 2]
  have k111 := notOk ![1, 2] ![3, 3]
  have k112 := notOk ![1, 3] ![0, 0]
  have k113 := notOk ![1, 3] ![0, 1]
  have k114 := notOk ![1, 3] ![0, 2]
  have k115 := notOk ![1, 3] ![0, 3]
  have k116 := notOk ![1, 3] ![1, 0]
  have k117 := notOk ![1, 3] ![1, 1]
  have k118 := notOk ![1, 3] ![1, 2]
  have k119 := okOf ![1, 3] ![1, 3]
  have k120 := notOk ![1, 3] ![2, 0]
  have k121 := notOk ![1, 3] ![2, 1]
  have k122 := notOk ![1, 3] ![2, 2]
  have k123 := notOk ![1, 3] ![2, 3]
  have k124 := notOk ![1, 3] ![3, 0]
  have k125 := notOk ![1, 3] ![3, 1]
  have k126 := notOk ![1, 3] ![3, 2]
  have k127 := notOk ![1, 3] ![3, 3]
  have k128 := notOk ![2, 0] ![0, 0]
  have k129 := notOk ![2, 0] ![0, 1]
  have k130 := okOf ![2, 0] ![0, 2]
  have k131 := okOf ![2, 0] ![0, 3]
  have k132 := notOk ![2, 0] ![1, 0]
  have k133 := okOf ![2, 0] ![1, 1]
  have k134 := okOf ![2, 0] ![1, 2]
  have k135 := okOf ![2, 0] ![1, 3]
  have k136 := okOf ![2, 0] ![2, 0]
  have k137 := okOf ![2, 0] ![2, 1]
  have k138 := okOf ![2, 0] ![2, 2]
  have k139 := okOf ![2, 0] ![2, 3]
  have k140 := notOk ![2, 0] ![3, 0]
  have k141 := okOf ![2, 0] ![3, 1]
  have k142 := okOf ![2, 0] ![3, 2]
  have k143 := okOf ![2, 0] ![3, 3]
  have k144 := notOk ![2, 1] ![0, 0]
  have k145 := notOk ![2, 1] ![0, 1]
  have k146 := notOk ![2, 1] ![0, 2]
  have k147 := okOf ![2, 1] ![0, 3]
  have k148 := notOk ![2, 1] ![1, 0]
  have k149 := notOk ![2, 1] ![1, 1]
  have k150 := okOf ![2, 1] ![1, 2]
  have k151 := okOf ![2, 1] ![1, 3]
  have k152 := notOk ![2, 1] ![2, 0]
  have k153 := okOf ![2, 1] ![2, 1]
  have k154 := okOf ![2, 1] ![2, 2]
  have k155 := okOf ![2, 1] ![2, 3]
  have k156 := notOk ![2, 1] ![3, 0]
  have k157 := notOk ![2, 1] ![3, 1]
  have k158 := okOf ![2, 1] ![3, 2]
  have k159 := okOf ![2, 1] ![3, 3]
  have k160 := notOk ![2, 2] ![0, 0]
  have k161 := notOk ![2, 2] ![0, 1]
  have k162 := notOk ![2, 2] ![0, 2]
  have k163 := notOk ![2, 2] ![0, 3]
  have k164 := notOk ![2, 2] ![1, 0]
  have k165 := notOk ![2, 2] ![1, 1]
  have k166 := notOk ![2, 2] ![1, 2]
  have k167 := okOf ![2, 2] ![1, 3]
  have k168 := notOk ![2, 2] ![2, 0]
  have k169 := notOk ![2, 2] ![2, 1]
  have k170 := okOf ![2, 2] ![2, 2]
  have k171 := okOf ![2, 2] ![2, 3]
  have k172 := notOk ![2, 2] ![3, 0]
  have k173 := notOk ![2, 2] ![3, 1]
  have k174 := notOk ![2, 2] ![3, 2]
  have k175 := okOf ![2, 2] ![3, 3]
  have k176 := notOk ![2, 3] ![0, 0]
  have k177 := notOk ![2, 3] ![0, 1]
  have k178 := notOk ![2, 3] ![0, 2]
  have k179 := notOk ![2, 3] ![0, 3]
  have k180 := notOk ![2, 3] ![1, 0]
  have k181 := notOk ![2, 3] ![1, 1]
  have k182 := notOk ![2, 3] ![1, 2]
  have k183 := notOk ![2, 3] ![1, 3]
  have k184 := notOk ![2, 3] ![2, 0]
  have k185 := notOk ![2, 3] ![2, 1]
  have k186 := notOk ![2, 3] ![2, 2]
  have k187 := okOf ![2, 3] ![2, 3]
  have k188 := notOk ![2, 3] ![3, 0]
  have k189 := notOk ![2, 3] ![3, 1]
  have k190 := notOk ![2, 3] ![3, 2]
  have k191 := notOk ![2, 3] ![3, 3]
  have k192 := notOk ![3, 0] ![0, 0]
  have k193 := notOk ![3, 0] ![0, 1]
  have k194 := notOk ![3, 0] ![0, 2]
  have k195 := okOf ![3, 0] ![0, 3]
  have k196 := notOk ![3, 0] ![1, 0]
  have k197 := notOk ![3, 0] ![1, 1]
  have k198 := okOf ![3, 0] ![1, 2]
  have k199 := okOf ![3, 0] ![1, 3]
  have k200 := notOk ![3, 0] ![2, 0]
  have k201 := okOf ![3, 0] ![2, 1]
  have k202 := okOf ![3, 0] ![2, 2]
  have k203 := okOf ![3, 0] ![2, 3]
  have k204 := okOf ![3, 0] ![3, 0]
  have k205 := okOf ![3, 0] ![3, 1]
  have k206 := okOf ![3, 0] ![3, 2]
  have k207 := okOf ![3, 0] ![3, 3]
  have k208 := notOk ![3, 1] ![0, 0]
  have k209 := notOk ![3, 1] ![0, 1]
  have k210 := notOk ![3, 1] ![0, 2]
  have k211 := notOk ![3, 1] ![0, 3]
  have k212 := notOk ![3, 1] ![1, 0]
  have k213 := notOk ![3, 1] ![1, 1]
  have k214 := notOk ![3, 1] ![1, 2]
  have k215 := okOf ![3, 1] ![1, 3]
  have k216 := notOk ![3, 1] ![2, 0]
  have k217 := notOk ![3, 1] ![2, 1]
  have k218 := okOf ![3, 1] ![2, 2]
  have k219 := okOf ![3, 1] ![2, 3]
  have k220 := notOk ![3, 1] ![3, 0]
  have k221 := okOf ![3, 1] ![3, 1]
  have k222 := okOf ![3, 1] ![3, 2]
  have k223 := okOf ![3, 1] ![3, 3]
  have k224 := notOk ![3, 2] ![0, 0]
  have k225 := notOk ![3, 2] ![0, 1]
  have k226 := notOk ![3, 2] ![0, 2]
  have k227 := notOk ![3, 2] ![0, 3]
  have k228 := notOk ![3, 2] ![1, 0]
  have k229 := notOk ![3, 2] ![1, 1]
  have k230 := notOk ![3, 2] ![1, 2]
  have k231 := notOk ![3, 2] ![1, 3]
  have k232 := notOk ![3, 2] ![2, 0]
  have k233 := notOk ![3, 2] ![2, 1]
  have k234 := notOk ![3, 2] ![2, 2]
  have k235 := okOf ![3, 2] ![2, 3]
  have k236 := notOk ![3, 2] ![3, 0]
  have k237 := notOk ![3, 2] ![3, 1]
  have k238 := okOf ![3, 2] ![3, 2]
  have k239 := okOf ![3, 2] ![3, 3]
  have k240 := notOk ![3, 3] ![0, 0]
  have k241 := notOk ![3, 3] ![0, 1]
  have k242 := notOk ![3, 3] ![0, 2]
  have k243 := notOk ![3, 3] ![0, 3]
  have k244 := notOk ![3, 3] ![1, 0]
  have k245 := notOk ![3, 3] ![1, 1]
  have k246 := notOk ![3, 3] ![1, 2]
  have k247 := notOk ![3, 3] ![1, 3]
  have k248 := notOk ![3, 3] ![2, 0]
  have k249 := notOk ![3, 3] ![2, 1]
  have k250 := notOk ![3, 3] ![2, 2]
  have k251 := notOk ![3, 3] ![2, 3]
  have k252 := notOk ![3, 3] ![3, 0]
  have k253 := notOk ![3, 3] ![3, 1]
  have k254 := notOk ![3, 3] ![3, 2]
  have k255 := okOf ![3, 3] ![3, 3]
  simp only [H_succ, sumC, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39, k40, k41, k42, k43, k44, k45, k46, k47, k48, k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59, k60, k61, k62, k63, k64, k65, k66, k67, k68, k69, k70, k71, k72, k73, k74, k75, k76, k77, k78, k79, k80, k81, k82, k83, k84, k85, k86, k87, k88, k89, k90, k91, k92, k93, k94, k95, k96, k97, k98, k99, k100, k101, k102, k103, k104, k105, k106, k107, k108, k109, k110, k111, k112, k113, k114, k115, k116, k117, k118, k119, k120, k121, k122, k123, k124, k125, k126, k127, k128, k129, k130, k131, k132, k133, k134, k135, k136, k137, k138, k139, k140, k141, k142, k143, k144, k145, k146, k147, k148, k149, k150, k151, k152, k153, k154, k155, k156, k157, k158, k159, k160, k161, k162, k163, k164, k165, k166, k167, k168, k169, k170, k171, k172, k173, k174, k175, k176, k177, k178, k179, k180, k181, k182, k183, k184, k185, k186, k187, k188, k189, k190, k191, k192, k193, k194, k195, k196, k197, k198, k199, k200, k201, k202, k203, k204, k205, k206, k207, k208, k209, k210, k211, k212, k213, k214, k215, k216, k217, k218, k219, k220, k221, k222, k223, k224, k225, k226, k227, k228, k229, k230, k231, k232, k233, k234, k235, k236, k237, k238, k239, k240, k241, k242, k243, k244, k245, k246, k247, k248, k249, k250, k251, k252, k253, k254, k255, if_true, if_false, add_zero, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> trivial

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
