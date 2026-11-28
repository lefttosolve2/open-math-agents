import OMAStatements.S_oeis_a209530
import Mathlib

/-!
# oeis-a209530: counting the arrays row by row

The subblock condition is a condition on consecutive rows, so the number `F m r` of ways to
continue a top row `r` by `m` more rows satisfies a linear recursion over the next row. The defect of
the recurrence satisfies the same recursion and vanishes for `m = 0` (computed for all 27 rows), so
it vanishes identically. This gives a recurrence for `N`, from which `N n = 2 * c n` with the closed
forms `c (2k) = 3 * 8^k + 1` and `c (2k+1) = 8^(k+1) + 1`; the stated formulas follow.
-/

namespace OMA.P_oeis_a209530

open OMA.S_oeis_a209530

abbrev R := Fin 3 → Fin 3

instance (u v : R) : Decidable (BlockOK u v) := by
  unfold BlockOK CW2; infer_instance

/-- Chains of rows whose consecutive rows satisfy `BlockOK`. -/
def Ch {m : ℕ} (y : Fin (m + 1) → R) : Prop := ∀ i : Fin m, BlockOK (y i.castSucc) (y i.succ)

instance {m : ℕ} (y : Fin (m + 1) → R) : Decidable (Ch y) := by unfold Ch; infer_instance

lemma Ch_cons {m : ℕ} (r s : R) (y : Fin m → R) :
    Ch (Fin.cons r (Fin.cons s y) : Fin (m + 2) → R) ↔ BlockOK r s ∧ Ch (Fin.cons s y : Fin (m + 1) → R) := by
  unfold Ch
  rw [Fin.forall_fin_succ]
  rfl

/-- Ways to continue a top row `r` by `m` more rows. -/
def F (m : ℕ) (r : R) : ℕ :=
  (Finset.univ.filter fun y : Fin m → R => Ch (Fin.cons r y : Fin (m + 1) → R)).card

lemma card_succ (m : ℕ) (P : (Fin (m + 1) → R) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ r : R, (Finset.univ.filter fun y : Fin m → R => P (Fin.cons r y)).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => R)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma N_eq (m : ℕ) : N m = ∑ r : R, F m r := by
  unfold N F
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_succ]
  rfl

lemma F_zero (r : R) : F 0 r = 1 := by
  unfold F
  have h : (Finset.univ.filter fun y : Fin 0 → R => Ch (Fin.cons r y : Fin 1 → R)) = Finset.univ :=
    Finset.filter_true_of_mem (fun y _ => fun i => i.elim0)
  rw [h, Finset.card_univ, Fintype.card_unique]

lemma F_succ (m : ℕ) (r : R) : F (m + 1) r = ∑ s : R, if BlockOK r s then F m s else 0 := by
  unfold F
  rw [card_succ]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Ch_cons]
  split_ifs with h
  · simp only [h, true_and]
  · simp [h]

lemma sumR {M : Type*} [AddCommMonoid M] (g : R → M) :
    ∑ s : R, g s = ∑ y0 : Fin 3, ∑ y1 : Fin 3, ∑ y2 : Fin 3, g ![y0, y1, y2] := by
  let e : Fin 3 × Fin 3 × Fin 3 ≃ R :=
    ⟨fun q => ![q.1, q.2.1, q.2.2], fun f => (f 0, f 1, f 2), fun q => by simp,
      fun f => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

lemma sumL {M : Type*} [AddCommMonoid M] (g : R → M) : ∑ s : R, g s = g ![0, 0, 0] + g ![0, 0, 1] + g ![0, 0, 2] + g ![0, 1, 0] + g ![0, 1, 1] + g ![0, 1, 2] + g ![0, 2, 0] + g ![0, 2, 1] + g ![0, 2, 2] + g ![1, 0, 0] + g ![1, 0, 1] + g ![1, 0, 2] + g ![1, 1, 0] + g ![1, 1, 1] + g ![1, 1, 2] + g ![1, 2, 0] + g ![1, 2, 1] + g ![1, 2, 2] + g ![2, 0, 0] + g ![2, 0, 1] + g ![2, 0, 2] + g ![2, 1, 0] + g ![2, 1, 1] + g ![2, 1, 2] + g ![2, 2, 0] + g ![2, 2, 1] + g ![2, 2, 2] := by
  rw [sumR]; simp only [Fin.sum_univ_three, add_assoc]

lemma st_000 (m : ℕ) : F (m + 1) ![0, 0, 0] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_001 (m : ℕ) : F (m + 1) ![0, 0, 1] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_002 (m : ℕ) : F (m + 1) ![0, 0, 2] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_010 (m : ℕ) : F (m + 1) ![0, 1, 0] = F m ![1, 0, 1] + F m ![1, 2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add]

lemma st_011 (m : ℕ) : F (m + 1) ![0, 1, 1] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_012 (m : ℕ) : F (m + 1) ![0, 1, 2] = F m ![1, 0, 1] + F m ![1, 2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add]

lemma st_020 (m : ℕ) : F (m + 1) ![0, 2, 0] = F m ![2, 0, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add]

lemma st_021 (m : ℕ) : F (m + 1) ![0, 2, 1] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_022 (m : ℕ) : F (m + 1) ![0, 2, 2] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_100 (m : ℕ) : F (m + 1) ![1, 0, 0] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_101 (m : ℕ) : F (m + 1) ![1, 0, 1] = F m ![0, 1, 0] + F m ![0, 1, 2] + F m ![2, 1, 0] + F m ![2, 1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_102 (m : ℕ) : F (m + 1) ![1, 0, 2] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_110 (m : ℕ) : F (m + 1) ![1, 1, 0] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_111 (m : ℕ) : F (m + 1) ![1, 1, 1] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_112 (m : ℕ) : F (m + 1) ![1, 1, 2] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_120 (m : ℕ) : F (m + 1) ![1, 2, 0] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_121 (m : ℕ) : F (m + 1) ![1, 2, 1] = F m ![0, 1, 0] + F m ![0, 1, 2] + F m ![2, 1, 0] + F m ![2, 1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_122 (m : ℕ) : F (m + 1) ![1, 2, 2] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_200 (m : ℕ) : F (m + 1) ![2, 0, 0] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_201 (m : ℕ) : F (m + 1) ![2, 0, 1] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_202 (m : ℕ) : F (m + 1) ![2, 0, 2] = F m ![0, 2, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add]

lemma st_210 (m : ℕ) : F (m + 1) ![2, 1, 0] = F m ![1, 0, 1] + F m ![1, 2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add]

lemma st_211 (m : ℕ) : F (m + 1) ![2, 1, 1] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_212 (m : ℕ) : F (m + 1) ![2, 1, 2] = F m ![1, 0, 1] + F m ![1, 2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add]

lemma st_220 (m : ℕ) : F (m + 1) ![2, 2, 0] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_221 (m : ℕ) : F (m + 1) ![2, 2, 1] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma st_222 (m : ℕ) : F (m + 1) ![2, 2, 2] = 0 := by
  rw [F_succ, sumL]
  simp +decide only [if_false, add_zero]

lemma v0_000 : F 0 ![0, 0, 0] = 1 := by
  exact F_zero _

lemma v0_001 : F 0 ![0, 0, 1] = 1 := by
  exact F_zero _

lemma v0_002 : F 0 ![0, 0, 2] = 1 := by
  exact F_zero _

lemma v0_010 : F 0 ![0, 1, 0] = 1 := by
  exact F_zero _

lemma v0_011 : F 0 ![0, 1, 1] = 1 := by
  exact F_zero _

lemma v0_012 : F 0 ![0, 1, 2] = 1 := by
  exact F_zero _

lemma v0_020 : F 0 ![0, 2, 0] = 1 := by
  exact F_zero _

lemma v0_021 : F 0 ![0, 2, 1] = 1 := by
  exact F_zero _

lemma v0_022 : F 0 ![0, 2, 2] = 1 := by
  exact F_zero _

lemma v0_100 : F 0 ![1, 0, 0] = 1 := by
  exact F_zero _

lemma v0_101 : F 0 ![1, 0, 1] = 1 := by
  exact F_zero _

lemma v0_102 : F 0 ![1, 0, 2] = 1 := by
  exact F_zero _

lemma v0_110 : F 0 ![1, 1, 0] = 1 := by
  exact F_zero _

lemma v0_111 : F 0 ![1, 1, 1] = 1 := by
  exact F_zero _

lemma v0_112 : F 0 ![1, 1, 2] = 1 := by
  exact F_zero _

lemma v0_120 : F 0 ![1, 2, 0] = 1 := by
  exact F_zero _

lemma v0_121 : F 0 ![1, 2, 1] = 1 := by
  exact F_zero _

lemma v0_122 : F 0 ![1, 2, 2] = 1 := by
  exact F_zero _

lemma v0_200 : F 0 ![2, 0, 0] = 1 := by
  exact F_zero _

lemma v0_201 : F 0 ![2, 0, 1] = 1 := by
  exact F_zero _

lemma v0_202 : F 0 ![2, 0, 2] = 1 := by
  exact F_zero _

lemma v0_210 : F 0 ![2, 1, 0] = 1 := by
  exact F_zero _

lemma v0_211 : F 0 ![2, 1, 1] = 1 := by
  exact F_zero _

lemma v0_212 : F 0 ![2, 1, 2] = 1 := by
  exact F_zero _

lemma v0_220 : F 0 ![2, 2, 0] = 1 := by
  exact F_zero _

lemma v0_221 : F 0 ![2, 2, 1] = 1 := by
  exact F_zero _

lemma v0_222 : F 0 ![2, 2, 2] = 1 := by
  exact F_zero _

lemma v1_000 : F 1 ![0, 0, 0] = 0 := by
  rw [st_000]

lemma v1_001 : F 1 ![0, 0, 1] = 0 := by
  rw [st_001]

lemma v1_002 : F 1 ![0, 0, 2] = 0 := by
  rw [st_002]

lemma v1_010 : F 1 ![0, 1, 0] = 2 := by
  rw [st_010]; simp only [v0_101, v0_121]

lemma v1_011 : F 1 ![0, 1, 1] = 0 := by
  rw [st_011]

lemma v1_012 : F 1 ![0, 1, 2] = 2 := by
  rw [st_012]; simp only [v0_101, v0_121]

lemma v1_020 : F 1 ![0, 2, 0] = 1 := by
  rw [st_020]; simp only [v0_202]

lemma v1_021 : F 1 ![0, 2, 1] = 0 := by
  rw [st_021]

lemma v1_022 : F 1 ![0, 2, 2] = 0 := by
  rw [st_022]

lemma v1_100 : F 1 ![1, 0, 0] = 0 := by
  rw [st_100]

lemma v1_101 : F 1 ![1, 0, 1] = 4 := by
  rw [st_101]; simp only [v0_010, v0_012, v0_210, v0_212]

lemma v1_102 : F 1 ![1, 0, 2] = 0 := by
  rw [st_102]

lemma v1_110 : F 1 ![1, 1, 0] = 0 := by
  rw [st_110]

lemma v1_111 : F 1 ![1, 1, 1] = 0 := by
  rw [st_111]

lemma v1_112 : F 1 ![1, 1, 2] = 0 := by
  rw [st_112]

lemma v1_120 : F 1 ![1, 2, 0] = 0 := by
  rw [st_120]

lemma v1_121 : F 1 ![1, 2, 1] = 4 := by
  rw [st_121]; simp only [v0_010, v0_012, v0_210, v0_212]

lemma v1_122 : F 1 ![1, 2, 2] = 0 := by
  rw [st_122]

lemma v1_200 : F 1 ![2, 0, 0] = 0 := by
  rw [st_200]

lemma v1_201 : F 1 ![2, 0, 1] = 0 := by
  rw [st_201]

lemma v1_202 : F 1 ![2, 0, 2] = 1 := by
  rw [st_202]; simp only [v0_020]

lemma v1_210 : F 1 ![2, 1, 0] = 2 := by
  rw [st_210]; simp only [v0_101, v0_121]

lemma v1_211 : F 1 ![2, 1, 1] = 0 := by
  rw [st_211]

lemma v1_212 : F 1 ![2, 1, 2] = 2 := by
  rw [st_212]; simp only [v0_101, v0_121]

lemma v1_220 : F 1 ![2, 2, 0] = 0 := by
  rw [st_220]

lemma v1_221 : F 1 ![2, 2, 1] = 0 := by
  rw [st_221]

lemma v1_222 : F 1 ![2, 2, 2] = 0 := by
  rw [st_222]

lemma v2_000 : F 2 ![0, 0, 0] = 0 := by
  rw [st_000]

lemma v2_001 : F 2 ![0, 0, 1] = 0 := by
  rw [st_001]

lemma v2_002 : F 2 ![0, 0, 2] = 0 := by
  rw [st_002]

lemma v2_010 : F 2 ![0, 1, 0] = 8 := by
  rw [st_010]; simp only [v1_101, v1_121]

lemma v2_011 : F 2 ![0, 1, 1] = 0 := by
  rw [st_011]

lemma v2_012 : F 2 ![0, 1, 2] = 8 := by
  rw [st_012]; simp only [v1_101, v1_121]

lemma v2_020 : F 2 ![0, 2, 0] = 1 := by
  rw [st_020]; simp only [v1_202]

lemma v2_021 : F 2 ![0, 2, 1] = 0 := by
  rw [st_021]

lemma v2_022 : F 2 ![0, 2, 2] = 0 := by
  rw [st_022]

lemma v2_100 : F 2 ![1, 0, 0] = 0 := by
  rw [st_100]

lemma v2_101 : F 2 ![1, 0, 1] = 8 := by
  rw [st_101]; simp only [v1_010, v1_012, v1_210, v1_212]

lemma v2_102 : F 2 ![1, 0, 2] = 0 := by
  rw [st_102]

lemma v2_110 : F 2 ![1, 1, 0] = 0 := by
  rw [st_110]

lemma v2_111 : F 2 ![1, 1, 1] = 0 := by
  rw [st_111]

lemma v2_112 : F 2 ![1, 1, 2] = 0 := by
  rw [st_112]

lemma v2_120 : F 2 ![1, 2, 0] = 0 := by
  rw [st_120]

lemma v2_121 : F 2 ![1, 2, 1] = 8 := by
  rw [st_121]; simp only [v1_010, v1_012, v1_210, v1_212]

lemma v2_122 : F 2 ![1, 2, 2] = 0 := by
  rw [st_122]

lemma v2_200 : F 2 ![2, 0, 0] = 0 := by
  rw [st_200]

lemma v2_201 : F 2 ![2, 0, 1] = 0 := by
  rw [st_201]

lemma v2_202 : F 2 ![2, 0, 2] = 1 := by
  rw [st_202]; simp only [v1_020]

lemma v2_210 : F 2 ![2, 1, 0] = 8 := by
  rw [st_210]; simp only [v1_101, v1_121]

lemma v2_211 : F 2 ![2, 1, 1] = 0 := by
  rw [st_211]

lemma v2_212 : F 2 ![2, 1, 2] = 8 := by
  rw [st_212]; simp only [v1_101, v1_121]

lemma v2_220 : F 2 ![2, 2, 0] = 0 := by
  rw [st_220]

lemma v2_221 : F 2 ![2, 2, 1] = 0 := by
  rw [st_221]

lemma v2_222 : F 2 ![2, 2, 2] = 0 := by
  rw [st_222]

lemma v3_000 : F 3 ![0, 0, 0] = 0 := by
  rw [st_000]

lemma v3_001 : F 3 ![0, 0, 1] = 0 := by
  rw [st_001]

lemma v3_002 : F 3 ![0, 0, 2] = 0 := by
  rw [st_002]

lemma v3_010 : F 3 ![0, 1, 0] = 16 := by
  rw [st_010]; simp only [v2_101, v2_121]

lemma v3_011 : F 3 ![0, 1, 1] = 0 := by
  rw [st_011]

lemma v3_012 : F 3 ![0, 1, 2] = 16 := by
  rw [st_012]; simp only [v2_101, v2_121]

lemma v3_020 : F 3 ![0, 2, 0] = 1 := by
  rw [st_020]; simp only [v2_202]

lemma v3_021 : F 3 ![0, 2, 1] = 0 := by
  rw [st_021]

lemma v3_022 : F 3 ![0, 2, 2] = 0 := by
  rw [st_022]

lemma v3_100 : F 3 ![1, 0, 0] = 0 := by
  rw [st_100]

lemma v3_101 : F 3 ![1, 0, 1] = 32 := by
  rw [st_101]; simp only [v2_010, v2_012, v2_210, v2_212]

lemma v3_102 : F 3 ![1, 0, 2] = 0 := by
  rw [st_102]

lemma v3_110 : F 3 ![1, 1, 0] = 0 := by
  rw [st_110]

lemma v3_111 : F 3 ![1, 1, 1] = 0 := by
  rw [st_111]

lemma v3_112 : F 3 ![1, 1, 2] = 0 := by
  rw [st_112]

lemma v3_120 : F 3 ![1, 2, 0] = 0 := by
  rw [st_120]

lemma v3_121 : F 3 ![1, 2, 1] = 32 := by
  rw [st_121]; simp only [v2_010, v2_012, v2_210, v2_212]

lemma v3_122 : F 3 ![1, 2, 2] = 0 := by
  rw [st_122]

lemma v3_200 : F 3 ![2, 0, 0] = 0 := by
  rw [st_200]

lemma v3_201 : F 3 ![2, 0, 1] = 0 := by
  rw [st_201]

lemma v3_202 : F 3 ![2, 0, 2] = 1 := by
  rw [st_202]; simp only [v2_020]

lemma v3_210 : F 3 ![2, 1, 0] = 16 := by
  rw [st_210]; simp only [v2_101, v2_121]

lemma v3_211 : F 3 ![2, 1, 1] = 0 := by
  rw [st_211]

lemma v3_212 : F 3 ![2, 1, 2] = 16 := by
  rw [st_212]; simp only [v2_101, v2_121]

lemma v3_220 : F 3 ![2, 2, 0] = 0 := by
  rw [st_220]

lemma v3_221 : F 3 ![2, 2, 1] = 0 := by
  rw [st_221]

lemma v3_222 : F 3 ![2, 2, 2] = 0 := by
  rw [st_222]

lemma v4_000 : F 4 ![0, 0, 0] = 0 := by
  rw [st_000]

lemma v4_001 : F 4 ![0, 0, 1] = 0 := by
  rw [st_001]

lemma v4_002 : F 4 ![0, 0, 2] = 0 := by
  rw [st_002]

lemma v4_010 : F 4 ![0, 1, 0] = 64 := by
  rw [st_010]; simp only [v3_101, v3_121]

lemma v4_011 : F 4 ![0, 1, 1] = 0 := by
  rw [st_011]

lemma v4_012 : F 4 ![0, 1, 2] = 64 := by
  rw [st_012]; simp only [v3_101, v3_121]

lemma v4_020 : F 4 ![0, 2, 0] = 1 := by
  rw [st_020]; simp only [v3_202]

lemma v4_021 : F 4 ![0, 2, 1] = 0 := by
  rw [st_021]

lemma v4_022 : F 4 ![0, 2, 2] = 0 := by
  rw [st_022]

lemma v4_100 : F 4 ![1, 0, 0] = 0 := by
  rw [st_100]

lemma v4_101 : F 4 ![1, 0, 1] = 64 := by
  rw [st_101]; simp only [v3_010, v3_012, v3_210, v3_212]

lemma v4_102 : F 4 ![1, 0, 2] = 0 := by
  rw [st_102]

lemma v4_110 : F 4 ![1, 1, 0] = 0 := by
  rw [st_110]

lemma v4_111 : F 4 ![1, 1, 1] = 0 := by
  rw [st_111]

lemma v4_112 : F 4 ![1, 1, 2] = 0 := by
  rw [st_112]

lemma v4_120 : F 4 ![1, 2, 0] = 0 := by
  rw [st_120]

lemma v4_121 : F 4 ![1, 2, 1] = 64 := by
  rw [st_121]; simp only [v3_010, v3_012, v3_210, v3_212]

lemma v4_122 : F 4 ![1, 2, 2] = 0 := by
  rw [st_122]

lemma v4_200 : F 4 ![2, 0, 0] = 0 := by
  rw [st_200]

lemma v4_201 : F 4 ![2, 0, 1] = 0 := by
  rw [st_201]

lemma v4_202 : F 4 ![2, 0, 2] = 1 := by
  rw [st_202]; simp only [v3_020]

lemma v4_210 : F 4 ![2, 1, 0] = 64 := by
  rw [st_210]; simp only [v3_101, v3_121]

lemma v4_211 : F 4 ![2, 1, 1] = 0 := by
  rw [st_211]

lemma v4_212 : F 4 ![2, 1, 2] = 64 := by
  rw [st_212]; simp only [v3_101, v3_121]

lemma v4_220 : F 4 ![2, 2, 0] = 0 := by
  rw [st_220]

lemma v4_221 : F 4 ![2, 2, 1] = 0 := by
  rw [st_221]

lemma v4_222 : F 4 ![2, 2, 2] = 0 := by
  rw [st_222]

def D (m : ℕ) (r : R) : ℤ := (F (m + 4) r : ℤ) - ((1 : ℤ) * (F (m + 3) r : ℤ) + (8 : ℤ) * (F (m + 2) r : ℤ) + (-8 : ℤ) * (F (m + 1) r : ℤ))

lemma D_succ (m : ℕ) (r : R) : D (m + 1) r = ∑ s : R, if BlockOK r s then D m s else 0 := by
  unfold D
  rw [show m + 1 + 1 = (m + 1) + 1 by omega, show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 3 = (m + 3) + 1 by omega, show m + 1 + 4 = (m + 4) + 1 by omega]
  rw [F_succ (m + 1), F_succ (m + 2), F_succ (m + 3), F_succ (m + 4)]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

lemma d0_000 : D 0 ![0, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_000, v2_000, v3_000, v4_000]; norm_num

lemma d0_001 : D 0 ![0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_001, v2_001, v3_001, v4_001]; norm_num

lemma d0_002 : D 0 ![0, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_002, v2_002, v3_002, v4_002]; norm_num

lemma d0_010 : D 0 ![0, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_010, v2_010, v3_010, v4_010]; norm_num

lemma d0_011 : D 0 ![0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_011, v2_011, v3_011, v4_011]; norm_num

lemma d0_012 : D 0 ![0, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_012, v2_012, v3_012, v4_012]; norm_num

lemma d0_020 : D 0 ![0, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_020, v2_020, v3_020, v4_020]; norm_num

lemma d0_021 : D 0 ![0, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_021, v2_021, v3_021, v4_021]; norm_num

lemma d0_022 : D 0 ![0, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_022, v2_022, v3_022, v4_022]; norm_num

lemma d0_100 : D 0 ![1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_100, v2_100, v3_100, v4_100]; norm_num

lemma d0_101 : D 0 ![1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_101, v2_101, v3_101, v4_101]; norm_num

lemma d0_102 : D 0 ![1, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_102, v2_102, v3_102, v4_102]; norm_num

lemma d0_110 : D 0 ![1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_110, v2_110, v3_110, v4_110]; norm_num

lemma d0_111 : D 0 ![1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_111, v2_111, v3_111, v4_111]; norm_num

lemma d0_112 : D 0 ![1, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_112, v2_112, v3_112, v4_112]; norm_num

lemma d0_120 : D 0 ![1, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_120, v2_120, v3_120, v4_120]; norm_num

lemma d0_121 : D 0 ![1, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_121, v2_121, v3_121, v4_121]; norm_num

lemma d0_122 : D 0 ![1, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_122, v2_122, v3_122, v4_122]; norm_num

lemma d0_200 : D 0 ![2, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_200, v2_200, v3_200, v4_200]; norm_num

lemma d0_201 : D 0 ![2, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_201, v2_201, v3_201, v4_201]; norm_num

lemma d0_202 : D 0 ![2, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_202, v2_202, v3_202, v4_202]; norm_num

lemma d0_210 : D 0 ![2, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_210, v2_210, v3_210, v4_210]; norm_num

lemma d0_211 : D 0 ![2, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_211, v2_211, v3_211, v4_211]; norm_num

lemma d0_212 : D 0 ![2, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_212, v2_212, v3_212, v4_212]; norm_num

lemma d0_220 : D 0 ![2, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_220, v2_220, v3_220, v4_220]; norm_num

lemma d0_221 : D 0 ![2, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_221, v2_221, v3_221, v4_221]; norm_num

lemma d0_222 : D 0 ![2, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_222, v2_222, v3_222, v4_222]; norm_num

lemma eR (q : R) : q = ![q 0, q 1, q 2] := by ext j; fin_cases j <;> rfl

lemma D_zero (r : R) : D 0 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1, r 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  exacts [d0_000, d0_001, d0_002, d0_010, d0_011, d0_012, d0_020, d0_021, d0_022, d0_100, d0_101, d0_102, d0_110, d0_111, d0_112, d0_120, d0_121, d0_122, d0_200, d0_201, d0_202, d0_210, d0_211, d0_212, d0_220, d0_221, d0_222]

lemma D_all (m : ℕ) : ∀ r, D m r = 0 := by
  induction m with
  | zero => exact D_zero
  | succ m ih => intro r; rw [D_succ]; exact Finset.sum_eq_zero fun s _ => by split_ifs <;> simp [ih]

theorem N_rec (m : ℕ) : (N (m + 4) : ℤ) = (1 : ℤ) * (N (m + 3) : ℤ) + (8 : ℤ) * (N (m + 2) : ℤ) + (-8 : ℤ) * (N (m + 1) : ℤ) := by
  simp only [N_eq]
  push_cast
  have hf : ∀ r, (F (m + 4) r : ℤ) = (1 : ℤ) * (F (m + 3) r : ℤ) + (8 : ℤ) * (F (m + 2) r : ℤ) + (-8 : ℤ) * (F (m + 1) r : ℤ) := fun r => by
    have := D_all m r; unfold D at this; linarith
  simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma N0 : N 0 = 27 := by
  rw [N_eq, sumL]; simp only [v0_000, v0_001, v0_002, v0_010, v0_011, v0_012, v0_020, v0_021, v0_022, v0_100, v0_101, v0_102, v0_110, v0_111, v0_112, v0_120, v0_121, v0_122, v0_200, v0_201, v0_202, v0_210, v0_211, v0_212, v0_220, v0_221, v0_222]

lemma N1 : N 1 = 18 := by
  rw [N_eq, sumL]; simp only [v1_000, v1_001, v1_002, v1_010, v1_011, v1_012, v1_020, v1_021, v1_022, v1_100, v1_101, v1_102, v1_110, v1_111, v1_112, v1_120, v1_121, v1_122, v1_200, v1_201, v1_202, v1_210, v1_211, v1_212, v1_220, v1_221, v1_222]

lemma N2 : N 2 = 50 := by
  rw [N_eq, sumL]; simp only [v2_000, v2_001, v2_002, v2_010, v2_011, v2_012, v2_020, v2_021, v2_022, v2_100, v2_101, v2_102, v2_110, v2_111, v2_112, v2_120, v2_121, v2_122, v2_200, v2_201, v2_202, v2_210, v2_211, v2_212, v2_220, v2_221, v2_222]

lemma N3 : N 3 = 130 := by
  rw [N_eq, sumL]; simp only [v3_000, v3_001, v3_002, v3_010, v3_011, v3_012, v3_020, v3_021, v3_022, v3_100, v3_101, v3_102, v3_110, v3_111, v3_112, v3_120, v3_121, v3_122, v3_200, v3_201, v3_202, v3_210, v3_211, v3_212, v3_220, v3_221, v3_222]

lemma N4 : N 4 = 386 := by
  rw [N_eq, sumL]; simp only [v4_000, v4_001, v4_002, v4_010, v4_011, v4_012, v4_020, v4_021, v4_022, v4_100, v4_101, v4_102, v4_110, v4_111, v4_112, v4_120, v4_121, v4_122, v4_200, v4_201, v4_202, v4_210, v4_211, v4_212, v4_220, v4_221, v4_222]

lemma Ncf (j : ℕ) : ((N (2 * j + 1) : ℤ) = 2 * (8 ^ (j + 1) + 1) ∧ (N (2 * j + 2) : ℤ) = 2 * (3 * 8 ^ (j + 1) + 1)) ∧
    ((N (2 * j + 3) : ℤ) = 2 * (8 ^ (j + 2) + 1) ∧ (N (2 * j + 4) : ℤ) = 2 * (3 * 8 ^ (j + 2) + 1)) := by
  induction j with
  | zero =>
    simp only [mul_zero, zero_add, N1, N2, N3, N4]
    norm_num
  | succ j ih =>
    obtain ⟨⟨-, h2⟩, h3, h4⟩ := ih
    have h5 : (N (2 * j + 5) : ℤ) = 2 * (8 ^ (j + 3) + 1) := by
      have r := N_rec (2 * j + 1)
      rw [show 2 * j + 1 + 4 = 2 * j + 5 by omega, show 2 * j + 1 + 3 = 2 * j + 4 by omega,
        show 2 * j + 1 + 2 = 2 * j + 3 by omega, show 2 * j + 1 + 1 = 2 * j + 2 by omega] at r
      rw [r, h4, h3, h2]; ring
    have h6 : (N (2 * j + 6) : ℤ) = 2 * (3 * 8 ^ (j + 3) + 1) := by
      have r := N_rec (2 * j + 2)
      rw [show 2 * j + 2 + 4 = 2 * j + 6 by omega, show 2 * j + 2 + 3 = 2 * j + 5 by omega,
        show 2 * j + 2 + 2 = 2 * j + 4 by omega, show 2 * j + 2 + 1 = 2 * j + 3 by omega] at r
      rw [r, h5, h4, h3]; ring
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega]; exact h3
    · rw [show 2 * (j + 1) + 2 = 2 * j + 4 by omega]; exact h4
    · rw [show 2 * (j + 1) + 3 = 2 * j + 5 by omega, show j + 1 + 2 = j + 3 by omega]; exact h5
    · rw [show 2 * (j + 1) + 4 = 2 * j + 6 by omega, show j + 1 + 2 = j + 3 by omega]; exact h6

lemma half (n c : ℕ) (h : (N n : ℤ) = 2 * (c : ℤ)) : a n = c := by
  unfold a
  have : N n = 2 * c := by exact_mod_cast h
  rw [this, Nat.mul_div_cancel_left c (by norm_num)]

lemma aodd (j : ℕ) : (a (2 * j + 1) : ℤ) = 8 ^ (j + 1) + 1 := by
  have := half (2 * j + 1) (8 ^ (j + 1) + 1) (by rw [(Ncf j).1.1]; push_cast; ring)
  rw [this]; push_cast; ring

lemma aeven (j : ℕ) : (a (2 * j + 2) : ℤ) = 3 * 8 ^ (j + 1) + 1 := by
  have := half (2 * j + 2) (3 * 8 ^ (j + 1) + 1) (by rw [(Ncf j).1.2]; push_cast; ring)
  rw [this]; push_cast; ring

lemma arec (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = a (n - 1) + 8 * a (n - 2) - 8 * a (n - 3) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show 2 * (j + 2) = 2 * (j + 1) + 2 by ring, show 2 * (j + 1) + 2 - 1 = 2 * (j + 1) + 1 by omega,
      show 2 * (j + 1) + 2 - 2 = 2 * j + 2 by omega, show 2 * (j + 1) + 2 - 3 = 2 * j + 1 by omega,
      aeven, aodd, aeven, aodd]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show 2 * (j + 2) + 1 - 1 = 2 * (j + 1) + 2 by omega, show 2 * (j + 2) + 1 - 2 = 2 * (j + 1) + 1 by omega,
      show 2 * (j + 2) + 1 - 3 = 2 * j + 2 by omega, aodd, aeven, aodd, aeven]
    ring

open PowerSeries in
theorem full :
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = a (n - 1) + 8 * a (n - 2) - 8 * a (n - 3)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 1 ≤ n → Even n →
      (a n : ℝ) = 3 * (2 : ℝ) ^ ((3 * ((n : ℝ) - 1)) / 2 + 3 / 2) + 1) ∧
    (∀ n : ℕ, 1 ≤ n → Odd n → (a n : ℝ) = (2 : ℝ) ^ ((3 * ((n : ℝ) - 1)) / 2 + 3) + 1) := by
  have a1 : (a 1 : ℤ) = 9 := by have := aodd 0; norm_num at this; exact this
  have a2 : (a 2 : ℤ) = 25 := by have := aeven 0; norm_num at this; exact this
  have a3 : (a 3 : ℤ) = 65 := by have := aodd 1; norm_num at this; exact this
  refine ⟨arec, ?_, ?_, ?_⟩
  · unfold G
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    set b := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hb
    have hL : b * ((1 - X) * (1 - 8 * X ^ 2)) = b + C (-1 : ℚ) * (b * X ^ 1) + C (-8 : ℚ) * (b * X ^ 2) +
        C (8 : ℚ) * (b * X ^ 3) := by
      simp only [map_neg, map_ofNat, map_one]; ring
    have hR : (X * (9 + 16 * X - 32 * X ^ 2) : PowerSeries ℚ) =
        C (9 : ℚ) * X ^ 1 + C (16 : ℚ) * X ^ 2 + C (-32 : ℚ) * X ^ 3 := by
      simp only [map_neg, map_ofNat]; ring
    rw [hL, hR]
    ext c
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', hb, coeff_mk, coeff_C]
    have q1 : (a 1 : ℚ) = 9 := by exact_mod_cast a1
    have q2 : (a 2 : ℚ) = 25 := by exact_mod_cast a2
    have q3 : (a 3 : ℚ) = 65 := by exact_mod_cast a3
    rcases Nat.lt_or_ge c 4 with h | h
    · interval_cases c <;> simp [q1, q2, q3] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, c = m + 4 := ⟨c - 4, by omega⟩
      have hr := congrArg (Int.cast : ℤ → ℚ) (arec (m + 4) (by omega))
      push_cast at hr
      simp (disch := omega) only [if_pos, if_neg, show m + 4 - 1 = m + 3 by omega,
        show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      linarith
  · intro n hn he
    obtain ⟨k, rfl⟩ := he
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := congrArg (Int.cast : ℤ → ℝ) (aeven j)
    push_cast at h
    rw [show j + 1 + (j + 1) = 2 * j + 2 by ring, h,
      show (3 * (((2 * j + 2 : ℕ) : ℝ) - 1)) / 2 + 3 / 2 = ((3 * (j + 1) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul]
    norm_num
  · intro n hn ho
    obtain ⟨k, rfl⟩ := ho
    have h := congrArg (Int.cast : ℤ → ℝ) (aodd k)
    push_cast at h
    rw [h, show (3 * (((2 * k + 1 : ℕ) : ℝ) - 1)) / 2 + 3 = ((3 * (k + 1) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul]
    norm_num

end OMA.P_oeis_a209530

theorem OMA.solution : type_of% @OMA.S_oeis_a209530.main := OMA.P_oeis_a209530.full
