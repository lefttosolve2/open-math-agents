import OMAStatements.S_mo_414239
import Mathlib

open OMA.S_mo_414239

namespace OMA.P_mo_414239

lemma mul_assoc (A B C : Mat2) : matMul (matMul A B) C = matMul A (matMul B C) := by
  unfold matMul
  congr 1 <;> ring

lemma id_mul (A : Mat2) : matMul matId A = A := by
  cases A <;> simp [matMul, matId]

lemma trace_eq (P M N : Mat2) (hp : IsSL2 P) (h : matMul P M = matMul N P) :
    matTrace M = matTrace N := by
  have h1 := congrArg Mat2.a h
  have h2 := congrArg Mat2.b h
  have h3 := congrArg Mat2.c h
  have h4 := congrArg Mat2.d h
  simp only [matMul] at h1 h2 h3 h4
  unfold IsSL2 matDet at hp
  unfold matTrace
  linear_combination P.d * h1 - P.c * h2 - P.b * h3 + P.a * h4 - (M.a + M.d - N.a - N.d) * hp

lemma evalAppend (u v : SL2Word) : evalWord (u ++ v) = matMul (evalWord u) (evalWord v) := by
  induction u with
  | nil => simpa [evalWord] using (id_mul (evalWord v)).symm
  | cons g gs ih => simp only [List.cons_append, evalWord, ih, mul_assoc]

lemma abelAppend (u v : SL2Word) : abelWord (u ++ v) = abelWord u + abelWord v := by
  induction u with
  | nil => simp [abelWord]
  | cons g gs ih => simp only [List.cons_append, abelWord, ih]; omega

lemma evalRel {u v : SL2Word} (h : SL2Rel u v) : evalWord u = evalWord v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ => simp only [evalAppend, ih₁, ih₂]
  | cancel_S | cancel_SInv | cancel_T | cancel_TInv | rel_S4 | rel_S2_ST3 => decide

lemma abelRel {u v : SL2Word} (h : SL2Rel u v) : abelWord u % 12 = abelWord v % 12 := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ => simp only [abelAppend]; omega
  | cancel_S | cancel_SInv | cancel_T | cancel_TInv | rel_S4 | rel_S2_ST3 => decide

lemma abelInv (u : SL2Word) : (abelWord u + abelWord (invWord u)) % 12 = 0 := by
  induction u with
  | nil => decide
  | cons g gs ih =>
    simp only [abelWord, invWord, abelAppend]
    cases g <;> simp [abelGen, invGen, abelWord] <;> omega

lemma evalT (n : Nat) : evalWord (List.replicate n SL2Gen.T) = ⟨1, (n : Int), 0, 1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, evalWord, evalGen, matT, matMul, ih, add_comm]

lemma abelT (n : Nat) : abelWord (List.replicate n SL2Gen.T) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, abelWord, abelGen, ih, add_comm]

lemma fiberWord (F : KodairaFiber) :
    evalWord (kodairaWord F) = kodairaMonodromy F ∧
    (kodairaEuler F : Int) % 12 = abelWord (kodairaWord F) % 12 := by
  cases F with
  | iso f => cases f <;> decide
  | In n => simp [kodairaWord, kodairaMonodromy, kodairaEuler, evalT, abelT]
  | InStar n =>
    constructor
    · simp [kodairaWord, kodairaMonodromy, evalAppend, evalT, evalWord, evalGen, matS, matId, matMul]
    · simp only [kodairaWord, kodairaEuler, abelAppend, abelT, abelWord, abelGen]
      omega

lemma sumWord (fs : List KodairaFiber) :
    (listNatSum (fs.map kodairaEuler) : Int) % 12 = abelWord (fs.flatMap kodairaWord) % 12 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have h := (fiberWord f).2
    simp only [List.map_cons, listNatSum, Nat.cast_add, List.flatMap_cons, abelAppend]
    omega

end OMA.P_mo_414239

open OMA.P_mo_414239

theorem OMA.solution : type_of% @OMA.S_mo_414239.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, trace_eq, ?_⟩
    · intro F
      cases F with
      | iso f => cases f <;> unfold IsSL2 <;> decide
      | In n => simp [IsSL2, matDet, kodairaMonodromy]
      | InStar n => simp [IsSL2, matDet, kodairaMonodromy]
    · intro f
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases f <;> decide
      · intro k hk hk'
        cases f <;> simp only [isoOrder] at hk' <;> interval_cases k <;> decide
      · cases f <;> decide
      · rintro ⟨P, hp, h⟩
        have ht := trace_eq P _ _ hp h
        cases f <;> simp [matTrace, kodairaMonodromy, matId] at ht
  · intro f
    refine ⟨?_, ?_, ?_⟩
    · cases f <;> decide
    · cases f <;> decide
    · intro g h
      cases f <;> cases g <;> first | rfl | exact False.elim ((by decide : _ ≠ _) h)
  · refine ⟨?_, ?_, ?_, fiberWord, ?_⟩
    · intro u v h; exact evalRel h
    · intro u v h; exact abelRel h
    · intro u w
      have h := abelInv u
      simp only [abelAppend]
      omega
    · intro fs h
      have hm := abelRel h
      have hs := sumWord fs
      simp only [abelWord] at hm
      omega
  · refine ⟨?_, ?_, ?_⟩
    · decide
    · decide
    · intro f; cases f <;> decide
