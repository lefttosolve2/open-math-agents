import OMAStatements.S_mo_403010
import Mathlib

-- Credit: @treybeathard-jpg

namespace RelativeComplexity403010

open OMA.S_mo_403010
open Encodable

private abbrev Input := List Bool × Option ℕ
private abbrev Code := Nat.Partrec.Code

private def interpreter : Machine :=
  fun x => (Denumerable.ofNat Code (x.1.takeWhile id).length).eval
    (encode ((x.1.dropWhile id).tail, x.2))

private theorem interpreter_partrec : Partrec interpreter := by
  apply Nat.Partrec.Code.eval_part.comp
  · exact ((Primrec.ofNat Code).comp (Primrec.list_length.comp
      ((Primrec.list_takeWhile Primrec.id).comp Primrec.fst))).to_comp
  · exact (Primrec.encode.comp
      ((Primrec.list_tail.comp ((Primrec.list_dropWhile Primrec.id).comp
        (Primrec.fst : Primrec (Prod.fst : Input → List Bool)))).pair Primrec.snd)).to_comp

private theorem unary_header (k : ℕ) (p : List Bool) :
    ((List.replicate k true ++ false :: p).takeWhile id).length = k ∧
      ((List.replicate k true ++ false :: p).dropWhile id).tail = p := by
  induction k with
  | zero => simp
  | succ k _ => simp [List.replicate_succ]

private theorem interpreter_universal : Universal interpreter := by
  refine ⟨interpreter_partrec, ?_⟩
  intro V hV
  have h : Nat.Partrec (fun n => (Part.ofOption (decode (α := Input) n)).bind V) := by
    simpa [Partrec, Part.map_id'] using hV
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp h
  refine ⟨List.replicate (encode c) true ++ [false], ?_⟩
  intro p a
  have hheader :
      ((List.replicate (encode c) true ++ [false]) ++ p) =
        List.replicate (encode c) true ++ false :: p := by simp
  unfold interpreter
  simp only [hheader, (unary_header (encode c) p).1, (unary_header (encode c) p).2,
    Denumerable.ofNat_encode, hc, encodek, Part.coe_some]
  exact Part.bind_some (p, a) V

private def withShortPrograms (V : Machine) : Machine :=
  fun x =>
    if x = ([], some 0) then Part.some 1 else
    if x = ([], some 1) then Part.some 0 else
    if x.1 = [false] then Part.some 1 else
    if x.1 = [true, false] then Part.some 0 else
    if x.1.take 2 = [true, true] then V (x.1.drop 2, x.2) else
    Part.none

private theorem partrec_if_eq {α β : Type} [Primcodable α] [Primcodable β]
    [DecidableEq β] {f : α → β} (hf : Primrec f) (b : β)
    {u v : α →. ℕ} (hu : Partrec u) (hv : Partrec v) :
    Partrec (fun x => if f x = b then u x else v x) := by
  have hc : Computable (fun x => decide (f x = b)) :=
    (Primrec.eq.decide.comp hf (Primrec.const b)).to_comp
  apply (Partrec.cond hc hu hv).of_eq
  intro x
  by_cases h : f x = b <;> simp [h]

private theorem short_partrec {V : Machine} (hV : Partrec V) :
    Partrec (withShortPrograms V) := by
  have ht : Primrec (fun x : Input => x.1.take 2) :=
    Primrec.list_take.comp (Primrec.const 2) Primrec.fst
  have hd : Primrec (fun x : Input => (x.1.drop 2, x.2)) :=
    (Primrec.list_drop.comp (Primrec.const 2) Primrec.fst).pair Primrec.snd
  have h0 : Partrec (fun _ : Input => Part.some 0) := Partrec.const' _
  have h1 : Partrec (fun _ : Input => Part.some 1) := Partrec.const' _
  exact partrec_if_eq Primrec.id ([], some 0) h1
    (partrec_if_eq Primrec.id ([], some 1) h0
      (partrec_if_eq Primrec.fst [false] h1
        (partrec_if_eq Primrec.fst [true, false] h0
          (partrec_if_eq ht [true, true] (hV.comp hd.to_comp) Partrec.none))))

private theorem short_universal {V : Machine} (hV : Universal V) :
    Universal (withShortPrograms V) := by
  refine ⟨short_partrec hV.1, ?_⟩
  intro W hW
  obtain ⟨head, hhead⟩ := hV.2 W hW
  refine ⟨true :: true :: head, ?_⟩
  intro p a
  simpa [withShortPrograms] using hhead p a

private theorem complexity_eq_of_shortest {U : Machine} {a : Option ℕ} {n : ℕ}
    (p : List Bool) (hp : n ∈ U (p, a))
    (hmin : ∀ q : List Bool, n ∈ U (q, a) → p.length ≤ q.length) :
    complexity U a n = p.length := by
  unfold complexity
  have hm : p.length ∈ {k : ℕ | ∃ q : List Bool, q.length = k ∧ n ∈ U (q, a)} :=
    ⟨p, rfl, hp⟩
  refine le_antisymm (Nat.sInf_le hm) ?_
  obtain ⟨q, hq, hn⟩ := Nat.sInf_mem ⟨p.length, hm⟩
  rw [← hq]
  exact hmin q hn

private theorem unconditional_zero (V : Machine) :
    complexity (withShortPrograms V) none 0 = 2 := by
  simpa using complexity_eq_of_shortest [true, false] (by simp [withShortPrograms])
    (fun q hq => by
      cases q with
      | nil => simp [withShortPrograms] at hq
      | cons b r =>
        cases r with
        | nil => cases b <;> simp [withShortPrograms] at hq
        | cons c t => simp)

private theorem unconditional_one (V : Machine) :
    complexity (withShortPrograms V) none 1 = 1 := by
  simpa using complexity_eq_of_shortest [false] (by simp [withShortPrograms])
    (fun q hq => by
      cases q with
      | nil => simp [withShortPrograms] at hq
      | cons b r => simp)

private theorem conditional_one (V : Machine) :
    complexity (withShortPrograms V) (some 0) 1 = 0 :=
  complexity_eq_of_shortest [] (by simp [withShortPrograms]) (fun _ _ => Nat.zero_le _)

private theorem conditional_zero (V : Machine) :
    complexity (withShortPrograms V) (some 1) 0 = 0 :=
  complexity_eq_of_shortest [] (by simp [withShortPrograms]) (fun _ _ => Nat.zero_le _)

end RelativeComplexity403010

open OMA.S_mo_403010 RelativeComplexity403010

theorem OMA.solution : type_of% @OMA.S_mo_403010.main := by
  refine ⟨withShortPrograms interpreter, short_universal interpreter_universal, ?_⟩
  intro ε hε
  refine ⟨0, 1, ?_, ?_⟩
  · norm_num [score, unconditional_one, conditional_zero]
  · simpa [score, unconditional_zero, unconditional_one, conditional_one, conditional_zero] using hε

