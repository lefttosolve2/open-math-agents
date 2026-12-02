import OMAStatements.S_mo_513029
import Mathlib

open Quandles Nat.Partrec Nat.Partrec.Code

namespace OMA

abbrev QT : Type := ℕ ⊕ (ℕ × ℕ × Bool)

def hb (e t : ℕ) : Bool := (evaln t (Denumerable.ofNat Code e) 0).isSome

def fl (e : ℕ) (p : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  if p.1 = e ∧ hb e p.2.1 = true then (p.1, p.2.1, !p.2.2) else p

def qa : QT → QT → QT
  | Sum.inl _, Sum.inl e' => Sum.inl e'
  | Sum.inl e, Sum.inr p => Sum.inr (fl e p)
  | Sum.inr _, b => b

theorem fl_fl (e : ℕ) (p : ℕ × ℕ × Bool) : fl e (fl e p) = p := by
  obtain ⟨a, t, b⟩ := p
  by_cases h : a = e ∧ hb e t = true
  · simp [fl, h]
  · simp [fl, h]

theorem fl_mk (e a t : ℕ) (b : Bool) :
    fl e (a, t, b) = (a, t, if a = e ∧ hb e t = true then !b else b) := by
  unfold fl; split_ifs <;> rfl

theorem fl_comm (e e' : ℕ) (p : ℕ × ℕ × Bool) : fl e (fl e' p) = fl e' (fl e p) := by
  obtain ⟨a, t, b⟩ := p
  simp only [fl_mk]
  split_ifs <;> simp

theorem qa_qa (x y : QT) : qa x (qa x y) = y := by
  rcases x with e | x <;> rcases y with e' | y <;> simp [qa, fl_fl]

theorem qa_sd (x y z : QT) : qa x (qa y z) = qa (qa x y) (qa x z) := by
  rcases x with e | x <;> rcases y with e' | y <;> rcases z with e'' | z <;> simp [qa, fl_comm]

instance QQ : Quandle QT where
  act := qa
  self_distrib := fun {x y z} => qa_sd x y z
  invAct := qa
  left_inv := fun x y => qa_qa x y
  right_inv := fun x y => qa_qa x y
  fix := fun {x} => by rcases x with e | x <;> rfl

theorem hb_prim : Primrec₂ hb := by
  have : Primrec (fun s : ℕ × ℕ => (evaln s.2 (Denumerable.ofNat Code s.1) 0).isSome) :=
    Primrec.option_isSome.comp (primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.const 0)))
  exact this

theorem fl_prim : Primrec₂ fl := by
  have hc : PrimrecPred (fun s : ℕ × (ℕ × ℕ × Bool) => s.2.1 = s.1 ∧ hb s.1 s.2.2.1 = true) :=
    PrimrecPred.and (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.eq.comp (hb_prim.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const true))
  have := Primrec.ite hc
    (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.not.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    Primrec.snd
  exact this

theorem qa_prim : Primrec₂ qa := by
  have h1 : Primrec₂ (fun (r : QT × QT) (e : ℕ) =>
      (Sum.casesOn r.2 (fun e' => Sum.inl e') (fun p => Sum.inr (fl e p)) : QT)) := by
    have := Primrec.sumCasesOn (f := fun s : (QT × QT) × ℕ => s.1.2)
      (g := fun _ e' => (Sum.inl e' : QT)) (h := fun s p => (Sum.inr (fl s.2 p) : QT))
      (Primrec.snd.comp Primrec.fst) (Primrec.sumInl.comp Primrec.snd).to₂
      ((Primrec.sumInr.comp (fl_prim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)
    exact this
  have := Primrec.sumCasesOn (f := fun r : QT × QT => r.1)
    (g := fun r e => (Sum.casesOn r.2 (fun e' => Sum.inl e') (fun p => Sum.inr (fl e p)) : QT))
    (h := fun r _ => r.2) Primrec.fst h1 (Primrec.snd.comp Primrec.fst).to₂
  refine this.of_eq ?_
  rintro ⟨a | a, b | b⟩ <;> rfl

open OMA.S_mo_513029 in
theorem key (c : Code) :
    wordValue [((Sum.inl (Encodable.encode c) : QT), true)] = 1 ↔ ¬ (eval c 0).Dom := by
  unfold wordValue
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, letter,
    if_true]
  rw [Subtype.ext_iff]
  simp only [leftMul, OneMemClass.coe_one]
  rw [Equiv.ext_iff]
  simp only [Rack.act'_apply, Equiv.Perm.one_apply]
  constructor
  · intro h hdom
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hdom
    obtain ⟨k, hk⟩ := evaln_complete.1 hx
    rw [Option.mem_def] at hk
    have h1 := h (Sum.inr (Encodable.encode c, k, false))
    change Sum.inr (fl (Encodable.encode c) (Encodable.encode c, k, false)) = _ at h1
    have h2 : hb (Encodable.encode c) k = true := by
      simp [hb, Denumerable.ofNat_encode, hk]
    rw [fl_mk] at h1
    simp [h2] at h1
  · intro h x
    rcases x with e' | ⟨a, t, b⟩
    · rfl
    · change Sum.inr (fl (Encodable.encode c) (a, t, b)) = _
      have h2 : hb (Encodable.encode c) t = false := by
        simp only [hb, Denumerable.ofNat_encode]
        cases hk : evaln t c 0 with
        | none => rfl
        | some v => exact absurd (Part.dom_iff_mem.2 ⟨v, evaln_complete.2 ⟨t, hk⟩⟩) h
      rw [fl_mk]
      simp [h2]

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_513029.main := by
  refine ⟨QT, QQ, inferInstance, ?_, ?_⟩
  · exact ⟨qa_prim.to_comp, qa_prim.to_comp⟩
  · intro h
    obtain ⟨D, hD⟩ := h
    have hF : Computable (fun c : Code => [((Sum.inl (Encodable.encode c) : QT), true)]) :=
      (Primrec.list_cons.comp (Primrec.pair (Primrec.sumInl.comp Primrec.encode)
        (Primrec.const true)) (Primrec.const [])).to_comp
    have h2 : ComputablePred (fun c : Code =>
        OMA.S_mo_513029.wordValue [((Sum.inl (Encodable.encode c) : QT), true)] = 1) :=
      ⟨fun c => D _, hD.comp hF⟩
    have h3 := (h2.of_eq key).not
    exact ComputablePred.halting_problem 0 (h3.of_eq (fun c => not_not))
