import OMAStatements.S_mo_97152

-- Problem: An algorithm for checking if a nonlinear function f is always positive
-- Upstream: formal-conjectures statements/mo-97152.lean:0 (declaration OMA.S_mo_97152.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable Denumerable

namespace OMA.P97152

def stepIdx (c : Code) (k : ℕ) : ℕ :=
  (List.range (k + 1)).findIdx (fun t => (evaln t c 0).isSome)

def outVal (c : Code) (k : ℕ) : ℕ :=
  Nat.pair (bif (evaln k c 0).isSome then encode (1 : ℤ) else encode (0 : ℤ)) (stepIdx c k)

def F (n : ℕ) : ℕ := outVal (ofNat Code n.unpair.1) n.unpair.2.unpair.2

theorem F_prim : Primrec F := by
  have h1 : Primrec (fun p : Code × ℕ => (evaln p.2 p.1 0).isSome) :=
    Primrec.option_isSome.comp
      (primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))
  have h2 : Primrec (fun p : Code × ℕ => stepIdx p.1 p.2) := by
    unfold stepIdx
    exact Primrec.list_findIdx (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
      (Primrec.option_isSome.comp (primrec_evaln.comp
        ((Primrec.snd.pair (Primrec.fst.comp Primrec.fst)).pair (Primrec.const 0))))
  have h3 : Primrec (fun p : Code × ℕ => outVal p.1 p.2) := by
    unfold outVal
    exact Primrec₂.natPair.comp (Primrec.cond h1 (Primrec.const _) (Primrec.const _)) h2
  have h4 : Primrec (fun n : ℕ => (ofNat Code n.unpair.1, n.unpair.2.unpair.2)) :=
    ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)).pair
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  exact h3.comp h4

theorem exists_g : ∃ g : Code, ∀ n, eval g n = Part.some (F n) := by
  obtain ⟨g, hg⟩ := exists_code.1 (Partrec.nat_iff.1 F_prim.to_comp)
  exact ⟨g, fun n => by rw [hg]; rfl⟩

theorem isSome_mono {c : Code} {a b : ℕ} (hab : a ≤ b) (h : (evaln a c 0).isSome) :
    (evaln b c 0).isSome := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  exact Option.isSome_iff_exists.2 ⟨x, evaln_mono hab hx⟩

theorem halts_iff (c : Code) : (eval c 0).Dom ↔ ∃ t, (evaln t c 0).isSome := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := evaln_complete.1 hx
    exact ⟨k, Option.isSome_iff_exists.2 ⟨x, hk⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ht
    exact ⟨x, evaln_sound hx⟩

open Classical in
noncomputable def fval (c : Code) : ℝ :=
  if h : ∃ t, (evaln t c 0).isSome then 1 / ((Nat.find h : ℝ) + 1) else 0

open Classical in
theorem stepIdx_eq (c : Code) (k : ℕ) (h : ∃ t, (evaln t c 0).isSome) (hk : Nat.find h ≤ k) :
    stepIdx c k = Nat.find h := by
  unfold stepIdx
  rw [List.findIdx_eq (by rw [List.length_range]; omega)]
  simp only [List.getElem_range]
  refine ⟨Nat.find_spec h, fun j hj => ?_⟩
  have := Nat.find_min h hj
  simpa using this

theorem represents (g : Code) (hg : ∀ n, eval g n = Part.some (F n)) (c : Code) :
    OMA.S_mo_97152.Represents (curry g (encode c)) (fun _ => fval c) := by
  intro x k _
  refine ⟨outVal c k, ?_, ?_⟩
  · rw [eval_curry, hg]
    simp [F]
  · unfold outVal OMA.S_mo_97152.rationalValue
    simp only [Nat.unpair_pair]
    cases hs : (evaln k c 0).isSome
    · simp only [cond_false, ofNat_encode, Int.cast_zero, zero_div, zero_sub, abs_neg]
      unfold fval
      split_ifs with h
      · have hlt : k < Nat.find h := by
          by_contra hcon
          push Not at hcon
          have := isSome_mono hcon (Nat.find_spec h)
          simp_all
        rw [abs_of_pos (by positivity)]
        gcongr
      · simp; positivity
    · have h : ∃ t, (evaln t c 0).isSome := ⟨k, hs⟩
      have hk : Nat.find h ≤ k := Nat.find_min' h hs
      rw [stepIdx_eq c k h hk]
      simp only [cond_true, ofNat_encode, Int.cast_one]
      simp [fval, h]
      positivity

end OMA.P97152

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_97152.main := by
  rintro ⟨T, hT⟩
  obtain ⟨g, hg⟩ := OMA.P97152.exists_g
  have key : ∀ c : Code,
      (if (eval c 0).Dom then 1 else 0) ∈ T.eval (encode (curry g (encode c))) := by
    intro c
    have hc := hT (curry g (encode c)) (fun _ => OMA.P97152.fval c) continuousOn_const
      (OMA.P97152.represents g hg c)
    by_cases hd : (eval c 0).Dom
    · have h' := (OMA.P97152.halts_iff c).1 hd
      have hpos : 0 < OMA.P97152.fval c := by
        unfold OMA.P97152.fval; rw [dif_pos h']; positivity
      rw [if_pos hd]
      rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd (fun x _ => hpos) h2
    · have h' : ¬ ∃ t, (evaln t c 0).isSome := fun h => hd ((OMA.P97152.halts_iff c).2 h)
      have hz : OMA.P97152.fval c = 0 := by
        unfold OMA.P97152.fval; rw [dif_neg h']
      rw [if_neg hd]
      rcases hc with ⟨_, h1⟩ | ⟨h0, _⟩
      · exfalso
        have := h1 0 ⟨le_refl _, zero_le_one⟩
        simp [hz] at this
      · exact h0
  have hcomp : Computable (fun c : Code => if (eval c 0).Dom then 1 else 0) :=
    Partrec.of_eq_tot (eval_part.comp (Computable.const T) (Computable.encode.comp
      (primrec₂_curry.to_comp.comp (Computable.const g) Computable.encode))) key
  apply ComputablePred.halting_problem 0
  refine ⟨Classical.decPred _, ?_⟩
  refine (Primrec.beq.to_comp.comp hcomp (Computable.const 1)).of_eq fun c => ?_
  by_cases hd : (eval c 0).Dom <;> simp [hd]
