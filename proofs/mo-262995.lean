import OMAStatements.S_mo_262995

open Nat.Partrec Nat.Partrec.Code Encodable Denumerable

namespace OMA.S_mo_262995

private def signal (c : Code) (i : ℕ) : ℤ :=
  if i = 0 then 1 else if (evaln i c 0).isSome then 2 else 0

private theorem signalProgram :
    ∃ q : Code, ∀ c i, eval (curry q (encode c)) (encode i) =
      Part.some (encode (signal c i)) := by
  let F : ℕ → ℕ := fun p => encode (signal (ofNat Code p.unpair.1) p.unpair.2)
  have hp : Primrec fun p : ℕ => (evaln p.unpair.2 (ofNat Code p.unpair.1) 0).isSome :=
    Primrec.option_isSome.comp (primrec_evaln.comp
      (((Primrec.snd.comp Primrec.unpair).pair
        ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair))).pair (Primrec.const 0)))
  have hzero : Primrec fun p : ℕ => p.unpair.2 == 0 :=
    (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0)).decide
  have hF : Primrec F := (hzero.cond (Primrec.const (encode (1 : ℤ)))
    (hp.cond (Primrec.const (encode (2 : ℤ))) (Primrec.const (encode (0 : ℤ))))).of_eq
      (fun p => by
        by_cases h : p.unpair.2 = 0
        · simp [F, signal, Bool.cond_eq_ite, h]
        · cases he : (evaln p.unpair.2 (ofNat Code p.unpair.1) 0).isSome <;>
            simp [F, signal, Bool.cond_eq_ite, h, he])
  obtain ⟨q, hq⟩ := exists_code.mp (Partrec.nat_iff.mp hF.to_comp.partrec)
  refine ⟨q, fun c i => ?_⟩
  rw [eval_curry, hq]
  simp [F]

private theorem norm_shift (v : Vector) (s : ℕ) :
    HasNorm (shift 1 v) s ↔ HasNorm v s := by
  have hzero : shift 1 v 0 = 0 := by norm_num [shift]
  have hsucc (i : ℕ) : shift 1 v (i + 1) = v i := by simp [shift]
  have hsum (n : ℕ) : (∑ i ∈ Finset.range (n + 1), (shift 1 v i).natAbs) =
      ∑ i ∈ Finset.range n, (v i).natAbs := by
    rw [Finset.sum_range_succ']
    simp [hzero, hsucc]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => (hsum n).symm.trans (hN _ (by omega))⟩
  · rintro ⟨N, hN⟩
    refine ⟨N + 1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n => exact (hsum n).trans (hN _ (by omega))

private theorem right_norm (v : Vector) (s k : ℕ) :
    HasNorm (trajectory (fun _ => 0) 1 (fun _ => 0) v k).2 s ↔ HasNorm v s := by
  induction k with
  | zero => rfl
  | succ k ih => exact (norm_shift _ _).trans ih

private theorem first_norm (v : Vector) (s k : ℕ) :
    HasNorm (trajectory (fun _ => 0) 1 (fun _ => 0) v (k + 1)).1 s ↔ HasNorm v s := by
  have h : (trajectory (fun _ => 0) 1 (fun _ => 0) v (k + 1)).1 =
      shift 1 (trajectory (fun _ => 0) 1 (fun _ => 0) v k).2 := by
    funext i
    simp [trajectory]
  rw [h, norm_shift, right_norm]

private theorem no_zero_norm {s : ℕ} (hs : 0 < s) : ¬ HasNorm (fun _ => 0) s := by
  rintro ⟨N, h⟩
  have := h N le_rfl
  simp at this
  omega

private theorem signal_norm (c : Code) :
    (¬ (eval c 0).Dom → HasNorm (signal c) 1) ∧
      ((eval c 0).Dom → ∀ s, ¬ HasNorm (signal c) s) := by
  constructor
  · intro hn
    refine ⟨1, fun n hn' => ?_⟩
    rw [Finset.sum_eq_single 0]
    · simp [signal]
    · intro i _ hi
      have hz : evaln i c 0 = Option.none := by
        cases h : evaln i c 0 with
        | none => rfl
        | some x =>
          exact (hn (evaln_sound (show x ∈ evaln i c 0 by simp [h])).1).elim
      simp [signal, hi, hz]
    · simp [Finset.mem_range, show 0 < n by omega]
  · intro hc s hs
    obtain ⟨b, hb⟩ := (evaln_complete.mp (Part.get_mem hc))
    obtain ⟨N, hN⟩ := hs
    let j := max 1 (max b N)
    have hjb : b ≤ j := le_trans (le_max_left _ _) (le_max_right _ _)
    have hjN : N ≤ j := le_trans (le_max_right _ _) (le_max_right _ _)
    have hj0 : j ≠ 0 := by have := le_max_left 1 (max b N); omega
    have hsome : (evaln j c 0).isSome := by
      have hm := evaln_mono hjb hb
      cases h : evaln j c 0 <;> simp_all
    have hj : (signal c j).natAbs = 2 := by simp [signal, hj0, hsome]
    have he := hN (j+1) (by omega)
    rw [Finset.sum_range_succ, hN j hjN, hj] at he
    omega

private theorem no_decider (test : ℕ → (ℕ → Vector × Vector) → Prop)
    (ht : ∀ c, test 2 (trajectory (fun _ => 0) 1 (fun _ => 0) (signal c)) ↔
      ¬ (eval c 0).Dom) : ¬ Decides test := by
  rintro ⟨P, hP, hcorrect⟩
  obtain ⟨q, hq⟩ := signalProgram
  let z := Code.const (encode (0 : ℤ))
  let input : Code → Input := fun c => (z, 1, z, curry q (encode c), 2)
  have hinput : Computable input :=
    (Computable.const z).pair ((Computable.const (1 : ℤ)).pair
      ((Computable.const z).pair (((primrec₂_curry.comp (Primrec.const q)
        Primrec.encode).to_comp).pair (Computable.const 2))))
  have hz {α : Type} [Encodable α] : Encodes z (fun _ : α => 0) := by
    intro i
    simp [z]
  have hvalid (c : Code) : Valid (input c) (fun _ => 0) (fun _ => 0) (signal c) := by
    refine ⟨hz, hz, hq c, by change Nat.Prime 2; decide, ⟨0, 0, by simp⟩, ?_⟩
    intro k i
    simp
  have hex (c : Code) := hcorrect (input c) (fun _ => 0) (fun _ => 0) (signal c) (hvalid c)
  let f (c : Code) : Bool := (hex c).choose
  have hf : Computable f :=
    (hP.comp hinput).of_eq_tot fun c => (hex c).choose_spec.1
  have hn : ComputablePred (fun c : Code => ¬ (eval c 0).Dom) := by
    refine ComputablePred.computable_iff.mpr ⟨f, hf, ?_⟩
    funext c
    exact propext ((ht c).symm.trans (hex c).choose_spec.2.symm)
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_iff.mpr (by
      obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp hn.not
      exact ⟨f, hf, by simpa only [not_not] using he⟩))

end OMA.S_mo_262995

open OMA.S_mo_262995

theorem OMA.solution : type_of% @OMA.S_mo_262995.main := by
  constructor
  · apply no_decider
    intro c
    constructor
    · rintro ⟨k,t,h⟩ hc
      cases k with
      | zero => exact no_zero_norm (pow_pos (by decide : 0 < (2 : ℕ)) _) h
      | succ k => exact (signal_norm c).2 hc _ ((first_norm _ _ _).mp h)
    · intro hc
      exact ⟨1, 0, (first_norm _ _ 0).mpr ((signal_norm c).1 hc)⟩
  · apply no_decider
    intro c
    constructor
    · rintro ⟨k,h⟩ hc
      cases k with
      | zero => exact no_zero_norm (by decide) h
      | succ k => exact (signal_norm c).2 hc _ ((first_norm _ _ _).mp h)
    · intro hc
      exact ⟨1, (first_norm _ _ 0).mpr ((signal_norm c).1 hc)⟩
