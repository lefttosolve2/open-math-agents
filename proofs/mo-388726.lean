import OMAStatements.S_mo_388726
import Mathlib

open Nat.Partrec Nat.Partrec.Code

namespace OMA.P388726

/-- At input n, return one exactly when n steps suffice to witness halting at zero. -/
private def probe (cn : Code × ℕ) : ℕ :=
  bif (evaln cn.2 cn.1 0).isSome then 1 else 0

private theorem computable_probe : Computable probe := by
  unfold probe
  apply Computable.cond
  · exact Primrec.option_isSome.to_comp.comp
      (primrec_evaln.to_comp.comp ((Computable.snd.pair Computable.fst).pair
        (Computable.const 0)))
  · exact Computable.const 1
  · exact Computable.const 0

end OMA.P388726

open OMA.P388726 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388726.main) := by
  rintro ⟨test, htest, hcorrect⟩
  let bounded : ℕ → ℕ := fun n => probe (Denumerable.ofNat Code n.unpair.1, n.unpair.2)
  have hbounded : Computable bounded :=
    computable_probe.comp (((Primrec.ofNat Code).to_comp.comp
      (Computable.fst.comp Primrec.unpair.to_comp)).pair (Computable.snd.comp Primrec.unpair.to_comp))
  obtain ⟨program, hprogram⟩ := exists_code.mp (Partrec.nat_iff.mp hbounded.partrec)
  let pairOf : Code → Code × Code :=
    fun c => (curry program (Encodable.encode c), Code.const 0)
  have hpairOf : Computable pairOf :=
    (primrec₂_curry.to_comp.comp (Computable.const program) Computable.encode).pair
      (Computable.const _)
  have heval (c : Code) (n : ℕ) : eval (pairOf c).1 n = Part.some (probe (c, n)) := by
    simp [pairOf, hprogram, bounded, PFun.coe_val]
  have hzero (c : Code) (n : ℕ) : eval (pairOf c).2 n = Part.some 0 := eval_const 0 n
  have heq (c : Code) : eval (pairOf c).1 = eval (pairOf c).2 ↔ ¬ (eval c 0).Dom := by
    constructor
    · intro h hd
      obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hd
      obtain ⟨n, hn⟩ := evaln_complete.mp hx
      have hsome : (evaln n c 0).isSome = true := by
        simpa [Option.mem_def] using congrArg Option.isSome hn
      have hval := congrFun h n
      rw [heval, hzero] at hval
      simp [probe, hsome] at hval
    · intro h
      funext n
      rw [heval, hzero]
      cases he : evaln n c 0 with
      | none => simp [probe, he]
      | some x => exact (h (Part.dom_iff_mem.mpr ⟨x, evaln_sound he⟩)).elim
  have hdec (c : Code) := hcorrect (pairOf c).1 (pairOf c).2
    (fun n => by simp [heval, Part.some_dom])
    (fun n => by simp [hzero, Part.some_dom])
  let answer : Code → Bool := fun c => (test (pairOf c)).get (hdec c).1
  have hanswer : Computable answer :=
    (htest.comp hpairOf).of_eq_tot (fun c => Part.get_mem (hdec c).1)
  apply ComputablePred.halting_problem 0
  classical
  refine ⟨inferInstance, (Primrec.not.to_comp.comp hanswer).of_eq ?_⟩
  intro c
  have htrue : answer c = true ↔ ¬ (eval c 0).Dom :=
    (Part.get_eq_iff_mem (hdec c).1).trans ((hdec c).2.trans (heq c))
  by_cases h : (eval c 0).Dom
  · have : answer c = false := Bool.eq_false_iff.mpr (fun ht => htrue.mp ht h)
    simp [h, this]
  · simp [h, htrue.mpr h]
