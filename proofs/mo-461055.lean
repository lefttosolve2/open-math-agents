import OMAStatements.S_mo_461055
import Mathlib

-- Problem: mo-461055
-- Upstream: https://mathoverflow.net/questions/461055
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_461055
open OMA.S_mo_461055
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable

def cnum (c : Code) : ℕ := encode c

lemma app_cnum (c : Code) (n : ℕ) :
    kleeneApp (cnum c) n = eval c n := by
  unfold kleeneApp cnum
  rw [← ofNatCode_eq, Denumerable.ofNat_encode]

def cnst (n : ℕ) : ℕ := cnum (Code.const n)

lemma app_cnst (m n : ℕ) : kleeneApp (cnst m) n = Part.some m := by
  rw [cnst, app_cnum, eval_const]

lemma realizable_of_partrec (f : ℕ →. ℕ) (hf : Partrec f) :
    ∃ e, ∀ n, kleeneApp e n = f n := by
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp hf)
  exact ⟨cnum c, fun n => (app_cnum c n).trans (congrFun hc n)⟩

lemma not_iff (A : ℕ → Prop) (e : ℕ) :
    rNot A e ↔ ¬ IsRealizable A := by
  constructor
  · intro h ⟨n, hn⟩
    obtain ⟨m, _, hm⟩ := h n hn
    exact hm
  · intro h n hn
    exact (h ⟨n, hn⟩).elim

lemma nn_iff (A : ℕ → Prop) (e : ℕ) :
    rNot (rNot A) e ↔ IsRealizable A := by
  classical
  rw [not_iff]
  constructor
  · intro h
    by_contra hn
    exact h ⟨0, (not_iff A 0).mpr hn⟩
  · intro h ⟨n, hn⟩
    exact (not_iff A n).mp hn h

lemma halt_iff (x : ℕ) : (kleeneApp x 0).Dom ↔ ∃ y, haltsIn x y := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨y, hy⟩ := evaln_complete.mp hw
    exact ⟨y, Option.isSome_iff_exists.mpr ⟨w, Option.mem_def.mp hy⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hy
    exact ⟨w, evaln_sound (Option.mem_def.mpr hw)⟩

lemma halt_mono {x y k : ℕ} (h : haltsIn x y) (hle : y ≤ k) : haltsIn x k := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨w, Option.mem_def.mp
    (evaln_mono hle (Option.mem_def.mpr hw))⟩

lemma bound_one (t : ℕ) : ∃ z, ∀ w ∈ kleeneApp t 0, w < z := by
  classical
  by_cases h : (kleeneApp t 0).Dom
  · obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp h
    refine ⟨w + 1, fun u hu => ?_⟩
    rw [Part.mem_unique hu hw]
    exact Nat.lt_succ_self _
  · exact ⟨0, fun w hw => (h (Part.dom_iff_mem.mpr ⟨w, hw⟩)).elim⟩

lemma bound_all (y : ℕ) : ∃ z, ∀ t ≤ y, ∀ w ∈ kleeneApp t 0, w < z := by
  induction y with
  | zero =>
    obtain ⟨z, hz⟩ := bound_one 0
    exact ⟨z, fun t ht => Nat.le_zero.mp ht ▸ hz⟩
  | succ y ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨u, hu⟩ := bound_one (y+1)
    refine ⟨max z u, fun t ht w hw => ?_⟩
    by_cases h : t ≤ y
    · exact (hz t h w hw).trans_le (le_max_left _ _)
    · have he : t = y+1 := by omega
      subst t
      exact (hu w hw).trans_le (le_max_right _ _)

lemma s_iff (x : ℕ) : IsRealizable (yankovS x) ↔ (kleeneApp x 0).Dom := by
  constructor
  · rintro ⟨m, hm⟩
    exact (halt_iff x).mpr ⟨(Nat.unpair m).1, hm.1⟩
  · intro h
    obtain ⟨y, hy⟩ := (halt_iff x).mp h
    obtain ⟨z, hz⟩ := bound_all y
    refine ⟨Nat.pair y (Nat.pair 0 (Nat.pair z (cnst (cnst (cnst 0))))), ?_⟩
    simp only [yankovS, rExists, rAnd, Nat.unpair_pair, rAtom]
    refine ⟨hy, ?_⟩
    intro t
    refine ⟨cnst (cnst 0), ?_, ?_⟩
    · rw [app_cnst]; exact Part.mem_some _
    · intro n hty
      refine ⟨cnst 0, ?_, ?_⟩
      · rw [app_cnst]; exact Part.mem_some _
      · intro v
        refine ⟨0, ?_, ?_⟩
        · rw [app_cnst]; exact Part.mem_some _
        · intro w hw
          exact hz t hty w (evaln_sound hw)

lemma s_bound {x m t : ℕ} (hm : yankovS x m) (ht : t ≤ (Nat.unpair m).1)
    {w : ℕ} (hw : w ∈ kleeneApp t 0) :
    w < (Nat.unpair (Nat.unpair (Nat.unpair m).2).2).1 := by
  obtain ⟨v, hv⟩ := evaln_complete.mp hw
  obtain ⟨a, _, ha⟩ := hm.2 t
  obtain ⟨b, _, hb⟩ := ha 0 ht
  obtain ⟨c, _, hc⟩ := hb v
  exact hc w hv

lemma yankov_bound (x k : ℕ) (hk : rImp (rNot (rNot (yankovS x))) (yankovS x) k)
    (hx : (kleeneApp x 0).Dom) : haltsIn x k := by
  obtain ⟨m, hm, hs⟩ := hk 0 ((nn_iff _ _).mpr ((s_iff x).mpr hx))
  have h : (Nat.unpair m).1 ≤ k := by
    by_contra h
    have hlt := s_bound hs (t := k) (by omega) hm
    have hle := (Nat.unpair_left_le (Nat.unpair (Nat.unpair m).2).2).trans
      ((Nat.unpair_right_le (Nat.unpair m).2).trans (Nat.unpair_right_le m))
    omega
  exact halt_mono hs.1 h
end OMA.Aux_mo_461055

namespace OMA.Aux_mo_461055
open OMA.S_mo_461055
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable

lemma app_partrec : Partrec₂ kleeneApp := by
  unfold kleeneApp
  rw [← ofNatCode_eq]
  exact (eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd).to₂

def decideOutput (x k : ℕ) : ℕ :=
  bif (evaln k (ofNatCode x) 0).isSome then Nat.pair 1 0 else Nat.pair 0 0

lemma decideOutput_comp : Computable₂ decideOutput := by
  have he : Computable (fun p : ℕ × ℕ => evaln p.2 (ofNatCode p.1) 0) := by
    rw [← ofNatCode_eq]
    exact primrec_evaln.to_comp.comp
      ((Computable.snd.pair ((Computable.ofNat Code).comp Computable.fst)).pair
        (Computable.const 0))
  exact (Computable.cond (Primrec.option_isSome.to_comp.comp he)
    (Computable.const _) (Computable.const _)).to₂

lemma decideOutput_correct (x k : ℕ)
    (hk : rImp (rNot (rNot (yankovS x))) (yankovS x) k) :
    rOr (rNot (yankovS x)) (rNot (rNot (yankovS x))) (decideOutput x k) := by
  by_cases h : haltsIn x k
  · have he : (evaln k (ofNatCode x) 0).isSome = true := h
    simp only [decideOutput, he, Bool.cond_true, rOr, Nat.unpair_pair]
    exact Or.inr ⟨by decide, (nn_iff _ _).mpr ((s_iff x).mpr ((halt_iff x).mpr ⟨k, h⟩))⟩
  · have he : (evaln k (ofNatCode x) 0).isSome = false := by
      simpa [haltsIn] using h
    simp only [decideOutput, he, Bool.cond_false, rOr, Nat.unpair_pair]
    exact Or.inl ⟨trivial, (not_iff _ _).mpr (fun hs => h (yankov_bound x k hk ((s_iff x).mp hs)))⟩

lemma antecedent : IsRealizable (rForall fun x =>
      rImp (rImp (rNot (rNot (yankovS x))) (yankovS x))
        (rOr (rNot (yankovS x)) (rNot (rNot (yankovS x))))) := by
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp
    ((decideOutput_comp.comp (Computable.fst.comp Computable.unpair)
      (Computable.snd.comp Computable.unpair)).partrec))
  have hcomp : Computable (fun x => cnum (curry c x)) :=
    Computable.encode.comp (primrec₂_curry.to_comp.comp (Computable.const c) Computable.id)
  obtain ⟨e, he⟩ := realizable_of_partrec _ hcomp.partrec
  refine ⟨e, fun x => ⟨cnum (curry c x), ?_, ?_⟩⟩
  · rw [he]; exact Part.mem_some _
  · intro k hk
    refine ⟨decideOutput x k, ?_, decideOutput_correct x k hk⟩
    rw [app_cnum, eval_curry, hc]
    simp only [PFun.coe_val, Nat.unpair_pair]
    exact Part.mem_some _

lemma consequent_not : ¬ IsRealizable (rForall fun x =>
      rOr (rNot (yankovS x)) (rNot (rNot (yankovS x)))) := by
  classical
  rintro ⟨e, he⟩
  let f : ℕ → ℕ := fun x => (he x).choose
  have hf : ∀ x, f x ∈ kleeneApp e x ∧
      rOr (rNot (yankovS x)) (rNot (rNot (yankovS x))) (f x) :=
    fun x => (he x).choose_spec
  have hcomp : Computable f :=
    (app_partrec.comp (Computable.const e) Computable.id).of_eq_tot fun x => (hf x).1
  have hbool : Computable (fun c : Code => !((Nat.unpair (f (cnum c))).1 == 0)) :=
    Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp
      (Computable.fst.comp (Computable.unpair.comp (hcomp.comp Computable.encode)))
      (Computable.const 0))
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨_, hbool, ?_⟩
  funext c
  apply propext
  have h := (hf (cnum c)).2
  have hdom : (kleeneApp (cnum c) 0).Dom ↔ (eval c 0).Dom := by rw [app_cnum]
  rcases h with ⟨hzero, hn⟩ | ⟨hnzero, hn⟩
  · have hnd : ¬ (eval c 0).Dom := fun hd =>
      (not_iff _ _).mp hn ((s_iff _).mpr (hdom.mpr hd))
    simp [hzero, hnd]
  · have hd : (eval c 0).Dom := hdom.mp ((s_iff _).mp ((nn_iff _ _).mp hn))
    simp [hnzero, hd]

lemma scott_not : ¬ IsRealizable (rForall fun x => scottFormula (yankovS x)) := by
  rintro ⟨e, he⟩
  obtain ⟨a, ha⟩ := antecedent
  have hrec : Partrec (fun x => (kleeneApp e x).bind fun m =>
      (kleeneApp a x).bind fun n => kleeneApp m n) := by
    refine Partrec.bind (app_partrec.comp (Computable.const e) Computable.id) ?_
    have h1 : Partrec (fun p : ℕ × ℕ => kleeneApp a p.1) :=
      app_partrec.comp (Computable.const a) Computable.fst
    have h2 : Partrec₂ (fun (p : ℕ × ℕ) (n : ℕ) => kleeneApp p.2 n) :=
      (app_partrec.comp (Computable.snd.comp (Computable.fst :
        Computable (@Prod.fst (ℕ × ℕ) ℕ))) Computable.snd).to₂
    exact (h1.bind h2).to₂
  obtain ⟨q, hq⟩ := realizable_of_partrec _ hrec
  apply consequent_not
  refine ⟨q, fun x => ?_⟩
  obtain ⟨m, hm, hsm⟩ := he x
  obtain ⟨n, hn, han⟩ := ha x
  obtain ⟨w, hw, hr⟩ := hsm n han
  refine ⟨w, ?_, hr⟩
  rw [hq]
  exact Part.mem_bind_iff.mpr ⟨m, hm, Part.mem_bind_iff.mpr ⟨n, hn, hw⟩⟩

lemma uniform_not : ¬ ∃ e : ℕ, ∀ (A : ℕ → Prop), scottFormula A e := by
  rintro ⟨e, he⟩
  apply scott_not
  exact ⟨cnst e, fun x => ⟨e, by rw [app_cnst]; exact Part.mem_some _, he _⟩⟩

end OMA.Aux_mo_461055

theorem OMA.solution : type_of% @OMA.S_mo_461055.main := by
  exact ⟨OMA.Aux_mo_461055.yankov_bound, OMA.Aux_mo_461055.antecedent,
    OMA.Aux_mo_461055.consequent_not, OMA.Aux_mo_461055.scott_not,
    OMA.Aux_mo_461055.uniform_not⟩
