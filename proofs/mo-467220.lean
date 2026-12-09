import OMAStatements.S_mo_467220
import Mathlib

open OMA.S_mo_467220

namespace OMA.P_mo_467220

def bad (n : Nat) (h : 0 < n) : CNF3 n :=
  let p : Lit n := ⟨⟨0,h⟩,true⟩
  let q : Lit n := ⟨⟨0,h⟩,false⟩
  [⟨p,p,p⟩,⟨q,q,q⟩]

lemma bad_unsat : ¬ Satisfiable (bad 1 (by decide)) := by
  rintro ⟨a,ha⟩
  cases h : a ⟨0,by decide⟩ <;> simp [bad, evalCNF, evalClause, evalLit, h] at ha

lemma firstPart :
    ∃ (InClass : ∀ n, CNF3 n → Prop)
       (decideClass : ∀ n, CNF3 n → Bool)
       (deg c : Nat)
       (nVars : Nat → Nat)
       (reduce : ∀ v, CNF3 v → CNF3 (nVars v)),
      (∀ n φ, decideClass n φ = true ↔ InClass n φ) ∧
      (∀ v, nVars v ≤ c * (v + 1) ^ deg) ∧
      (∀ v φ, (reduce v φ).length ≤ c * (v + 1) ^ deg) ∧
      (∀ v φ, InClass (nVars v) (reduce v φ)) ∧
      (∀ v φ, Satisfiable φ ↔ Satisfiable (reduce v φ)) ∧
      (∀ n, ∃ enum : Fin (2 ^ n) → Option (CNF3 n),
        ∀ φ, InClass n φ → ∃ idx, enum idx = some φ) := by
  classical
  let C := fun (n : Nat) (φ : CNF3 n) => φ = [] ∨ ∃ h : 0 < n, φ = bad n h
  refine ⟨C, fun n φ => decide (C n φ), 0, 2, fun _ => 1,
    fun _ φ => if Satisfiable φ then [] else bad 1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro v φ
    dsimp only
    split_ifs <;> simp [bad]
  · intro v φ
    dsimp only
    split_ifs <;> simp [C]
  · intro v φ
    by_cases h : Satisfiable φ
    · dsimp only
      rw [if_pos h]
      exact iff_of_true h ⟨fun _ => false, rfl⟩
    · dsimp only
      rw [if_neg h]
      exact iff_of_false h bad_unsat
  · intro n
    refine ⟨fun i => if i.val = 0 then some [] else
      if h : 0 < n then some (bad n h) else none, ?_⟩
    intro φ hφ
    rcases hφ with rfl | ⟨h,rfl⟩
    · exact ⟨⟨0,by positivity⟩, by simp⟩
    · have hp : 1 < 2 ^ n := by
        cases n with
        | zero => omega
        | succ n => rw [pow_succ]; have : 0 < 2 ^ n := by positivity
                    omega
      exact ⟨⟨1,hp⟩, by simp [h]⟩

lemma below (m : Nat) (f : Nat → Bool) :
    anyBelow m f = true ↔ ∃ i < m, f i = true := by
  induction m with
  | zero => simp [anyBelow]
  | succ m ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨m,by omega,h⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases e : i = m
      · exact Or.inl (e ▸ h)
      · exact Or.inr ⟨i,by omega,h⟩

lemma bitEq (m d : Nat) : getBit m d = m.testBit d := by
  simp [getBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]

lemma nextBits (w m d : Nat) (b : Bool) (hd : d < w) :
    getBit (nextMask w m b) d = if d = 0 then b else getBit m (d-1) := by
  have he : 2*m + (if b then 1 else 0) = Nat.bit b m := by
    cases b <;> simp [Nat.bit, two_mul]
  simp only [bitEq, nextMask, he, Nat.testBit_mod_two_pow, hd, Bool.true_and]
  cases d with
  | zero => simp [Nat.testBit_bit_zero]
  | succ d => simp [Nat.testBit_bit_succ]

def maskAgrees (w k m : Nat) (a : Nat → Bool) : Prop :=
  ∀ i < k, k - 1 - i < w → getBit m (k - 1 - i) = a i

def upd (a : Nat → Bool) (k : Nat) (b : Bool) (i : Nat) : Bool :=
  if i = k then b else a i

lemma matchStep {w k m : Nat} {a : Nat → Bool} (b : Bool)
    (hm : maskAgrees w k m a) : maskAgrees w (k+1) (nextMask w m b) (upd a k b) := by
  intro i hi hd
  rw [nextBits _ _ _ _ hd]
  by_cases e : i = k
  · subst i
    simp [upd]
  · have hh : k+1-1-i ≠ 0 := by omega
    have hh' : k+1-1-i-1 = k-1-i := by omega
    simp only [if_neg hh, upd, if_neg e, hh']
    exact hm i (by omega) (by omega)

lemma litStep {n w k m : Nat} {a : Nat → Bool} (b : Bool)
    (hm : maskAgrees w k m a) (l : Lit n) (hl : l.var.val ≤ k)
    (hw : k - l.var.val ≤ w) :
    evalLitWin k m b l = evalLit (fun i => upd a k b i.val) l := by
  by_cases e : l.var.val = k
  · simp [evalLitWin, evalLit, upd, e]
  · simp [evalLitWin, evalLit, upd, e, hm l.var.val (by omega) (by omega)]

lemma clauseStep {n w k m : Nat} {a : Nat → Bool} (b : Bool)
    (hm : maskAgrees w k m a) (c : Clause3 n) (hk : maxVar c = k)
    (hw : maxVar c - minVar c ≤ w) :
    evalClauseWin k m b c = evalClause (fun i => upd a k b i.val) c := by
  unfold maxVar at hk
  unfold maxVar minVar at hw
  unfold evalClauseWin evalClause
  rw [litStep b hm c.l1 (by omega) (by omega),
      litStep b hm c.l2 (by omega) (by omega),
      litStep b hm c.l3 (by omega) (by omega)]

lemma oldClause {n k : Nat} {a : Nat → Bool} (b : Bool) (c : Clause3 n)
    (hk : maxVar c < k) :
    evalClause (fun i => upd a k b i.val) c = evalClause (fun i => a i.val) c := by
  unfold maxVar at hk
  have h1 : c.l1.var.val ≠ k := by omega
  have h2 : c.l2.var.val ≠ k := by omega
  have h3 : c.l3.var.val ≠ k := by omega
  simp [evalClause, evalLit, upd, h1, h2, h3]

lemma dpStep {n w k m : Nat} {φ : CNF3 n} :
    dpTable w φ (k+1) m = true ↔
    m < 2^w ∧ ∃ p < 2^w, dpTable w φ k p = true ∧
      ∃ b : Bool, nextMask w p b = m ∧ checkClausesAt φ k p b = true := by
  simp only [dpTable, Bool.and_eq_true, decide_eq_true_eq, below, Bool.or_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨hm,p,hp,hd,h | h⟩
    · exact ⟨hm,p,hp,hd,false,h⟩
    · exact ⟨hm,p,hp,hd,true,h⟩
  · rintro ⟨hm,p,hp,hd,b,h⟩
    cases b
    · exact ⟨hm,p,hp,hd,Or.inl h⟩
    · exact ⟨hm,p,hp,hd,Or.inr h⟩

lemma sound {n w : Nat} {φ : CNF3 n} (hw : IsWindowed w φ)
    (k m : Nat) (h : dpTable w φ k m = true) :
    ∃ a : Nat → Bool, maskAgrees w k m a ∧
      ∀ c ∈ φ, maxVar c < k → evalClause (fun i => a i.val) c = true := by
  induction k generalizing m with
  | zero => exact ⟨fun _ => false, by intro i hi; omega, by intro c hc hk; omega⟩
  | succ k ih =>
    obtain ⟨_,p,_,hp,b,rfl,hc⟩ := dpStep.mp h
    obtain ⟨a,ha,hs⟩ := ih p hp
    refine ⟨upd a k b, matchStep b ha, ?_⟩
    intro c hmem hk
    by_cases e : maxVar c = k
    · have hh := List.all_eq_true.mp hc c hmem
      simp [e] at hh
      rw [← clauseStep b ha c e (hw c hmem)]
      exact hh
    · rw [oldClause b c (by omega)]
      exact hs c hmem (by omega)

lemma complete {n w : Nat} {φ : CNF3 n} (hw : IsWindowed w φ)
    (a : Nat → Bool) (hs : ∀ c ∈ φ, evalClause (fun i => a i.val) c = true)
    (k : Nat) :
    ∃ m < 2^w, dpTable w φ k m = true ∧ maskAgrees w k m a := by
  induction k with
  | zero => exact ⟨0,by positivity, by simp [dpTable], by intro i hi; omega⟩
  | succ k ih =>
    obtain ⟨p,hp,hd,hm⟩ := ih
    have hu : upd a k (a k) = a := by
      funext i
      by_cases e : i=k <;> simp [upd,e]
    have hbound : nextMask w p (a k) < 2^w := Nat.mod_lt _ (by positivity)
    refine ⟨_, hbound, dpStep.mpr ⟨hbound,p,hp,hd,a k,rfl,?_⟩, ?_⟩
    · apply List.all_eq_true.mpr
      intro c hc
      by_cases e : maxVar c = k
      · simp only [e, beq_self_eq_true, if_true]
        rw [clauseStep (a k) hm c e (hw c hc), hu]
        exact hs c hc
      · simp [e]
    · simpa only [hu] using matchStep (a k) hm

end OMA.P_mo_467220

open OMA.P_mo_467220

theorem OMA.solution : type_of% @OMA.S_mo_467220.main := by
  refine ⟨firstPart, ?_⟩
  intro w n φ hw
  rw [windowedDP, below]
  constructor
  · rintro ⟨m,_,hm⟩
    obtain ⟨a,_,ha⟩ := sound hw n m hm
    refine ⟨fun i => a i.val, List.all_eq_true.mpr ?_⟩
    intro c hc
    apply ha c hc
    unfold maxVar
    have := c.l1.var.isLt
    have := c.l2.var.isLt
    have := c.l3.var.isLt
    omega
  · rintro ⟨a,ha⟩
    let b : Nat → Bool := fun i => if h : i < n then a ⟨i,h⟩ else false
    have hb : (fun i : Fin n => b i.val) = a := by
      funext i
      simp [b,i.isLt]
    obtain ⟨m,hm,hd,_⟩ := complete hw b (by rw [hb]; exact List.all_eq_true.mp ha) n
    exact ⟨m,hm,hd⟩
