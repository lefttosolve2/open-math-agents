import OMAStatements.S_mo_451072
import Mathlib.Data.List.Nodup
import Mathlib.Order.MinMax

open OMA.S_mo_451072

namespace OMA.P_mo_451072

def capT : ArithTerm → Nat
  | .zero => 0
  | .var v => v + 1
  | .succ t => capT t
  | .add a b | .mul a b => max (capT a) (capT b)

def capF : ArithForm → Nat
  | .eq a b | .lt a b => max (capT a) (capT b)
  | .bot => 0
  | .and a b | .or a b | .imp a b => max (capF a) (capF b)
  | .all _ a | .ex _ a => capF a

theorem var_lt (t : ArithTerm) (v : Nat) (hv : TermHasVar t v) : v < capT t := by
  induction t with
  | zero => exact hv.elim
  | var w =>
    have e : w = v := hv
    subst v
    exact Nat.lt_succ_self _
  | succ t ih => exact ih hv
  | add a b ia ib | mul a b ia ib =>
    exact hv.elim
      (fun ha => Nat.lt_of_lt_of_le (ia ha) (Nat.le_max_left ..))
      (fun hb => Nat.lt_of_lt_of_le (ib hb) (Nat.le_max_right ..))

theorem eval_agree (M : ArithStruct) (a b : Nat → M.Dom) (t : ArithTerm)
    (H : ∀ v, TermHasVar t v → a v = b v) : evalTerm M a t = evalTerm M b t := by
  induction t <;> simp_all [evalTerm, TermHasVar] <;> grind

theorem eval_update (M : ArithStruct) (ρ : Nat → M.Dom) (t : ArithTerm)
    (n : Nat) (d : M.Dom) (H : capT t ≤ n) :
    evalTerm M (updateEnv ρ n d) t = evalTerm M ρ t := by
  apply eval_agree
  intro v hv
  have := var_lt t v hv
  simp [updateEnv, show v ≠ n by omega]

def check (lt : Bool) (a b : ArithTerm) : ArithForm :=
  if lt then .lt a b else .eq a b

def link (lt : Bool) (h o : Nat) (t : ArithTerm) : ArithForm :=
  .ex h (.and (.eq (.var o) (.var h)) (check lt t (.var h)))

def plug (n : Nat) (a b : ArithForm) : ArithForm := .ex n (.and a b)

def term (h : Nat) : ArithTerm → Nat → Nat → ArithForm
  | .zero, o, _ => .eq (.var o) .zero
  | .var v, o, _ => link false h o (.var v)
  | .succ t, o, n =>
      plug n (term h t n (n+1)) (link false h o (.succ (.var n)))
  | .add a b, o, n =>
      plug n (term h a n (n+2))
        (plug (n+1) (term h b (n+1) (n+2)) (link false h o (.add (.var n) (.var (n+1)))))
  | .mul a b, o, n =>
      plug n (term h a n (n+2))
        (plug (n+1) (term h b (n+1) (n+2)) (link false h o (.mul (.var n) (.var (n+1)))))

def atom (lt : Bool) (h : Nat) (a b : ArithTerm) : ArithForm :=
  plug (h+1) (term h a (h+1) (h+3))
    (plug (h+2) (term h b (h+2) (h+3)) (link lt h (h+2) (.var (h+1))))

def trans (h : Nat) : ArithForm → ArithForm
  | .eq a b => atom false h a b
  | .lt a b => atom true h a b
  | .bot => .bot
  | .and a b => .and (trans h a) (trans h b)
  | .or a b => .or (trans h a) (trans h b)
  | .imp a b => .imp (trans h a) (trans h b)
  | .all v a => .all v (trans h a)
  | .ex v a => .ex v (trans h a)

def Shape (h : Nat) (f : ArithForm) : Prop :=
  IsFlatAtom f ∧ ∀ u v, AcrossEdge f u v → u = h ∨ v = h

theorem link_shape (lt : Bool) (h o : Nat) (t : ArithTerm) (H : IsFlatTerm t) :
    Shape h (link lt h o t) := by
  refine ⟨?_, ?_⟩
  · cases lt
    · exact ⟨⟨trivial, Or.inr ⟨h, rfl⟩⟩, ⟨H, Or.inr ⟨h, rfl⟩⟩⟩
    · exact ⟨⟨trivial, Or.inr ⟨h, rfl⟩⟩, ⟨H, ⟨h, rfl⟩⟩⟩
  · intro u v e
    cases lt <;> simp [link, check, AcrossEdge, TermHasVar] at e <;> grind

theorem plug_shape {h n : Nat} {a b : ArithForm} (A : Shape h a) (B : Shape h b) :
    Shape h (plug n a b) := by
  simp [Shape, plug, IsFlatAtom, AcrossEdge] at *
  grind

theorem term_shape (h : Nat) (t : ArithTerm) (o n : Nat) : Shape h (term h t o n) := by
  induction t generalizing o n with
  | zero => simp [term, Shape, IsFlatAtom, IsFlatTerm, AcrossEdge, TermHasVar]
  | var v => exact link_shape false h o (.var v) trivial
  | succ t ih => exact plug_shape (ih _ _) (link_shape false h o (.succ (.var n)) trivial)
  | add a b ia ib | mul a b ia ib =>
    exact plug_shape (ia _ _) (plug_shape (ib _ _) (link_shape false h o _ trivial))

theorem trans_shape (h : Nat) (f : ArithForm) : Shape h (trans h f) := by
  induction f
  case eq | lt =>
    unfold trans atom
    exact plug_shape (term_shape ..) (plug_shape (term_shape ..) (link_shape _ _ _ _ trivial))
  all_goals simp [trans, Shape, IsFlatAtom, AcrossEdge] at * <;> grind

theorem star_acyclic (h : Nat) (f : ArithForm)
    (H : ∀ u v, AcrossEdge f u v → u = h ∨ v = h) : IsAcyclic f := by
  intro c ⟨len, nd, path, close⟩
  have a := H _ _ (path 0 (by omega))
  have b := H _ _ (path 1 (by omega))
  have d := H _ _ (close (by omega) (by omega))
  have inj : ∀ i j (hi : i < c.length) (hj : j < c.length), c[i] = c[j] → i = j :=
    fun _ _ _ _ e => (nd.getElem_inj_iff).mp e
  rcases a with a | a
  · rcases b with b | b
    · have := inj 0 1 (by omega) (by omega) (a.trans b.symm)
      omega
    · have := inj 0 2 (by omega) (by omega) (a.trans b.symm)
      omega
  · rcases d with d | d
    · have := inj 1 (c.length-1) (by omega) (by omega) (a.trans d.symm)
      omega
    · have := inj 1 0 (by omega) (by omega) (a.trans d.symm)
      omega

theorem link_free (lt : Bool) (h o v : Nat) (t : ArithTerm)
    (O : o ≠ h) (T : ¬ TermHasVar t h) :
    FormHasFreeVar (link lt h o t) v ↔ o = v ∨ TermHasVar t v := by
  cases lt <;> simp [link, check, FormHasFreeVar, TermHasVar] <;> grind

theorem term_free (h : Nat) (t : ArithTerm) (o n v : Nat)
    (H : capT t ≤ h) (O : h < o) (N : o < n) :
    FormHasFreeVar (term h t o n) v ↔ o = v ∨ TermHasVar t v := by
  induction t generalizing o n with
  | zero => simp [term, FormHasFreeVar, TermHasVar]
  | var w =>
    rw [term, link_free]
    · exact Ne.symm (Nat.ne_of_lt O)
    · exact fun hh => (Nat.not_lt_of_ge H) (var_lt (.var w) h hh)
  | succ t ih =>
    simp only [capT, TermHasVar] at H ⊢
    rw [term, plug, FormHasFreeVar, FormHasFreeVar, ih _ _ H (by omega) (by omega),
      link_free _ _ _ _ _ (by omega) (by simp [TermHasVar] <;> omega)]
    simp only [TermHasVar]
    have hv := var_lt t v
    grind
  | add a b ia ib | mul a b ia ib =>
    simp only [capT, TermHasVar, max_le_iff] at H ⊢
    simp only [term, plug, FormHasFreeVar]
    rw [ia _ _ H.1 (by omega) (by omega), ib _ _ H.2 (by omega) (by omega),
      link_free _ _ _ _ _ (by omega) (by simp [TermHasVar] <;> omega)]
    simp only [TermHasVar]
    have ha := var_lt a v
    have hb := var_lt b v
    grind

theorem atom_free (lt : Bool) (h : Nat) (a b : ArithTerm) (v : Nat)
    (A : capT a ≤ h) (B : capT b ≤ h) :
    FormHasFreeVar (atom lt h a b) v ↔ TermHasVar a v ∨ TermHasVar b v := by
  simp only [atom, plug, FormHasFreeVar]
  rw [term_free _ _ _ _ _ A (by omega) (by omega),
    term_free _ _ _ _ _ B (by omega) (by omega),
    link_free _ _ _ _ _ (by omega) (by simp [TermHasVar])]
  simp only [TermHasVar]
  have ha := var_lt a v
  have hb := var_lt b v
  grind

theorem trans_free (h : Nat) (f : ArithForm) (v : Nat) (H : capF f ≤ h) :
    FormHasFreeVar (trans h f) v ↔ FormHasFreeVar f v := by
  induction f <;> simp_all [capF, max_le_iff, trans, FormHasFreeVar, atom_free]

theorem link_sat (M : ArithStruct) (ρ : Nat → M.Dom) (lt : Bool) (h o : Nat)
    (t : ArithTerm) (O : o ≠ h) (H : ¬ TermHasVar t h) :
    Sat M ρ (link lt h o t) ↔
      (if lt then M.lt (evalTerm M ρ t) (ρ o) else evalTerm M ρ t = ρ o) := by
  have e (d : M.Dom) : evalTerm M (updateEnv ρ h d) t = evalTerm M ρ t := by
    apply eval_agree
    intro v hv
    have ne : v ≠ h := fun z => H (z ▸ hv)
    simp [updateEnv, ne]
  cases lt <;> simp [link, check, Sat, evalTerm, updateEnv, O, e]

theorem term_sat (M : ArithStruct) (ρ : Nat → M.Dom) (h : Nat) (t : ArithTerm)
    (o n : Nat) (H : capT t ≤ h) (O : h < o) (N : o < n) :
    Sat M ρ (term h t o n) ↔ evalTerm M ρ t = ρ o := by
  induction t generalizing ρ o n with
  | zero => simp [term, Sat, evalTerm, eq_comm]
  | var w => simpa only [term, Bool.false_eq_true, ↓reduceIte] using
      link_sat M ρ false h o (.var w) (by omega) (fun hv => Nat.not_lt_of_ge H (var_lt (.var w) h hv))
  | succ t ih =>
    simp only [capT] at H
    simp only [term, plug, Sat]
    simp only [ih _ _ _ H (by omega : h < n) (by omega : n < n+1),
      link_sat M _ false h o (.succ (.var n)) (by omega) (by simp [TermHasVar] <;> omega),
      eval_update M ρ t n _ (by omega), evalTerm, updateEnv,
      if_neg (show o ≠ n by omega), Bool.false_eq_true, ↓reduceIte]
    grind
  | add a b ia ib | mul a b ia ib =>
    simp only [capT, max_le_iff] at H
    simp only [term, plug, Sat]
    simp only [ia _ _ _ H.1 (by omega : h < n) (by omega : n < n+2),
      ib _ _ _ H.2 (by omega : h < n+1) (by omega : n+1 < n+2),
      eval_update M ρ a n _ (by omega), eval_update M _ b (n+1) _ (by omega),
      eval_update M ρ b n _ (by omega), evalTerm, updateEnv, ↓reduceIte]
    simp only [link_sat M _ false h o (.add (.var n) (.var (n+1))) (by omega)
        (by simp [TermHasVar] <;> omega),
      link_sat M _ false h o (.mul (.var n) (.var (n+1))) (by omega)
        (by simp [TermHasVar] <;> omega)]
    simp [evalTerm, updateEnv, show o ≠ n+1 by omega, show o ≠ n by omega]

theorem atom_sat (M : ArithStruct) (ρ : Nat → M.Dom) (lt : Bool) (h : Nat)
    (a b : ArithTerm) (A : capT a ≤ h) (B : capT b ≤ h) :
    Sat M ρ (atom lt h a b) ↔ Sat M ρ (check lt a b) := by
  simp only [atom, plug, Sat]
  simp only [term_sat _ _ _ a _ _ A (by omega : h < h+1) (by omega : h+1 < h+3),
    term_sat _ _ _ b _ _ B (by omega : h < h+2) (by omega : h+2 < h+3)]
  simp only [show ∀ (x y : M.Dom), Sat M (updateEnv (updateEnv ρ (h+1) x) (h+2) y)
      (link lt h (h+2) (.var (h+1))) ↔ (if lt then M.lt x y else x = y) by
    intro x y
    rw [link_sat _ _ _ _ _ _ (by omega) (by simp [TermHasVar])]
    simp [evalTerm, updateEnv]]
  simp only [eval_update M ρ a (h+1) _ (by omega),
    eval_update M _ b (h+2) _ (by omega), eval_update M ρ b (h+1) _ (by omega),
    updateEnv]
  cases lt <;> simp [check, Sat]

theorem trans_sat (M : ArithStruct) (ρ : Nat → M.Dom) (h : Nat) (f : ArithForm)
    (H : capF f ≤ h) : Sat M ρ (trans h f) ↔ Sat M ρ f := by
  induction f generalizing ρ
  case eq a b => exact atom_sat M ρ false h a b (max_le_iff.mp H).1 (max_le_iff.mp H).2
  case lt a b => exact atom_sat M ρ true h a b (max_le_iff.mp H).1 (max_le_iff.mp H).2
  all_goals simp_all [capF, trans, Sat]

def std : ArithStruct := ⟨Nat, 0, Nat.succ, Nat.add, Nat.mul, Nat.lt⟩

def extSucc : Option Nat → Option Nat := Option.map Nat.succ

def extAdd : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

def extMul : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a * b)
  | some 0, none | none, some 0 => some 0
  | _, _ => none

def extLt : Option Nat → Option Nat → Prop
  | some a, some b => a < b
  | _, none => True
  | none, some _ => False

def ext : ArithStruct := ⟨Option Nat, some 0, extSucc, extAdd, extMul, extLt⟩

theorem std_Q : ModelsTheory std robinsonQ := by
  intro f hf ρ
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sat, negForm, evalTerm, updateEnv, std, if_true,
      if_neg (show (0 : Nat) ≠ 1 by decide)]
  · exact Nat.succ_ne_zero
  · exact fun _ _ => Nat.succ.inj
  · intro d
    cases d with
    | zero => exact Or.inl rfl
    | succ d => exact Or.inr ⟨d, rfl⟩
  · exact Nat.add_zero
  · exact Nat.add_succ
  · exact Nat.mul_zero
  · exact Nat.mul_succ
  · exact Nat.not_lt_zero
  · intro a b
    change (a < b.succ → a < b ∨ a = b) ∧ ((a < b ∨ a = b) → a < b.succ)
    omega

theorem ext_Q : ModelsTheory ext robinsonQ := by
  intro f hf ρ
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sat, negForm, evalTerm, updateEnv, ext, if_true,
      if_neg (show (0 : Nat) ≠ 1 by decide)]
  · intro a
    cases a <;> simp [extSucc]
  · intro a b
    cases a <;> cases b <;> simp [extSucc]
  · intro a
    cases a with
    | none => exact Or.inr ⟨none, rfl⟩
    | some a =>
      cases a with
      | zero => exact Or.inl rfl
      | succ a => exact Or.inr ⟨some a, rfl⟩
  · intro a
    cases a <;> simp [extAdd]
  · intro a b
    cases a <;> cases b <;> rfl
  · intro a
    cases a <;> simp [extMul]
  · intro a b
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => cases b <;> rfl
    | some a =>
      cases b with
      | none => cases a <;> rfl
      | some b => exact congrArg some (Nat.mul_succ a b)
  · intro a
    cases a <;> simp [extLt]
  · intro a b
    cases a <;> cases b <;> simp [extLt, extSucc] <;> omega

def witness : ArithForm := .all 0 (negForm (.eq (.succ (.var 0)) (.var 0)))

theorem separate :
    ∀ (T : ArithForm → Prop) (M N : ArithStruct) (f : ArithForm),
      ModelsTheory M T → ModelsTheory N T → ModelsSentence M f →
      ModelsSentence N (negForm f) → IsSentence f → IsFlatAtom f → IsAcyclic f →
      ¬ Entails T f ∧ ¬ Entails T (negForm f) ∧ ¬ IsAcyclicallyComplete T := by
  intro T M N f hm hn pm pn hs hf ha
  have n1 : ¬ Entails T f := fun e => pn (fun _ => N.zero) (e N hn (fun _ => N.zero))
  have n2 : ¬ Entails T (negForm f) := fun e => e M hm (fun _ => M.zero) (pm (fun _ => M.zero))
  exact ⟨n1, n2, fun c => (c f hs hf ha).elim n1 n2⟩

end OMA.P_mo_451072

open OMA.P_mo_451072

theorem OMA.solution : type_of% @OMA.S_mo_451072.main := by
  have reduction : ∀ f : ArithForm, ∃ g : ArithForm,
      IsFlatAtom g ∧ IsStarGraph g ∧ IsAcyclic g ∧
      (∀ v, FormHasFreeVar g v ↔ FormHasFreeVar f v) ∧
      (∀ (M : ArithStruct) (ρ : Nat → M.Dom), Sat M ρ g ↔ Sat M ρ f) := by
    intro f
    obtain ⟨fl, st⟩ := trans_shape (capF f) f
    exact ⟨trans (capF f) f, fl, ⟨capF f, st⟩, star_acyclic _ _ st,
      fun v => trans_free _ _ v (Nat.le_refl _), fun M ρ => trans_sat M ρ _ _ (Nat.le_refl _)⟩
  refine ⟨reduction, ?_, ?_, ?_⟩
  · intro T
    constructor
    · exact fun c f s _ _ => c f s
    · intro c f sf
      obtain ⟨g, fl, _, ac, fr, ev⟩ := reduction f
      have sg : IsSentence g := fun v h => sf v ((fr v).mp h)
      exact (c g sg fl ac).imp (fun e M m ρ => (ev M ρ).mp (e M m ρ))
        (fun e M m ρ p => e M m ρ ((ev M ρ).mpr p))
  · intro T M N f hm hn sf pm pn
    obtain ⟨g, fl, _, ac, fr, ev⟩ := reduction f
    have sg : IsSentence g := fun v h => sf v ((fr v).mp h)
    have pg : ModelsSentence M g := fun ρ => (ev M ρ).mpr (pm ρ)
    have ng : ModelsSentence N (negForm g) := fun ρ p => pn ρ ((ev N ρ).mp p)
    exact ⟨g, sg, fl, ac, pg, ng, separate T M N g hm hn pg ng sg fl ac⟩
  · have sf : IsSentence witness := by
      simp [witness, IsSentence, negForm, FormHasFreeVar, TermHasVar]
      grind
    have fl : IsFlatAtom witness := by
      simp [witness, negForm, IsFlatAtom, IsFlatTerm]
    have ac : IsAcyclic witness := by
      apply star_acyclic 0
      simp [witness, negForm, AcrossEdge, TermHasVar]
      grind
    have rect : IsRectified witness := by
      simp [witness, negForm, IsRectified, FormHasBoundVar, FormHasFreeVar]
    have pos : ModelsSentence std witness := by
      intro ρ
      simp [witness, negForm, Sat, evalTerm, updateEnv, std]
    have neg : ModelsSentence ext (negForm witness) := by
      intro ρ H
      exact (H none) rfl
    exact ⟨std, ext, witness, std_Q, ext_Q, sf, fl, ac, rect, pos, neg,
      (separate _ _ _ _ std_Q ext_Q pos neg sf fl ac).2.2⟩
