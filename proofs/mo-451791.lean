import OMAStatements.S_mo_451791

namespace OMA.SentenceCount

open OMA.S_mo_451791

private instance shortFinite (α : Type) [Finite α] (n : ℕ) : Finite (Short α n) :=
  List.finite_length_le α n

private instance formFinite (n h : ℕ) : Finite (Form n h) := by
  induction h with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ h ih =>
    change Finite (Prefix n × Head n (Form n h))
    unfold Head Atom Prefix Term Token
    infer_instance

private abbrev S {n : ℕ} (w : Fin n → ℕ) (h : ℕ) (b : Bool) := {f : Form n h //
  (info w h f).size ≤ n ∧ (info w h f).free = ∅ ∧ (info w h f).well ∧
    ((info w h f).holds (fun _ => 0) ↔ b = true)}

private def binderFlip {n : ℕ} (q : Bool × Fin n) := (!q.1,q.2)

private def preFlip {n : ℕ} (q : Prefix n) : Prefix n :=
  ⟨q.val.map binderFlip,by simpa using q.property⟩

private def flip {n h : ℕ} (f : Form n (h+1)) : Form n (h+1) :=
  (preFlip f.1,match f.2 with
    | .inl (b,l,r) => .inl (!b,l,r)
    | .inr ⟨k,t,v⟩ => .inr ⟨k,fun x => !(t x),v⟩)

private theorem twice {n h : ℕ} (f : Form n (h+1)) : flip (flip f) = f := by
  obtain ⟨qs,root⟩ := f
  apply Prod.ext
  · apply Subtype.ext
    change (qs.val.map binderFlip).map binderFlip = qs.val
    rw [List.map_map,show binderFlip ∘ binderFlip = (id : Bool × Fin n → _) by
      funext x; cases x; simp [binderFlip,Function.comp_def],List.map_id]
  · cases root with
    | inl a => obtain ⟨b,l,r⟩ := a; simp [flip]
    | inr t => obtain ⟨k,t,v⟩ := t; simp [flip]

private structure Match {n : ℕ} (strong : Prop) (u v : Info n) : Prop where
  size : u.size = v.size
  free : u.free = v.free
  well : u.well ↔ v.well
  disj : ∀ ρ, u.holds ρ → ¬v.holds ρ
  other : strong → ∀ ρ, ¬u.holds ρ → v.holds ρ

private theorem liftMatch {n : ℕ} {s : Prop} {u v : Info n} (m : Match s u v) (w : Fin n → ℕ)
    (qs : List (Bool × Fin n)) :
    Match s (qs.foldr (quantify w) u) ((qs.map binderFlip).foldr (quantify w) v) := by
  classical
  induction qs with
  | nil => exact m
  | cons q qs ih =>
    obtain ⟨b,i⟩ := q
    obtain ⟨sz,fr,ok,dis,oth⟩ := ih
    cases b <;> constructor
    all_goals simp only [List.map_cons,List.foldr_cons,binderFlip,quantify,Bool.not_true,
      Bool.not_false,if_true,Bool.false_eq_true,if_false]
    all_goals first | rw [sz] | rw [fr] | exact ok | skip
    · rintro ρ ⟨k,hk⟩ hv
      exact dis _ hk (hv k)
    · intro hs ρ hu k
      exact oth hs _ (fun hk => hu ⟨k,hk⟩)
    · rintro ρ hu ⟨k,hk⟩
      exact dis _ (hu k) hk
    · intro hs ρ hu
      push Not at hu
      obtain ⟨k,hk⟩ := hu
      exact ⟨k,oth hs _ hk⟩

private def booleanRoot {n h : ℕ} (f : Form n (h+1)) : Prop := f.2.isRight

private theorem matched {n h : ℕ} (w : Fin n → ℕ) (f : Form n (h+1)) :
    Match (booleanRoot f) (info w _ f) (info w _ (flip f)) := by
  classical
  obtain ⟨qs,root⟩ := f
  cases root with
  | inl a =>
    obtain ⟨b,l,r⟩ := a
    apply liftMatch
    refine ⟨rfl,rfl,Iff.rfl,?_,?_⟩
    · cases b <;> simp [atomInfo] <;> omega
    · simp [booleanRoot]
  | inr t =>
    obtain ⟨k,t,v⟩ := t
    apply liftMatch
    refine ⟨rfl,rfl,Iff.rfl,?_,?_⟩
    · intro ρ
      simp [boolInfo]
    · intro _ ρ
      simp [boolInfo]

private def pair {n h : ℕ} (w : Fin n → ℕ) (x : S w (h+1) true) : S w (h+1) false := by
  refine ⟨flip x.val,?_⟩
  have m := matched w x.val
  obtain ⟨sz,fr,ok,tr⟩ := x.property
  exact ⟨m.size ▸ sz,m.free ▸ fr,m.well.mp ok,by simpa using m.disj _ (tr.mpr rfl)⟩

private theorem pairInj {n h : ℕ} (w : Fin n → ℕ) : Function.Injective (pair (h := h) w) := by
  intro x y eq
  have p : flip x.val = flip y.val := congrArg Subtype.val eq
  exact Subtype.ext (by simpa only [twice] using congrArg flip p)

private noncomputable def sideEquiv {n : ℕ} (w : Fin n → ℕ) (b : Bool) : Side w b ≃ S w n b where
  toFun f := ⟨f.val,f.property.1.1,f.property.1.2.1,f.property.1.2.2,f.property.2⟩
  invFun f := ⟨f.val,⟨f.property.1,f.property.2.1,f.property.2.2.1⟩,f.property.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cardSide {n : ℕ} (w : Fin n → ℕ) (b : Bool) : count w b = Nat.card (S w n b) :=
  Nat.card_congr (sideEquiv w b)

private def emptyPre (n : ℕ) : Prefix n := ⟨[],by simp⟩

private def comparison {n h : ℕ} (hn : 3 ≤ n) : Form n (h+1) :=
  (emptyPre n,.inl (true,⟨[.inr 1],by simp; omega⟩,⟨[.inr 0],by simp; omega⟩))

private theorem strict {n h : ℕ} (w : Fin n → ℕ) (hn : 3 ≤ n) :
    Nat.card (S w (h+1) true) < Nat.card (S w (h+1) false) := by
  classical
  let a := comparison (h := h) hn
  have facts : (info w _ a).size ≤ n ∧ (info w _ a).free = ∅ ∧ (info w _ a).well ∧
      ¬ (info w _ a).holds (fun _ => 0) ∧ ¬ (info w _ (flip a)).holds (fun _ => 0) := by
    simpa [a,comparison,info,emptyPre,atomInfo,termCost,termFree,termOK,termRun,
      termValue,flip,preFlip,List.foldlM] using hn
  let b : S w (h+1) false := ⟨a,facts.1,facts.2.1,facts.2.2.1,by simpa using facts.2.2.2.1⟩
  letI := Fintype.ofFinite (S w (h+1) true)
  letI := Fintype.ofFinite (S w (h+1) false)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_of_notMem (pair w) (pairInj w) (b := b)
  rintro ⟨x,hx⟩
  have eq : flip x.val = a := congrArg Subtype.val hx
  have xa : x.val = flip a := by rw [← eq,twice]
  exact facts.2.2.2.2 (xa ▸ x.property.2.2.2.mpr rfl)

private def exceptional {n h : ℕ} (w : Fin n → ℕ) (x : S w (h+1) false) :
    S w (h+1) true ⊕ (Prefix n × Atom n) :=
  match e : x.val.2 with
  | .inl a => .inr (x.val.1,a)
  | .inr _ => .inl ⟨flip x.val,by
      have m := matched w x.val
      obtain ⟨sz,fr,ok,tr⟩ := x.property
      refine ⟨m.size ▸ sz,m.free ▸ fr,m.well.mp ok,?_⟩
      simpa using m.other (by simp [booleanRoot,e]) _ (by simpa using tr)⟩

private theorem exceptionInj {n h : ℕ} (w : Fin n → ℕ) : Function.Injective (exceptional (h := h) w) := by
  let dec : S w (h+1) true ⊕ (Prefix n × Atom n) → Form n (h+1) :=
    Sum.elim (fun f => flip f.val) (fun f => (f.1,.inl f.2))
  have back (x : S w (h+1) false) : dec (exceptional w x) = x.val := by
    obtain ⟨⟨q,r⟩,p⟩ := x
    cases r with
    | inl a => rfl
    | inr b => exact twice (n := n) (h := h) (q,Sum.inr b)
  intro x y eq
  exact Subtype.ext ((back x).symm.trans ((congrArg dec eq).trans (back y)))

private theorem difference {n h : ℕ} (w : Fin n → ℕ) :
    Nat.card (S w (h+1) false) - Nat.card (S w (h+1) true) ≤ Nat.card (Prefix n × Atom n) := by
  have h := Nat.card_le_card_of_injective _ (exceptionInj (h := h) w)
  rw [Nat.card_sum] at h
  omega

private theorem shorts (α : Type) [Finite α] (n : ℕ) :
    Nat.card (Short α n) ≤ (Nat.card α+1)^n := by
  let encode := fun (w : Short α n) (i : Fin n) => w.val[i.val]?
  have inj : Function.Injective encode := by
    intro x y eq
    apply Subtype.ext
    apply List.ext_getElem?'
    intro k hk
    exact congrFun eq ⟨k,lt_of_lt_of_le hk (max_le x.property y.property)⟩
  letI := Fintype.ofFinite α
  simpa [Nat.card_fun,Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective encode inj

private theorem excBound (n : ℕ) (hn : 5 ≤ n) : Nat.card (Prefix n × Atom n) ≤ 2^(1+3*n*(n+1)) := by
  have growth : n+5 ≤ 2^(n+1) ∧ 2*n+1 ≤ 2^(n+1) := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ (2:ℕ) (n+1)]; omega
  have hq := shorts (Bool × Fin n) n
  have ht := shorts (Token n) n
  have qb : Nat.card (Prefix n) ≤ (2^(n+1))^n := by
    apply hq.trans
    apply Nat.pow_le_pow_left
    simpa [Nat.card_prod,Nat.card_eq_fintype_card] using growth.2
  have tb : Nat.card (Term n) ≤ (2^(n+1))^n := by
    apply ht.trans
    apply Nat.pow_le_pow_left
    simpa [Token,Nat.card_sum,Nat.card_fin,Nat.add_assoc] using growth.1
  change Nat.card (Prefix n × (Bool × Term n × Term n)) ≤ _
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
  apply (Nat.mul_le_mul qb (Nat.mul_le_mul_left 2 (Nat.mul_le_mul tb tb))).trans
  rw [← pow_mul]
  calc
    2 ^ ((n+1)*n) * (2 * (2^((n+1)*n) * 2^((n+1)*n))) =
      2 ^ (1+((n+1)*n)+((n+1)*n)+((n+1)*n)) := by simp only [pow_add,pow_one]; ring
    _ ≤ 2^(1+3*n*(n+1)) := le_of_eq (congrArg (fun k : ℕ => (2:ℕ)^k) (by ring))

private def nullary {n h : ℕ} : Form n (h+1) :=
  (emptyPre n,.inr ⟨⟨0,by omega⟩,fun _ => false,Fin.elim0⟩)

private def tableForm {n h : ℕ} (t : Table (n-1)) : Form n (h+2) :=
  (emptyPre n,.inr ⟨⟨n-1,by omega⟩,t,fun _ => nullary⟩)

private def Valid {n h : ℕ} (w : Fin n → ℕ) := {f : Form n h //
  (info w h f).size ≤ n ∧ (info w h f).free = ∅ ∧ (info w h f).well}

private noncomputable def chooseSide {n h : ℕ} (w : Fin n → ℕ) (x : Valid (h := h) w) :
    S w h true ⊕ S w h false := by
  classical
  by_cases hx : (info w h x.val).holds (fun _ => 0)
  · exact .inl ⟨x.val,x.property.1,x.property.2.1,x.property.2.2,by simp [hx]⟩
  · exact .inr ⟨x.val,x.property.1,x.property.2.1,x.property.2.2,by simp [hx]⟩

private theorem many {n h : ℕ} (w : Fin n → ℕ) (hn : 1 ≤ n) :
    2^(2^(n-1)) ≤ Nat.card (S w (h+2) true) + Nat.card (S w (h+2) false) := by
  classical
  have ns : (info w (h+1) nullary).size = 1 := by
    change 1 + (∑ i : Fin 0, (info w h (Fin.elim0 i)).size) = 1
    simp
  have nf : (info w (h+1) nullary).free = ∅ := by
    change (⋃ i : Fin 0, (info w h (Fin.elim0 i)).free) = ∅
    simp
  have nw : (info w (h+1) nullary).well := by
    change ∀ i : Fin 0, (info w h (Fin.elim0 i)).well
    intro i; exact i.elim0
  let mapT : Table (n-1) → Valid (h := h+2) w := fun t => ⟨tableForm t,by
    change (1 + ∑ _ : Fin (n-1), (info w (h+1) nullary).size) ≤ n ∧
      (⋃ _ : Fin (n-1), (info w (h+1) nullary).free) = ∅ ∧ (∀ _ : Fin (n-1), (info w (h+1) nullary).well)
    simp [ns,nf,nw]; omega⟩
  have ht : Function.Injective mapT := by
    intro a b eq
    have eq' : tableForm (h := h) a = tableForm b := congrArg Subtype.val eq
    have H := Sum.inr.inj (congrArg Prod.snd eq')
    exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp H).2)
  have hs : Function.Injective (chooseSide (h := h+2) w) := by
    intro x y eq
    let recover : S w (h+2) true ⊕ S w (h+2) false → Form n (h+2) :=
      Sum.elim Subtype.val Subtype.val
    have r (x : Valid (h := h+2) w) : recover (chooseSide w x) = x.val := by
      unfold chooseSide
      split <;> rfl
    exact Subtype.ext ((r x).symm.trans ((congrArg recover eq).trans (r y)))
  have le := Nat.card_le_card_of_injective _ (hs.comp ht)
  simpa [Table,Nat.card_fun,Nat.card_fin,Nat.card_sum,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] using le

private theorem expBound (n : ℕ) (hn : 16 ≤ n) : n + (1+3*n*(n+1)) ≤ 2^(n-1) := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-1 = (n-1)+1 by omega,pow_succ]
    nlinarith [sq_nonneg (n-4 : ℤ),Nat.mul_le_mul_left n hn]

end OMA.SentenceCount

theorem OMA.solution : type_of% @OMA.S_mo_451791.main := by
  intro n w hw
  open OMA.SentenceCount in
    simp only [cardSide]
    cases n with
    | zero =>
      haveI (b : Bool) : IsEmpty (S w 0 b) := ⟨fun x => Empty.elim x.val⟩
      simp
    | succ n =>
      refine ⟨Nat.card_le_card_of_injective _ (pairInj w),strict w,?_⟩
      intro hn
      cases n with
      | zero => omega
      | succ n =>
        have hb := Nat.mul_le_mul_left (2^(n+2)) ((difference (h := n+1) w).trans (excBound (n+2) (by omega)))
        rw [← pow_add] at hb
        exact hb.trans ((Nat.pow_le_pow_right (by decide) (expBound _ hn)).trans (many (h := n) w (by omega)))

