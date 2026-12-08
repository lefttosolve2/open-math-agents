import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2018 original clauses, 406
learned clauses, 12599 unit-propagation hints, max 87 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a b d ∧ fn a b d = fn a c d) ∨
    (fn a b c = fn a b d ∧ fn a c d = fn b c d) ∨
    (fn a b d = fn a c d ∧ fn a c d = fn b c d)

private def Mono (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a c d → fn a b d = fn a b c) ∧
    (fn a b d = fn b c d → fn a c d = fn a b d) ∧
    (fn a b c = fn b c d → fn a b d = fn a b c)

private def CupCap6 (fn : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    fn a b c = true ∧ fn b c d = true ∧ fn c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    fn a b c = false ∧ fn b c d = false ∧ fn c d e = false ∧ fn d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    fn a x y = true ∧ fn x y b = true ∧ fn a u v = false ∧ fn u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    fn a x b = true ∧ fn a u v = false ∧ fn u v w = false ∧ fn v w b = false)

private lemma mono_of_packet {fn : C} (hp : Packet fn) : Mono fn := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private inductive H
  | A | B | D | E | F | G | I | J | K | L | M | O | Q | R | S | T

private def H.toFin : H → Fin 16
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private def H.toNat : H → Nat
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private lemma H.toFin_val (x : H) : x.toFin.val = x.toNat := by cases x <;> rfl

private def H.ltb (x y : H) : Bool := decide (x.toNat < y.toNat)

private lemma H.lt_of_ltb {x y : H} (h : x.ltb y = true) : x.toFin < y.toFin := by
  change x.toFin.val < y.toFin.val
  rw [H.toFin_val, H.toFin_val]
  exact of_decide_eq_true h

private def H.succ : H → H × Bool
  | .A => (.B, false) | .B => (.D, false) | .D => (.E, false) | .E => (.F, false)
  | .F => (.G, false) | .G => (.I, false) | .I => (.J, false) | .J => (.K, false)
  | .K => (.L, false) | .L => (.M, false) | .M => (.O, false) | .O => (.Q, false)
  | .Q => (.R, false) | .R => (.S, false) | .S => (.T, false) | .T => (.A, true)

private inductive Cid
  | k (x y z : H)

private def cidSucc : Cid → Cid
  | .k x y z =>
      match z.succ with
      | (z', false) => .k x y z'
      | (z', true) =>
          match y.succ with
          | (y', false) => .k x y' z'
          | (y', true) => .k x.succ.1 y' z'

private inductive Lit
  | P (x y z : H)
  | N (x y z : H)

private def evalLit (fn : C) : Lit → Prop
  | .P x y z => fn x.toFin y.toFin z.toFin = true
  | .N x y z => fn x.toFin y.toFin z.toFin = false

private def negLit : Lit → Lit
  | .P x y z => .N x y z
  | .N x y z => .P x y z

private lemma evalLit_negLit (fn : C) (l : Lit) : evalLit fn (negLit l) ↔ ¬ evalLit fn l := by
  cases l <;> simp [evalLit, negLit]

private def EvalCl (fn : C) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, evalLit fn l

-- Generic 16-way node (zero arithmetic!)
private structure V16 (α : Type) where
  xa : α
  xb : α
  xc : α
  xd : α
  xe : α
  xf : α
  xg : α
  xh : α
  xi : α
  xj : α
  xk : α
  xl : α
  xm : α
  xn : α
  xo : α
  xp : α

private def v16Const (v : α) : V16 α := ⟨v,v,v,v,v,v,v,v,v,v,v,v,v,v,v,v⟩

private def v16Get (t : V16 α) : H → α
  | .A => t.xa | .B => t.xb | .D => t.xc | .E => t.xd
  | .F => t.xe | .G => t.xf | .I => t.xg | .J => t.xh
  | .K => t.xi | .L => t.xj | .M => t.xk | .O => t.xl
  | .Q => t.xm | .R => t.xn | .S => t.xo | .T => t.xp

private def v16Set (t : V16 α) (k : H) (v : α) : V16 α :=
  match k with
  | .A => { t with xa := v } | .B => { t with xb := v } | .D => { t with xc := v } | .E => { t with xd := v }
  | .F => { t with xe := v } | .G => { t with xf := v } | .I => { t with xg := v } | .J => { t with xh := v }
  | .K => { t with xi := v } | .L => { t with xj := v } | .M => { t with xk := v } | .O => { t with xl := v }
  | .Q => { t with xm := v } | .R => { t with xn := v } | .S => { t with xo := v } | .T => { t with xp := v }

private lemma v16Get_const (v : α) (k : H) : v16Get (v16Const v) k = v := by cases k <;> rfl

private lemma v16All_set {α : Type} {P : H → α → Prop} {t : V16 α} {k : H} {v : α}
    (ht : ∀ j, P j (v16Get t j)) (hv : P k v) : ∀ j, P j (v16Get (v16Set t k v) j) := by
  intro j
  cases k <;> cases j <;> first | exact hv | exact ht _

-- 3-level 16-way optional trie (maps H × H × H → β with default d)
private inductive T1 (β : Type) | e | n (v : V16 β)
private inductive T2 (β : Type) | e | n (v : V16 (T1 β))
private inductive T3 (β : Type) | e | n (v : V16 (T2 β))

private def t1Get (d : β) : T1 β → H → β
  | .e, _ => d
  | .n v, k => v16Get v k

private def t2Get (d : β) : T2 β → H → H → β
  | .e, _, _ => d
  | .n v, j, k => t1Get d (v16Get v j) k

private def t3Get (d : β) : T3 β → H → H → H → β
  | .e, _, _, _ => d
  | .n v, i, j, k => t2Get d (v16Get v i) j k

private def t1Set (d : β) (t : T1 β) (k : H) (f : β → β) : T1 β :=
  match t with
  | .e => .n (v16Set (v16Const d) k (f d))
  | .n v => .n (v16Set v k (f (v16Get v k)))

private def t2Set (d : β) (t : T2 β) (j k : H) (f : β → β) : T2 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) j (t1Set d .e k f))
  | .n v => .n (v16Set v j (t1Set d (v16Get v j) k f))

private def t3Set (d : β) (t : T3 β) (i j k : H) (f : β → β) : T3 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) i (t2Set d .e j k f))
  | .n v => .n (v16Set v i (t2Set d (v16Get v i) j k f))

private lemma t1Set_pres {β : Type} {d : β} {P : H → β → Prop}
    (hd : ∀ k, P k d) {t : T1 β} (ht : ∀ k, P k (t1Get d t k))
    {k : H} {f : β → β} (hf : P k (f (t1Get d t k))) :
    ∀ k', P k' (t1Get d (t1Set d t k f) k') := by
  cases t with
  | e => exact v16All_set (fun j => by rw [v16Get_const]; exact hd j) hf
  | n v => exact v16All_set ht hf

private lemma t2Set_pres {β : Type} {d : β} {P : H → H → β → Prop}
    (hd : ∀ j k, P j k d) {t : T2 β} (ht : ∀ j k, P j k (t2Get d t j k))
    {j k : H} {f : β → β} (hf : P j k (f (t2Get d t j k))) :
    ∀ j' k', P j' k' (t2Get d (t2Set d t j k f) j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      (fun j' k' => by rw [v16Get_const]; exact hd j' k')
      (t1Set_pres (t := .e) (hd j) (fun k' => hd j k') hf)
  | n v =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      ht (t1Set_pres (hd j) (ht j) hf)

private lemma t3Set_pres {β : Type} {d : β} {P : H → H → H → β → Prop}
    (hd : ∀ i j k, P i j k d) {t : T3 β} (ht : ∀ i j k, P i j k (t3Get d t i j k))
    {i j k : H} {f : β → β} (hf : P i j k (f (t3Get d t i j k))) :
    ∀ i' j' k', P i' j' k' (t3Get d (t3Set d t i j k f) i' j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      (fun i' j' k' => by rw [v16Get_const]; exact hd i' j' k')
      (t2Set_pres (t := .e) (hd i) (fun j' k' => hd i j' k') hf)
  | n v =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      ht (t2Set_pres (hd i) (ht i) hf)

-- Assignment trie: Val records forced polarity for each (a, b, c)
private inductive Val | u | t | f | b

private def valOk (v : Bool) : Val → Prop
  | .u => True
  | .t => v = true
  | .f => v = false
  | .b => False

private def valSetT : Val → Val
  | .u => .t | .t => .t | _ => .b

private def valSetF : Val → Val
  | .u => .f | .f => .f | _ => .b

private def isFalseT : Val → Bool
  | .f => true | .b => true | _ => false

private def isFalseF : Val → Bool
  | .t => true | .b => true | _ => false

private abbrev BT := T3 Val

private def BTValid (fn : C) (bt : BT) : Prop :=
  ∀ i j k, valOk (fn i.toFin j.toFin k.toFin) (t3Get .u bt i j k)

private lemma btValid_e (fn : C) : BTValid fn .e := fun _ _ _ => trivial

private def hasFalse (bt : BT) : Lit → Bool
  | .P i j k => isFalseT (t3Get .u bt i j k)
  | .N i j k => isFalseF (t3Get .u bt i j k)

private def setLit (bt : BT) : Lit → BT
  | .P i j k => t3Set .u bt i j k valSetT
  | .N i j k => t3Set .u bt i j k valSetF

private lemma hasFalse_sound {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hf : hasFalse bt l = true) : ¬ evalLit fn l := by
  cases l with
  | P i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseT] at hf
    | t => simp [hg, isFalseT] at hf
    | f => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok
  | N i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseF] at hf
    | f => simp [hg, isFalseF] at hf
    | t => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok

private lemma btValid_setLit {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hl : evalLit fn l) : BTValid fn (setLit bt l) := by
  cases l with
  | P i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetT] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)
  | N i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetF] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)

-- Clause trie: maps Cid → Option (List Lit)
private abbrev CT := T3 (Option (List Lit))

private def CTValid (fn : C) (ct : CT) : Prop :=
  ∀ i j k, match t3Get none ct i j k with | none => True | some cl => EvalCl fn cl

private lemma ctValid_e (fn : C) : CTValid fn .e := fun _ _ _ => trivial

private def ctGet (ct : CT) : Cid → Option (List Lit)
  | .k x y z => t3Get none ct x y z

private def ctSet (ct : CT) : Cid → List Lit → CT
  | .k x y z, cl => t3Set none ct x y z (fun _ => some cl)

private lemma ctValid_set {fn : C} {ct : CT} {c : Cid} {cl : List Lit}
    (hct : CTValid fn ct) (hev : EvalCl fn cl) : CTValid fn (ctSet ct c cl) := by
  cases c with
  | k x y z =>
    exact t3Set_pres (d := (none : Option (List Lit)))
      (P := fun _ _ _ o => match o with | none => True | some c' => EvalCl fn c')
      (fun _ _ _ => trivial) hct hev

private inductive ScanRes | conf | unit (u : Lit) | open2

private def scanAux (bt : BT) : List Lit → Option Lit → ScanRes
  | [], none => .conf
  | [], some u => .unit u
  | l :: ls, cur =>
      match hasFalse bt l with
      | true => scanAux bt ls cur
      | false =>
          match cur with
          | none => scanAux bt ls (some l)
          | some _ => .open2

private lemma scanAux_some_ne_conf (bt : BT) : ∀ ls u, scanAux bt ls (some u) ≠ .conf
  | [], _ => by simp [scanAux]
  | l :: ls, u => by
    unfold scanAux
    cases hasFalse bt l
    · simp
    · exact scanAux_some_ne_conf bt ls u

private lemma scanAux_conf {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls, scanAux bt ls none = .conf → ∀ l ∈ ls, ¬ evalLit fn l
  | [], _, _, hl => absurd hl List.not_mem_nil
  | l :: ls, hsc, x, hx => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp only [hf] at hsc; exact absurd hsc (scanAux_some_ne_conf bt ls l)
    | true =>
      simp only [hf] at hsc
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact scanAux_conf hv ls hsc x hxs

private lemma scanAux_unit_some {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u0 u, scanAux bt ls (some u0) = .unit u → u = u0 ∧ ∀ l ∈ ls, ¬ evalLit fn l
  | [], u0, u, hsc => by simp [scanAux] at hsc; exact ⟨hsc.symm, fun _ hl => absurd hl List.not_mem_nil⟩
  | l :: ls, u0, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp [hf] at hsc
    | true =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls u0 u hsc
      refine ⟨heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs

private lemma scanAux_unit_none {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u, scanAux bt ls none = .unit u → u ∈ ls ∧ ∀ l ∈ ls, l ≠ u → ¬ evalLit fn l
  | [], u, hsc => by simp [scanAux] at hsc
  | l :: ls, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | true =>
      simp only [hf] at hsc
      obtain ⟨hu, hrest⟩ := scanAux_unit_none hv ls u hsc
      refine ⟨List.Mem.tail _ hu, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs hne
    | false =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls l u hsc
      subst heq
      refine ⟨List.Mem.head _, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hne
      · exact hrest x hxs

private def checkHints (ct : CT) : BT → List Cid → Bool
  | _, [] => false
  | bt, hid :: rest =>
      match ctGet ct hid with
      | none => false
      | some cl =>
          match scanAux bt cl none with
          | .conf => true
          | .unit u => checkHints ct (setLit bt u) rest
          | .open2 => false

private lemma checkHints_sound {fn : C} {ct : CT} (hct : CTValid fn ct) :
    ∀ hints bt, BTValid fn bt → checkHints ct bt hints = true → False
  | [], _, _, hc => by simp [checkHints] at hc
  | hid :: rest, bt, hv, hc => by
    unfold checkHints at hc
    cases hget : ctGet ct hid with
    | none => simp [hget] at hc
    | some cl =>
      simp only [hget] at hc
      have hev : EvalCl fn cl := by cases hid with | k x y z => have := hct x y z; dsimp [ctGet] at hget; rwa [hget] at this
      obtain ⟨w, hwmem, hwev⟩ := hev
      cases hsc : scanAux bt cl none with
      | conf => exact scanAux_conf hv cl hsc w hwmem hwev
      | unit u =>
        simp only [hsc] at hc
        obtain ⟨_, hrest⟩ := scanAux_unit_none hv cl u hsc
        have huev : evalLit fn u := by
          by_cases hwu : w = u
          · rwa [← hwu]
          · exact absurd hwev (hrest w hwmem hwu)
        exact checkHints_sound hct rest (setLit bt u) (btValid_setLit hv huev) hc
      | open2 => simp [hsc] at hc

private def assumeNeg : BT → List Lit → BT
  | bt, [] => bt
  | bt, l :: ls => assumeNeg (setLit bt (negLit l)) ls

private lemma assumeNeg_sound {fn : C} :
    ∀ ls bt, BTValid fn bt → (∀ l ∈ ls, ¬ evalLit fn l) → BTValid fn (assumeNeg bt ls)
  | [], _, hv, _ => hv
  | l :: ls, bt, hv, hne =>
    assumeNeg_sound ls (setLit bt (negLit l))
      (btValid_setLit hv ((evalLit_negLit fn l).mpr (hne l (List.Mem.head _))))
      (fun x hx => hne x (List.Mem.tail _ hx))

private def checkStep (ct : CT) (cl : List Lit) (hints : List Cid) : Bool :=
  checkHints ct (assumeNeg .e cl) hints

private lemma checkStep_sound {fn : C} {ct : CT} (hct : CTValid fn ct)
    {cl : List Lit} {hints : List Cid} (hc : checkStep ct cl hints = true) : EvalCl fn cl := by
  by_contra hne
  have hneg : ∀ l ∈ cl, ¬ evalLit fn l := fun l hl he => hne ⟨l, hl, he⟩
  exact checkHints_sound hct hints (assumeNeg .e cl) (assumeNeg_sound cl .e (btValid_e fn) hneg) hc

-- Original base clause specs using H directly
private inductive OrigSpec
  | m1F (a b c d : H) | m1T (a b c d : H)
  | m2F (a b c d : H) | m2T (a b c d : H)
  | m3F (a b c d : H) | m3T (a b c d : H)
  | k5 (a b c d e : H) | k6 (a b c d e f : H)
  | j44 (a b x y u v : H) | j35 (a b x u v w : H)

private def specClause : OrigSpec → Option (List Lit)
  | .m1F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P a c d, .N a b d] else none
  | .m1T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N a c d, .P a b d] else none
  | .m2F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b d, .P b c d, .N a c d] else none
  | .m2T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b d, .N b c d, .P a c d] else none
  | .m3F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P b c d, .N a b d] else none
  | .m3T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N b c d, .P a b d] else none
  | .k5 a b c d e => if a.ltb b && b.ltb c && c.ltb d && d.ltb e then some [.N a b c, .N b c d, .N c d e] else none
  | .k6 a b c d e f => if a.ltb b && b.ltb c && c.ltb d && d.ltb e && e.ltb f then some [.P a b c, .P b c d, .P c d e, .P d e f] else none
  | .j44 a b x y u v => if a.ltb x && x.ltb y && y.ltb b && a.ltb u && u.ltb v && v.ltb b then some [.N a x y, .N x y b, .P a u v, .P u v b] else none
  | .j35 a b x u v w => if a.ltb x && x.ltb b && a.ltb u && u.ltb v && v.ltb w && w.ltb b then some [.N a x b, .P a u v, .P u v w, .P v w b] else none

private lemma specClause_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) {sp : OrigSpec} {cl : List Lit}
    (hs : specClause sp = some cl) : EvalCl fn cl := by
  cases sp with
  | m1F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m1T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m2F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m2T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m3F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m3T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | k5 a b c d e =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h3 : fn c.toFin d.toFin e.toFin = true := by cases hv : fn c.toFin d.toFin e.toFin; exact absurd ⟨.N c d e, by simp, hv⟩ hne; rfl
      exact hnc (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, h1, h2, h3⟩)
    · cases hs
  | k6 a b c d e f =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hef⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h3 : fn c.toFin d.toFin e.toFin = false := by cases hv : fn c.toFin d.toFin e.toFin; rfl; exact absurd ⟨.P c d e, by simp, hv⟩ hne
      have h4 : fn d.toFin e.toFin f.toFin = false := by cases hv : fn d.toFin e.toFin f.toFin; rfl; exact absurd ⟨.P d e f, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, f.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, H.lt_of_ltb hef, h1, h2, h3, h4⟩))
    · cases hs
  | j44 a b x y u v =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxy⟩, hyb⟩, hau⟩, huv⟩, hvb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin y.toFin = true := by cases hv : fn a.toFin x.toFin y.toFin; exact absurd ⟨.N a x y, by simp, hv⟩ hne; rfl
      have h2 : fn x.toFin y.toFin b.toFin = true := by cases hv : fn x.toFin y.toFin b.toFin; exact absurd ⟨.N x y b, by simp, hv⟩ hne; rfl
      have h3 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h4 : fn u.toFin v.toFin b.toFin = false := by cases hv : fn u.toFin v.toFin b.toFin; rfl; exact absurd ⟨.P u v b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inl ⟨a.toFin, b.toFin, x.toFin, y.toFin, u.toFin, v.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxy, H.lt_of_ltb hyb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvb, h1, h2, h3, h4⟩)))
    · cases hs
  | j35 a b x u v w =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxb⟩, hau⟩, huv⟩, hvw⟩, hwb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin b.toFin = true := by cases hv : fn a.toFin x.toFin b.toFin; exact absurd ⟨.N a x b, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h3 : fn u.toFin v.toFin w.toFin = false := by cases hv : fn u.toFin v.toFin w.toFin; rfl; exact absurd ⟨.P u v w, by simp, hv⟩ hne
      have h4 : fn v.toFin w.toFin b.toFin = false := by cases hv : fn v.toFin w.toFin b.toFin; rfl; exact absurd ⟨.P v w b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inr ⟨a.toFin, b.toFin, x.toFin, u.toFin, v.toFin, w.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvw, H.lt_of_ltb hwb, h1, h2, h3, h4⟩)))
    · cases hs

private def loadInit : CT → Cid → List (List Lit) → CT × Cid
  | ct, idx, [] => (ct, idx)
  | ct, idx, cl :: rest => loadInit (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadInit_sound {fn : C} :
    ∀ cls ct idx, CTValid fn ct → (∀ cl ∈ cls, EvalCl fn cl) → CTValid fn (loadInit ct idx cls).1
  | [], _, _, hct, _ => hct
  | cl :: rest, ct, idx, hct, hev =>
    loadInit_sound rest (ctSet ct idx cl) (cidSucc idx)
      (ctValid_set hct (hev cl (List.Mem.head _)))
      (fun c hc => hev c (List.Mem.tail _ hc))

private def loadSpecs : CT → Cid → List OrigSpec → Option (CT × Cid)
  | ct, idx, [] => some (ct, idx)
  | ct, idx, sp :: rest =>
      match specClause sp with
      | none => none
      | some cl => loadSpecs (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadSpecs_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ sps ct idx ct' idx', CTValid fn ct → loadSpecs ct idx sps = some (ct', idx') → CTValid fn ct'
  | [], ct, idx, ct', idx', hct, hl => by simp [loadSpecs] at hl; obtain ⟨rfl, _⟩ := hl; exact hct
  | sp :: rest, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecs at hl
    cases hsp : specClause sp with
    | none => simp [hsp] at hl
    | some cl =>
      simp only [hsp] at hl
      exact loadSpecs_sound hm hnc rest _ _ ct' idx' (ctValid_set hct (specClause_sound hm hnc hsp)) hl

private inductive SpecTree
  | leaf (xs : List OrigSpec)
  | node (l r : SpecTree)

private def loadSpecTree (ct : CT) (idx : Cid) : SpecTree → Option (CT × Cid)
  | .leaf xs => loadSpecs ct idx xs
  | .node l r =>
      match loadSpecTree ct idx l with
      | none => none
      | some (ct', idx') => loadSpecTree ct' idx' r

private lemma loadSpecTree_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ tr ct idx ct' idx', CTValid fn ct → loadSpecTree ct idx tr = some (ct', idx') → CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', hct, hl => loadSpecs_sound hm hnc xs ct idx ct' idx' hct hl
  | .node l r, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecTree at hl
    cases h1 : loadSpecTree ct idx l with
    | none => simp [h1] at hl
    | some p =>
      simp only [h1] at hl
      exact loadSpecTree_sound hm hnc r p.1 p.2 ct' idx' (loadSpecTree_sound hm hnc l ct idx p.1 p.2 hct h1) hl

private def runSteps : CT → Cid → List (List Lit × List Cid) → Option (CT × Cid × Bool)
  | ct, idx, [] => some (ct, idx, false)
  | ct, idx, (cl, hints) :: rest =>
      match checkStep ct cl hints with
      | false => none
      | true =>
          match cl with
          | [] => some (ct, idx, true)
          | _ :: _ => runSteps (ctSet ct idx cl) (cidSucc idx) rest

private lemma runSteps_sound {fn : C} :
    ∀ st ct idx ct' idx' done, CTValid fn ct →
      runSteps ct idx st = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | [], ct, idx, ct', idx', done, hct, hr => by
    simp [runSteps] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hct
  | (cl, hints) :: rest, ct, idx, ct', idx', done, hct, hr => by
    unfold runSteps at hr
    cases hcs : checkStep ct cl hints with
    | false => simp [hcs] at hr
    | true =>
      simp only [hcs] at hr
      have hev := checkStep_sound hct hcs
      cases cl with
      | nil => obtain ⟨_, hm, _⟩ := hev; exact absurd hm List.not_mem_nil
      | cons l ls => exact runSteps_sound rest _ _ ct' idx' done (ctValid_set hct hev) hr

private inductive StepTree
  | leaf (xs : List (List Lit × List Cid))
  | node (l r : StepTree)

private def runStepTree (ct : CT) (idx : Cid) : StepTree → Option (CT × Cid × Bool)
  | .leaf xs => runSteps ct idx xs
  | .node l r =>
      match runStepTree ct idx l with
      | none => none
      | some (ct', idx', true) => some (ct', idx', true)
      | some (ct', idx', false) => runStepTree ct' idx' r

private lemma runStepTree_sound {fn : C} :
    ∀ tr ct idx ct' idx' done, CTValid fn ct →
      runStepTree ct idx tr = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', done, hct, hr => runSteps_sound xs ct idx ct' idx' done hct hr
  | .node l r, ct, idx, ct', idx', done, hct, hr => by
    unfold runStepTree at hr
    cases h1 : runStepTree ct idx l with
    | none => simp [h1] at hr
    | some p =>
      rcases p with ⟨c1, i1, b1⟩
      simp only [h1] at hr
      have h1s := runStepTree_sound l ct idx c1 i1 b1 hct h1
      cases b1 with
      | true => exact False.elim h1s
      | false => exact runStepTree_sound r c1 i1 ct' idx' done h1s hr

private def checkProof (inits : List (List Lit)) (specs : SpecTree) (st : StepTree) : Bool :=
  let (ct1, i1) := loadInit .e (.k .A .A .A) inits
  match loadSpecTree ct1 i1 specs with
  | none => false
  | some (ct2, i2) =>
      match runStepTree ct2 i2 st with
      | some (_, _, true) => true
      | _ => false

private lemma checkProof_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn)
    {inits : List (List Lit)} {specs : SpecTree} {st : StepTree}
    (hinit : ∀ cl ∈ inits, EvalCl fn cl) (hchk : checkProof inits specs st = true) : False := by
  unfold checkProof at hchk
  have hct1 := loadInit_sound inits .e (.k .A .A .A) (ctValid_e fn) hinit
  cases hs : loadSpecTree (loadInit .e (.k .A .A .A) inits).1 (loadInit .e (.k .A .A .A) inits).2 specs with
  | none => simp [hs] at hchk
  | some p2 =>
    simp only [hs] at hchk
    have hct2 := loadSpecTree_sound hm hnc specs _ _ p2.1 p2.2 hct1 hs
    cases hr : runStepTree p2.1 p2.2 st with
    | none => simp [hr] at hchk
    | some p3 =>
      rcases p3 with ⟨c3, i3, b3⟩
      simp only [hr] at hchk
      cases b3 with
      | false => simp at hchk
      | true => exact runStepTree_sound st p2.1 p2.2 c3 i3 true hct2 hr

open H Lit Cid

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [N J K O], [P G I L], [P O R S], [P J L Q]]

private def sp0 : List (OrigSpec) := [
  .m3F A B D E, .m1F A B D F, .m1T A B D G, .m3T A B D G, .m1F A B E F, .m1T A B E F, .m1F A B E G, .m1F A B E I,
  .m3F A B E I, .m3T A B F G, .m3F A B F I, .m3F A B I L, .m3F A B I Q, .m3F A B L Q, .m1T A D E F, .m1T A D E G,
  .m3T A D E G, .m3T A D E I, .m3T A D F G, .m1T A D F J, .m1F A D G I, .m1F A E G I, .m1T A E G K, .m3F A E I L,
  .m3F A E I Q, .m3F A E L Q, .m1F A F G I, .m3F A F I Q, .m3F A F L O, .m1F A F L Q, .m3F A F L Q, .m3F A F O Q
]
private def sp1 : List (OrigSpec) := [
  .m3F A I K L, .m3F A I L Q, .m3F A L M O, .m3F A L O Q, .m3F A M O Q, .m1F B D E F, .m2F B D E F, .m3F B D E F,
  .m1F B D E G, .m2F B D E G, .m3F B D E G, .m1F B D E I, .m3F B D E I, .m2F B D E L, .m3F B D E L, .m1T B D F G,
  .m1F B D F I, .m3T B D F J, .m1F B D G I, .m3F B D G L, .m1T B D I J, .m3T B D I J, .m2F B D I L, .m2T B E F G,
  .m2F B E F I, .m3T B E F I, .m3F B E F J, .m1F B E F Q, .m3F B E F Q, .m1F B E G I, .m1T B E I J, .m2T B E I J
]
private def sp2 : List (OrigSpec) := [
  .m2F B E I L, .m3F B E I L, .m3F B E I Q, .m1F B E L Q, .m3F B E L Q, .m2T B F I J, .m3T B F I J, .m1F B F I L,
  .m1T B F I L, .m2F B F I L, .m3F B F I L, .m1F B F I Q, .m2F B F L M, .m3F B F L M, .m2F B G L Q, .m3F B G L Q,
  .m2T B I L M, .m3T B I L O, .m1F B I L Q, .m2F B I L Q, .m3F B I L Q, .m3F B I M Q, .m2F B J L M, .m3F B L M O,
  .m3F B L M Q, .m3F B L O Q, .m3F B M O Q, .m1T D E F G, .m2T D E F G, .m3F D E F G, .m3T D E F G, .m1F D E F I
]
private def sp3 : List (OrigSpec) := [
  .m1T D E F I, .m2F D E F I, .m2T D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F K, .m2T D E F K, .m3F D E F K,
  .m3T D E F K, .m3F D E F L, .m2T D E F O, .m1F D E G I, .m3F D E G I, .m1F D E G J, .m2F D E G J, .m2T D E G J,
  .m3F D E G J, .m2T D E G K, .m3T D E G K, .m1F D E G L, .m3F D E G L, .m2T D E G O, .m3T D E G O, .m1T D E I J,
  .m2T D E I J, .m3T D E I J, .m2F D E I L, .m2T D E J K, .m1F D E J L, .m2T D E K O, .m1F D F G I, .m1F D F G J
]
private def sp4 : List (OrigSpec) := [
  .m2F D F G J, .m3F D F G J, .m3T D F G J, .m2T D F G K, .m3T D F G K, .m3F D F G L, .m1T D F I J, .m2T D F I J,
  .m3T D F I J, .m2F D F I L, .m3T D F I M, .m1T D F J K, .m1F D F J L, .m3F D F J L, .m2T D G I J, .m3T D G I J,
  .m2T D G J K, .m3T D G J K, .m3T D J M O, .m3F D L M Q, .m3F D L O Q, .m3F D M O Q, .m1F E F G I, .m1T E F G I,
  .m3F E F G I, .m1F E F G J, .m2F E F G J, .m2T E F G J, .m3F E F G J, .m3T E F G J, .m2T E F G K, .m1T E F I J
]
private def sp5 : List (OrigSpec) := [
  .m1F E F I L, .m1T E F I L, .m2F E F I L, .m2T E F I L, .m3F E F I L, .m3T E F I L, .m2F E F I Q, .m3F E F I Q,
  .m3F E F J K, .m1F E F J L, .m2F E F J L, .m1F E F L Q, .m3F E F L Q, .m1F E F O Q, .m2T E F Q R, .m3T E G I J,
  .m2T E G I L, .m2T E G J K, .m3T E G J K, .m2F E G J L, .m3F E G J L, .m1F E G J M, .m3F E G J M, .m2F E G K M,
  .m2T E G K O, .m1F E G K Q, .m2F E G L M, .m2F E I J L, .m2F E I L M, .m3F E I L M, .m3T E I L M, .m3T E I L O
]
private def sp6 : List (OrigSpec) := [
  .m1F E I L Q, .m2F E I L Q, .m2T E I L Q, .m3F E I L Q, .m3T E I L Q, .m2F E I L T, .m3F E I L T, .m3F E I M Q,
  .m2F E I M T, .m2F E I O Q, .m3F E I O Q, .m2F E I O R, .m3F E I O R, .m2F E I Q T, .m3F E I Q T, .m1T E J K L,
  .m2F E J L M, .m2T E J L Q, .m2T E K M O, .m3T E K M O, .m1F E K O Q, .m3F E L M O, .m1F E L M Q, .m2F E L M Q,
  .m3F E L M Q, .m3F E L M R, .m1F E L O Q, .m3F E L O Q, .m3F E L O R, .m2F E L Q R, .m2T E L Q R, .m3T E L Q R
]
private def sp7 : List (OrigSpec) := [
  .m2T E L Q S, .m1F E M O Q, .m3F E M O Q, .m3F E Q R S, .m3T F G I J, .m2T F G I L, .m2T F G J K, .m3T F G J K,
  .m1F F G J L, .m2F F G J L, .m3F F G J L, .m1F F G J M, .m2F F G J O, .m3F F G J O, .m3T F G J O, .m2T F G K O,
  .m3T F G K O, .m3T F G L O, .m2F F I J L, .m2T F I K M, .m2F F I L M, .m3F F I L M, .m3T F I L M, .m3T F I L O,
  .m1F F I L Q, .m2F F I L Q, .m3F F I L Q, .m2F F I L T, .m3F F I L T, .m3F F I M Q, .m2F F I O Q, .m3F F I O Q
]
private def sp8 : List (OrigSpec) := [
  .m2T F I Q R, .m2F F I Q T, .m2F F J K L, .m2T F J K M, .m3T F J K M, .m2F F J L M, .m3T F J L M, .m1T F J L O,
  .m3T F J M O, .m3T F K L O, .m3T F K M O, .m3F F L M O, .m2F F L M Q, .m3F F L M Q, .m1F F L O Q, .m3F F L O Q,
  .m2F F L Q R, .m2F F L Q T, .m3F F L Q T, .m1F F M O Q, .m3F F M O Q, .m3T F O Q R, .m2F F Q R T, .m1T G I J K,
  .m1T G I J M, .m2T G I J M, .m1T G I J O, .m2T G I K M, .m1T G I L M, .m2T G I L M, .m3T G I L M, .m2T G I L O
]
private def sp9 : List (OrigSpec) := [
  .m3T G I L O, .m1T G I L Q, .m2T G I L T, .m3T G I L T, .m2F G J K L, .m1F G J K M, .m1T G J K M, .m2F G J K M,
  .m2T G J K M, .m3T G J K M, .m2F G J K O, .m3F G J K O, .m3T G J K Q, .m3T G J L M, .m1T G J L O, .m3T G J L O,
  .m3T G J L Q, .m3T G J L R, .m2T G J M O, .m3T G J M O, .m2F G J M Q, .m1T G J O Q, .m2T G J Q R, .m3T G J Q R,
  .m3T G K L O, .m1T G K M O, .m2F G K M O, .m2T G K M O, .m3F G K M O, .m3T G K M O, .m1F G K O Q, .m1F G L M Q
]
private def sp10 : List (OrigSpec) := [
  .m2F G L M Q, .m3F G L M Q, .m3F G L M T, .m1T G M Q R, .m3T G O Q R, .m2F I J K L, .m3F I J K L, .m1F I J K M,
  .m3F I J K M, .m2F I J K O, .m3F I J K O, .m3F I J K Q, .m3F I J K R, .m2F I J L M, .m2F I J L O, .m2T I J L Q,
  .m2F I J L T, .m2F I J M O, .m3T I J M O, .m1F I J M Q, .m2F I J M Q, .m3F I J M Q, .m1F I J O Q, .m1F I J O R,
  .m1F I J O T, .m2F I J Q R, .m3T I K M O, .m3T I K M Q, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1F I L M Q
]
private def sp11 : List (OrigSpec) := [
  .m2F I L M Q, .m2T I L M Q, .m3F I L M Q, .m3T I L M Q, .m3F I L M R, .m1F I L M T, .m2F I L M T, .m3F I L M T,
  .m1T I L O Q, .m3T I L O Q, .m3T I L O T, .m1F I L Q T, .m2F I L Q T, .m3F I L Q T, .m1F I M O Q, .m1T I M O Q,
  .m2T I M O Q, .m3F I M O Q, .m3T I M O Q, .m3F I M O R, .m1F I M Q T, .m2F I O Q T, .m3F I O R T, .m1T J K M O,
  .m2F J K M O, .m3T J K M O, .m1F J K M Q, .m3T J K M Q, .m1F J K O Q, .m3F J K O Q, .m1F J K O R, .m1T J K Q R
]
private def sp12 : List (OrigSpec) := [
  .m3T J K Q R, .m2T J L M O, .m1F J L M Q, .m2T J L M Q, .m3F J L M Q, .m3F J L M R, .m1T J L Q R, .m1T J M O Q,
  .m2F J M O Q, .m2F J M O S, .m2T J M O S, .m3F J M O S, .m3T J M O S, .m1T J M Q R, .m2T J M R S, .m3T J M R S,
  .m3T J O Q R, .m2T J O Q S, .m2F J O Q T, .m3F J O Q T, .m2T J O R S, .m2F J Q R S, .m2T K L Q R, .m1T K M O Q,
  .m2F K M O Q, .m2F K M O S, .m3F K M O S, .m2F K M R S, .m2T K O Q R, .m3T K O Q R, .m2T K O Q S, .m3T K O Q S
]
private def sp13 : List (OrigSpec) := [
  .m2T K O R S, .m2F K Q R S, .m3F K Q R S, .m1F L M O Q, .m2T L M O Q, .m3F L M O R, .m1F L M Q R, .m2F L M Q R,
  .m2T L M Q R, .m3T L M Q T, .m2T L M S T, .m2F L O Q R, .m2F L O Q T, .m2F L O S T, .m2F L Q R S, .m1T M O Q R,
  .m3T M O Q R, .m2T M O Q S, .m3T M O Q S, .m2F M O Q T, .m3F M O Q T, .m2T M O R S, .m3T M O R S, .m2F M O R T,
  .m3F M O R T, .m1F M O S T, .m2F M O S T, .m2F M Q R S, .m3F M Q R S, .m2F M Q S T, .m2F O Q R S, .m3F O Q R S
]
private def sp14 : List (OrigSpec) := [
  .m1F O Q R T, .m2F O Q R T, .m1T O Q S T, .m1T O R S T, .m2F O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G,
  .k5 A B D F J, .k5 A B D F K, .k5 A B D F O, .k5 A B D G J, .k5 A B D G K, .k5 A B D G O, .k5 A B D I J, .k5 A B D J K,
  .k5 A B D K O, .k5 A B E F G, .k5 A B E F K, .k5 A B E G K, .k5 A B E G O, .k5 A B E I J, .k5 A B E J K, .k5 A B E K O,
  .k5 A B F G K, .k5 A B F J K, .k5 A B G J K, .k5 A B G K O, .k5 A B I L M, .k5 A B I L O, .k5 A D E F G, .k5 A D E F K
]
private def sp15 : List (OrigSpec) := [
  .k5 A D E G K, .k5 A D E I J, .k5 A D E J K, .k5 A D E K O, .k5 A D E L O, .k5 A D E M O, .k5 A D F G K, .k5 A D F I J,
  .k5 A D F J K, .k5 A D F L O, .k5 A D G J K, .k5 A D G J O, .k5 A D G K M, .k5 A D G K O, .k5 A D J M O, .k5 A E F J K,
  .k5 A E G J K, .k5 A E G K M, .k5 A E I L O, .k5 A E K M O, .k5 A F G J K, .k5 A F G K M, .k5 A F G R S, .k5 A F I L O,
  .k5 A G I L O, .k5 A G J K M, .k5 A G J O S, .k5 A I M Q R, .k5 B D F G K, .k5 B D F I J, .k5 B D F J K, .k5 B D F K M
]
private def sp16 : List (OrigSpec) := [
  .k5 B D F K O, .k5 B D G J K, .k5 B D G K M, .k5 B D G K O, .k5 B D G M O, .k5 B D I L O, .k5 B D J K M, .k5 B D J M O,
  .k5 B D J O S, .k5 B D K M O, .k5 B D K O T, .k5 B E F G K, .k5 B E F G O, .k5 B E F I J, .k5 B E F J K, .k5 B E F K O,
  .k5 B E G J K, .k5 B E G J O, .k5 B E G K M, .k5 B E G M O, .k5 B E I J M, .k5 B E I L M, .k5 B E I L O, .k5 B E I L Q,
  .k5 B E J M O, .k5 B F G J K, .k5 B F G K M, .k5 B F G M O, .k5 B F I L O, .k5 B F I L Q, .k5 B F I M O, .k5 B F J M O
]
private def sp17 : List (OrigSpec) := [
  .k5 B G I L M, .k5 B G I L O, .k5 B G J K M, .k5 B G J M Q, .k5 B G J O S, .k5 B G L M O, .k5 B I L M O, .k5 B I L M Q,
  .k5 B I L M R, .k5 B I O R S, .k5 B J M Q R, .k5 B L M Q R, .k5 D E F G K, .k5 D E F G O, .k5 D E F I J, .k5 D E F J K,
  .k5 D E F J M, .k5 D E F K M, .k5 D E F K O, .k5 D E F L M, .k5 D E F L O, .k5 D E F L Q, .k5 D E F Q R, .k5 D E G J K,
  .k5 D E G J O, .k5 D E G K M, .k5 D E G K O, .k5 D E G L M, .k5 D E G L O, .k5 D E G M O, .k5 D E I J M, .k5 D E I K M
]
private def sp18 : List (OrigSpec) := [
  .k5 D E I L M, .k5 D E I L O, .k5 D E I L Q, .k5 D E I M O, .k5 D E I Q R, .k5 D E J K M, .k5 D E J K R, .k5 D E J L O,
  .k5 D E J L Q, .k5 D E J M O, .k5 D E J O S, .k5 D E K M O, .k5 D E K O T, .k5 D E K Q R, .k5 D E L M O, .k5 D E M Q R,
  .k5 D E O R S, .k5 D F G J K, .k5 D F G J O, .k5 D F G K M, .k5 D F G K O, .k5 D F G L O, .k5 D F G M O, .k5 D F G O S,
  .k5 D F G Q R, .k5 D F G R S, .k5 D F I K M, .k5 D F I L M, .k5 D F I L O, .k5 D F I L Q, .k5 D F I M O, .k5 D F I M R
]
private def sp19 : List (OrigSpec) := [
  .k5 D F I Q R, .k5 D F J K M, .k5 D F J K Q, .k5 D F J K R, .k5 D F J L Q, .k5 D F J M O, .k5 D F J O S, .k5 D F J Q R,
  .k5 D F J R S, .k5 D F K M O, .k5 D F K O Q, .k5 D F K O R, .k5 D F K Q R, .k5 D F K R S, .k5 D F L M O, .k5 D F M O S,
  .k5 D G I L M, .k5 D G I L O, .k5 D G J K M, .k5 D G J K Q, .k5 D G J K R, .k5 D G J K S, .k5 D G J L O, .k5 D G J L Q,
  .k5 D G J M O, .k5 D G J M S, .k5 D G J O R, .k5 D G J O S, .k5 D G J Q R, .k5 D G J Q S, .k5 D G J R S, .k5 D G K M O
]
private def sp20 : List (OrigSpec) := [
  .k5 D G K O Q, .k5 D G K O R, .k5 D G K O S, .k5 D G K O T, .k5 D G K Q R, .k5 D G K R S, .k5 D G L M O, .k5 D G L Q R,
  .k5 D G M O S, .k5 D G O Q S, .k5 D I L M O, .k5 D I L M Q, .k5 D I M O S, .k5 D J L Q R, .k5 D J L Q T, .k5 D J M O S,
  .k5 D J M Q R, .k5 D J M R S, .k5 D J O Q R, .k5 D J O R S, .k5 D K M Q R, .k5 D K O Q R, .k5 D K O Q S, .k5 D K O R S,
  .k5 E F G J K, .k5 E F G K M, .k5 E F G K O, .k5 E F G L O, .k5 E F I J M, .k5 E F I L M, .k5 E F I L O, .k5 E F I L Q
]
private def sp21 : List (OrigSpec) := [
  .k5 E F I M O, .k5 E F I M R, .k5 E F I Q R, .k5 E F J K M, .k5 E F J L O, .k5 E F J L Q, .k5 E F J M O, .k5 E F J O S,
  .k5 E F J Q R, .k5 E F K L M, .k5 E F K O T, .k5 E F L M O, .k5 E F L Q R, .k5 E F O Q S, .k5 E G I L M, .k5 E G I L O,
  .k5 E G J K M, .k5 E G J K Q, .k5 E G J K R, .k5 E G J L M, .k5 E G J L O, .k5 E G J L Q, .k5 E G J M O, .k5 E G J O S,
  .k5 E G J Q R, .k5 E G J R S, .k5 E G K M O, .k5 E G K O R, .k5 E G L M O, .k5 E G L Q R, .k5 E G M O S, .k5 E G M Q R
]
private def sp22 : List (OrigSpec) := [
  .k5 E G O Q S, .k5 E G O R S, .k5 E I J M O, .k5 E I L M O, .k5 E I L M Q, .k5 E I L M R, .k5 E I L O Q, .k5 E I L Q R,
  .k5 E I M O S, .k5 E I O Q S, .k5 E I O R S, .k5 E J K Q S, .k5 E J K R S, .k5 E J L Q R, .k5 E J L Q T, .k5 E J M O S,
  .k5 E J M Q R, .k5 E J M R S, .k5 E J O Q R, .k5 E J O Q S, .k5 E J O R S, .k5 E K L M O, .k5 E K M Q R, .k5 E K O Q R,
  .k5 E K O Q S, .k5 E K O R S, .k5 E K Q R T, .k5 E L M Q R, .k5 F G I L M, .k5 F G I L O, .k5 F G J K M, .k5 F G J K Q
]
private def sp23 : List (OrigSpec) := [
  .k5 F G J K R, .k5 F G J K S, .k5 F G J L O, .k5 F G J L Q, .k5 F G J M O, .k5 F G J M Q, .k5 F G J M R, .k5 F G J O R,
  .k5 F G J O S, .k5 F G J Q R, .k5 F G J Q S, .k5 F G J R S, .k5 F G K L M, .k5 F G K M O, .k5 F G K Q R, .k5 F G K R S,
  .k5 F G L M O, .k5 F G M O S, .k5 F G M Q R, .k5 F G O Q R, .k5 F G O R S, .k5 F I J M O, .k5 F I L M O, .k5 F I L M Q,
  .k5 F I L M R, .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S, .k5 F I L Q R, .k5 F I M Q R, .k5 F I O R S, .k5 F J K R S
]
private def sp24 : List (OrigSpec) := [
  .k5 F J L M O, .k5 F J L Q R, .k5 F J L Q T, .k5 F J M O S, .k5 F J M Q R, .k5 F J M R S, .k5 F J O Q R, .k5 F J O Q S,
  .k5 F J O R S, .k5 F K L M O, .k5 F K M O T, .k5 F K M Q R, .k5 F K O Q R, .k5 F K O Q S, .k5 F K O R S, .k5 F O R S T,
  .k5 G I J M O, .k5 G I K Q R, .k5 G I L M O, .k5 G I L M Q, .k5 G I L M R, .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S,
  .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L Q T, .k5 G I L R S, .k5 G I M O S, .k5 G I M Q R, .k5 G I M R S
]
private def sp25 : List (OrigSpec) := [
  .k5 G I O Q R, .k5 G I O Q S, .k5 G I O R S, .k5 G J K M S, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K R S, .k5 G J L M O,
  .k5 G J L Q R, .k5 G J L Q S, .k5 G J L Q T, .k5 G J M O Q, .k5 G J M O R, .k5 G J M O S, .k5 G J M Q R, .k5 G J M R S,
  .k5 G J M S T, .k5 G J O Q R, .k5 G J O Q S, .k5 G J O R S, .k5 G J R S T, .k5 G K L M O, .k5 G K M O T, .k5 G K M Q R,
  .k5 G K O Q R, .k5 G K O Q S, .k5 G K O R S, .k5 G L M Q R, .k5 G M O Q S, .k5 G M O R S, .k5 G M R S T, .k5 G O R S T
]
private def sp26 : List (OrigSpec) := [
  .k5 J L M Q R, .k5 J L M R S, .k5 J M O Q R, .k5 J M O Q S, .k5 J M O R S, .k5 J M O S T, .k5 J M Q R T, .k5 J O R S T,
  .k5 K L M O S, .k5 K L M Q R, .k5 K L M Q S, .k5 K L M Q T, .k5 K L M R S, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O R S,
  .k5 K M O S T, .k5 K O R S T, .k5 M O R S T, .k6 A B D E F I, .k6 A B D E F K, .k6 A B D E F L, .k6 A B D E F M, .k6 A B D E F O,
  .k6 A B D E F Q, .k6 A B D E F T, .k6 A B D E G I, .k6 A B D E G L, .k6 A B D E G M, .k6 A B D E I L, .k6 A B D E I M, .k6 A B D E I Q
]
private def sp27 : List (OrigSpec) := [
  .k6 A B D E I S, .k6 A B D E I T, .k6 A B D E J L, .k6 A B D E K O, .k6 A B D E K T, .k6 A B D E L M, .k6 A B D E L Q, .k6 A B D E L T,
  .k6 A B D E M Q, .k6 A B D E M T, .k6 A B D E O Q, .k6 A B D E O R, .k6 A B D E Q R, .k6 A B D E Q T, .k6 A B D F G I, .k6 A B D F I L,
  .k6 A B D F I Q, .k6 A B D F J L, .k6 A B D F L Q, .k6 A B D G I Q, .k6 A B D G J L, .k6 A B D G J O, .k6 A B D I L Q, .k6 A B D I L T,
  .k6 A B D I M Q, .k6 A B D I M T, .k6 A B D I Q T, .k6 A B E F G I, .k6 A B E F I M, .k6 A B E F I T, .k6 A B E F L Q, .k6 A B E F L T
]
private def sp28 : List (OrigSpec) := [
  .k6 A B E F M T, .k6 A B E F Q T, .k6 A B E F R T, .k6 A B E G J L, .k6 A B E G M Q, .k6 A B E I L Q, .k6 A B E I L T, .k6 A B E I M Q,
  .k6 A B E I M T, .k6 A B E I Q T, .k6 A B E I S T, .k6 A B E J M Q, .k6 A B E L M Q, .k6 A B E L M T, .k6 A B E L Q T, .k6 A B E O R T,
  .k6 A B F I L Q, .k6 A B F I L T, .k6 A B F L M Q, .k6 A B F Q R S, .k6 A B I L M Q, .k6 A B I L M T, .k6 A B I L Q T, .k6 A B I Q R S,
  .k6 A B L M O R, .k6 A B L Q R S, .k6 A B Q R S T, .k6 A D E F G I, .k6 A D E F I L, .k6 A D E F I M, .k6 A D E F I Q, .k6 A D E F L Q
]
private def sp29 : List (OrigSpec) := [
  .k6 A D E F L T, .k6 A D E F M Q, .k6 A D E F M T, .k6 A D E F Q R, .k6 A D E F Q T, .k6 A D E F R T, .k6 A D E G I Q, .k6 A D E G I T,
  .k6 A D E I L T, .k6 A D E I M Q, .k6 A D E I M T, .k6 A D E I Q R, .k6 A D E I Q S, .k6 A D E I Q T, .k6 A D E I S T, .k6 A D E L Q T,
  .k6 A D F G I M, .k6 A D F I L Q, .k6 A D F I M T, .k6 A D F I Q T, .k6 A D G I S T, .k6 A D G L M T, .k6 A D I L M Q, .k6 A D I L M T,
  .k6 A E F I L Q, .k6 A E F I L T, .k6 A E F Q R S, .k6 A E F R S T, .k6 A E I L M Q, .k6 A E I L M T, .k6 A E I L Q T, .k6 A E I M Q T
]
private def sp30 : List (OrigSpec) := [
  .k6 A E I O R T, .k6 A E I Q R S, .k6 A E L M O Q, .k6 A E L O S T, .k6 A E Q R S T, .k6 A F I L M Q, .k6 A F I L M T, .k6 A F I L Q T,
  .k6 A F I M Q T, .k6 A F I O R T, .k6 A F J M Q T, .k6 A F L M O Q, .k6 A F L O Q T, .k6 A F Q R S T, .k6 A G I M Q T, .k6 A I J K O R,
  .k6 A I J M R T, .k6 A I J O R T, .k6 A I L M Q T, .k6 A I L Q R S, .k6 A I M O Q T, .k6 A I M O S T, .k6 A I M Q R S, .k6 A I Q R S T,
  .k6 A L M O S T, .k6 A L Q R S T, .k6 A M Q R S T, .k6 B D E F G I, .k6 B D E F G L, .k6 B D E F I L, .k6 B D E F I M, .k6 B D E F I Q
]
private def sp31 : List (OrigSpec) := [
  .k6 B D E F I S, .k6 B D E F I T, .k6 B D E F J L, .k6 B D E F K L, .k6 B D E F K O, .k6 B D E F L M, .k6 B D E F L Q, .k6 B D E F L T,
  .k6 B D E F M T, .k6 B D E F O Q, .k6 B D E F Q T, .k6 B D E G I M, .k6 B D E G I Q, .k6 B D E G I S, .k6 B D E G I T, .k6 B D E G J L,
  .k6 B D E G J M, .k6 B D E G J O, .k6 B D E G K O, .k6 B D E I L M, .k6 B D E I L Q, .k6 B D E I L R, .k6 B D E I L T, .k6 B D E I M Q,
  .k6 B D E I M T, .k6 B D E I Q T, .k6 B D E J M Q, .k6 B D E K O R, .k6 B D E L M Q, .k6 B D E L M T, .k6 B D E L O Q, .k6 B D E L Q T
]
private def sp32 : List (OrigSpec) := [
  .k6 B D E L S T, .k6 B D E O R T, .k6 B D E Q R S, .k6 B D E Q S T, .k6 B D F G I M, .k6 B D F G I Q, .k6 B D F G I T, .k6 B D F G J L,
  .k6 B D F G J O, .k6 B D F G K O, .k6 B D F I L Q, .k6 B D F I L T, .k6 B D F I M Q, .k6 B D F I M T, .k6 B D F I Q T, .k6 B D F I S T,
  .k6 B D F J O Q, .k6 B D F L M T, .k6 B D F L Q T, .k6 B D F O Q T, .k6 B D G I M T, .k6 B D G J L M, .k6 B D G J M Q, .k6 B D I J K L,
  .k6 B D I L M Q, .k6 B D I L M T, .k6 B D I L Q R, .k6 B D I L Q T, .k6 B D I L R S, .k6 B D I M Q T, .k6 B D I O Q T, .k6 B D I O R T
]
private def sp33 : List (OrigSpec) := [
  .k6 B D I Q R S, .k6 B D L O R T, .k6 B D L O S T, .k6 B E F I L Q, .k6 B E F I L T, .k6 B E F L M Q, .k6 B E F Q R S, .k6 B E G J M Q,
  .k6 B E I L M Q, .k6 B E I L M T, .k6 B E I L Q T, .k6 B E I M Q T, .k6 B E I O Q T, .k6 B E I O R T, .k6 B E J M Q T, .k6 B E L M O Q,
  .k6 B E L O R T, .k6 B E L O S T, .k6 B E Q R S T, .k6 B F G J M Q, .k6 B F I J K L, .k6 B F I L M Q, .k6 B F I L M T, .k6 B F I L Q T,
  .k6 B F I M O Q, .k6 B F I M Q T, .k6 B F I Q R S, .k6 B F J M Q T, .k6 B F L M O Q, .k6 B F L M O R, .k6 B F L M Q T, .k6 B F L O S T
]
private def sp34 : List (OrigSpec) := [
  .k6 B F Q R S T, .k6 B I J K O R, .k6 B I J M Q T, .k6 B I J O Q T, .k6 B I L M Q T, .k6 B I L Q R S, .k6 B I M O S T, .k6 B I Q R S T,
  .k6 B L M O Q T, .k6 B L Q R S T, .k6 B M Q R S T, .k6 D E F L Q T, .k6 D E I L Q T, .k6 D E Q R S T, .k6 D F I J K L, .k6 D F I L Q T,
  .k6 D F L O S T, .k6 D I J K O R, .k6 D I J M Q T, .k6 D I J M R T, .k6 D I J O R T, .k6 D I J O S T, .k6 D I L Q R S, .k6 D I Q R S T,
  .k6 D L M O Q T, .k6 D L Q R S T, .k6 D M Q R S T, .k6 E F G I M Q, .k6 E F G J K L, .k6 E F G J L M, .k6 E F G J M Q, .k6 E F G L M T
]
private def sp35 : List (OrigSpec) := [
  .k6 E F G L Q T, .k6 E F I J K L, .k6 E F I L M Q, .k6 E F I L M T, .k6 E F I L Q T, .k6 E F I L R S, .k6 E F I L S T, .k6 E F I M Q T,
  .k6 E F I O Q T, .k6 E F I O R T, .k6 E F I Q R S, .k6 E F J L M T, .k6 E F J L R S, .k6 E F J M Q T, .k6 E F J M R T, .k6 E F L O Q T,
  .k6 E F L O R T, .k6 E F L O S T, .k6 E F Q R S T, .k6 E G J L M T, .k6 E G J M Q T, .k6 E G J O S T, .k6 E G J Q R S, .k6 E G L M Q T,
  .k6 E G L O R T, .k6 E G L Q R S, .k6 E G M O Q T, .k6 E I J K O R, .k6 E I J M Q T, .k6 E I J M R T, .k6 E I J O Q T, .k6 E I J O R T
]
private def sp36 : List (OrigSpec) := [
  .k6 E I L M O R, .k6 E I L M Q T, .k6 E I L Q R S, .k6 E I L Q S T, .k6 E I L R S T, .k6 E I M O Q T, .k6 E I M O R T, .k6 E I M O S T,
  .k6 E I M Q R S, .k6 E I M R S T, .k6 E I Q R S T, .k6 E J Q R S T, .k6 E K Q R S T, .k6 E L M O Q T, .k6 E L M O R T, .k6 E L M O S T,
  .k6 E L M R S T, .k6 E L Q R S T, .k6 E M Q R S T, .k6 E O Q R S T, .k6 F G J M S T, .k6 F I J K M O, .k6 F I J K O R, .k6 F I J O R T,
  .k6 F I J O S T, .k6 F I L M Q T, .k6 F I L Q R S, .k6 F I M O S T, .k6 F I M R S T, .k6 F I Q R S T, .k6 F L M O Q T, .k6 F L M O R T
]
private def sp37 : List (OrigSpec) := [
  .k6 F L M O S T, .k6 F L M R S T, .k6 F L Q R S T, .k6 F M Q R S T, .k6 G I M O S T, .k6 G J Q R S T, .k6 G K M O S T, .k6 I J K M O Q,
  .k6 I J K M R S, .k6 I J K O Q T, .k6 I J K O R T, .k6 I J K O S T, .k6 I J K Q R S, .k6 I J K R S T, .k6 I J L O R T, .k6 I J M O Q T,
  .k6 I J M O R T, .k6 I J M O S T, .k6 I J M Q R S, .k6 I J M R S T, .k6 I J Q R S T, .k6 I L M Q R S, .k6 I L Q R S T, .k6 I M Q R S T,
  .k6 I O Q R S T, .k6 L M Q R S T, .k6 L O Q R S T, .k6 M O Q R S T, .j44 A G B E D F, .j44 A G B F D E, .j44 A G E F B D, .j44 A I B D F G
]
private def sp38 : List (OrigSpec) := [
  .j44 A I B E D F, .j44 A I B E D G, .j44 A I B F D E, .j44 A I B F D G, .j44 A I D E F G, .j44 A I E F D G, .j35 A I B B D F, .j35 A I B D E F,
  .j35 A I B D E G, .j35 A I E B D F, .j35 A I E B D G, .j35 A I E B F G, .j35 A I E D F G, .j35 A I F B D E, .j35 A I F B D G, .j44 A J B D F G,
  .j44 A J B E D F, .j44 A J B F D E, .j44 A J B I D E, .j44 A J E F B D, .j44 A J E F D G, .j44 A J E I B D, .j44 A J E I D F, .j44 A J F I D E,
  .j44 A J F I D G, .j35 A J E B D F, .j35 A J I B D E, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I B E G, .j35 A J I E F G, .j44 A K B G D E
]
private def sp39 : List (OrigSpec) := [
  .j44 A K E F B D, .j44 A K E G B D, .j35 A K I B D E, .j44 A L B D G J, .j44 A L B F G J, .j35 A L B D E J, .j35 A L E B D J, .j35 A L E F G J,
  .j35 A L F B D J, .j35 A L F D E J, .j35 A L F D G J, .j35 A L I B D E, .j35 A L I B D G, .j35 A L I B E F, .j35 A L I B E J, .j35 A L I B F J,
  .j35 A L I B G J, .j35 A L I D E F, .j35 A L I D E J, .j35 A L I D G J, .j35 A L I D G K, .j35 A L I E F J, .j35 A L I E G J, .j44 A M B F D G,
  .j44 A M E I D G, .j44 A M F I D G, .j44 A M I L F G, .j35 A M I B D G, .j35 A M I F G L, .j35 A M L D E G, .j35 A M L I J K, .j44 A O D I G J
]
private def sp40 : List (OrigSpec) := [
  .j44 A O I L G K, .j35 A O L B D G, .j35 A O L B D K, .j35 A O L I J K, .j35 A O M I J K, .j35 A Q B D E F, .j35 A Q B D E I, .j35 A Q B D E L,
  .j35 A Q B D F L, .j35 A Q B E I L, .j35 A Q B F I L, .j35 A Q E B D F, .j35 A Q E B D I, .j35 A Q E B D L, .j35 A Q E B F L, .j35 A Q E D F I,
  .j35 A Q E D F L, .j35 A Q E F G I, .j35 A Q E F I L, .j35 A Q E I J M, .j35 A Q F B D E, .j35 A Q F B E I, .j35 A Q F B E L, .j35 A Q F D E L,
  .j35 A Q F D I L, .j35 A Q F E I L, .j35 A Q I B D E, .j35 A Q I B E G, .j35 A Q I I J K, .j35 A Q L B D E, .j35 A Q L B E I, .j35 A Q L B F I
]
private def sp41 : List (OrigSpec) := [
  .j35 A Q L D E F, .j35 A Q L D E I, .j35 A Q L D E M, .j35 A Q L D I M, .j35 A Q L E F I, .j35 A Q L E I M, .j35 A Q L E I O, .j35 A Q L E J M,
  .j35 A Q L I J K, .j35 A Q L I J M, .j35 A Q L I J O, .j35 A Q M B D E, .j35 A Q M B I L, .j35 A Q M D E F, .j35 A Q M D I L, .j35 A Q M E I L,
  .j35 A Q M F I L, .j35 A Q M I J K, .j35 A Q M I J O, .j44 B I E F D G, .j35 B I E D F G, .j35 B I F D E G, .j44 B J E F D G, .j44 B J E I D F,
  .j44 B J E I D G, .j44 B J E I F G, .j44 B J F I D E, .j44 B J F I D G, .j44 B J F I E G, .j35 B J E D F G, .j35 B J I D E F, .j35 B J I D E G
]
private def sp42 : List (OrigSpec) := [
  .j35 B J I D F G, .j44 B K E F D G, .j44 B K E G D F, .j44 B K E J F G, .j44 B K F J D G, .j44 B K G J D E, .j44 B K G J D F, .j44 B L D F G J,
  .j35 B L E D F I, .j35 B L E D F J, .j35 B L E D G J, .j35 B L F D G J, .j35 B L F E G J, .j35 B L I D E F, .j35 B L I D E G, .j35 B L I D E J,
  .j35 B L I D E K, .j35 B L I D F G, .j35 B L I D F J, .j35 B L I D F K, .j35 B L I D G J, .j35 B L I D G K, .j35 B L I E F J, .j35 B L I E G J,
  .j44 B M D I F J, .j44 B M D L F J, .j44 B M E G D K, .j44 B M E I D G, .j44 B M E I D J, .j44 B M E L D J, .j44 B M F I D G, .j44 B M F L D J
]
private def sp43 : List (OrigSpec) := [
  .j44 B M I L D E, .j44 B M I L D K, .j44 B M I L E G, .j44 B M I L E K, .j44 B M I L G J, .j44 B M I L G K, .j35 B M I D E G, .j35 B M I D E L,
  .j35 B M I D F J, .j35 B M I D J L, .j35 B M I E G J, .j35 B M I E J L, .j35 B M L D E F, .j35 B M L D E G, .j35 B M L D E I, .j35 B M L D E J,
  .j35 B M L D F J, .j35 B M L D G J, .j35 B M L E G J, .j35 B M L F G J, .j35 B M L I J K, .j44 B O E I F G, .j44 B O E I G J, .j44 B O F I D J,
  .j44 B O I L D E, .j44 B O I L D J, .j35 B O E I J K, .j35 B O L D E G, .j35 B O L D E J, .j35 B O L D E K, .j35 B O L D F J, .j35 B O L D F K
]
private def sp44 : List (OrigSpec) := [
  .j35 B O L E F K, .j35 B O L E I K, .j35 B O L I J K, .j35 B O M D E J, .j35 B O M D E K, .j35 B O M I J K, .j44 B Q E I I L, .j44 B Q F I I L,
  .j35 B Q E D G I, .j35 B Q E D I L, .j35 B Q E F I L, .j35 B Q F D E I, .j35 B Q F D E L, .j35 B Q F D I L, .j35 B Q F E I L, .j35 B Q G D F I,
  .j35 B Q I D E F, .j35 B Q I D E G, .j35 B Q I D E I, .j35 B Q I D E K, .j35 B Q I F I L, .j35 B Q I G J M, .j35 B Q L D E F, .j35 B Q L D E G,
  .j35 B Q L D E I, .j35 B Q L D E K, .j35 B Q L D F I, .j35 B Q L D F J, .j35 B Q L D G J, .j35 B Q L D I L, .j35 B Q L D I M, .j35 B Q L D I O
]
private def sp45 : List (OrigSpec) := [
  .j35 B Q L D J M, .j35 B Q L E F I, .j35 B Q L E G J, .j35 B Q L E I M, .j35 B Q L E J M, .j35 B Q L F G J, .j35 B Q L F I L, .j35 B Q L F I M,
  .j35 B Q L F I O, .j35 B Q L F J M, .j35 B Q L G J M, .j35 B Q L I J K, .j35 B Q L I J M, .j35 B Q L I J O, .j35 B Q L I M O, .j35 B Q M D E G,
  .j35 B Q M D E I, .j35 B Q M D E L, .j35 B Q M D G J, .j35 B Q M D I L, .j35 B Q M E I L, .j35 B Q M F I L, .j35 B Q M I J K, .j35 B R Q D E I,
  .j35 B R Q D E L, .j35 B R Q D I L, .j35 B R Q D I M, .j35 B R Q E G J, .j35 B R Q E I M, .j35 B R Q E J M, .j35 B R Q F G J, .j35 B R Q F I L
]
private def sp46 : List (OrigSpec) := [
  .j35 B R Q F I O, .j35 B R Q F J M, .j35 B R Q F M O, .j35 B R Q I J K, .j35 B R Q L M O, .j44 B T F Q E F, .j44 D J E I F G, .j44 D J F I E G,
  .j44 D K E F F G, .j44 D K E G I J, .j44 D K E J F G, .j44 D K F G I J, .j44 D L E F G J, .j35 D L E F G J, .j35 D L E F G K, .j35 D L E G J K,
  .j35 D L E I J K, .j35 D L F I J K, .j35 D L I F G J, .j44 D M E I F G, .j44 D M E I F J, .j44 D M E I F K, .j44 D M E I G J, .j44 D M E I G K,
  .j44 D M E I J K, .j44 D M E L F G, .j44 D M E L F J, .j44 D M E L F K, .j44 D M E L G J, .j44 D M E L G K, .j44 D M F I E G, .j44 D M F I G J
]
private def sp47 : List (OrigSpec) := [
  .j44 D M F I G K, .j44 D M F L E J, .j44 D M F L G J, .j44 D M F L G K, .j44 D M G L F K, .j44 D M I L F J, .j44 D M I L F K, .j44 D M I L G J,
  .j44 D M I L G K, .j44 D M I L J K, .j35 D M E F G L, .j35 D M I F G J, .j35 D M I F J L, .j35 D M L I J K, .j44 D O E F G J, .j44 D O E I F G,
  .j44 D O E I F K, .j44 D O E I G J, .j44 D O E I G K, .j44 D O E L F G, .j44 D O E L F J, .j44 D O E L F K, .j44 D O E L G J, .j44 D O E L G K,
  .j44 D O E M G J, .j44 D O F I G J, .j44 D O F I G K, .j44 D O F L G J, .j44 D O F L G K, .j44 D O G J F K, .j44 D O G K E G, .j44 D O G K J K
]
private def sp48 : List (OrigSpec) := [
  .j44 D O G L F K, .j44 D O I L E J, .j44 D O I L F G, .j44 D O I L F J, .j44 D O I L F K, .j44 D O I L G J, .j44 D O I L G K, .j44 D O I L J K,
  .j44 D O I M F G, .j44 D O I M F J, .j44 D O I M F K, .j44 D O I M G J, .j44 D O I M G K, .j44 D O J M F K, .j44 D O J M G K, .j35 D O E F G J,
  .j35 D O E I J K, .j35 D O F I J K, .j35 D O I F G J, .j35 D O I F J M, .j35 D O L F G J, .j35 D O L F G K, .j35 D O L I J K, .j35 D O M I J K,
  .j44 D Q E F I L, .j44 D Q E L G J, .j44 D Q E L G K, .j44 D Q E L G M, .j44 D Q E L J M, .j44 D Q E L K M, .j44 D Q E L K O, .j44 D Q E M G J
]
private def sp49 : List (OrigSpec) := [
  .j44 D Q J L F O, .j44 D Q J L G O, .j35 D Q E F I L, .j35 D Q E F J M, .j35 D Q E F J O, .j35 D Q E G J M, .j35 D Q E I L M, .j35 D Q E I M O,
  .j35 D Q E L M O, .j35 D Q I G J M, .j35 D Q I G K O, .j35 D Q I I J K, .j35 D Q L F J M, .j35 D Q L I J K, .j35 D Q L I J O, .j35 D Q L I M O,
  .j35 D Q M I J K, .j44 D R E L J M, .j44 D R E L J O, .j44 D R E M G J, .j44 D R E Q G J, .j44 D R E Q I J, .j44 D R E Q J K, .j44 D R E Q J M,
  .j44 D R E Q J O, .j44 D R F J G O, .j44 D R F Q J K, .j44 D R F Q J M, .j44 D R G J F O, .j44 D R I M G J, .j44 D R I Q G J, .j44 D R L Q G J
]
private def sp50 : List (OrigSpec) := [
  .j35 E L F F G J, .j35 E L F G J K, .j35 E L F I J K, .j35 E L I F G J, .j35 E L I F G K, .j35 E L I G J K, .j35 E L I I J K, .j44 E M F I G J,
  .j44 E M F I G K, .j44 E M F I J K, .j44 E M F L G J, .j44 E M F L G K, .j44 E M F L J K, .j44 E M G L F J, .j44 E M G L F K, .j44 E M I L F G,
  .j44 E M I L F J, .j44 E M I L F K, .j44 E M I L G J, .j44 E M I L G K, .j44 E M I L J K, .j35 E M F G J L, .j35 E M I F G J, .j35 E M I F J K,
  .j35 E M I F J L, .j35 E M I G J L, .j35 E M L F G J, .j35 E M L F G K, .j35 E M L F J K, .j35 E M L I J K, .j44 E O F I G J, .j44 E O F I G K
]
private def sp51 : List (OrigSpec) := [
  .j44 E O F I J K, .j44 E O F J G K, .j44 E O F L G J, .j44 E O F L G K, .j44 E O F L J K, .j44 E O F M G J, .j44 E O G J F K, .j44 E O G J J K,
  .j44 E O G L F J, .j44 E O G L F K, .j44 E O G M F J, .j44 E O G M F K, .j44 E O I L F J, .j44 E O I L F K, .j44 E O I L G J, .j44 E O I L G K,
  .j44 E O I L J K, .j44 E O I L L M, .j44 E O I M F G, .j44 E O I M F J, .j44 E O I M G J, .j44 E O J L G K, .j44 E O J M F J, .j44 E O L M G J,
  .j35 E O F I J K, .j35 E O I F G J, .j35 E O L F G J, .j35 E O L F G K, .j35 E O L F I K, .j35 E O L F J K, .j35 E O L F J M, .j35 E O L I J K
]
private def sp52 : List (OrigSpec) := [
  .j35 E O M I J K, .j44 E Q F I J M, .j44 E Q F L G J, .j44 E Q F L G K, .j44 E Q F L G M, .j44 E Q F L G O, .j44 E Q F L I O, .j44 E Q F L J K,
  .j44 E Q F L J M, .j44 E Q F L K M, .j44 E Q F L K O, .j44 E Q F M G J, .j44 E Q F M I L, .j44 E Q G L F K, .j44 E Q G L F O, .j44 E Q G L K M,
  .j44 E Q G L K O, .j44 E Q I J I L, .j44 E Q I L F G, .j44 E Q I L F J, .j44 E Q I L G J, .j44 E Q I L G M, .j44 E Q I L J M, .j44 E Q I M F J,
  .j44 E Q I M G J, .j44 E Q J L F O, .j44 E Q J L G K, .j44 E Q J L I L, .j44 E Q J M I L, .j44 E Q L M F J, .j44 E Q L M G J, .j35 E Q F F I L
]
private def sp53 : List (OrigSpec) := [
  .j35 E Q F F L O, .j35 E Q F G I M, .j35 E Q F G J M, .j35 E Q F G J O, .j35 E Q F G M O, .j35 E Q F I L M, .j35 E Q F I M O, .j35 E Q F L M O,
  .j35 E Q G F J M, .j35 E Q I F I L, .j35 E Q I F J M, .j35 E Q I F J O, .j35 E Q I G I M, .j35 E Q I G J M, .j35 E Q I G L M, .j35 E Q L F G J,
  .j35 E Q L F I L, .j35 E Q L F I M, .j35 E Q L F I O, .j35 E Q L F J M, .j35 E Q L F J O, .j35 E Q L G J M, .j35 E Q L G J O, .j35 E Q L I J K,
  .j35 E Q L I J M, .j35 E Q L I J O, .j35 E Q L I M O, .j35 E Q M F G J, .j35 E Q M F I L, .j35 E Q M I J K, .j44 E R F L J K, .j44 E R F M G J
]
private def sp54 : List (OrigSpec) := [
  .j44 E R F Q G J, .j44 E R F Q I O, .j44 E R F Q J K, .j44 E R F Q J M, .j44 E R F Q J O, .j44 E R G M F J, .j44 E R G Q F J, .j44 E R G Q J O,
  .j44 E R I L J M, .j44 E R I M G J, .j44 E R I Q F G, .j44 E R I Q F I, .j44 E R I Q F J, .j44 E R I Q F K, .j44 E R I Q G J, .j44 E R I Q G K,
  .j44 E R I Q J K, .j44 E R I Q J M, .j44 E R L Q J K, .j44 E R L Q J O, .j44 E R M Q I O, .j44 E R O Q J K, .j35 E R I G L M, .j35 E R L I M O,
  .j35 E R Q F G J, .j35 E R Q F I L, .j35 E R Q F I M, .j35 E R Q F I O, .j35 E R Q F J K, .j35 E R Q F J M, .j35 E R Q F J O, .j35 E R Q G J M
]
private def sp55 : List (OrigSpec) := [
  .j35 E R Q G J O, .j35 E R Q G M O, .j35 E R Q I J K, .j35 E R Q I J M, .j35 E R Q I L M, .j35 E R Q I L Q, .j35 E R Q I M O, .j35 E R Q L M O,
  .j44 E S O R Q R, .j35 E S I F J R, .j35 E S I G J L, .j35 E S I G J R, .j35 E S I G Q R, .j35 E S I L Q R, .j35 E S Q I J K, .j44 E T O Q I L,
  .j35 E T F I L M, .j35 E T F I L Q, .j35 E T F I O R, .j35 E T F J L M, .j35 E T F J M Q, .j35 E T F L O S, .j35 E T F Q R S, .j35 E T I J L M,
  .j35 E T I J M Q, .j35 E T I L M Q, .j35 E T I Q R S, .j35 E T K Q R S, .j35 E T L F I L, .j35 E T L G M Q, .j35 E T L I L Q, .j35 E T L I M Q
]
private def sp56 : List (OrigSpec) := [
  .j35 E T L I O Q, .j35 E T L I O R, .j35 E T L I O S, .j35 E T L M O S, .j35 E T L Q R S, .j35 E T M I L M, .j35 E T M I L Q, .j35 E T M I O R,
  .j35 E T M L O S, .j35 E T M Q R S, .j35 E T Q I L M, .j35 E T Q I O R, .j35 E T Q L O R, .j35 E T Q L O S, .j35 E T Q L R S, .j35 E T Q M R S,
  .j35 F L I G J K, .j35 F L I I J K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j35 F M I G J L, .j35 F M L I J K, .j44 F O G J J K,
  .j44 F O G J K M, .j44 F O I L G J, .j44 F O I L G K, .j44 F O I L J K, .j44 F O I L K M, .j44 F O I M G J, .j44 F O I M G K, .j44 F O I M J K
]
private def sp57 : List (OrigSpec) := [
  .j44 F O J L G K, .j44 F O J M G K, .j44 F O L M G J, .j35 F O I G J M, .j35 F O I G K M, .j35 F O L G J M, .j35 F O L I J K, .j35 F O M I J K,
  .j44 F Q G L K O, .j44 F Q G M K O, .j44 F Q I L G J, .j44 F Q I L J M, .j44 F Q I L L O, .j44 F Q I M G J, .j44 F Q J L G O, .j44 F Q J L I L,
  .j44 F Q J M G O, .j44 F Q L M G J, .j35 F Q I G J M, .j35 F Q I G L M, .j35 F Q I J K O, .j35 F Q I L M O, .j35 F Q L G J M, .j35 F Q L I J K,
  .j35 F Q L I J M, .j35 F Q L I J O, .j35 F Q L I M O, .j35 F Q M I J K, .j44 F R G J K O, .j44 F R I Q G J, .j44 F R I Q G K, .j44 F R I Q J K
]
private def sp58 : List (OrigSpec) := [
  .j44 F R I Q J M, .j44 F R I Q J O, .j44 F R K M G O, .j44 F R L Q G J, .j44 F R L Q I O, .j44 F R L Q J K, .j44 F R L Q J O, .j44 F R O Q I O,
  .j44 F R O Q J K, .j35 F R Q G J M, .j35 F R Q G M O, .j35 F R Q I J K, .j35 F R Q I L M, .j35 F R Q I L Q, .j35 F R Q I M O, .j35 F R Q L M O,
  .j44 F S I O J M, .j44 F S O Q L O, .j35 F S I L Q R, .j35 F S R I J K, .j35 F T I G J Q, .j35 F T I J L M, .j35 F T I J M Q, .j35 F T I L M Q,
  .j35 F T I Q R S, .j35 F T L I L M, .j35 F T L I L Q, .j35 F T L I M Q, .j35 F T L I O Q, .j35 F T L I O R, .j35 F T L J M Q, .j35 F T L M O S
]
private def sp59 : List (OrigSpec) := [
  .j35 F T L Q R S, .j35 F T M I L Q, .j35 F T M I O R, .j35 F T M L O S, .j35 F T M Q R S, .j35 F T Q I L Q, .j35 F T Q I O R, .j35 F T Q L O S,
  .j35 F T Q L R S, .j35 F T Q M R S, .j35 F T R L O S, .j44 G M I L J K, .j44 G O I L J K, .j44 G O I L J M, .j44 G O I L K M, .j44 G O I L L M,
  .j44 G O J M J K, .j44 G Q I L I M, .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L K O, .j44 G Q I L M O, .j44 G Q I M K O, .j44 G Q J L K O,
  .j44 G Q J L M O, .j44 G Q J M K O, .j44 G R I Q J M, .j44 G R I Q J O, .j44 G R I Q K O, .j44 G R I Q L M, .j44 G R I Q M O, .j44 G R J M M O
]
private def sp60 : List (OrigSpec) := [
  .j44 G R L Q K O, .j44 G R M Q K O, .j44 G S I Q M R, .j35 G S I K Q R, .j35 G S I L Q R, .j35 G S I M Q R, .j44 G T I L M O, .j44 G T I L M Q,
  .j44 G T I L O Q, .j44 G T I L O R, .j44 G T I L O S, .j44 G T I L R S, .j44 G T I M O Q, .j35 G T I J L M, .j35 G T I J M Q, .j35 G T I J O S,
  .j35 G T I L M Q, .j35 G T I Q R S, .j44 I O L M J K, .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M, .j35 I Q L J K M, .j35 I Q L J K O,
  .j35 I Q L J M O, .j35 I Q M J K O, .j44 I R L O J K, .j44 I R L Q J K, .j44 I R M Q J K, .j44 I R M Q J O, .j44 I R O Q J K, .j35 I R L J K O
]
private def sp61 : List (OrigSpec) := [
  .j35 I R Q J K O, .j35 I R Q J M O, .j44 I S M O J K, .j35 I S L J Q R, .j44 I T L O M Q, .j35 I T L J M Q, .j35 I T L J O Q, .j35 I T L J O R,
  .j35 I T L J O S, .j35 I T L J R S, .j35 I T L K M S, .j35 I T L M O Q, .j35 I T L M O R, .j35 I T L M O S, .j35 I T L M R S, .j35 I T L Q R S,
  .j35 I T M J O R, .j35 I T M J O S, .j35 I T M J R S, .j35 I T M Q R S, .j35 I T Q J O R, .j35 I T Q J O S, .j35 I T Q J R S, .j35 I T Q M R S,
  .j35 I T S J K O, .j35 I T S J M O, .j35 I T S L Q R, .j44 J Q L M K O, .j44 J R L Q K L, .j44 J R L Q K O, .j44 J R L Q M O, .j44 J R M Q K O
]
private def sp62 : List (OrigSpec) := [
  .j44 J R O Q M O, .j44 J S O Q Q R, .j35 J S L M Q R, .j44 J T L M O Q, .j44 J T L M O R, .j44 J T L M O S, .j44 J T L M R S, .j44 J T L Q O R,
  .j44 J T L Q O S, .j44 J T L Q Q R, .j44 J T L Q R S, .j44 J T M O O S, .j44 J T M Q O R, .j44 J T M Q O S, .j44 J T M Q R S, .j44 J T R S K O,
  .j44 J T R S M O, .j35 J T L M O Q, .j35 J T L Q R S, .j44 K R O Q M O, .j44 K S O Q Q R, .j44 K S O R Q R, .j44 K T O Q M S, .j44 K T O Q R S,
  .j44 K T O R R S, .j35 L T M Q R S, .j35 L T Q M O R, .j35 L T Q M O S, .j35 L T Q M R S, .j35 L T Q Q R S, .j44 M T O Q R S, .j35 M T S Q R S
]
private def sp63 : List (OrigSpec) := [
  .j35 O T R Q R S, .j35 O T S Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.leaf sp15))))) (.node (.node (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19))) (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27))) (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.leaf sp31)))))) (.node (.node (.node (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.leaf sp35))) (.node (.node (.leaf sp36) (.leaf sp37)) (.node (.leaf sp38) (.leaf sp39)))) (.node (.node (.node (.leaf sp40) (.leaf sp41)) (.node (.leaf sp42) (.leaf sp43))) (.node (.node (.leaf sp44) (.leaf sp45)) (.node (.leaf sp46) (.leaf sp47))))) (.node (.node (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.leaf sp51))) (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.leaf sp55)))) (.node (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.leaf sp59))) (.node (.node (.leaf sp60) (.leaf sp61)) (.node (.leaf sp62) (.leaf sp63))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N D E F,N D F K,N B I L,P F J L,N E I L,N I L Q,N J Q R,P G J L,N F J K,N F G K],[k A A I,k A A K,k A A L,k A A M,k D E Q,k D E L,k D O Q,k J J L,k I M A,k I G A,k D J F,k D T I,k G G T,k I M B,k B R I,k D F F,k E I J]), ([P E F I,P G J L,P I L M,P L M T,P D E F,N J Q R,N E F K,N D F K,N I L Q,P G K O],[k A A I,k A A K,k A A L,k A A M,k F J A,k E I A,k D S M,k J J L,k J D J,k E S K,k A L A,k A M O,k D M G,k B R L,k J E J,k D K L,k D Q G,k G I B,k E T Q,k E M D,k B S R,k F R F]),
  ([P G J L,P D E F,P L M T,P I L M,N J Q R,P G K O,N F L Q,N F I J,N I M O,N E F K,N D F K,N I L Q],[k A A I,k A A K,k A A L,k A A M,k J T A,k A E F,k D O Q,k E D D,k J J L,k D M O,k D M R,k B B Q,k E R E,k F F E,k J I I,k B A B,k G F D,k E T F,k F B S,k D F F,k I A L,k I K T,k D K L,k G F K,k B R L,k E I I,k F R M,k I T R,k D F S]), ([P D E F,P L M T,N F I J,P I L M,P G K O,N L M O,N J Q R,N F L Q,N I M O,N I L Q,N J M O,N B I J,N D E K],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k A J D,k A J F,k A E F,k G F O,k B G J,k E D D,k J T B,k D O D,k D O E,k B G O,k B B Q,k D K F,k D Q D,k E E F,k G F Q,k B B D,k J I D,k E T D,k F B S,k E S S,k I J A,k I A L,k D M O,k B S R,k E R E,k F F E,k F S F,k G F K,k D G F,k B R L,k J A A,k E I I]),
  ([P A B D,P F G J,N E I J,P J L M,P L M T,N F G K,N A I J,P D F J],[k A A K,k A A Q,k F S K,k F S J,k D A L,k D G G,k G R E,k J A F,k E I S]), ([N G J L,P E F G,N I L Q,P I L M,P L M T,N E I J,N B I J,P F K O,N D I J,N F G K,N A I J,P E F J,N J Q R,N L M O],[k A A I,k A A Q,k E E F,k B E R,k D T A,k F J K,k B F F,k D J B,k B F E,k J T E,k B R O,k F D I,k I B B,k B R I,k G F F,k G F R,k F E I,k D I G,k I L T]),
  ([P J L M,P G J L,P L M T],[k A A I,k A A K,k A A L,k A A M,k F K A,k J L M,k D O Q,k J J L,k E T O,k D F F]), ([N F G J,N D F K,P L M T,N D E F,N I L Q,P F J L,P I L M,N J Q R,P G J L,N F J K,N F G K,P F K O,P B D F],[k A A I,k A A L,k A A M,k D T I,k D O Q,k D S M,k J J L,k D G S,k G F B,k F E I,k I J M,k I M B,k J S T,k B S Q,k D F F,k E M D,k F R G]),
  ([N A B D,P L M T,P I L M,N E I J,N J Q R,P G J L,N E M Q,N D E F,N I L Q,P F J L,N F J K,N F G K,P F K O,P G K O,N D I J],[k A A I,k D E L,k B R O,k F D I,k I B B,k I B E,k B R I,k B R L,k J T I,k I G A,k I Q K,k F E I,k D K L,k G F G]), ([P B D F,P G J L,P I L M,P L M T,N D E F,N I L Q,P F J L,N J Q R,N F J K,N F G K,P F K O,P D F I,P A B D,N B D K],[k D E Q,k E J S,k F R I,k D J F,k E Q M,k I M A]),
  ([P F G J,P L M T,P I L M,N E I J,P D F G,P E F G,P G J L],[k A A K,k G R E,k I G A,k F A A]), ([P L Q R,N L M Q,P F K O,P D K O,N E M Q,P G K O,N D I J,N B I J,N A I J,N F I J,N I M O,N J M O,N D E K,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k E S I,k F L S,k F M T,k F Q E,k J S I,k B G J,k B D R,k D J S,k D O Q,k E D A,k E D D,k J J L,k B Q O,k B I O,k A E A,k A S K,k E D S,k I K Q,k B I E,k F Q B,k J T D,k D E O,k F J A,k D I L,k J D J,k J D K,k D E L,k D E Q,k J T F,k J T G,k E A R,k J T J,k E I J,k G A T,k D F F,k J T K,k D A L,k J T L,k D T I,k I M B,k I M O,k E Q M,k E J D,k F R J,k I D I,k D A S]),
  ([P A B D,P E M T,P G J Q,N E M Q,N A E I],[k A A I,k A A K,k A A L,k A A M,k E J I,k D J S,k J J L,k I D Q,k F R J,k D A S]), ([P E I L,P L M T,P I L M,P F K O,N D I J,P G J Q,N E M Q,P D F G],[k A A I,k A A M,k E Q M,k F E I,k J B D,k D S M,k J T O,k G F B,k B R O,k B R I,k F D I,k I B B]),
  ([P L M T,P G J Q,P I L M,N J Q R,P F J L,N I M Q,P E F J,N D E F,N D E K,P F K O,N D I J,N E M Q,P D F G,P I L T],[k A A I,k A A K,k A A L,k A A M,k J T Q,k B J E,k D O Q,k J J L,k D F S,k I J M,k F A G,k A J E,k B S Q,k I M F,k I M G,k D J F,k D F F,k E I J,k F R G,k B R I,k E M D,k G G T]), ([N A B D,N L M T,P O Q T,P F J L,P E F J,P I L Q,P D F G,P F K O,N D I J],[k A A G,k A A I,k A A K,k A A M,k A A O,k B R O,k D S M,k E D G,k B Q O,k B O L,k B Q Q,k F D K,k I A T,k I B B,k E A A,k B R I,k F B B,k G F B,k J L L,k F E J,k D F S,k I J L,k F A G,k E B E,k I I G,k J R A])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N F G J,N E M Q,P I L Q,N I M Q,P O Q T,P F J L,P F K O,N D I J,P I L M,N J Q R,N D E K,P I L T],[k A A I,k A A K,k A A L,k A A M,k D T I,k B J J,k D O Q,k D S M,k J J L,k B O L,k A T F,k D G S,k D M G,k A T E,k E S K,k D E Q,k J T R,k J T S,k E I J,k D F F,k I M G,k E I O,k D F S,k E Q O,k J B E,k J T O]), ([N E I L,P A B D,P G K O,P I L Q,P L Q T,P F G J,P G J L],[k A A I,k A A K,k I G A,k D F S,k F R M,k E R F,k D M O,k J D J,k E I A,k D E L]),
  ([P A B D,P I L Q,P G K O,P L Q T,N F I J,N E I J,P F G J,N F M Q,P G J L],[k A A I,k A A K,k K A A,k E I M,k E Q O,k I L L,k G R E,k E I E,k D E O,k F J B,k D I L,k J D J,k F R I,k D A L]), ([N D E F,N E F G,P I L Q,P L Q T,P G K O,N F I J],[k A A I,k D E L,k D E O,k J D J,k F J B]),
  ([P E I L,P I L Q,P L Q T,P G K O,N F I J,N E M Q,P F G J,N J Q R,P B D G,N E I J,N F M Q],[k A A I,k F E J,k F G L,k I L L,k G F G,k B S S,k D K L,k I Q K,k K A D,k A I Q,k E M T,k D I L,k J I S]), ([P F I L,N F M Q,N J Q R,P D E F,P B D G,N F I J,P I L Q,P L Q T],[k A A I,k A A K,k A A L,k A A M,k F F F,k J I S,k D O Q,k J J L,k G F K,k E T G,k G F D,k D K L,k D F F,k I L K]),
  ([P M Q R,N J M O,P G K O,P F K O,P I Q T,P D K O,P O Q T,P R S T,P E K O,P M O Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k E S J,k F G J,k F I J,k F L T,k F O A,k F Q F,k F Q I,k F Q K,k B G J,k B D R,k E D G,k A E B,k A I J,k A M D,k A S T,k B D B,k B J S,k E D A,k E D R,k B O L,k G B B,k G L B,k G L D,k I D F,k I K R,k J E F,k B I E,k J T M,k F Q B,k E A S,k E D I,k E E G,k B J K,k J T T,k K A B,k B R O,k F D K,k I B E,k B R L,k K A E,k I G A,k I J Q,k K A D,k K A F,k D M O,k J D I,k E S O,k E E S,k J D D,k J E M,k J R A,k D K L,k D Q G,k G I B,k E T Q,k E M D,k B S R,k F R F]), ([N F I L,P D E F,P M Q T,P I M Q,N M Q R,N J Q R,N J M O,P O Q T,N E F K,P G K O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k E G I,k D I L,k D M O,k J D J,k B G J,k D S M,k J J L,k B Q O,k A I Q,k E S S,k A M O,k E S K,k B Q Q,k J I F,k D M G,k J D I,k E E S,k B M A,k F G A,k J O E,k B L T,k G F O,k F A E,k J I B,k D O E,k D Q G,k J I E,k G F Q,k E E O,k B S R,k I G J,k I G T,k F T S,k E R T]),
  ([P I L Q,N A B D,N F I J,N F L M,N J M O,P D E F,P G K O,P F I L,P L Q T,P B D I],[k A A I,k A A K,k A A L,k A A M,k F F F,k J I J,k F D K,k D O Q,k J J L,k E T F,k I B E,k G F D,k B R L,k D F F,k G F K,k I G J,k D K G]), ([P E G J,P G J M,P M Q T,P D E F,N E F I,P I M Q,N F L M],[k A A K,k I G F,k I G J,k J I K,k E T F]),
  ([P G J M,N B L O,P O Q T,P F I L,P M Q T,P D E F,P I M Q,N F L M,N B L M,N M Q R,N I L Q],[k A A I,k A A K,k A A L,k A A M,k E S M,k A T D,k D O Q,k J J L,k J J T,k K A K,k E S L,k D R R,k A O T,k D F F,k D M G,k G J Q,k A O S,k G F D,k G J M,k G K A,k B S T,k D Q Q,k F Q M,k J L F,k E L S]), ([N I L Q,P F I L,N F I J,N J M O,N F L M,P G K M,P D E F,P M Q T,P I J M,N B I J,N M Q R,P O Q T,P I M Q,N B L M,P R S T],[k A A G,k A A I,k A A K,k A A M,k G F O,k E D D,k E D I,k D O E,k F G I,k F M T,k A I I,k K A L,k D Q E,k E E O,k G F Q,k F F K,k J I O,k J O D,k E T F,k I G K,k I L G,k B S R,k D G I,k F R S,k G F J,k E L S]),
  ([P D E F,P M Q T,N M Q R,P G K M,P I J M,P O Q T,P I M Q,P R S T,P J K M,P E K M,P M O Q,P G K O,P F K L],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k B I A,k F O Q,k E G I,k J O B,k A E F,k E T A,k D O Q,k J J L,k F Q B,k B O L,k K A I,k F M I,k E B T,k F G G,k F M O,k G K B,k J D E,k K A M,k B A J,k F F F,k J I J,k B A I,k G F D,k G F J,k E T F,k F B T,k D F F,k D G I,k G T A,k I G J,k D K G,k E E O,k G F K,k J A B,k B R L,k E I I]), ([N B F I,P J M Q,N E L Q,N J M O,N A E F,P E L T,N D E I,P G K M,P M Q T,P M O Q,P O Q T,P D G J,N F I J,N F I M,N B I J],[k A A K,k A G E,k G F K,k D D O,k D D Q,k F L D,k F J M,k G S F,k B R L,k E J F,k F S A,k I D L,k D B F]),
  ([P A B D,P J M Q,P M Q T,N J M O,P G K O,N E L Q,N D F G,P E L T,N A B F],[k A A K,k A A S,k E J F,k B T E,k I D L,k J D S,k B T O,k E R J,k A D A]), ([N G J M,N D I J,P G K O,P M Q T,P F I L,N E L Q,P G K M,P M O Q,P O Q T,N F I J,N F I M,N B I J,N E I J,P E I L,P E F I,P I J M,N M Q R],[k A A K,k F O Q,k E E O,k D K G,k D T B,k J O D,k E Q I,k F A E,k F E B,k J A L,k G R E,k K A Q,k E L S,k K A R,k B R F,k F B K,k A L E,k G S R,k D J D,k B R L,k F J M,k G F E])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P D G J,N D I M,P G K M,P O Q T,P M O S,P G K O,P E I L,P L S T,N A B D,N E L M,P G J M,N B L M],[k A A G,k A A K,k A A O,k G J S,k B Q O,k B R L,k B O T,k I B L,k F L D,k J O K,k G S E,k F A E]), ([N D F I,P I L T,P E I L,N B E F,P D J M,P B D J,N E L M,P G J M,P M O Q,P O Q T,N F I M],[k A A I,k A A L,k A A M,k D I O,k D J S,k J J L,k F L D,k A K O,k G I L,k D G S,k E L E,k I I E,k B R S]),
  ([P I L T,N D I M,P O Q T,P F K O,P M O Q,P F K M,N A B D,P F I L,P E I L,P D J M,P B D J,N E L M,P G J M,N F I M,P E F I],[k A A K,k F E B,k F A E,k K B A,k F B K,k B R I,k G S D,k I B J,k F L D]), ([N A B D,P F I L,P F K O,P F K M,P O Q T,P E I L,P D J M,N E L M,P G J M,P E F I,P G K M,P M O S,P G K O,P L S T,N B L M,P I M Q,P M Q T,N D I J],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k F J E,k F J F,k B R O,k B G J,k J J L,k J J M,k B Q O,k F D M,k B G T,k B O T,k B Q Q,k K A T,k B I A,k A L S,k J O A,k A L R,k D K L,k B R Q,k K B B,k J L G,k J O K,k B F D,k E A A,k J D M,k I B G,k D G S]),
  ([N I L T,N E L M,P A B D,P I M Q,P M Q T,N F I M,N M Q R,N D E I,P M O Q,P O Q T],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k J O K,k F O I,k J L F,k B Q O,k D G A,k D I O,k D T T,k E F I,k E Q Q,k J A Q,k J D O,k F R I,k E J F,k D A L,k G S I]), ([P F I L,P I M Q,P M Q T,N M Q R,P O Q T,P F K O,P F K M,P G K M,P M O S,P G K O,P L S T,P I J M,P R S T,N D E F,P J K M],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k E G I,k J O B,k A T D,k D D S,k J J L,k B Q E,k F M I,k B O L,k B O Q,k E B T,k F G G,k F I G,k F L M,k F M O,k G K B,k G T M,k I I M,k D F A,k J D E,k A M T,k D E O,k F J B,k F J F,k E D I,k F L S,k K A S,k J J T,k D L R,k K B D,k E I M,k K B E,k E Q I,k J A L,k E J F,k G S L,k D A S,k A E T,k F Q O,k E K F,k I I J,k A L I,k D G S,k A L D]),
  ([P D E L,P E G M,N M Q R,P I L T,P M Q T,P E F G,P A B D],[k A A E,k A A K,k E G I,k E J F,k F T K,k A R D,k J A M,k E R T,k A R E,k D T T,k I G Q]), ([N E I L,N D E L,P L M Q,P M Q T,P A B D,P G J M],[k A A I,k A A K,k A A L,k A A M,k D F S,k D O Q,k J J L,k E I S,k E I J,k J A I,k D F F,k D G O,k I G T,k B I O]),
  ([P A B D,P G J M,P O Q T,N F I L,P M O Q,P M Q T,N M Q R,P I L T,P E F G],[k A A E,k A A I,k A A K,k A A L,k A A M,k E G I,k J D K,k D O Q,k D S M,k J J L,k E I J,k D F F,k A Q E,k F K B,k K B G,k E B B,k K B I,k F K S,k E A E,k J B T,k F L M,k D G S,k G S J,k E J O,k D A O]), ([P B D F,N B E G,P D F G,P I L T,P E I L,N F J K,N B L M,P F J M],[k A A I,k A A M,k G J R,k D S M,k B T G,k G F B,k F Q L,k E L E]),
  ([P E I L,N A B D,P O Q T,P F K O,P M O Q,P I L T,N M Q R,P I M Q,P M Q T,P G J M,N F I L],[k A A E,k A A I,k A A K,k A A L,k A A M,k E G I,k F A E,k J D K,k D J S,k D S M,k J J L,k F K S,k A J K,k E A E,k J B T,k D F F,k F G G,k D A B,k D G S,k F K B,k G J T,k F Q Q,k E B B,k F D M,k K B K,k B R G,k B R I,k G S B,k I B J,k F L D]), ([P G J M,P I L T,N M Q R,N D E F,P E F G,P F K O,P O Q T,P M O Q,P M Q T,P I M Q,N F I L],[k A A E,k A A I,k A A L,k A A M,k A A Q,k K B J,k E G I,k J D K,k D S M,k J J L,k K B L,k B L B,k D E Q,k I J M,k B E M,k A J G,k I G A,k A J E,k D G S,k B R I,k F B E,k J L O,k J L R,k E B B,k I G R,k B I O,k F G B,k D T R,k G G S]),
  ([N E I L,P E G M,N M Q R,P E F G,P R S T,P M O Q,P O Q T,N J L M,P F G J],[k A A G,k A A I,k A A Q,k I G A,k E E F,k E E G,k B I O,k F Q E,k I G Q,k I M D,k D T T]), ([P I L T,P M Q T,N F G K,N M Q R,P R S T,P M O Q,P O Q T,P I J M,N J M R,P M O R,N D E F,P F K O,P I M Q,N F I L],[k A A E,k A A I,k A A K,k A A L,k A A Q,k F O Q,k D E L,k E G I,k J D K,k K B M,k B L B,k D E Q,k D Q E,k D T B,k E E O,k J K Q,k F F T,k F G T,k F J M,k F K L,k G F Q,k D J D,k D F M,k K B O,k F A E,k A K F,k G R E,k D G I,k B T E,k D A L,k F E O,k G F F,k F R R,k E L E]),
  ([P M R S,P M S T,P R S T,P L S T,P I Q T,N K O R,P O Q T,N K R S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B M K,k J M A,k E D D,k J J L,k B Q D,k B Q O,k D M F,k D S I,k E B O,k E F J,k F Q J,k E E A,k E E E,k B M J,k B Q E,k B Q I,k B O T,k B B I,k B G G,k A S A,k B B J,k B F M,k B Q A,k F O Q,k F Q A,k K A G,k J M L,k B K B,k K A O,k K B F,k D A F,k J D J,k E R G,k D E L,k K B Q,k B J D,k J L G,k J O D,k J O K,k E A E,k E A A,k E E O,k F I G,k F L M,k I J T,k J B T,k G T M,k F A F,k D G S,k K B E,k I B G,k B R O,k F D M]), ([P M O Q,N D I M,P I M Q,N M Q R,P O Q T,P F K O,P G K O,P L S T,P R S T,N I L M,N G I M,N J L T,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A M,k B Q B,k J R S,k J O K,k F Q K,k J M A,k F O I,k J J L,k J L G,k B Q A,k J L E,k B K F,k B K G,k E B R,k D L L,k B B I,k B M G,k E A A,k B F I,k B B J,k J O D,k D S E,k I B G,k E E O,k K A O,k D G S,k K B F,k J B T])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N A B D,N I L T,P I Q T,P J K R,P O Q T,P M S T,N M Q R,P F K O,P G K O,P L S T,P R S T,N J L T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B J K,k J M L,k J O Q,k J R T,k B G J,k B D R,k E D D,k J J L,k J L G,k B Q O,k E D I,k B I Q,k J J S,k B K Q,k B G I,k J O E,k F Q J,k D Q R,k E D S,k F G I,k F I I,k F L S,k F M T,k D S A,k E B F,k E E T,k A I I,k I E M,k A S K,k I Q F,k B B Q,k J F F,k G K K,k G K L,k B R O,k D F F,k F D O,k G M O,k I I T,k K B S,k E G M,k J M B,k D G D,k D J T,k D S O,k E E A,k I R R,k I B T,k J O J,k F A I,k B R F,k D F Q,k G K O,k G K S,k D I S,k B S D,k J F Q,k F B O,k D I J,k I A I,k I K L,k J I L,k D B M,k E K Q]), ([N I L T,P M S T,P I Q T,P J K R,P O Q T,N M Q R,P F K O,P G K O,P L S T,P R S T,P I J T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B J K,k B G R,k B G J,k B D R,k D O Q,k E D D,k J J L,k J L G,k B Q O,k E D I,k K B T,k J O E,k D L I,k E D S,k E S I,k F L S,k E I J,k E E T,k A E A,k A S K,k D F F,k G A S,k I J O,k D A S,k E I M,k I A E,k G T S,k E J F,k J A R]),
  ([P G J O,P F I L,P R S T,P O Q T,P E O Q,N D E F,P D G J,N D E L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k G T O,k I A E,k G R Q,k F O I,k E D G,k B Q O,k A O M,k A S J,k B O L,k B M Q,k F J T,k F L S,k B M R,k E D I,k E E E,k F J B,k J G K,k D E O]), ([P F I L,P E O Q,P R S T,N D E L,P G K O,N G K M,N D E F,P A B D,P D G J,P O Q T],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k K D B,k B R E,k B G J,k E D G,k E F A,k B Q S,k B O L,k E R S,k F M F,k F S L,k D E O,k D A T,k F J B,k I A F,k E D I,k A S J,k F L S]),
  ([P K M O,N D E F,P G K O,P R S T,P O Q T,P A B D,P J K R,P I L T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k J M B,k A A R,k B G J,k D O Q,k E D D,k J J L,k J J O,k B G O,k E I J,k F Q J,k D J T,k D S O,k D F I,k I J Q,k I K D,k A R E,k E L E,k E I T,k A R D,k D G D,k E J F,k I S D,k K D D,k J D I,k J D J,k E E S,k D D J,k F K O,k G F I]), ([N F I L,P M R T,P A B D,P I J M,N M Q R,P I L T,N D E F,P F K O,P O Q T,P M O Q,P I M Q,P R S T,P M O R,P G K O],[k A A G,k A A I,k A A K,k A A L,k B Q B,k F O Q,k B I A,k J D J,k J D K,k B Q A,k F Q B,k D E L,k D E Q,k K B Q,k K B J,k B L M,k E R R,k F J O,k F K M,k D T B,k F S J,k D J D,k D G I,k F S K,k J A G,k D A L,k E I S,k G R E]),
  ([N D E F,P A B D,P I L T,P O Q T,N M Q R,P L S T,P R S T,P L M Q,P O R T,P J K R],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k J M L,k B G J,k F O J,k D A G,k D O Q,k E D D,k J J L,k B G I,k E B O,k E F J,k E I J,k F Q J,k K D E,k D F F,k B B J,k B F M,k B I J,k B K I,k E G M,k E G Q,k B G F,k B Q B,k F O Q,k B Q A,k B Q F,k E R O,k K D F,k F M I,k K B F,k D R Q,k E D M,k E E M,k A Q D,k E S B,k F L D,k I G T,k F K J,k E I M,k D L G,k G S E,k G A K,k D A S]), ([P G J M,P D E F,N M Q R,P O Q T,P I M Q,P R S T,P G K O,P F K L,P E G J,N G I M],[k A A G,k A A I,k A A L,k A A M,k A A O,k A Q E,k B D I,k B R E,k J J L,k J J M,k B Q O,k B Q S,k B E E,k B E I,k E G B,k E G A,k A Q F,k B Q G,k K A O,k B Q A]),
  ([P E G K,P F O Q,P R S T,N E F T,P L Q T,N E F L,P G K O],[k A A G,k A A I,k A A M,k I J A,k I J Q,k B B O,k I T S,k F M T,k E D I]), ([P A B D,N M Q R,P O Q T,P R S T,P I L T,P L S T,P L M Q,P O R T,P J K R],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K D G,k J M L,k B J J,k F O J,k D O Q,k E D D,k J J L,k B Q O,k E I B,k E I D,k E I F,k E I G,k E I I,k B O L,k D S I,k E F J,k E I J,k F Q J,k D O I,k D O M,k I M S,k D F F,k K D J,k K D I,k D F I,k B D K,k B E G,k J J O,k B G F,k A S A,k E G M,k B Q B,k K A O,k B Q A]),
  ([P D E G,N D F I,P E G J],[k A A A,k A A B,k A A D,k A A K,k G R F,k A O Q,k F F B,k G F D]), ([P D E F,N G K M,P G K O,P R S T,P O Q T,N A B D,P J K R,N J K M,P I L T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k B J J,k A E F,k B G J,k D S M,k E D D,k J J L,k B O L,k B G O,k E S K,k F Q J,k D J T,k D O R,k D M I,k J D J,k J D R,k B A L,k F B K,k E S T,k B A K,k K D L,k D O A,k E T F,k D F I,k J G G,k I J A,k F D A,k B B O,k E R L,k I B S,k F M T,k B R O,k E D I,k E E G,k F D K,k F T J,k I B E,k B T L]),
  ([N E F L,N D E F,P R S T,P D G J],[k A A G,k A A Q,k D F D,k G R L,k F M T,k E E G]), ([N L Q R,P E I L,N G K M,P L Q T,P G K O,P F G J,P E F I],[k A A I,k A A K,k A A M,k A A Q,k E D I,k E E G,k A R A,k F J B,k A Q S,k J D J,k F A Q,k D I A,k G R M]),
  ([P E I L,P D G J,N A B D,P I L T,N F I O,P G M O,P E F I,P G K O,N G K M,P F G J,P R S T,P L Q T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k B F M,k K D Q,k F A E,k E D D,k J M B,k F I I,k F L S,k A M B,k A S K,k I D E,k I K Q,k G R E,k B R F,k D I A,k J D J,k F B K,k F E B,k A L E,k I A J,k D I S,k B R L,k I K M,k G F E]), ([N M O Q,N A B D,P F K O,P I L T,P G K O,P R S T,P O Q T,P J K R],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k B J J,k B D R,k E D D,k J J L,k B Q O,k B O L,k E D S,k E F L,k E G O,k J J O,k J M B,k D J T,k D S O,k K D M,k K D O,k F J Q,k J E E,k D E O,k F J G,k K D R,k A M T,k I J M,k J D L,k D E S])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N F I L,N E I J,P I L T,N A B D,N J M O,N M Q R,P R S T,P M O Q,P O Q T,N J L M,N G M O,N B I J,P M R T,P F K O,P I M Q,P G K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k D Q T,k B Q B,k B F I,k B F J,k J D J,k J M A,k B K F,k F O I,k J D K,k E F M,k B I A,k B Q A,k B B I,k B M F,k F Q B,k D S E,k K A O,k D E L,k D E Q,k K B Q,k K B M,k B L M,k F I A,k F J O,k D Q E,k D T B,k D J D,k G F Q,k D F M,k K B O,k F A E,k A K F,k G R E,k D G I,k B R F,k B T E,k F E O,k G F F,k F R R,k E L E]), ([P L Q R,N A B D,P O Q T,P F K O,P M O Q,P I L T,N J M O,P G K O,N M Q R,P I M Q,P L S T,P R S T,N J L M,P M R T,P L M Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k B Q B,k E B R,k F G I,k F I I,k F L S,k F M T,k F Q E,k J M A,k B K F,k B K G,k B Q A,k A I G,k A M A,k A S G,k B B M,k J K D,k B B I,k J M E,k B B J,k B F M,k G K B,k G T M,k I I M,k J D E,k D S E,k B R O,k K D T,k K A O,k F D M,k D E O,k D F A,k K B F,k F J F,k A M T,k D L L,k D L Q,k E E M,k F A E,k F L D,k K B B,k G S G,k B R Q]),
  ([P E I L,P I L T,N A B D,N J M O,N M Q R,P R S T,P M O Q,P O Q T,N J L M,P M R T,P F K O,P I M Q,P G K O,P I Q T,P I L Q,P L M Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k B Q B,k A R A,k E B R,k F K T,k B J J,k J M A,k F A B,k B K F,k B K G,k F O I,k D J S,k J J L,k B Q A,k A Q S,k D L M,k B O L,k B B I,k B F M,k B M F,k A J K,k F K S,k F A Q,k D S E,k D F F,k E B T,k A K L,k K A O,k F G G,k F L M,k F M O,k D G I,k G K B,k I I M,k J D E,k A Q D,k D E O,k F K J,k F J B,k K D T]), ([P M S T,P O Q T,P R S T,P L S T,P O R T,N K R S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k B M S,k J M A,k B G J,k F O I,k F O J,k B D R,k E D G,k J J L,k B M T,k E B O,k E F J,k E D T,k B O L,k B D F,k E E D,k E E E,k B B I,k B K E,k E B S,k B G K,k B I G,k B K D,k F Q B,k K B R,k B L E,k B Q K,k E G L,k B Q L,k E G J,k B L D,k J M L,k K D A,k K D K,k K D S,k B M G,k B Q B,k B I K,k B K K,k D S E,k E F F,k B Q A,k B Q F,k B G F,k F O Q,k K A O,k K E A,k E D I,k E E G,k K E B,k D F S,k A I R,k F G O,k F G Q,k K A D,k I G A,k K B M,k D T B]),
  ([N E I L,P O Q T,P E G J,N G K M,P G K O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k I J O,k I J Q,k B G J,k B Q O,k D F I,k E E T,k G F Q,k F G A]), ([P E F G,P E I L,P O Q T,P F G J,N G K M,P G K O,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k F I L,k A T B,k B G J,k F O I,k E D D,k E D G,k B Q O,k A M G,k F Q J,k B O L,k J S B,k K D Q,k E E B,k F L S,k A S K,k I Q F,k I K J,k I K K,k E E S,k D I A,k J O E,k G R E,k F A E]),
  ([P I L T,N M O Q,P R S T,P O Q T,P J K R,N M Q R,P L S T,P L M Q,P O R T],[k A A A,k A A L,k A A O,k K D K,k F O J,k E B O,k E F J,k K D S]), ([P O Q T,P O R T,P R S T,P O S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B R E,k B G J,k F O J,k F O K,k B D R,k E D D,k E D G,k J J L,k B Q O,k B R D,k E F J,k J S D,k B M R,k E D T,k F Q J,k B O M,k E D S,k E E B,k E E E,k B K E,k K E D,k B K D,k B O J,k B Q J,k B Q M,k J S Q,k B Q B,k B O I,k E G M,k K E G,k J J O,k J M B,k B J K,k J O E,k J O Q,k D J T,k D O R,k D S O,k E D I,k D R T,k E E S,k K E E,k F G I,k F L S,k F M T,k E T S,k K E F,k A I I,k A S K,k I Q F,k B B Q,k J F F,k A I L,k G K L,k I A E,k I I T,k D G D,k I R R,k F A I,k G T S,k F E L,k J A R,k B S D,k E J F,k B R F,k G F F,k D I S,k J F Q,k F B O,k I A I,k F J G,k J I L,k D B M,k E K Q]),
  ([N G K M,P B D F,N F I J,N E I J,P O R T,N B L Q,P E F L,N A B D,N I Q R,P J K R,P G J O,N D F J,N D E J],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A L F,k B E J,k B D R,k J J L,k B R O,k B F M,k E D T,k J M B,k F D Q,k D A I,k D G D,k D I S,k D J T,k G A Q,k I R R,k J F Q,k G M G,k G M J,k A B S,k I A I,k F J I,k J I M,k D E O,k E M R]), ([N E F I,P E F L,P O R T,P G J O,P E G J,N F I J],[k A A I,k A A K,k A A M,k A A O,k I I O,k D E O,k B D R,k E T F,k E D T,k J I M]),
  ([P L Q R,P F G J,P J K R,N I L T,P O R T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k E S I,k F G I,k F I I,k F L S,k F M T,k J O Q,k J S I,k B G J,k B D R,k E D D,k J J L,k J L I,k B J F,k J O F,k E D T,k A I I,k A M B,k A S K,k B B Q,k D Q S,k B D O,k E D A,k D S B,k E F A,k I K Q,k J E E,k G K K,k F Q I,k G K L,k I D B,k I K J,k J D I,k D F F,k E D O,k I I T,k K E K,k E S M,k F J I,k I O S,k B S O,k D E L,k J D M,k J O L,k E G Q,k J E B,k J M B,k D G D,k D J T,k I R R,k I A E,k G D S,k G T S,k F E M,k J A S,k E J F,k B R F,k G F F,k K E J]), ([P E F I,P I L Q,P O R T,P G J O,N L Q T,P E I L,N E F G,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A M F,k F A B,k B D R,k J J L,k A J L,k E D T,k D M G,k A I L,k F J I,k J D I,k F E A,k I Q L,k B R S,k F L T,k E L D,k E G I,k F I T,k E B T,k J S J,k E G Q,k J M B,k D D T,k D J T,k G K E,k I A I,k J B K,k F B J,k I D T,k B R F,k E J M]),
  ([P A B D,N E F I,P O R T,P R S T,P G J O,P E L Q,N A F I],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k F L S,k F R M,k B D R,k D J S,k E D E,k J J L,k E E G,k E D T,k F R O,k D A S,k G T S,k I T T,k E I I,k D E O,k G R L,k J E E,k F J R]), ([P E F L,P E G J,P G J O,P O R T,N E F I],[k A A A,k A A I,k A A L,k A A M,k K E K,k E D E,k J E E,k F J R]),
  ([P F I J,N L Q T,P O R T,P G J O,P E I L,P I L Q,P B D I,P R S T,P J K R],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k J G K,k J E E,k J E F,k E D F,k J J L,k B Q O,k F F R,k F J T,k J G S,k G L M,k B D A,k I B D,k F O A,k D J T,k E G I,k F M D,k J D E,k I O D,k E G Q,k D L J,k F M Q]), ([N E F G,N I L T,P J K R,P O R T,P E I L,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k J M J,k B G J,k A O R,k B D R,k D J S,k J J L,k J O F,k F K G,k E D T,k D M G,k E F A,k K E L,k B E O,k E D I,k A R A,k B J M,k F A B,k A Q S,k K E M,k A J K,k D F F,k I I O,k K E Q,k E R I,k J I T,k J J E,k I F T,k K E O,k A K I,k B S S,k A K G,k B R O,k F D Q,k K E R,k D E O,k E M T,k E O B,k I I D,k I L L,k F O A,k E F R,k I O D,k E B T,k J S J,k E G Q,k J M B,k D A I,k D G D,k D J T,k G A Q,k I Q T,k I B D,k E R M,k G D G])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N J K M,P D F I,N A B D,P G J O,P O R T,P E F G],[k A A A,k A A I,k A A K,k A A L,k A A M,k B G J,k E D D,k E D E,k J J L,k B G O,k D S O,k B E Q,k I K J,k J D I,k F A O,k F E R,k G R M,k G G G,k B R F]), ([N M Q R,P M O R,N I L T,P O R T,P R S T,N A B D,P D G J,P E I M,P J K R],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k J O L,k J M L,k E G I,k B G J,k B D R,k F A F,k J O F,k E D T,k E F A,k G T S,k I B D,k I B K,k A R L,k A R K,k F A S,k I B R,k B R O,k F D G,k G M O,k E B T,k F G I,k J S J,k E D I,k B J M]),
  ([P D G J,N A B D,P R S T,N I L T,P O R T,P J K R,P E F G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k F O M,k B G J,k F O J,k B D R,k D O Q,k E D D,k J J L,k J L I,k B M S,k J O F,k D M F,k D S I,k E B O,k E F J,k E D T,k A M E,k F Q J,k E A B,k E E D,k E F A,k F I S,k F J I,k I B D,k I A I,k K E T,k B G G,k J M B,k E G M,k E G Q,k F O R,k J O L,k I J T,k K F A,k E S J,k F G J,k F I J,k F L T,k F Q I,k G E S,k A I J,k G Q E,k I E R,k G L B,k B R O,k J T M,k G Q A,k E D I]), ([P M Q R,P I L Q,P E F G,P G J Q,P A D I,P F G O,P R S T],[k A A G,k A A I,k A A L,k A A M,k E S J,k F L T,k J J L,k G E O,k I Q K,k I A T,k D G S]),
  ([P I L Q,P B D I,P E F G,P G J Q,P A D I,P R S T,P M O R,P O R T,N I L T],[k A A E,k A A I,k A A L,k A A M,k A A O,k A A Q,k B J M,k D O Q,k J J L,k J L I,k J R F,k J S J,k A M E,k E A B,k E F A,k E B T,k K F D,k E G I,k E Q E,k F I T,k I A T,k J D I,k D G S]), ([N A B D,N I L T,P R S T,P J K R,P O R T,P E F G],[k A A A,k A A D,k A A G,k A A I,k A A L,k A A M,k A A O,k K F B,k B G L,k J O Q,k B E A,k D A G,k J J L,k J L I,k A L O,k B I I,k B D T,k B T J,k D J T,k E A B,k B R O,k D K L,k A D B,k J M B,k E G Q,k J O L,k K F E,k E D I,k E S I,k J S I,k K E L,k B F T,k B J F,k D G S,k B D L,k E D A,k I B G,k F Q I,k G E A,k E D O]),
  ([P L Q R,P A B D,P O R T,P E I Q,P J K R,N I L T,P R S T],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K E L,k E S I,k F L S,k A A R,k B D R,k E D D,k J J L,k J L I,k G D O,k E D T,k A S K,k D D I,k D G S,k E A B,k G K D,k I A A,k J A S,k E J F]), ([P D F G,N L Q T,P O R T,P R S T,P A B D,P F G O,P I L Q,N D E I,N D E O,P G J O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k G T Q,k I B Q,k B R E,k I A T,k B D R,k D J S,k J J L,k J R I,k B D Q,k E D T,k A K O,k D S O,k D T I,k A T S,k E Q R,k J B F,k J B K,k J M B,k E J I,k J T O,k E J M,k E G Q,k G T J,k F L T,k I D T,k J S J,k E F K,k E A E,k I E E]),
  ([N I L T,P E I L,P R S T,P J K R,P O R T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K E S,k J O Q,k B G J,k B D R,k D J S,k D O Q,k J J L,k J L I,k B Q O,k K F F,k J O F,k E D T,k A M E,k E A B,k E D S,k E I M,k E F A,k F J I,k D G B,k A R I,k K F G,k E J J,k E D I,k B J M,k K F I,k D G S,k I K I,k J D I,k E Q R,k J B K,k F R J,k E J M,k D A S,k I D T,k I A I]), ([P E F G,P G J O,P I L Q,P A B D,P O R T,P I L T,P F G J],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k I K I,k I K J,k F I L,k A T B,k J D I,k B D R,k D J S,k E D E,k A M G,k E D T,k J B L,k E Q R,k F J I,k E J M,k F R J,k I D T,k D A S,k I A I]),
  ([P D G J,P G J O,P O R T,P I L Q,P F I L,P R S T,P A B D,N D E I],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k E K D,k G T S,k F M J,k B D R,k J J L,k A E G,k E E G,k E D T,k D B R,k I T T,k J B K,k E I I,k E J M,k G R L,k I D T,k K E Q,k I A I,k F J I]), ([P G J O,P I L Q,P O R T,P A B D,P R S T,N D E I,P I L T,P F G J],[k A A I,k A A L,k A A M,k A A O,k K F K,k J D I,k B D R,k D J S,k J J L,k K F L,k E D T,k A J K,k D A S,k D F F,k F Q O,k F R O,k E Q G,k E R I,k I I O]),
  ([P I L Q,P A B D,N D F G,P E I L,P O R T,P R S T,P I L T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k E I M,k B G J,k F O J,k J J L,k E F J,k D G S,k K F M,k E F A,k F M F,k J R F,k E Q O,k I T S,k E I I,k D E O,k F J B,k D I L,k J D J,k F R I,k D A L]), ([N F I L,N I L Q,P R S T,P E I L,P I L T,P A B D,N D F G,P G K O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k D D M,k D I M,k D M Q,k E A L,k E A I,k J D J,k A A R,k J D K,k J J L,k E I A,k E S I,k F L S,k J S I,k F Q J,k D A L,k D I A,k E L E,k D G S,k D E Q,k A E A,k A S K,k A E R,k F R I,k J J O,k G B A,k I K Q,k E K F,k E Q M,k E G M,k F S K,k D D B,k D L K,k J B T,k J M G,k F Q I,k D J D,k E E O,k I Q A]),
  ([P D G J,N A E F,N E L Q,P I L T,P A B D,P F I L,N B I J,N I L Q,P I J M,N D E L,N M Q R,N D G K,N E L M,N A I J],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k G S L,k F S L,k B G E,k B Q O,k E E O,k D A T,k A T T,k B Q Q,k I D L,k J J O,k E G M,k J M G,k D B F,k A F B,k F S A,k E K F,k I Q A,k A L I,k D J D,k A L M]), ([P E F I,P A B D,P F G J,P I L T,P F I L,N B I J,N I L Q,P I J M,N D E L,N D G K,P R S T],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k E Q I,k B G J,k B D R,k E D D,k E D I,k J J L,k B Q O,k E S I,k F L S,k J S I,k E D S,k A E A,k A S K,k F J A,k B I E,k G B A,k E B T,k E D A,k F Q B,k A S D,k F Q I,k K F R,k D A S,k D K L,k F Q O,k I O Q])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P A B D,N D F G,P E I L,P I L T,P R S T,P O R T,P E O Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A R E,k K F O,k F M A,k A A R,k E J J,k B G J,k F O J,k A O R,k B D R,k D D S,k E D D,k J J L,k A R D,k E D I,k E L E,k D G R,k B M L,k E F J,k E I K,k E D R,k D G S,k E J F,k F L S,k F M T,k J S I,k A F M,k E L Q,k E E B,k K F Q,k D F F,k B I E,k A S J,k B B Q,k G K J,k I Q F,k J F F,k B A L,k F Q B,k I A F,k A F O,k D D B,k B A K,k K F S,k D B M,k D E O,k E K Q,k E I I,k I J A,k I K T,k I T R,k D B T,k D K L,k E B T,k E D A,k J J O,k A S D,k F Q I,k E G M,k G S L,k J M G,k E E O,k D D G,k I L G]), ([N E F L,P D G J,N I L Q,P E I L,P I L T,P F I L,P R S T,N A B D,P G K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k I F T,k A L Q,k F A E,k B D R,k E D D,k E D I,k B Q O,k A J K,k A K I,k D F O,k F Q J,k F G I,k F M T,k J S I,k E D S,k A I I,k B B Q,k I L E,k I J A,k I J B,k G T T,k D F I,k B R L,k J J O,k G F G,k E G M,k E L E,k F E I,k J M G,k B S E,k E B T,k E D A,k D G I,k A I F,k F Q I,k G O B,k G J S,k E E O]),
  ([P D G J,N D F I,P R S T,N A B D,P O R T,P F I L,P I L T,N I L Q,P E I L],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B A L,k F A E,k F O J,k B D R,k E D D,k E D I,k J J L,k B A K,k E F J,k J S D,k E D T,k F G I,k F I I,k F L S,k F M T,k J S I,k K G A,k E E B,k A I I,k A S K,k E T F,k I E M,k I Q F,k J F F,k A L E,k D F O,k D E O,k F E B,k F J A,k F J I,k E B T,k E D A,k I A J,k A I F,k F Q I,k B R L,k G F E,k G J S,k I K M,k E E O,k D I S,k I Q A,k J M B,k D J D,k E G Q,k F O R]), ([P F I L,N I L Q,P J K R,P R S T,P E I L,P O R T,N A B D,P F G J,P B D F],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K F J,k F O M,k J M K,k B G J,k B D R,k D J S,k E D D,k J J L,k B Q O,k B A L,k F A E,k F B K,k B M S,k F L S,k F M T,k J S I,k F Q J,k E D S,k B A K,k A J K,k K G B,k E E D,k B J E,k B I E,k D F F,k A L S,k B R K,k B T J,k D J T,k J F F,k F Q B,k A L R,k F D B,k A B R,k B G G,k J M B,k D K L,k B R Q,k E G M,k E G Q,k I K T,k I O Q,k J M G,k E M R,k D K G,k D E O,k I Q D,k F E B,k F J A,k B R S,k E D A,k E L E,k F Q I,k D L R,k E D O,k G I L,k I O S,k F L E,k D I O]),
  ([N I L Q,N A B D,P E I L,P R S T,N D F G,P J K R,P O R T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B R F,k K F J,k F O M,k J M K,k B G J,k F O J,k B D R,k E D D,k J J L,k B Q O,k F A E,k B M S,k E S I,k F G I,k F I I,k F L S,k J S I,k E B O,k E F J,k F Q J,k D G S,k E D S,k E E D,k A I I,k K G D,k B I E,k G E G,k I E M,k I Q F,k G K Q,k D I L,k J D J,k J D K,k J E J,k F Q B,k A K F,k D F O,k A I Q,k A L A,k B T E,k D I A,k D K L,k D E L,k B R L,k J J O,k F S O,k G F G,k E G M,k E L E,k F E I,k J M G,k A B D,k E A F,k J B T,k D G I,k B S I,k F Q I,k E E O,k G O B,k G O I,k F R R,k D J D]), ([N F I L,P I L Q,P O R T,P R S T,N D E I,P E I L,N A B D,N D F G],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k F K T,k D I L,k E A J,k B G J,k F O J,k A O R,k J J L,k B G Q,k E E G,k A I Q,k E F J,k F K G,k D G S,k F Q B,k J D J,k D I D,k J D I,k A L B,k D E L,k D I A,k E F A,k A L A,k F I M,k J J O,k F K Q,k J R F,k B R L,k J R B,k E G Q,k F E J,k F I Q,k J Q O,k G F G,k D K G,k D K L,k F I O,k J B T,k I Q K,k J R L,k F L T,k F K S,k E F K]),
  ([P I L M,P L M Q,P B D J,P F I T,P O R T,P A D G,P B D G,P F I L,P E I L],[k A A A,k A A I,k A A L,k A A M,k A A O,k A A Q,k F I T,k A Q M,k E Q L,k F E G,k I O D,k B I O,k B G J,k B D R,k D A G,k D J S,k J J L,k B L B,k A Q L,k E D T,k A D D,k F Q S,k G F A,k E E F,k B T R,k E L L,k E K S,k G G J,k B A S,k J J E,k J Q B,k I I O,k D K J]), ([P L M O,P B D I,P I L Q,P F I L,N A B D,P J K M,P O R T],[k A A A,k A A I,k A A L,k A A O,k B G G,k J M B,k F O J,k E G Q,k E F J,k F M Q,k F O R,k J S J,k J D E,k F J B,k K A J,k D E O]),
  ([N D G J,P I L Q,P O R T,P E G J,P E I L,P F G J,P F I L,P R S T,P F I T,N A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k B R K,k A L O,k F O J,k B D R,k D J S,k J J L,k B G Q,k B R O,k E F J,k E D T,k A L S,k B T J,k D J T,k D K A,k F Q B,k A L R,k K G I,k D K L,k B R Q,k E B T,k K G G,k E G I,k F G J,k F L T,k F O A,k G Q B,k G Q D,k I Q L,k I Q M,k I L K,k J F K,k F Q S,k G F A,k K A E,k E K R,k J R F,k J I T,k D M A,k G K F]), ([P M Q R,P I L Q,P G K O,N A B D,P D G J,P F I L,P R S T],[k A A A,k A A G,k A A I,k A A L,k B A J,k F G J,k F I J,k F O A,k F Q F,k B J G,k G Q D,k B A O,k B J R,k B D A,k A M D,k J E F,k I D F,k G F K,k B R O,k B R L,k G Q A,k I B E]),
  ([P D G K,P I L Q,P R S T,P J K R,N A B D,P B D F,P O R T,N D E I,N D F I],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k F O J,k B D R,k E F J,k E D T,k G T T,k I A J,k I B E,k A R L,k F J I,k J J E,k A R K,k F A S,k I B R,k B R O,k G L M,k F F R,k I Q S,k J G K,k E T J,k D E O]), ([N D F G,P E I L,P O R T,P R S T,P J K R,P E O Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K F J,k J M J,k B D R,k D J S,k J J L,k F A E,k K F T,k E D T,k D G S,k A J K,k B R F,k K G E,k D F F,k F K T,k K G F,k E E G,k B A L,k F B J,k K G J,k K G L,k B R L,k G G J,k F E R,k I K Q,k G F G,k F E J,k F E M,k J R F,k G T S,k E F A]),
  ([P D I L,P M O R,P B D I,P O R T,P R S T,P I L Q],[k A A E,k A A G,k A A M,k F D K,k G Q A,k J S J,k F G J,k E B T,k E G I,k F D G]), ([P M O R,P B D I,P R S T,P O R T,P I L Q,P D F G,N A B D,P E I L],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k K G O,k F O J,k D S M,k E B O,k I B B,k B R I,k G F B,k F E J,k G Q B,k J S J,k F G J,k D L J,k E G I,k F E G]),
  ([P K M O,N L Q R,P O R T,P E F I,P E I L,N A B D,P D F I,P E F G],[k A A A,k A A I,k A A L,k A A M,k A A O,k A A Q,k J M B,k F O J,k J J L,k J J O,k K E T,k E F J,k D S O,k E F A,k K D Q,k J R F]), ([P I L Q,N A B D,P O R T,P R S T,P D F G,P E I L,P J K R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k F K T,k J M J,k F A B,k D J S,k A J K,k A K O,k A I L,k A I T,k K G R,k E G Q,k K G Q,k B R O,k G R R,k I D E,k A E O,k F D S])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P L M Q,N A B D,P O R T,P E I L,P D F G,P J K R,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B R B,k K F J,k K G S,k F O M,k F Q I,k B G J,k F O J,k B D R,k D J S,k E D D,k J J L,k B Q O,k K E I,k F A E,k E D I,k B M S,k J M L,k E B O,k F Q J,k E D S,k I T Q,k A J K,k F G I,k F I I,k F L S,k E E D,k B I E,k A I L,k D F F,k A I G,k A S J,k I E M,k I Q F,k F Q B,k A M I,k B R O,k D F O,k G R E,k I K M,k G M O,k D S O,k D T I,k J M B,k G M T,k E G M,k E G Q,k J M G,k D T B,k I Q D,k E B B,k K B K,k B R G,k B R I,k G S B,k I B J,k F L E]), ([N A B D,P D F G,P O R T,P E I L,P J K R,P R S T,P E K Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K G S,k K G T,k B G E,k F L L,k J M J,k F O J,k D J S,k E D D,k E D I,k E D A,k E G I,k B K R,k F O O,k D M F,k E B O,k E F J,k A K O,k B O A,k E S I,k F G I,k F I I,k B I L,k F L T,k F G O,k B K S,k G E G,k G M I,k G O K,k I E M,k J T M]),
  ([N I L Q,P D F J,P R S T,P E I L,P I L T,P A B D,P D F G],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A R E,k A A R,k E I M,k B G J,k J M F,k A O R,k B D R,k D D S,k D J S,k D S M,k E D D,k E D I,k J J L,k B Q O,k A R D,k E L E,k E I K,k E J O,k F Q J,k F L S,k J S I,k E B M,k E D S,k E J F,k D F F,k A S K,k B I E,k I A B,k I A D,k I K Q,k F Q B,k E B E,k D A Q,k D D B,k G R E,k I Q E,k D T I,k J D G,k I D I,k E G M,k D A S,k J M G,k A E T,k F R J,k D K G,k E K F,k E Q M,k I Q D,k D L K,k G T D,k F Q I,k E B B]), ([P B D I,P E I L,P O R T,P G J M,P R S T,P A B D,P G J Q,P I L Q,P D F J,P I L T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k E K E,k A R E,k F K T,k B G J,k D J S,k J J L,k I B A,k E A S,k E B G,k J O R,k J Q B,k J R F,k A R G,k E K I,k A R M,k E Q O,k G T L,k E J M,k F R J,k J T O,k D A S,k F L T,k G T F,k I E D,k E F R,k J R L,k F K S]),
  ([P L M Q,P D G J,P O R T,P M O R,P E I T,P A B D,P E L Q,P D I L,P I L M],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k I E E,k E J E,k B G J,k E D E,k E J M,k A R M,k J B L,k J Q B,k I A E,k E F A]), ([P E I L,P O R T,P R S T,P J K R,N O Q T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K F J,k B Q R,k J M A,k B G J,k F O J,k B D R,k D D S,k D S M,k J J L,k A R E,k F A E,k I T Q,k J M O,k D S I,k E F J,k E D T,k A R D,k K G M,k B I E,k A S B,k B F G,k F Q B,k K I A,k E J F,k E J O,k G R O,k A T E,k D A O,k K I B,k A R A,k F K T,k A Q S,k E E G,k G R M,k D S O,k D T I,k B G G,k J M B,k E G Q,k F O R,k D T B,k K I D,k A E T,k D B D,k D A S,k G S L,k F L O,k E B T,k K I E,k E G I,k E S J,k F L T,k G E Q,k J T O,k A R G,k J B F,k J O R,k G T S,k D T F]),
  ([P A B D,N F M Q,P O R T,P I L Q,N F I J,N E I J,P G J L,N J Q R,N I M O,N I M Q,P D E I],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k E I M,k E I O,k F O J,k D O Q,k J J L,k E F J,k E I J,k D F F,k I J O,k I M G,k E F A,k D T I,k J R F,k K A A]), ([N G J Q,P L Q T,P I L Q,P G K O,N E I L,P G J L,P M Q R,N A B D,P R S T,P B D G],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A Q,k F O A,k F Q F,k B J G,k I J Q,k B G Q,k B J R,k F Q B,k B D B,k D K L,k D Q G,k D T I,k J E F,k G I B,k K G K,k E T Q,k I G A,k E M E,k D M O,k B S R,k K A D,k F R F]),
  ([P J O R,P F J L,P O R T,P I L M,N D E K,P I L Q,N E I L,P G J L,P M Q R,N A B D,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k F L T,k F Q F,k D D E,k D F S,k B G J,k F O J,k D O Q,k D S M,k J J L,k B G Q,k J R F,k A E K,k F I B,k J O F,k J O R,k E B O,k E F J,k F Q B,k F D K,k F A G,k I B B,k I B E,k B R I,k B R L,k K I I,k I M G,k D F F,k G F D,k F F F,k D I L,k J D K,k F B M,k J E M,k D G S,k D M G,k E S K,k D E Q,k I I G,k J T R,k J R B]), ([N L M Q,N E I L,P O R T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D R B,k I G E,k E G I,k A Q Q,k D D E,k D F S,k D R E,k B G J,k F O J,k I J R,k D O Q,k J J L,k B Q O,k B I L,k E S J,k F G J,k F L T,k F O A,k F Q F,k A E K,k B O B,k D M F,k D S I,k E B O,k E F J,k D R I,k B G S,k F D F,k A E B,k A I J,k B D B,k B I E,k G B B,k G L B,k G L D,k J E F,k F Q B,k A K K,k J T M,k D R F,k E A S,k E E G,k K I G,k B R Q,k K I J,k D M A,k D S B,k E F A,k G K I,k G L A,k I J O,k G E L,k B S T,k D F F,k F R G]),
  ([N J O R,P I L Q,P O R T,N A B D,P R S T,N E I L],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k K I K,k D D E,k I J R,k D O Q,k J J L,k D M A,k D S B,k E F A,k A E K,k I J O,k D F F,k D O R,k J M B,k E G Q,k K G O,k I A S,k I B F,k B S T,k B R Q,k F R G,k G K I,k E M B,k E M E,k D L J,k J S J]), ([P D E G,N I L M,P I L Q,P L Q T,N E I L,P B D F,P O R T,N L Q R],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k F O J,k D O O,k D S L,k J J L,k E A S,k E E G,k E B O,k G F D,k E T Q,k I J M,k F F F,k D O R,k J D K,k B G G,k J M B,k E G Q,k F O R,k D Q E,k J B T,k D M G,k E S K,k B S Q,k D E Q,k F R G,k I G R,k E M E,k D J D,k G G T]),
  ([N I L M,P L Q T,P I L Q,N F I J,N E I L,N L Q R,N A B D,P O R T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D D D,k D R A,k F O J,k B D O,k J J L,k E E G,k A E K,k E B O,k E F J,k F D K,k I J Q,k I B B,k I B E,k B R I,k B R L,k K I M,k B S R,k D F F,k D F I,k I G T,k B D K,k J J O,k B E G,k B G F,k E G Q,k K G I,k F O R,k D M M,k J D A,k D K G,k D T B,k G I B,k I G A,k E M E,k D E L,k F R F]), ([N A B I,P D E F,P L Q T,N F I J,P E G J,N E G K,P I L Q,P A D E,P B E I],[k A A I,k F R F,k A B G,k D M O,k B S A,k F F F,k G F L]),
  ([P D E F,P E G J,P I L M,P J O R,P O R T,N E I Q,P L M Q,N E G K,P G J L,P B D G,P I L Q,P A D E,P B E I,P B D F],[k A A A,k A A I,k A A K,k A A L,k A A Q,k A E E,k B I L,k B I O,k B G J,k J R F,k B G S,k F M F,k K I Q,k E M B,k G G M,k G I B,k G I F,k D O K,k D K G,k B S A,k I O M,k J R L,k F M I,k J I F,k D M O,k E K M]), ([N D E G,P J O R,P O R T,P L M Q,P I L M,P B D F,N E I L,P G J L,P I L Q,P B D G],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B I L,k B I O,k D D E,k D F S,k B G J,k F O J,k B D R,k J J L,k J R F,k B G S,k F M F,k J Q B,k E F J,k B D Q,k D F F,k F A I,k I J Q,k D F L,k B S R,k I O O,k K I R,k D T R,k K A D,k I G A,k D G S,k D T B,k G G S,k I O M,k F G B,k J R L])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N D E F,P J O R,P O R T,N E I Q,P L M Q,N J M O,N L M O,P F J L,P B D F,P D E G,P I L Q,N E F K],[k A A A,k A A I,k A A K,k A A L,k A A M,k A I K,k B S Q,k J L T,k D O Q,k J J L,k G R G,k E O F,k F R G,k A T E,k E M B,k D E Q,k G G O,k G G T,k D Q L,k D J D,k J L R,k I O J,k J R L]), ([P I L Q,N A B D,N E I L,P O R T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K I K,k K I L,k F Q E,k D D E,k D F S,k B G J,k F O J,k B D R,k D O Q,k D S M,k J J L,k J R F,k E A S,k E E G,k A E K,k F M F,k J Q B,k E B O,k E F J,k B D Q,k F D K,k K I O,k F A I,k I J M,k I B B,k I B E,k B I L,k B I O,k B R I,k B R L,k B G S,k K I S,k E T Q,k G F D,k K I T,k D Q E,k F F D,k E S K,k D I L,k D M G,k D M K,k F B O,k J E T,k J F A,k J R L,k D Q L,k F G B,k G G O]),
  ([P D E G,P I L T,N I L Q,N E J K,N M Q R,P B D F,N B L Q,P F G J,N J Q R,P I M Q,N B I J],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B I S,k A E J,k G F Q,k D O Q,k J J L,k B Q O,k A I G,k D Q G,k G F D,k D O R,k B Q Q,k G M L,k G O D,k J E J,k B G G,k J M B,k E L S,k E G M,k A B I,k F Q M,k J M G,k B S J,k B S T,k D K G,k G J Q,k G O J,k D R R]), ([P D E F,N I L Q,N E I L,P B D G,P B D F,P J K R,P O R T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k D R F,k K I K,k A Q Q,k D R E,k B G J,k F O J,k I J R,k D S M,k J J L,k B Q O,k F G I,k F M T,k B I T,k F Q I,k F Q J,k E F J,k E S K,k D R I,k A I I,k B B Q,k B D O,k J M L,k I J Q,k D M G,k B I E,k G K T,k J E E,k K E L,k F Q B,k G F O,k K J B,k D O G,k B S R,k D F F,k D F I,k G M K,k I G T,k I M B,k B D K,k J J O,k E E O,k D K L,k B G F,k E G M,k I M E,k G F K,k J M G,k D G I,k D J D,k G O I,k J E K,k F R S,k E L S]),
  ([N A B D,N E I L,P J K R,P O R T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K I K,k K J A,k F O M,k D F S,k D R E,k F O J,k I J R,k F Q I,k B I T,k D R F,k B M S,k F Q J,k D S I,k E B O,k E F J,k J M L,k F G I,k F M T,k D R K,k I J M,k I J Q,k A I I,k B B M,k G O K,k G K M,k A J E,k A J S,k B R I,k B R L,k K J D,k A I R,k D E S,k D F A,k F B L,k A M T,k B A A,k J D J,k J D K,k J D L,k B G F,k D E L,k D E Q,k E G M,k I G Q,k I G R,k J K D,k J M G,k E B B,k D I E,k J J T,k G F R,k D T B]), ([N I L Q,N M Q R,N E I L,P E G J,P E J M,P I M Q],[k I M E,k B I Q,k E E O,k I G T]),
  ([P O R T,P O S T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K E I,k B G J,k F O J,k F O K,k D O Q,k J J L,k E F J,k B M R,k E E E,k K I F,k D F S,k I J Q,k K I K,k K J E,k F Q I,k A A R,k E I J,k E I Q,k F R M,k J M L,k D F F,k D F I,k I O L,k I J O,k J J O,k B D K,k E F A,k E G Q,k B G F,k E R S,k J O F,k J R F,k F O R,k F S J,k F S M,k B E T,k D G I,k D D A,k K J F,k E R F,k F Q E,k D M O,k J D J,k E E G,k E I A,k K A A,k D E L,k D T B,k I O M,k J R L,k K B G,k K B I]), ([N E I L,P E G L,P G J M,P R S T,P E G J,N J M Q,P O S T,N F G J,P F K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k I G T,k A M K,k I G D,k D F S,k I J M,k I J O,k E T R,k B G J,k D T A,k B I O,k A M M,k D G S,k D S Q,k D T G,k A I M,k B G K,k J O S,k J R M,k A J G,k F Q B,k F A G,k A J E,k D T I,k I I I,k I M G,k F Q F,k E F R,k E R T,k F G B,k F K F,k D T R,k G G S,k B R I,k F T K,k K B I]),
  ([P A B D,P I L M,P L M Q,P O S T,N D E L,P G J O,N A E I],[k A A I,k A A K,k A A L,k A A M,k D J S,k E D F,k J J L,k F R J,k D A S,k I A E,k I B D,k J B M,k I E E,k E J M]), ([P I L M,N D E L,P L M Q,P O S T,P F K O,N F G J,N J M Q,P E I L],[k A A A,k A A B,k A A I,k A A L,k A A M,k E Q L,k F E G,k F K S,k G R R,k D S M,k J J L,k J R M,k D G S,k D T G,k G F B,k K J J,k B R I,k B R O,k I B B,k F D G]),
  ([P D F J,P B D I,P M O R,P R S T,P I L Q,P F J M,N D E L,N I L M],[k A A A,k A A G,k A A L,k G S J,k G T D,k J L T,k G L I,k I T F,k F E T]), ([N A B D,N D E L,N F G J,P R S T,P E I L,P I L Q,P F J M,P E G J,N I L M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k G R R,k D S L,k J J L,k B R O,k A T F,k D G S,k D S O,k A T E,k J M B,k E G Q,k K J L,k A K Q,k B R G,k B T G,k G F B,k F R L,k E L D,k F E J,k G B I,k F Q L,k J R J,k E M J,k D K O,k G Q K]),
  ([N D E L,P F J M,P R S T,N G I M,P O S T,P I L Q,N F G J,P E G J,P L M Q,N J M Q],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K J G,k D T D,k F Q E,k D S M,k J J L,k D T A,k J S R,k J J M,k J Q M,k A T F,k D D I,k D G S,k A Q B,k E F T,k E G B,k E B O,k A T E,k K J I,k K J K,k E B T,k K J M,k E J O,k D A O,k G S J,k K J L,k E Q T,k F L Q,k I T F,k A D F,k E D M,k E J L,k F R K,k I E F,k B S I,k G I G]), ([N M Q R,P E G J,P R S T,P I L Q,N F G J,P O S T,N J M Q],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A M K,k D R R,k D T D,k E B B,k E G E,k E G I,k J Q Q,k D S M,k E D G,k J J L,k D T A,k A M M,k A Q D,k J J M,k B R D,k B I R,k E B O,k B O M,k D A B,k D G S,k A Q B,k E G B,k F I K,k K J I,k K J O,k A R A,k F A B,k F L A,k A K J,k F A R,k A Q S,k F R B,k A S R,k E J E,k F A Q,k G B F,k A T A,k F Q Q,k E M J,k I S S,k F D G,k G Q G,k E B T,k J S K,k D T S,k E D M,k G S A,k I S F]),
  ([N A B D,N B M Q,P F K O,P I L Q,N B D F,P A F G],[k A A I,k A A M,k B R I,k D S M,k I B B,k F Q Q,k G Q A]), ([P E G J,N J M Q,P O S T,P I L Q,P R S T,N F G J],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D T D,k K J Q,k F Q E,k D J S,k D S M,k E D F,k J J L,k B G Q,k D T A,k E S J,k F G J,k F L T,k J Q M,k D A B,k D G S,k F Q B,k A Q B,k E B O,k D T I,k K J I,k A R A,k G E Q,k G Q B,k A Q S,k G F B,k G O S,k K J R,k F R J,k J T O,k D A S,k J B E,k J B G,k J R G,k I A E,k D T G])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N J O S,N D E J,P D E G,P A D E,P J O R,N F G J,P R S T],[k A A G,k A A I,k A A K,k A A M,k D G J,k D T G,k D O Q,k E O E,k E O F,k F R G,k J K K,k J L S,k E M F,k I R F,k G L S]), ([N D E L,N J M Q,P I L Q,P R S T,P O S T,N F G J],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D T D,k K J S,k F Q E,k B G J,k B D R,k D J S,k D O Q,k D S M,k J J L,k B G Q,k J J M,k D L M,k E A S,k J Q M,k B D Q,k A O T,k A T F,k D F F,k D M G,k F Q B,k A K L,k E B O,k A O S,k A T E,k A J K,k A K A,k A K B,k E I J,k E T O,k E S K,k B S T,k I A R,k D E Q,k F R G,k B R I,k I J G,k E B G,k K J T,k J O S,k J R G,k J R M,k E O J,k E M E,k I I G,k G G T,k D J D,k D J F,k I G M,k I M F,k J L R,k F Q F,k E F R]),
  ([P J O S,P B E L,P R S T,P E F J,P O S T,N J M O,P B D F,P D E G,P I L Q,P A B I,N J M Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R M,k F Q E,k B G J,k D J S,k D O Q,k B G Q,k J R G,k E A S,k J Q M,k J O S,k A J K,k E T O,k F Q B,k E M E,k E B O,k F A B,k F A G,k G G O,k G G T,k G I E,k I J M,k I I G,k D J D,k D J F,k B R T,k J R D,k I G M,k E L M,k J L R,k I M M]), ([N J M Q,N F G J,P R S T,P I L Q,P O S T],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D T D,k K J S,k K K A,k F Q E,k D J S,k D O Q,k D S M,k J J L,k J J M,k A E O,k E A S,k J Q M,k A T F,k D F F,k D M G,k A E M,k E B O,k A T E,k A J K,k E I J,k E T L,k E S K,k F A B,k D E Q,k I J M,k I J L,k A J G,k B S Q,k E B G,k A J E,k F R G,k B R I,k K K B,k D J E,k D Q F,k G G T,k J K K,k A I B,k E M F]),
  ([N F J O,P B D F,P R S T,P I L Q,P G J O,N G I Q,N J O S],[k A A G,k A A O,k A A Q,k D J E,k F Q E,k E B G,k E A S,k J K K,k G G T,k F G F,k A I B]), ([P B D F,P G J O,P M O R,P R S T,P L M Q,P I L Q,P E F J,P J O Q,P O S T,N J O S,P D F G,P G M Q],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k F B G,k F Q E,k B E J,k D J S,k D S M,k J J L,k K K D,k J Q O,k F B I,k F B D,k G F B,k B F A,k A T E,k K K E,k F B R,k I J L,k B T G,k E L D,k F A B,k F Q L,k A J K,k F E F,k D F F]),
  ([N L M O,N D I J,P O S T,P G J O,P L M Q,P D I L,P E I L,P E G J],[k A A A,k A A K,k A A L,k I K F,k J L T,k F A L,k E Q L,k F D G,k K J J,k B R O]), ([P F J O,P D F J,P O S T,P G J O,P J K S,P M O R,P Q S T,P J M Q,P I L Q,P E F J,P J O Q,N J M O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k I E B,k I Q B,k B B G,k I K E,k I B A,k I J L,k D J S,k J J L,k B L A,k F A T,k F B A,k F A J,k F A B,k I T O,k A J K,k G S B,k A K G,k B S S,k D F F,k I T E,k K K G,k J M T,k I T F,k J S K,k G S J,k E O Q]),
  ([P E I L,P G J O,P A F G,P R S T,P J O R,P I L Q],[k A A G,k A A I,k A A K,k A A L,k A A M,k A R A,k F A B,k D J S,k D S M,k J J L,k F L J,k A J K,k J K K,k D F F,k G B S,k I S R,k E R B]), ([N J O S,N F G J,P I L Q,P O S T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D T G,k K J G,k K K D,k B R E,k F Q E,k D O Q,k D S M,k J J L,k B M B,k J S R,k B L A,k B R D,k J Q M,k A T F,k D A B,k D G S,k D M G,k D S O,k D S S,k B M D,k E B O,k A T E,k E S K,k J M B,k D T J,k D E Q,k E G M,k E G Q,k B F B,k B L G,k J Q O,k K K F,k D A O,k K K I,k E B G,k K K J,k I J M,k I J O,k A J G,k D F F,k A J E,k E I J,k B R I]),
  ([P G J O,P J O S,P O S T],[k A A I,k A A K,k A A L,k A A M,k F K D,k J L Q,k D O Q,k J J L,k E T O,k D F F]), ([N E G J,N J M O,P F J L,P I L Q,P L Q T,P J M Q,P E F J,P I Q T,N D E F,P F K O,N G J O],[k A A I,k A A K,k A A M,k D F G,k I J E,k D J S,k D O Q,k A J G,k B S Q,k A J K,k E I J,k A J E,k F R G,k E O M,k B R I,k E M E,k I O J,k G G T,k D J D]),
  ([N A B D,P L Q T,P I L Q,P F K O,N B D F,P A F G],[k A A I,k A A M,k B R I,k D S M,k I B B,k F Q Q,k F D K]), ([N F G J,P I L Q,P O S T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K K D,k K K K,k F Q E,k B G J,k D J S,k D S M,k J J L,k J R G,k K K L,k E A S,k J Q M,k J Q D,k D A B,k D G S,k D M G,k D S O,k J D F,k E B O,k E S K,k J M B,k D E Q,k E G Q,k J Q O,k D T B,k K K M,k I O M,k A R O,k F A I,k A R M,k D F S,k E Q O,k F E J,k G F B,k K K O,k E J M,k F R J,k I E D,k D A S]),
  ([P L Q T,N B D F,P I L Q,P O S T,P R S T,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K K Q,k F Q E,k A E F,k D J S,k E D F,k J J L,k E E G,k J Q M,k E F J,k K A A,k E Q O,k J A O,k F R J,k E J F,k D A S,k G R M,k G R L,k D A L,k F J S,k J D J,k J E E,k F G Q,k D A M]), ([N B D F,P A B D,P I L Q,P R S T,P O S T,N G J O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K K Q,k K K R,k F Q E,k A E D,k E D F,k E F A,k D R O,k E E J,k J R G,k J Q M,k E I T,k D E B,k E F J,k D G J,k G G F,k I S A,k F G R,k E J E,k J E E,k G R M,k G R R,k D A M,k D B M,k D A L,k J D J,k A L I,k I D T,k E K E,k E J L,k E J M,k A F D,k I S I,k D B G,k E D L,k I E T,k J B O])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P L M O,N J M O,P D G J,N D F L,N L Q T,P O S T,P M O R,N F Q R],[k J S K,k J G Q,k E E M,k G S T]), ([P F I L,P I L M,P R S T,P E F I,P I L Q],[k A A E,k A A G,k F I T,k I Q L,k E G I,k F L T]),
  ([P E F L,P D G J,P J O Q,P J O R,P B D F,P A B D,P I L Q,P R S T,N L Q T,P O S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k F Q E,k A A R,k E I D,k E D F,k D R O,k E A T,k E E J,k J R G,k J Q M,k F J S,k E I T,k E J S,k E K B,k E F J,k J E E,k D G J,k D J E,k D E O,k I S A,k J G E,k A O K,k E J T,k E K O,k F J T,k I A L,k D A T,k J J O,k E G Q,k J Q O,k K K T,k E B T,k K L A,k D I L,k J D K,k E J R,k F R I,k D B O,k J F S,k I O K,k E Q S]), ([N L Q T,P A B D,P R S T,P I L Q,P O S T,N G J O],[k A A G,k A A K,k A A O,k A A Q,k K K S,k F Q E,k B Q O,k E F A,k D L O,k D R O,k E A T,k E E J,k J R G,k E E T,k E I T,k E J S,k D K K,k D G J,k D J E,k K L B,k J G E,k G R L,k E I G,k E I I,k I R B,k J A E,k E R M,k A D O,k G D B,k F T G,k I F G,k D B G]),
  ([P A B D,N G J O,P I L Q,P R S T,P O S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K K Q,k K K S,k K L D,k F Q E,k B E K,k D J S,k E D F,k E E G,k J Q M,k E F J,k K A A,k E Q O,k I T S,k F R I,k F R J,k E I I,k D I L,k D A S,k F J B,k G R L,k D E O,k F J S,k J E E]), ([N D E F,P D G J,P G J L,P L Q T,N A B D,P I L Q,N D F G,P G K O,P F G J,N F I J],[k A A I,k D E O,k K A D,k F J B,k I G A,k D I L,k J D J,k A R A,k F E J,k A L B,k B T E,k A Q S,k A L A,k F Q R,k B R L,k E L O,k G G J]),
  ([P D E F,P L Q T,P R S T,P I L Q,P O S T,P J O R,P E F L],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k K K Q,k F G K,k F Q E,k E T D,k E T F,k G G M,k B K O,k B G Q,k B A I,k E A S,k E E G,k J G E,k J Q M,k J I J,k A I B,k E M E,k J G D,k F Q B,k G L F,k E S T,k E F J,k A O D,k F G F,k A B J,k D O A,k D O F,k I I S,k J D J,k F R F,k B G G,k J M B,k B S G,k B S R,k E G Q,k E T Q,k J M S,k D Q G,k D Q E,k J E S,k F F A,k J B T,k J R M,k F G B]), ([P L Q T,P E F L,P R S T,N G J O,P I L Q,P O S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K K Q,k K L E,k F Q E,k B E K,k E D F,k E F A,k B G Q,k E A S,k E E G,k J Q M,k F J S,k K L G,k F Q B,k A T G,k E F J,k J E E,k D E O,k K A D,k F J B,k F I M,k F I R,k I G A,k D L F,k A R A,k K D Q,k A Q S,k J J O,k F A Q,k E G Q,k G R M,k J Q O,k K L F,k B T J,k D K G,k D K K,k D K L,k F I O,k J B T,k J R D,k I Q K,k J R M,k E Q D,k F L T,k F K S,k E F K]),
  ([P L M Q,P I L M,P D G J,P D F I,N A B D,N F G K,P G K O,P F G J,P E I L,P G J L,P B D I],[k A A I,k A Q M,k F E G,k F D G,k A Q L,k G R T,k I B E,k B T E,k B R L,k F Q R,k G G J,k E L L]), ([P M Q R,P E I L,P D G J,P B D I,P I L Q,N A B D,P R S T],[k A A A,k A A G,k A A I,k A A L,k A A O,k A A Q,k A R A,k F G J,k F K T,k F L T,k B J G,k G Q A,k G Q B,k J Q M,k A R I,k E F J,k A S S,k I B E,k I K R,k B R L,k G F G]),
  ([N F I L,N D E F,N L Q T,P D G J,N A B D,P B D I,P I L Q,P R S T,P O S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K K Q,k F Q E,k D I L,k E A K,k E E J,k J Q M,k E F J,k J D J,k D E L,k F I M,k I G A,k F A B,k K L K,k E F R,k K L J,k E A E,k J B T,k J S K,k E E M,k J Q O,k E G Q,k J J O,k D A D,k D I A,k F T F,k G R E,k E R A,k I K Q]), ([P D F G,N D E I,P F G J,P G J L],[k A A A,k A A I,k A A K,k A A L,k A A M,k G R E,k G R M,k E D D,k I K Q,k F A O]),
  ([P E I J,P F L Q,P G K O,N A B D,N F L O,P A D F,P G J L,P D G J,P R S T,P O S T],[k A A A,k A A G,k A A I,k A A L,k A A M,k K J G,k F K K,k I K Q,k E D F,k J J L,k J S G,k F E S,k E E E,k G G J,k I S T,k B R L,k E R B,k I A L,k G B R]), ([P D G K,P E F I,P R S T,P B D I,P I L Q,N D F I],[k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k F Q E,k B D R,k J Q M,k E D T,k E F J,k I A J,k I B E,k I S K,k G L I,k F E T]),
  ([N D E F,P D G J,P J O R,P R S T,N A B D,P B D I,P I L Q,P O S T,P E F L,N L Q T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K K Q,k K L L,k F D F,k F Q E,k E D F,k E E J,k J R G,k A M T,k B A J,k J Q M,k F J S,k A R A,k F A B,k B A I,k E F J,k J E E,k K L M,k D E O,k B R F,k F E A,k F B J,k A L E,k B T F,k K L Q,k D J E,k K L O,k B R L,k G F E,k G F G,k I S O,k A F T,k F E T]), ([P E F L,N G J O,P I L Q,P O S T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K L E,k K L I,k F Q E,k E D F,k E F A,k E A T,k E E J,k J R G,k D A J,k D K K,k F T A,k F D T,k I D E,k B R O,k K L R,k E S T,k E T E,k D O F,k J G E])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N L Q T,N F L O,P O S T,P B F I,P I L Q,P D G J,P R S T,N I Q R,N G J O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K L D,k K L S,k F F B,k J M R,k E F A,k D R O,k E E J,k J R G,k D F B,k E F J,k A O I,k D Q F,k I J A,k D O F,k E T Q,k J F S,k D F I,k E S Q,k J J O,k D M L,k D M O,k E G Q,k K G K,k J M S,k E G I,k F F D,k E B T,k B B K,k J S K,k I G J,k E E M]), ([N D G K,P D G J,P R S T,P O S T,P I L Q,N G J O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K K Q,k K L E,k K L S,k F Q E,k F O K,k E D F,k E F A,k B G Q,k B R L,k K D O,k D L M,k D O L,k E E G,k D K T,k F Q B,k A E F,k F D D,k G G J,k G G K,k G I B,k F B F,k F E S,k F F Q,k A I B,k I J A,k J E E,k F G F,k G F K,k K L T,k B J M,k E M E,k F B T,k F F F,k B J L,k A L L,k B T I,k D I L,k D M O,k J D J,k J D K,k E Q A,k F R F,k D I A,k D I S,k J F S,k B S R,k B T B,k J J O,k B G G,k D J E,k E T Q,k E G Q,k J R D,k D Q G,k J M S,k F A M,k G O T,k D Q E,k F G J,k F D E,k G S T,k D S K,k J R M,k F F O]),
  ([P L Q T,P B D F,P F L Q,N A B D,P I L Q,P D I L],[k A A A,k A A B,k F B T,k F D K,k G R S,k B R O]), ([N E G K,N D E G,P D G K],[k A J T,k A J S]),
  ([P D G J,N G J O,P I L Q,P R S T,P O S T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K L E,k K L S,k K M A,k B D J,k F Q E,k E D F,k K D O,k E D T,k D O L,k E E G,k J Q M,k A E F,k E F J,k I B E,k K M B,k J R G,k D A J,k D Q F,k F T A,k E T Q,k F D T,k K M D,k I D E,k I J A,k I J Q,k B R O,k J J F,k F A B,k G L M,k E T J,k G T T,k F F R,k I Q S]), ([P L M Q,P M Q T,P D E F,P I L M,P F L M],[k A A I,k A A K,k F M I,k J I F,k D M O,k E S S]),
  ([P E G J,P G J Q,P I L Q,P B D G,P R S T,P M O S,P O S T,P J O S,N E F L,P G J M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K K Q,k F K D,k I K T,k I G J,k I F S,k I F T,k F K E,k F Q E,k E T R,k B G J,k B E R,k J R G,k K M E,k F M R,k J Q M,k F M G,k J O S,k I F R,k B B T,k B T J,k E B T,k E F J,k B B S,k A B R,k K A D,k E O B,k I M T,k J R M,k K M F,k E G I,k F L T,k F O A,k F Q F,k K A E,k I M G,k D F S,k E O J]), ([N G J O,P I L Q,P O S T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K K Q,k K L E,k K L S,k K M E,k F Q E,k B E K,k B G J,k D O Q,k B G Q,k A K R,k B R K,k B T K,k D K F,k D K K,k D O L,k J Q M,k D J T,k F Q B,k A K S,k B R G,k I F R,k F M G,k J O S,k J Q D,k J R G,k E F J,k J M B,k D K L,k A B T,k F B T,k K A D,k E G Q,k J Q O,k D K G,k J R K,k B Q J,k F M B,k B L J,k K M G,k D F F,k G F D,k F F F,k D I L,k D M O,k J B T,k E O T,k E Q A,k E S S,k B I O,k J D D,k J E M,k J E T,k D J O,k F Q F,k J R M,k E F R,k J I F]),
  ([N L M Q,P D E F,P O S T,P I L Q,P R S T],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k B J A,k K K Q,k K M I,k E G I,k B J I,k D O Q,k E D F,k J J L,k B I O,k J D I,k F G J,k F O A,k B O B,k J D T,k G Q D,k B D B,k E T D,k G F D,k D F F,k I I T,k I J D,k J J A,k E T G]), ([P L Q T,N E F Q,N M Q R,P L M O,N J O Q,P G J O,P F L Q,P I L Q,P D E F,P E I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A O L,k A R A,k F E J,k I T S,k F K T,k A E F,k E D E,k J J L,k I F T,k A Q S,k E I I,k B O K,k B S D,k K M B,k E L O,k I B D,k I B F,k D J T,k B R Q,k J M B,k E G M,k B L G,k I O F,k D L R,k G I M]),
  ([N J M Q,P E I L,P I L Q,P R S T,N M O S,N E F Q,P I M O,P L M O,N E F R,N E F L,P E G J,N M Q R],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k I M L,k A M R,k E E O,k I F S,k F A B,k B Q O,k A Q D,k I G F,k J J M,k E G A,k E G B,k I O B,k I O E,k J G O,k D L G,k G S E,k E R M,k B T J,k G D I,k G A G]), ([P E G J,P D E F,P O S T,P I L Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K J G,k K K Q,k K M I,k K M J,k A O Q,k F Q E,k F O K,k E D F,k J J L,k J S R,k I J O,k J D I,k B I R,k F Q I,k E E G,k B M R,k A R A,k F A B,k B A J,k E E E,k A Q S,k B A I,k E T E,k I F T,k I I T,k A K I,k B S S,k F F Q,k J J F,k J J J,k A K G,k E O B,k E O D,k I M S,k I O A,k I O D,k E B T,k K M K,k J S K,k E D M,k K M L,k B L G,k E G M,k J M B,k D A I,k D G D,k D J T,k F T B,k I Q T,k I B D,k E M A,k G L L,k G L M,k I A E,k B R O,k J A D,k E I I]),
  ([P D E F,P I L Q,P O S T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K J G,k K K Q,k K M I,k K M J,k K M M,k A E F,k D J S,k D O Q,k J J L,k J S R,k J D I,k B I R,k D F F,k D O R,k B A J,k F B J,k A J K,k E T L,k G F D,k J M B,k F M M,k F A B,k F A F,k F F D,k F F F,k E G M,k E G Q,k D R A,k J K O,k J S K,k D Q O,k D R G,k G S O,k F F G]), ([N E G J,P F G J,N D E F],[k A A I,k A A L,k A A M,k A M J,k J J L,k A M L,k D F F,k A I O]),
  ([N E F L,P M O R,P R S T,P E I L,N M O S,P L M O,P E G J,N D E F,P I L Q,P F I L],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k A M R,k B O D,k F K R,k D F A,k K D O,k I F S,k F K T,k D J S,k D E O,k B D O,k J G Q,k B T J,k D K D,k B O F,k J Q O,k E D M,k F J T,k F R D,k J I A,k D K G,k E Q K,k I M T,k K M L]), ([N D G J,P M O R,N M O S,P D G M,P R S T,P I L Q,P F I L,P I M O,P M O Q,N F I M,N D F G],[k A A G,k A A I,k A A L,k A A M,k J J L,k B T J,k D A S,k A B T,k G A I,k G I O,k E O S,k G B J,k E L R,k A L J,k E M J,k G A F,k D J Q,k G Q T])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N K M O,N M O S,P I L Q,P R S T,P L M O,N D E F,P F G J,P G J O],[k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K M Q,k A T M,k F Q E,k B I O,k J D I,k B Q O,k E G Q,k I J O,k A T L,k E E G,k B D O,k B A J,k E G O,k J Q O,k F A B,k K M R,k E D M,k B A I,k B B G,k B F A,k K L M,k A O L,k A T K,k F J T,k J G J,k J G O,k D L G,k K M S,k G S E,k G S Q,k I T E,k I D T,k F A T]), ([P D F I,P D G J,P G J O,P O S T,P E L Q,N D F G,P F I L,P I L Q],[k A A I,k A A K,k A A M,k F B J,k I D T,k E D F,k B R F,k E J E,k E J M,k I A E,k J B M]),
  ([P D G J,P I L Q,P O S T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K K Q,k K M E,k K M O,k F Q E,k B D R,k E D F,k I B D,k J D I,k K D O,k E E G,k E D T,k I D G,k B A J,k A M T,k F J S,k A O E,k B A I,k F A B,k I A K,k J E E,k A Q S,k K L M,k D E O,k K O A,k B T F,k I A I,k G B R,k I S K,k E R B]), ([P E F I,P I L Q,P R S T,P O S T],[k A A A,k A A I,k A A L,k A A M,k K K Q,k K M I,k K M O,k K O B,k J J L,k J D I,k D J T,k F J B,k K L A,k J M B,k E B T,k J S K,k K M T]),
  ([P I L Q,P O S T,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k K K Q,k K M I,k K M O,k K O B,k K O D,k D J S,k E D F,k J J L,k J D I,k K M Q,k D E O,k B T J,k D J T,k D K A,k D K B,k I J O,k J E E,k F R D,k F M D,k J D E,k J F K,k J G K,k F J S,k E G Q,k F O A,k E Q J,k E G I,k I D G,k I O D,k D L J,k F M R,k K M R]), ([P F G J,P E I L,N D J K,P D J M,P B D G,P E F I,P F I L,P M O S,P O S T,N F I M,P G J O,N E L Q,P G J Q],[k J D M,k I O Q,k F L F,k J O M,k E Q I,k F E B,k F Q O,k B R S,k B R Q,k E L E,k G I L]),
  ([P I M O,N A B D,P F J M,N B L M,P E I L,P D F G,N F J K,N B E G,P A D E,P M O S,P O S T],[k F L F,k J O M,k E O G,k K B K,k G S B,k B R G]), ([N I M O,P D F G,N F J K,N A L Q,P I M Q,P F J O,N D I M,P G J O,P E G J],[k A A I,k A A M,k I B I,k I K B,k D S M,k B T G,k G E D,k F R L]),
  ([P F I L,N D E F,P O S T,P G J O,P G J Q,P A D G,P M O S,N D J K,P B D G,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K K L,k K J G,k K O E,k A T D,k D A G,k D D S,k E D D,k J J L,k B Q O,k B L I,k J S R,k E D I,k J K A,k A D B,k A E T,k B E L,k B O T,k B L K,k E S I,k F G I,k F L S,k F M T,k J S I,k D L T,k E B E,k J K D,k B F A,k A I I,k D F D,k J F F,k A L T,k B B G,k A M T,k D E O,k F J A,k B D O,k E B T,k E D A,k A I F,k F Q I,k E D O,k G E A,k I O S,k K O F,k A T F,k D G S,k A T E,k A L D,k D E Q,k A L I,k I J J,k G J M,k A B R,k D F F,k G J T,k K O I,k J O M,k K O G,k E K F]), ([P I M O,P E I L,P D F G,N F J K,P F J M,N B L Q,P G J Q,P E G M,P M O S,P O S T],[k A A I,k A A K,k A A L,k A A M,k F G E,k F L F,k J O M,k B I L,k J J L,k G J E,k F A E,k A G R,k D F F,k G S B,k G M T,k D A O,k K B K]),
  ([P D F J,N I M O,P J K R,P A D I,P L M T,N B L Q,P B D I,P F J O,P R S T],[k A A A,k A A G,k A A I,k A A M,k I B I,k I B A,k G M O,k E Q F,k J M L,k E D A,k F Q I]), ([N D E F,N D J K,P R S T,P G J Q,P M O S,P O S T,P G J O,P A D G,P B D G],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k K J G,k K O E,k K O J,k F O D,k B E J,k D A G,k D D S,k D S M,k E D D,k J J L,k B Q E,k B Q O,k B E R,k J S R,k E D I,k J K A,k J M F,k J D I,k J D K,k J D J,k A D B,k A E T,k J E L,k B O T,k E S I,k F G I,k J S I,k E B E,k J Q R,k E B L,k D G S,k D S R,k D E Q,k J K D,k B B F,k B B G,k I J L,k I J J,k K O K,k I K A,k K O L,k A L K,k B T G,k D A O,k E O R,k F R L,k J T I,k G E D,k E A F,k E D O,k F Q I]),
  ([N I M O,P D E F,P O S T,P M O S,P G J O,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K J G,k K M O,k A E F,k B E J,k B G J,k F O K,k D O Q,k D S M,k E D D,k J J L,k B Q O,k J S R,k E D I,k J K A,k J M F,k B G O,k B G S,k E S K,k B M O,k F G I,k F M T,k J S I,k J Q S,k E B L,k B E Q,k B F A,k D M G,k E E D,k A I I,k B B Q,k E T B,k J D M,k J F F,k G K Q,k J T B,k B D O,k E B T,k E D A,k A I F,k B B K,k F Q I,k G J L,k E D O,k G O F,k G F D,k D F F,k I G J,k I J D,k E T F,k J I Q]), ([N D G J,P G J O,P M O S,P O S T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K K L,k K O E,k B D R,k D S M,k J J L,k B Q O,k B L I,k E D I,k J K A,k A L S,k B T J,k D A S,k D J T,k D K A,k B L S,k E D S,k D K I,k F G I,k J Q S,k A L R,k D K M,k G O K,k K O M,k A E F,k E S K,k K O O,k D M G,k B J O,k F M K,k J O M,k J D I,k F Q F,k E S M,k I G F,k I G I,k D F F,k K J B]),
  ([P I M O,P E I L,P D G J,P G J M,P M O S,P O S T],[k A A K,k F L F,k J O M,k G S E,k F A E]), ([P G J O,P M O S,P O S T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K K L,k K J G,k K O E,k K O Q,k F O K,k B D R,k E D D,k J J L,k B Q O,k B L I,k J S R,k E D I,k J K A,k E D T,k B M O,k B O T,k B L K,k E S I,k F G I,k F I I,k F L S,k J S I,k D R T,k E E D,k J K D,k B F A,k A I I,k A S K,k I E M,k I Q F,k G K L,k I A E,k A J M,k A J Q,k F A M,k D F M,k I J O,k I K F,k A Q J,k K O R,k A I F,k B O A,k B D L,k I B K,k I K B,k F Q I,k G J O,k E D O,k B S S,k G T S,k G M O,k I S B,k B R O,k G D T,k E J F,k I A G,k J B A])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N F G J,P E F J,P I M Q,P R S T,N I M O,P O S T,N J M O,N G J O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k B J Q,k K K Q,k D T B,k D G T,k D T G,k F Q F,k B G J,k J D F,k D S M,k F Q G,k B I Q,k J M F,k J J T,k F I D,k J O G,k E B L,k E B B,k J R M,k I G R,k F A E,k D G A,k E Q Q,k F E K,k F R L,k G F B,k B T G,k K I B,k B R I,k B R O,k I B J,k F D M]), ([N A B D,P E F G,N I L Q,P O S T,N I M O,N G Q R,N B L Q,P I M Q,P F G J,N B I J,N E I J,P D G J,N D I J],[k A A A,k A A G,k A A L,k A A M,k A A O,k B I Q,k B J T,k B R O,k B G J,k J M F,k J J S,k B Q O,k E B T,k J K D,k G M O,k B G S,k E D M,k E B M,k E F I,k B K F,k E S G,k F L Q,k I B J,k B F I,k I B L,k G A O,k B R I,k I I K,k B R L,k F S O,k G F R,k G F G,k B T E,k D I E,k G O A,k A B O,k I G Q,k D G A,k I J T,k E O G,k D I F,k J L J]),
  ([N D E F,P I M Q,N J M O,P O S T,N I M O,P R S T,N G J O],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k B J Q,k K O E,k E B R,k F Q F,k B G J,k B Q O,k F Q G,k B I S,k E D I,k J M F,k B I A,k E E T,k E S I,k F G I,k F I I,k F L S,k F M T,k E F G,k F Q B,k G E J,k G O M,k I E O,k A S G,k I Q I,k J F I,k D E O,k I O S,k J D O,k J D Q,k D E L,k D E Q,k K O T,k I I J,k I O Q,k D K G,k E E O,k B F F,k I Q A,k B F E,k D J D,k K Q A,k F S J,k F S K,k D G I,k D A L,k I M E,k G R E,k E I M]), ([P A B D,N M Q R,N F L M,N F L Q,N J M O,P D E F,N A I J],[k A A I,k A A K,k A A L,k A A M,k E I D,k F S J,k D O Q,k J J L,k D G I,k E I J,k I L G,k D F F,k E E O,k I G J]),
  ([N G J M,P I M Q,N B L Q,N I M O,P D E F,P B D G,N F I J,N I L Q,P F J M,N J M O,N M Q R],[k A A K,k D K G,k E E O,k G F K,k J E K,k G O F,k E S M,k D M R]), ([P I M Q,N I M O,P O S T,N G J O,N J M O,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B J Q,k K M I,k K Q B,k F Q F,k B E K,k B G J,k D O Q,k D S M,k B Q O,k F Q G,k B I Q,k B I S,k E D I,k J M F,k E S K,k E E T,k E S I,k F G I,k F I I,k F M T,k E F G,k D M G,k G E J,k A I G,k G O M,k I E O,k B B M,k J F I,k G F O,k K Q D,k D O E,k B R O,k G M O,k I B L,k B R L,k K Q E,k G J S,k J B T,k J F E,k D K K,k E S M,k J R M,k D M R,k K A K,k F F I,k D F F,k G F D]),
  ([N I M O,N J M O,P R S T,P O S T,N G J O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K J G,k K O E,k K Q F,k B G J,k E D D,k B Q O,k E F A,k J S R,k E D I,k J M F,k E E T,k J M M,k E S I,k F G I,k F I I,k F M T,k D M D,k D S F,k E B L,k E F G,k F L T,k F Q I,k G E J,k A I I,k G O M,k I E O,k J F I,k G K M,k J T M]), ([N E G J,N A B D,N I L Q,N M Q R,N B L Q,P I L T,N J Q R,P I M Q,N B I J,N I L M,N G J O,N J M O],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k B I S,k D B S,k D F G,k D Q E,k B E K,k I J F,k J M F,k D J R,k D S L,k B Q O,k A I G,k A E G,k J J T,k A J K,k E B M,k G J S,k D R R,k E B B,k F A E,k I A M,k G J Q,k I G R,k B R I,k B S T,k K J B,k D M G,k J D F,k E M K,k D E Q]),
  ([N F G J,P E G M,P I M O,N B L Q,N M Q R,P M O S,P O S T,N I L Q,P E G J,N G J O,N J Q R],[k A A A,k A A L,k A A M,k D G T,k D T I,k B E K,k J D F,k I M B,k D S O,k K O K,k B G G,k E B B,k F O S,k J J T,k D T B]), ([P E I L,P D F J,P I L T,N E I J,N B L Q,P J M Q,N F G K,N J M O,P F G J,N D I J],[k A A K,k F A E,k A K F,k G R E,k D G I,k B T E,k D A L,k G O B,k G F F,k F R R,k E L E]),
  ([N F J M,P E G M,N I L M,N I L Q,N M Q R,P I L T,N E I J,N B L Q,N J M O,P F G J,N D I J,N B I J],[k A A A,k A A G,k A A K,k A A L,k A A O,k E B B,k D J D,k D O E,k J M F,k B Q O,k G F O,k E F I,k J D S,k D E L,k K Q K,k I G Q,k I M D,k D T T]), ([P J M Q,N D E G,N F L Q,N J M O,N F I M,P G K M,N F I J,P I L T,N A B D,N I L Q,P F J M,N B L Q,N D L Q,N E L Q],[k A A K,k A A M,k J E K,k G O I,k I E L,k I Q A,k J J T,k B A L,k B R G,k D K G,k B A K,k F B K,k G S R,k B R L,k G F E,k G F K,k F E B,k E L S,k D E O,k I G G,k E T F,k B S R,k I L G,k F R S,k D G I]),
  ([N A B D,N G J O,P I M O,P M O S,P O S T,N I L Q,N M Q R,N F L Q,P G K M,N F I J,N B L Q,N D L Q,N E L Q,N E I J,N D I J,N B I J,N J Q R],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k E S D,k F L F,k F M K,k F O B,k J O M,k F O E,k B I L,k B Q E,k D A K,k B D K,k B K I,k B O Q,k B G F,k J K D,k F O S,k K Q I,k G F Q,k D F M,k K Q J,k K Q L,k K Q M,k D L R,k D R R,k E E O,k K J F,k I G F,k I I E,k J B T,k F A E,k F E B,k G S G,k B R S,k B R Q,k E L E,k G I L]), ([P M O S,P O S T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K J G,k K O E,k K O S,k B G J,k F O K,k B D R,k D O Q,k E D D,k J J L,k B Q E,k B Q O,k J S R,k E D I,k J M F,k B M I,k B O T,k E D S,k E E T,k E S I,k F G I,k F I I,k F L S,k F M T,k E F G,k J S A,k E E A,k J K D,k B I E,k G E J,k G O M,k I E O,k I Q I,k B B Q,k J F I,k B F M,k B G G,k F Q B,k F O S,k K Q G,k B I M,k B J O,k F L F,k J O M,k B B K,k F Q F,k K Q O,k E I J,k F S J,k K Q D,k D F F,k D F M,k D G I,k D E O,k K Q J,k K J F,k A R E,k E I M,k A R D,k G R E,k G S F,k E J F,k K F Q,k K F S]),
  ([P I L T,N E F G,N E I M,P E I L,P D G M,P G J M,P E F I,P F I L],[k A A I,k A A K,k A A L,k A A M,k F E B,k F A E,k J J L,k B R S,k G S E,k E L E,k D A S,k G I K]), ([N D G J,N E F G,N A L Q,N B L Q,P E F I,N I Q R,P E G J,P F G J,P D G M,N E I M,N J R S],[k A A I,k A A L,k A A M,k D K O,k J J L,k I R O,k J F M,k D A S,k G M S,k G I K,k B R S,k G D O])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P F G J,N J R S,P J K R,N B L Q,N B L M,P F J M,P E I L,N F I M,P G J M,N E I M,N A L Q,P E G J,P D G M,P R S T,N I L M,N D I M,N E L M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k I I E,k I G F,k J B T,k G T K,k J J M,k B Q O,k E S M,k K Q R,k E G A,k B S O,k D E L,k J O Q,k J M R,k K Q S,k E F J,k G S E,k G S Q,k J D O,k E I M,k G D S,k G O O,k B R F,k G J G,k G M J,k D J G,k J F Q,k I R L,k D E Q]), ([N J M O,P E I L,P R S T,P J K R,N M O S,N I L Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B L L,k E B A,k E E M,k J M K,k E G G,k E D D,k J J L,k B Q D,k B Q O,k E S I,k F G I,k F I I,k F L S,k F M T,k B I O,k B O A,k B L O,k E G A,k B D O,k A I G,k A S G,k J K D,k E D M,k D L G,k D Q O,k D T S,k I E Q,k I Q J,k J F J,k G J M,k D F F,k K Q T,k D G S,k D T K,k G S A,k F A E,k G M G,k J O Q,k I R O]),
  ([P J K M,P J M O,N I L Q],[k A A A,k A A G,k A A I,k A A O,k B G G,k J M B,k B Q O,k J M G,k E G O]), ([P D E I,P E F I,N J Q R,P F K O,N F K M,N K R S,N D L O,P G K O,N B L Q,N D E K,N J K M,N I Q R,P E G K,P E I L],[k A A I,k A A K,k A A M,k E I M,k G M G,k E D D,k I R Q,k A I I,k D T Q,k I D D,k J D J,k B R F,k E S M,k G K Q,k D E S,k D J M,k I R M]),
  ([P E F I,N F J M,N E I J,P R S T,N A L Q,P F K O,N E L O,P G K O,N J K M,N G K M,N I Q R,N K R S,N D L O,N B L Q,N D E K,P E I L],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B B A,k B G J,k B D R,k E D D,k J J L,k B Q O,k E D T,k A I I,k D O R,k D S O,k E E E,k E D S,k B I F,k G K T,k B I I,k G F Q,k D F I,k K R D,k A J A,k D G B,k G R E,k D E R,k D E S,k D I A,k I K M,k G K R,k I K K,k D I S,k B R S,k G D O,k G F F,k B R F,k D A Q,k G D M,k G T R,k I A D,k G E E,k E J F,k F S D,k J B B,k D B E,k I F E]), ([N E F I,N J K M,P J K R,N F I J,P R S T,N B L Q,P E F L,P E G K,P G K O],[k A A G,k A A I,k A A K,k A A M,k A A O,k D E O,k I I Q,k B D R,k B Q O,k E T F,k G M E,k E D S,k J I R,k G O G,k I Q T,k G F J,k D G D]),
  ([N I Q R,N E F G,P O S T,P R S T,P E I L],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K J G,k K O E,k K Q Q,k B R E,k F O K,k J M R,k B D R,k E D D,k J J L,k B Q O,k E D I,k J M F,k B Q D,k B Q S,k B M R,k D S I,k E B O,k E F J,k J S D,k D M G,k E D S,k E S I,k F G I,k F I I,k F L S,k F M T,k E E E,k E E B,k A I I,k A M B,k A S K,k B B Q,k K R A,k G O K,k I Q F,k J F F,k G K M,k J E D,k K R B,k E E Q,k B E G,k D J T,k D O R,k E E A,k D M I,k G F Q,k J S E,k I D D,k J D J,k D F I,k E E R,k I J A,k K R F,k E S M,k I O T,k K R E,k B S O,k I K O,k J F R,k J G R,k A O F,k G E B,k A O E,k F S B,k G D S,k B T L,k G T T,k I A F,k I A J,k J A T,k G M J,k E J F,k B R F]), ([N E F G,P E I L,P R S T,P O S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K J G,k K O E,k K Q Q,k K R G,k F O K,k B D R,k J J L,k B Q O,k J S R,k E D K,k J M F,k E S F,k F I F,k F L J,k F M M,k J O Q,k B M R,k D M G,k B M O,k E D S,k E F G,k F A E,k E E E,k E E D,k A R J,k B A Q,k K R A,k G D L,k I E K,k G T T,k J E A,k K R B,k A K F,k B E G,k D J T,k D G D,k B F I,k D A T,k I I R,k F S L,k K D R]),
  ([P E I L,P O S T,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K J G,k K O E,k K Q Q,k K R I,k F O K,k D O Q,k E D D,k J J L,k B Q O,k J S R,k E D I,k J M F,k B M R,k A M E,k B M O,k E S I,k F G I,k F I I,k F L S,k D S F,k E B L,k E F G,k E E E,k E E D,k A I I,k A M B,k A S K,k K R A,k I Q F,k G K M,k I K K,k J J M,k K R B,k A T E,k B E G,k D S O,k B B B,k D I A,k K R E,k G R E,k J O Q,k F A E]), ([N G K M,N B I J,N E G K,P G K O],[k A A A,k A A I,k A A K,k A A L,k A A M,k D F I,k D Q J,k J J L,k G F Q,k J M B,k D O R]),
  ([P O S T,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K J G,k K O E,k K Q Q,k K R J,k F O K,k J J L,k B Q O,k J S R,k E D I,k J M F,k E G G,k I J R,k B M R,k B M O,k B O S,k F G I,k E F G,k B I O,k D R L,k D R K,k B Q L,k I J Q,k A Q O,k G O K,k J M L,k D R G,k K R K,k J J O,k B K I,k E G M,k K R B,k G O O,k J K D,k D R Q,k D Q O,k K J F,k G J E,k D F F]), ([N E F G,N I L Q,P G J Q,P E F I,P D E G],[k A A I,k A A K,k A A L,k A A M,k A I O,k J J L,k E S M,k D M G,k J E J]),
  ([P F J M,N I L Q,N D E F,P L M T,P B D F,N F G J,N J Q R,P G J L,N F G K,N D F K,N E I L],[k A A A,k A A I,k A A L,k A A M,k J T G,k J M F,k J J L,k B B E,k D J J,k A T E,k D E Q,k J T I,k I G R]), ([N I L Q,P G J L,N B I J,N J M O,P R S T,P G K O,N E I L,P G J Q,P E F I,P D E G,N B L O,P G J M,N E I Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k D D F,k D R F,k K R M,k B E B,k F I S,k F O D,k A Q Q,k J M F,k D O Q,k D S M,k J J L,k J J T,k B Q O,k A E K,k E S I,k J S I,k I G A,k I G B,k E I J,k E S K,k B E L,k D M E,k D R I,k D S G,k E B M,k F D F,k G E G,k G K M,k I J M,k A J E,k B R I,k K R O,k E B B,k F L T,k F Q F,k F Q I,k B J O,k J T M]),
  ([P E F J,N G I T,P R S T,P B E I,N E F K,N D F J,N E G L,P F J M,N B I L,P F J L,N E G Q,N E I Q],[k A A A,k A A E,k A A G,k A O G,k I G M,k G I E,k I O G,k J L S,k D I T,k D J A,k B R T,k I R E,k B G K,k B G L,k D J G,k F Q B,k J O T,k J R O,k D J F,k E L G,k J L R,k I M F,k E G I,k F Q F]), ([N E G J,P E F I,P R S T,N J M O,N B L Q,N E I L,P G K O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D Q E,k D D E,k D F S,k D R E,k I J R,k B D R,k D O Q,k D S M,k J J L,k D Q D,k A E K,k A F G,k A I S,k G M G,k A I I,k B D Q,k D F F,k D O S,k G K T,k E I J,k E T O,k G M F,k B G K,k F Q B,k D Q G,k K R Q,k A I A,k F Q E,k G M M,k G O E,k A I B,k D R M,k E A S,k J Q M,k J D K,k G G O,k G G Q,k E B O,k D Q M,k B S T,k I B B,k I J I,k A G O,k B R I,k A G Q,k G G T,k G L Q,k D J D,k K R R,k D E Q,k E M K,k E M M,k D M G,k D M K,k J B T,k J D D,k J E M,k B I O,k F Q F,k D E D,k E F R,k J F A])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P I L Q,P F G J,N E I L,P R S T,N J M O,P E F I,N B L Q,N E F G,P G K O],[k A A G,k A A I,k A A K,k A A Q,k A I A,k K R S,k F Q E,k D D E,k I J Q,k B G Q,k A I B,k E E G,k A F G,k F Q B,k E T Q,k G I F,k G M B,k K M D,k B S A,k J D J,k D B K,k D E L,k E K L,k E K M,k E I A,k G G M,k G L R,k J D D,k J I G,k B R L,k I Q R,k G I B,k D K G,k D K L,k D K O,k I G J,k I M T,k J E M,k J R O,k F Q F,k J I F,k E F R]), ([N M Q R,N J M Q,N I L Q,N E I L,P E G J],[k A A E,k E E O,k E G I,k I G T,k B I T]),
  ([P M Q R,P L Q R,P D K O,P F K O,P G K O,N D I J,N B I J,N F I J,N J M O,N D E K,P R S T],[k A A A,k A A G,k A A I,k A A L,k A A M,k E S I,k F L T,k F Q I,k E D D,k E D A,k A E A,k B I L,k G B A,k J T M]), ([N I L Q,P F J M,P E F I,N J M O,N E I L,P E G J,P G K O,N B I J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k D R F,k F I S,k I J Q,k G F Q,k J M F,k B Q O,k A J T,k G R I,k D M E,k E B M,k K S B,k K S A,k J E K,k A M T,k A O B]),
  ([P J M Q,P F J M,P R S T,N J M O,P E F I,N B L Q,P G K O,N E I L],[k A A A,k A A B,k A A I,k A A K,k G O I,k K R S,k F I S,k D F S,k A G D,k G M G,k K S D,k I O J,k A M I,k A M K,k K R T]), ([N E F G,P I L Q,P R S T,N J M O,P E F I,N B L Q,N E I L,P G K O],[k K R S,k K R T,k A M K,k A M M]),
  ([P J R S,N M Q R,P A B D,P E F G,P E G M,N E I L,P G J M,N J M Q,P R S T],[k A A E,k A A I,k A A K,k A A L,k A A M,k J R O,k E G I,k E I L,k J J L,k K B I,k D F F,k F T K,k I G T,k E R T]), ([N M Q R,P I L Q,P R S T,P E G J,N E I Q,P E F G,P E G M,N E I L,P G J M,N J M Q,N D F K,N B I L,N L M O,P E G L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A Q,k I G D,k E G I,k F Q E,k D F S,k I O O,k E E G,k D L E,k D T R,k I G A,k D G S,k G G S,k B R I,k E I S,k K S G,k J A J,k D T K,k I R O,k E S F,k A D S,k G D J,k F T L,k I F B,k D A S]),
  ([P F J M,P E F I,N E I L,N J M O,P R S T,N B L Q,P G K O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K R S,k K S E,k A Q Q,k D D E,k D F S,k D R E,k I J Q,k B G J,k B D R,k B Q O,k I J O,k D R J,k A E K,k G M G,k A I I,k B D Q,k D R I,k B E T,k B I F,k G K T,k B I E,k G F Q,k K S D,k F Q B,k D F L,k D F M,k A I A,k F Q E,k G M M,k K S F,k A I B,k E E G,k J Q M,k A M I,k G I F,k I G A,k E B O,k I G R,k B S A,k D T B,k D T I,k I B B,k B I O,k K S I,k F Q F,k I M G,k E L G,k J O T,k J Q A,k D T K,k I R O]), ([P M Q R,P E G J,P D F J,N E I L,P E F G,N B L Q,P G K O,N F I J,N J M O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k K R L,k E S J,k F L T,k F Q F,k F Q I,k A Q Q,k D D E,k D F S,k D R E,k I J O,k B G J,k B Q O,k J S S,k J M I,k D R B,k A E K,k A I I,k D R I,k E E T,k D M D,k D S F,k E B L,k B I L,k F D F,k G K T,k B I E,k G E T,k G K M,k I J M,k F Q B,k J T M,k A J E,k D R F,k E A S,k E E G,k A I A,k I G A,k A I B,k D T I,k G G T,k I M G,k B R I,k E I O]),
  ([P E F I,N B L Q,P R S T,N J M O,N E I L,P G K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k K R S,k K S J,k F I S,k D F S,k D R E,k I J O,k D J D,k D O E,k J D S,k G M G,k A I I,k B E T,k G K T,k G F O,k G F Q,k D E L,k D F M,k K S K,k E B B,k B K T,k I O M,k D T B,k I G A,k E E F,k E E G,k B I O,k F Q E,k I G Q,k I M D,k D T T]), ([P E G J,N I L Q,P R S T,N J M O,P G K M,N E F I,N B L Q,N M Q R,N E G K,N E I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A R B,k D F T,k D R F,k K S A,k I G E,k E B R,k E G I,k A Q T,k A J B,k E S I,k F I I,k F M T,k I M E,k A M Q,k B I D,k G O L,k G E I,k B B M,k J F G,k D G I,k D O E,k B I B,k G F Q,k K Q D,k G F J,k G O I,k B S R,k G O F,k F R S,k K Q M,k G D Q,k J O Q,k D M T]),
  ([N I L Q,N M Q R,N E F I,P R S T,N B L Q,N J M O,P G K M,N E G K,N E I L],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k D D F,k D R F,k K S M,k E G I,k B K F,k I J R,k D O Q,k J J L,k A F I,k E S I,k D Q E,k A I G,k A M E,k D F F,k D O S,k D O T,k A E D,k J J T,k G K B,k D M G,k G F D,k B G K,k J M L,k D R R,k G K A,k F Q B,k G J Q,k K J B,k B S T,k J O Q,k F Q M,k D M T,k G D Q]), ([N J M Q,N B L M,N D G K,N G J R,P R S T,P F I L,P E G J,N E I L,N M Q R],[k A A I,k A A K,k A M T,k D E J,k D E K,k E E O,k D F S,k A I E,k I G J,k I G T,k B E M,k A G L,k E R D,k F M I,k A G M,k F R M,k J R O,k B R L,k D K O,k G G K]),
  ([N M Q R,N B L Q,N E I L,P G K O,N J M O,P R S T,P G K M],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K S L,k E G I,k D D E,k D F S,k I J Q,k D O Q,k J J L,k D M O,k A I G,k A E K,k A J B,k G M G,k K S O,k A M E,k G M E,k A I A,k B A J,k F M J,k G M M,k G O E,k D M G,k A I B,k F M M,k D R M,k E E G,k I B E,k G F D,k A G G,k G G Q,k D F F,k D G I,k I R O,k I R S,k K S Q,k I M T,k D K G,k E E Q,k G G K,k B R L,k F R M,k K A A,k E R D,k J S L,k D E G]), ([N B L Q,N J M O,P G K O,P R S T,N E I L,P G K M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K R L,k K S L,k K S R,k A Q Q,k D D E,k D F S,k D R E,k I J Q,k B G J,k D O Q,k J J L,k B Q O,k J S S,k A M S,k D M O,k E S J,k F L T,k F O A,k F Q F,k F Q I,k A E K,k A J B,k G M G,k A I I,k D R I,k E G A,k J M I,k F D F,k G K T,k B I E,k B J O,k A E B,k B D B,k D M D,k D S F,k E B L,k F Q B,k G B B,k J E F,k G K M,k A J S,k J T M,k D O L,k D R F,k B A G,k G E R,k G O E,k F M M,k F R M,k G F D,k B R L,k K G K,k D F F,k K A F,k I R O,k J R J,k D K O])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N D G J,P E G J,N E I Q,P R S T,P D E I,N I M Q],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k A J O,k B G J,k B D R,k J J L,k A J R,k E D T,k B T J,k D K A,k B I F,k A B R,k B G K,k F Q B,k D K L,k I M G,k E O J,k J O T,k J Q A,k D K O,k I R O]), ([P F I L,P D G J,P G K O,P D E I,P M Q R,P I L Q,P R S T],[k A A G,k A A K,k K G K,k E S J,k F R M,k G E R]),
  ([P A B D,P E G J,N E I L,P G J L,N I M Q,N J Q R,N F G K,P E F I],[k A A I,k A A K,k D F S,k E I A,k E I O,k D E L,k I M G,k I G A,k D T I]), ([P E G J,P M Q R,P G J L,P I L Q,P G K O,N E I L,P R S T],[k A A G,k A A I,k A A K,k A A Q,k E S J,k F G J,k F Q F,k D F S,k I J Q,k E T Q,k B G Q,k G O R,k B S R,k K M D,k F Q B,k K S T,k K T A,k D M O,k J D J,k K T B,k B R L,k G I B,k G O T,k G E L,k D T I,k F R F,k I G A,k D E L]),
  ([P F G J,P E F I,P G J Q,N I M Q,N E G J],[k A A K,k J E M,k K M Q,k E S O]), ([P M Q R,P F J L,P R S T,N J M O,P I L Q,P G J L,P G K O,N E I L,P F K O],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K T D,k E S J,k F G J,k F Q F,k D D E,k D F S,k I J M,k D O Q,k D S M,k J J L,k B G Q,k A E K,k G O R,k D F F,k F Q B,k G Q A,k E I J,k E T O,k G F D,k G O Q,k D Q G,k I B B,k G Q D,k B R I,k D M O,k J D K,k K T E,k D M G,k E S K,k B S Q,k D E Q,k F R G,k G E L,k G G O,k G G T,k D J D,k K R R]),
  ([N B I L,N E I Q,P E F J,P R S T,P L M Q,P D E G,P B E I,N E F K,P F J L,N J M O,P B D F],[k A A G,k A A I,k A A K,k A A M,k G I E,k G G T,k A E J,k G G O,k D O Q,k B R T,k D J D,k A E I,k E T O,k I G M,k I O J,k K R R,k J L R,k G D K,k J R O,k E S F,k D J G,k I R L]), ([P B I L,N G I Q,P R S T,P G J M,N E I L,P E F J,P L M Q,P A B I,P I L Q],[k A A G,k E M B,k A I B,k E M E,k D R D,k I G R,k E M F,k J S L,k J K J,k E B D]),
  ([P D E G,P E F J,P R S T,P L M Q,N J M O,N L Q R,P G J M,N E I L,N D F K,P A D E],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D R F,k A Q Q,k D D E,k D F S,k A E J,k B G J,k D O Q,k B L B,k E A S,k J Q M,k D R J,k A E I,k E I J,k E O E,k F R G,k D J K,k B I F,k B R I,k K T I,k I J M,k G G O,k G G T,k G I E,k K T G,k D Q M,k D J D,k B R T,k E O K,k E O L,k E O M,k B F R,k I G M,k J Q E,k E L B,k J K M,k D J G,k E F S,k I R D,k J K T]), ([P E I Q,N B I L,N L M O,P E G J,N E I M,P R S T,N F G J,N D F K,P D E I],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A G S,k B S M,k E I Q,k F A I,k G L T,k B G J,k J J L,k D T A,k D E I,k B R I,k A B L,k D G S,k A Q B,k I I I,k B I F,k E M J,k G G S,k J Q E,k G Q F,k D T R,k D T K,k I S E,k I R I,k E F S,k J Q F]),
  ([N B I L,P G J M,P E G J,P R S T,P I L Q,N M Q R,N E I L,N D F K,P E G L,N E I M,N F G J],[k A A I,k A Q E,k I G T,k A M K,k D F S,k B I O,k A M M,k K T K,k I O M,k K S I]), ([N F G J,N M Q R,N E G K,P R S T,N E I L,N J M O,N L Q R],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D T B,k D R F,k E G I,k B T T,k D F S,k B K F,k B D R,k D S M,k J J L,k J Q M,k B I R,k B E F,k B D Q,k A T F,k D M G,k D Q K,k E B O,k F A F,k A T E,k E S K,k K S R,k I J M,k D E Q,k A J G,k B S Q,k A J E,k K T J,k D F F,k D F L,k I G T,k K T L,k A G T,k E M B,k F G B,k F G F,k A B F,k B S A,k F E F,k J R O,k D T K,k G Q K,k I R O,k E M J,k G B E]),
  ([P I L M,P A D E,N E F G,P G K O,P L M Q,N F I J,P E G J,N E G K,P A E I,P B I L],[k A A I,k E M B,k A B F,k B S A,k G F L,k F F D,k D M O,k J D J,k F R F,k D E L]), ([N A B I,P E G J,P I L Q,N F I J,N E G K,P B E I,P A D E,N E F G,P G K O,P L M R,P R S T,N G J M,N B Q R,N J M O,N E J K,N B I J,P A E I],[k A B G,k F R T,k B S E,k D G I,k G Q M,k E E Q,k J S L,k K A D,k K I Q]),
  ([P D E F,P J M R,N E I L,N J M O,P A D E,P B F I,N B Q R,P I L Q,N I Q R,N B I J],[k A A I,k A A K,k G F O,k D O E,k G Q S,k J F R,k E M O,k D M O,k E L R,k G Q Q,k F R S,k I R G,k D G I]), ([P E G J,P E I Q,P I L Q,N E F G,N E I L,N J M O,P R S T,P B I L,P L M Q,P J K R,P G K O,P G J L],[k A A A,k A A G,k A A I,k A A K,k A A L,k F L J,k B T T,k D D E,k D F S,k I J Q,k E T Q,k I J R,k E I Q,k G L K,k A I L,k B S R,k D F I,k K M D,k F F R,k B R F,k G B E,k B R L,k J G K,k E M J,k K T O,k G R A,k D R D,k I G T,k D K G,k K T Q,k G F K,k E M E,k J S L,k E E Q,k K T R,k A I R,k D E L,k F B J,k J D A])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P A D E,P G J R,P F G J,P R S T,P D E G,N A B F,P D E I,P E I Q],[k A A G,k F Q M,k G B E,k G Q O,k E M J]), ([P E I Q,P B I L,P M O R,N L Q R,N J M O,N E I L,P R S T,P G K O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A R B,k K R L,k F L J,k A Q Q,k D F S,k I J Q,k B G J,k I J R,k D O Q,k J J L,k B Q O,k E E G,k J Q M,k B R A,k D R J,k F A I,k G L K,k G O R,k E G A,k J S G,k B I F,k F F R,k F G J,k D R L,k J Q E,k E G I,k K T M,k J G K,k I G A,k K T S,k D F F,k D Q E,k D Q I,k K M Q,k G F D,k J G I,k J F M,k J G A,k A E F,k A G F,k E S Q,k D M O,k E L R,k F B J,k F F D,k F F F,k K T T,k B T F,k D R A,k D R D,k B S T,k F F L,k J S L,k D R S,k G J Q,k G S S,k G R B,k G B G,k E M J]),
  ([P F I L,N A B Q,P D E J,P R S T,N F Q R,P M O R,N J M R,N L Q R,P L M Q,P B F I,P B D F,N E I L],[k A A A,k A A B,k A G J,k F F D,k A M T,k D R F,k F F B,k D R A,k D R D,k D O L,k F B J,k F F F,k F F M,k B T F,k J S L,k G B G,k D R S,k G S S]), ([N F I L,N E G J,P R S T,P F G J,N I Q R,P G J M,P L M Q,P B I L,P D E F],[k A A I,k A A K,k J B T,k D M O,k F G B,k E S Q,k J E T,k J F M,k J R O,k D Q I]),
  ([N A D E,P D E F,P R S T,N L Q R,P L M Q,N E I L,P F G J,P B I L,P M O R,N J M O,N E G K],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k D R F,k B S R,k A E F,k I J R,k D O Q,k E E G,k A I B,k B S T,k E T L,k G F D,k E T Q,k F G F,k A G K,k D Q E,k F F R,k J K J,k L A D,k F F D,k F F F,k L A B,k D R A,k D R D,k E M J,k J S L,k G R B,k D R S,k G J Q]), ([N E G J,N B L M,P F I L,P I L Q,P F G J,P A D E,N J M O],[k A A I,k A A K,k A A L,k A A M,k D Q E,k D O Q,k J J L,k G K A,k D F F,k F Q M,k G F D,k E L R]),
  ([P B F I,P L M R,P R S T,N G J M,P I L Q,P F I L,N E I L,N J M O,P D E F,P A D E,N B Q R,N I Q R,N B I J],[k F F F,k K T R,k J S L,k E E Q]), ([P M R S,P E G J,N E G K,P I L Q,P J K M,P D E F,P B E I,P A D E,P B I L,P L M R,P R S T],[k A A A,k F M S,k J S L,k J D E,k E M E,k K I Q]),
  ([N I L M,N B Q R,P E J L,N J M O,N E I Q,N E G K,P I L Q,P J K M,P D E F,P A D E,P B I L,P R S T,P F I L,N E I L,N B I J,P F G J,P M O R],[k A A A,k A A G,k A A K,k A A O,k A I B,k G L E,k D R A,k D R D,k B Q O,k F G F,k G R B,k E G A,k L A F,k I G T,k L A I,k L A G,k E E Q,k I R S,k D G I,k F T I,k G F J,k E R K,k J D E]), ([P I L M,N E F L,N E G K,P L M Q,P D E I,P A D E,P A E I,P G J L,P F I L,P B I L],[k A A I,k A A L,k A A M,k B A D,k F F D,k E M B,k D O Q,k J J L,k B A B,k F Q T,k A B F,k F R G,k E L T,k B S A,k D F F,k G G L]),
  ([P A B L,P F I L,N E I Q,N E G K,P J K M,P D E F,P A D E,P B I L,P R S T,N J M O,N E I L,N I L M,P F G J,P M O R,P M O S,P B L Q],[k A A A,k A A G,k A A Q,k D R A,k A B M,k E M I,k E M G,k E M J,k D R F,k D R M,k G K B,k L A J]), ([P F I L,P D E F,P J K M,N E G K,P B I L,P R S T,N E I L,N E I Q,N J M O,P F G J,P M O R,P M O S,P B L Q,P L M Q],[k A A G,k A A I,k A A L,k A A M,k A A Q,k A M T,k A G T,k F G I,k B T T,k D D E,k D F S,k D O Q,k J J L,k F G F,k D R F,k D R M,k E E G,k L A E,k L A K,k D R D,k L A L,k A B K,k F T D,k F R G,k D G I,k D F F,k I R S,k I G T,k L A I,k E E Q]),
  ([P D E F,P B I L,P F G J,P R S T,P L M Q,P J K M,N E G K,N E I L,N E I Q,N J M O,P M O R,P M O S,P B L Q],[k A A G,k A A I,k A A K,k A A Q,k A G T,k L A M,k F G I,k F G F,k D M O,k D R F,k E A S,k L A E,k E S Q,k E S T,k F R F,k D O E,k E M B,k E M E,k J F R,k D R D,k J B T,k J S L,k E E Q]), ([P B I L,N J M O,P R S T,P J K M,N E I L,P G K O,P M O R,P M O S,P B L Q],[k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k F G I,k D F S,k I J Q,k D R F,k E A S,k E E G,k J Q M,k L A A,k E B O,k K T F,k E G I,k K T M,k I G A,k L A O,k A J B,k D E L,k I O I,k J D J]),
  ([N F I L,P F G J,P R S T,N B I L,P L M Q,N J M O,P G J L,N D G K,P F G L,N E F G,P G K O],[k A A B,k A A G,k A A I,k A A K,k J B R,k B S M,k D M O,k J D J,k D E L,k E I A,k E S Q,k E S S,k G G M,k B R L,k J F A,k J I G,k G I B,k D K G,k J B T,k J E T,k B I O,k D O K,k D Q L,k J I F,k G G O,k J R O,k D F F,k D K O,k I Q R,k J F M,k G L R,k E M F]), ([N E I Q,N D G J,N M Q T,P R S T,N I Q R,P E G J,P G J M],[k I R O,k I O M,k D K O,k J R O])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P I L M,N E I M,P R S T,P F I L,P D E I,N I Q R,N J M O,N B I L,P G J L,N D G K,P L M Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A Q M,k B A D,k A G I,k E R D,k F F D,k F M I,k A G S,k B G J,k J M R,k D O Q,k J J L,k B L B,k D D E,k F R M,k D E I,k D K S,k G F D,k B R L,k B I F,k I J Q,k D F F,k G G K,k G G L,k D K G,k B S A,k L A S,k E L I,k G D D,k J Q E,k E R M,k D K O,k J G L,k I R I,k E F S,k F M L]), ([N J M O,N E I L,P R S T,P G K O,P G K M],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K R L,k K S S,k D F S,k I J Q,k B K F,k I J R,k D O Q,k J J L,k E G B,k E G D,k F G I,k L A Q,k D R F,k D R M,k E A S,k E E G,k J Q M,k A R Q,k G G Q,k E B O,k G G R,k B S T,k D G E,k D G I,k K T F,k A J S,k E G I,k J M L,k K T M,k E O I,k A T G,k I G A,k L A R,k A G I,k B A J,k A G J,k F M M,k G F D,k L A T,k D F F,k D E G,k I G T,k D K G,k G G K,k B R L,k E I Q,k K A A,k I R S,k J S L,k E E Q]),
  ([P J M O,P J K M,P R S T,P M O R],[k A A G,k A A Q,k K R B,k J Q O,k F Q E]), ([P F G J,N B I L,P E I L,P I L Q,N J M O,P R S T,N F G K,N F I L,N I L M],[k A A G,k A A K,k A A Q,k A F R,k A R A,k D E G,k D I K,k J B T,k F K T,k F A B,k F L J,k D K G,k E A S,k E E G,k G G J,k K L M,k A L B,k D A L,k A L A,k G G I,k B R L,k D J D,k E J R,k F R I,k J F R,k E Q O,k E E Q,k J S L]),
  ([P M R S,P G J M,P I L Q,N B D F,P A F G,P E I L,P L M R,P R S T],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A R A,k F L R,k J S L,k F K T,k D J S,k J J L,k A Q S,k E Q O,k J Q M,k F A Q,k E B O,k G S L,k K K O,k D A S,k F R J]), ([P B D G,N D E L,N I Q R,P G J M,P I L Q,P R S T,N I L M,P M O R,P D F J,N M R S,P A B D],[k A A M,k D D R,k D J R,k A E T,k E K A,k K J L,k J K J,k E B D]),
  ([P A B D,P G J M,P M O Q,N F J K,P B F G,P R S T,P E I L,P M O R,N B I L,N I L M,P I L Q,P D F J,N M R S],[k A A G,k A A I,k A A K,k A A L,k A A M,k D E E,k D E F,k A R A,k D S L,k J J L,k F Q I,k A Q S,k F L J,k E J E,k L B F,k D A S,k G S L,k G T F,k E Q T,k I T F,k A F E,k A D F,k E J L,k F R K,k I E D,k I E G,k B S I,k E B B,k G I I]), ([N B I L,N I L M,P R S T,P E I L,P M O R,P M O Q,P I L Q,N J M O,N F G K,N F I L],[k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k D E E,k D E G,k A F R,k L B D,k F K T,k B K G,k J D K,k D S L,k J J L,k J J Q,k A F S,k D T B,k J Q M,k D A B,k D D I,k D G S,k G J B,k E B O,k G F B,k B S J,k B B J,k D A O,k L B E,k L B G,k A B A,k B R I,k G T B,k G T E,k A F A,k A F E]),
  ([P F J M,P D F J,N A B D,P I M R,P M O R,P R S T,P I L Q,N I L M,N F G J,P E I L],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k G T D,k A K T,k A R A,k F K T,k F A B,k D J R,k D S L,k J J L,k A Q S,k J Q M,k G S B,k A J K,k D A B,k E B O,k D F F,k F Q Q,k F R B,k K J M,k G L I,k G B F,k F E T,k E M J,k I T E,k G Q J,k G Q L,k I B J,k G F B,k B R I]), ([P J M R,P A F G,P R S T,P G J M,P E G J,N I Q R],[k A A G,k A A I,k A A M,k I S Q,k J K J,k D S M,k E R B,k G B S]),
  ([P D E L,N F G J,P I L Q,N F J K,N A B D,P M O R,P R S T,N I L M,P E I L,N J M R],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A R A,k F A B,k B D O,k D J R,k D S L,k E D B,k J J L,k A Q S,k A J K,k D A B,k D G S,k F A Q,k D F F,k F R B,k J R J,k J S L,k G B F,k D T K,k E B D,k E D Q,k E M J,k L B J,k G Q K,k B R G,k B T G,k G F B,k F Q L,k E L D]), ([P G J M,N A B D,P I L Q,P R S T,N I L M,P E I L,P M O R,N F I L],[k A A G,k A A I,k A A K,k A A L,k A A M,k A R A,k E A G,k J B T,k F A B,k J D K,k D J R,k D S L,k J J L,k F L J,k A J K,k D A B,k D G S,k D F F,k L B K,k L B L,k K J M,k E B D,k J S L,k L B E,k F E J,k G F B]),
  ([N A B D,P B L Q,P E I L,P I L Q,P J K M,P M O S,P R S T,P G K O,N I L M,P M O R,N F I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A Q,k L B B,k D I K,k E A E,k E A G,k J D B,k L B M,k J B S,k F G I,k J D J,k F A B,k D K G,k D T B,k E E K,k E E G,k A I Q,k K L M,k D E Q,k A L B,k B T E,k G R K,k K L F,k A L A,k A K F,k J S L,k B R L,k D G I,k E E Q,k G G J,k A G A,k F E Q,k F E T,k I I M,k I S M,k G F G,k D J D,k E L D,k F S E,k F R R,k G B I,k G Q M,k E M J]), ([P B D F,P J M R,N I Q R,N J M O,P D F I,P A B D,P F J L],[k E J R,k E J S,k J F R,k D J D]),
  ([P J M R,P A B D,N I Q R,N J M O,N D E I,P G J L,N F G K,P D F I,P R S T,P F J L],[k A A I,k A A L,k A A M,k L B Q,k D J S,k J J L,k D A L,k A J K,k K L M,k D F F,k D A B,k D T B,k L B K]), ([N F G J,P A B D,P M O Q,N F J K,P R S T,P E I L,P M O R,P I L Q,N I L M,N J M R,N J M O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A R A,k D T E,k F K T,k J L T,k D S L,k E D B,k J J L,k A Q S,k F L J,k D A B,k D D I,k D G S,k E J E,k E J O,k D A O,k L B E,k B L Q,k E B D,k L B F,k B L O,k G S J,k D A S,k D T K,k E Q T,k I T F,k I F Q,k A D F,k E J L,k E R B,k F R K,k I E G,k G B M,k B S I,k G I I])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N I L M,N F I L,P R S T,P I L Q,P M O Q,P E I L,P M O R,P J K M,P M O S,P G K O],[k A A G,k A A I,k A A K,k A A Q,k D I K,k E A G,k A R A,k J D B,k L B B,k F K T,k J D J,k F A B,k A Q S,k F L J,k E A S,k E E G,k L B I,k A I B,k A I A,k L B O,k E J E,k L B R,k L B S,k G R M,k J B T,k D A L,k E E Q,k F R E,k J S L,k E M E]), ([P A E I,P I L M,P E I L,P R S T,P I L Q],[k A A E,k A A G,k E Q L,k G E Q,k E G I,k E S J]),
  ([P D G J,P B D I,P E I L,P I L Q,N A B D,P R S T,N F G K,P I L M,P D F I,P G K O,P F G J],[k A A E,k A A G,k A A Q,k K L K,k F K T,k E G I,k E E G,k K L J]), ([N D F G,P B F I,P R S T,N F G K,P E I L,P I L M,N J M O,P I L Q,P D F I,P G K O],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k B T E,k D A L,k A R A,k L D A,k F K T,k F A A,k J J L,k B G Q,k A E R,k F L J,k F R I,k E E G,k A I Q,k D G S,k F Q B,k D E L,k L D B,k F I M,k D K G,k D K L,k F I O,k I Q K,k F L T,k E F R,k F K S,k J R O,k D K O,k I S G,k J F M,k E R B,k G B Q]),
  ([P L M Q,N A B D,P F K O,P D F G,P I L M,P B D I,P E I L],[k A A I,k A A M,k F D G,k F E G,k D S M,k I B B,k G F B,k B R I]), ([N A B D,P D F G,P I L Q,P E I L,P R S T,P I L M],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k F K T,k F A A,k D S M,k J J L,k E E G,k J Q M,k K L M,k E B O,k D A B,k F Q Q,k L D E,k E G I,k F G J,k G Q B,k K J R,k G F B]),
  ([P M Q R,N F G J,P R S T,P E I L,P I L Q,N A E I,P A B D],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k E S J,k F L T,k D J S,k J J L,k B G Q,k G E K,k F R J,k F Q B,k D A S,k D T I,k J T O,k J B E,k J B I,k J R J,k I F B,k D T K]), ([P J R S,P B D I,P D G J,P A B D,P G J M,N M Q T,P R S T],[k A A M,k A A Q,k J R O,k J R J,k I E I,k J J T,k E K J,k B J M,k B J L]),
  ([P B D I,P I L M,P E I L,P R S T,P A B D,P D G J,N I Q R,N F G J,P G J M,N M Q T,P I M Q],[k A A E,k A A G,k A A Q,k A Q M,k L D I,k E K G,k E G K,k D T K,k B L B,k I F M,k I F O,k F L I,k G B L,k E F S,k E R B,k I T B]), ([N F I L,P I L Q,P E I L,P R S T,P G K O,P M O Q,P M O R,P J K M,P M O S],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A R A,k K O E,k L B B,k L B T,k F K T,k D D L,k D I L,k J D J,k F A B,k J D K,k D J S,k J J L,k A Q S,k F L J,k B R A,k L D A,k E E G,k J Q M,k L D D,k J S G,k K L M,k L D F,k E A Q,k D T B,k F R J,k L D G,k D A S,k E G I,k J M L,k A S F,k B L B,k F K S,k E J G,k L D J,k D B D,k I E E,k E J L,k E J M,k I T B,k J B J,k E F S,k J R E,k J B Q,k D T K,k I F A]),
  ([N F G J,P F K M,P M O R,P I L Q,P R S T,P E I L,P M O Q,N J M O,P F I L],[k A A G,k A A I,k A A K,k A A L,k A A M,k A R A,k D T B,k F A B,k D A G,k D J S,k D O Q,k J J L,k F L J,k A J K,k A T F,k D A B,k D G S,k D M G,k D F F,k A T E,k A D J,k A K O,k A M E,k L B K,k G B T,k F B J,k K L A,k E R B,k E B T,k L B S,k I T F,k B R I,k L B L,k G S K]), ([P D G J,P G J M,P E G J,P F L Q,P M O R,P R S T,P E L Q,P A D E,N A B D,P I L Q,P B D F,P B D I,N D F I,N E L M,N I L M],[k A A A,k A A G,k A A L,k A A M,k A A O,k A A Q,k G S Q,k G S L,k F L S,k J L T,k B D O,k E D B,k E O Q,k G B F,k G D F,k J Q M,k J S L,k E M J,k E R M,k E F J,k E D Q,k G R B,k J G O,k G Q J,k G J S,k I B L,k B R L]),
  ([N F Q R,P D J M,P B D J,P M O R,N E Q R,P E I L,P I L Q,P G K O,N E F G,P I M R,P F I L,P G J M,P L M O,P J K R],[k A A A,k A A I,k A A K,k A A L,k A A M,k B A J,k J G Q,k I S T,k J G K,k F A B,k D J S,k J J L,k B A I,k B S S,k A J K,k D F F,k I G J,k E M Q,k D E L,k D E O,k F E A,k I S J,k B R S,k J D O,k E L D,k I T E,k G I L]), ([N M R S,P B D J,P I L Q,P R S T,P E I L,P M O R,N E Q R,P G K O,N E F G,P F I L,P G J M,P L M O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K O E,k A R A,k I T D,k F K R,k I T F,k F A B,k D J S,k J J L,k B R A,k A Q S,k J Q M,k B D O,k A J K,k B E I,k J S G,k E D Q,k D F F,k I I M,k E E E,k I S Q,k D L S,k G I M,k L D O,k E R M,k F F R,k G D E,k G L O,k B S D]),
  ([P G J M,N E Q R,P F I L,P I L Q,P E I L,P R S T,P M O R,P J K M,P G K O,N A B D,N I L M,P F G J],[k A A A,k A A K,k A A L,k A A M,k A A Q,k B A J,k A R A,k I T D,k F A B,k J L T,k D J R,k E D B,k J J K,k B A I,k A Q S,k E E G,k I T F,k A J K,k K L M,k I I J,k I I M,k D F F,k B R F,k A K I,k B S S,k F B J,k A K G,k B R O,k L D M,k A L S,k A L R,k B R Q,k L D Q,k F M S,k J S L,k I G J,k J D E,k E M Q,k K A D]), ([P M R S,P B D I,P I L Q,N A B D,P G K O,P F I L,N J M O,P J K M,P L M R,P R S T],[k A A A,k F M S,k J S L,k J D E,k F J B,k K A J,k D E O])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P D G K,P I M R,P B D I,P R S T,P G K O,P E L Q,P A D E,N E Q R,P G K M,N E L M,N D E I],[k A A G,k A A I,k A A M,k A A O,k G S M,k G S F,k J J O,k G B F,k E G Q,k E M J,k I T E,k G Q J,k I B L]), ([N E Q R,N I L M,P I L Q,N A B D,P G K O,P G K M,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K O E,k F Q E,k J L T,k B D O,k E D B,k J J O,k B Q O,k E E G,k J Q M,k B K I,k E G Q,k E G R,k E G O,k E B O,k I T F,k J Q O,k B B J,k I I M,k L B A,k A R A,k F A B,k L B T,k A Q S,k A K I,k B S S,k B A J,k L D L,k A K G,k D G I,k B A I,k G R E,k L D R,k B R O,k B R F,k D K G,k L D S,k F B J,k E D Q,k E E Q,k A L E,k L D T,k D J D,k B R L,k I S M,k G F G,k G G K,k G F E,k E L D,k G L O,k F F L,k F E A,k F F R,k J D E,k I R A,k D E O,k E M Q,k G B D,k I G L,k E M J,k B S E,k G Q M]),
  ([N I L M,N A B D,P R S T,P G K O,P I L Q,P G K M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K R L,k L E A,k F Q E,k J L T,k D J R,k E D B,k J J L,k J J O,k B Q O,k E R B,k F A T,k F E T,k A S O,k E E G,k B K I,k E G Q,k E G R,k E G O,k A S Q,k J Q O,k I E G,k A G B,k L B A,k G T M,k A Q R,k L B T,k B R O,k F L J,k B A J,k G L J,k G L I,k L D S,k B A I,k G T G,k G T I,k B R L,k B R Q,k G G J,k G L G,k B T J,k D K G,k F R A,k J K J,k G B O,k D L S,k G I M,k G I Q,k I O F,k J G Q,k F J T]), ([P E Q R,P B D G,P R S T,P E G J,P E I L,P I L M,N E F I,P G J L,P E L Q,P E I Q],[k A A E,k A A G,k A A I,k A A L,k A A M,k A A Q,k B R E,k F E T,k J A E,k D J S,k J J L,k A R S,k A F T,k A G B,k G F A,k F L K,k G G J,k A F K,k A F L,k B T J,k D K L,k G R D,k I O D,k F Q S,k B D E,k E G I,k E K T,k F O A,k A O O,k I L K,k J J B,k E K R]),
  ([P F Q R,P G J Q,P R S T,P B E F,N E I J,P E I L,P I L M,P I L Q],[k A A E,k A A G,k A A I,k A A L,k A A M,k L D A,k F E E,k F F R,k J J B,k D A G,k J J L,k I O D,k G L O,k A D D,k E G I,k B S D,k B T R,k F O A,k E K R,k I L K]), ([N E F Q,N D G J,P G K O,P I L Q,P F G J,P B D G,N E I J,P R S T,P E I L,N F Q R,P I L M],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A Q,k I L S,k I O D,k L D A,k D A G,k J J L,k F Q B,k E G I,k A D D,k D K B,k F L T,k F O A,k B T R,k J G K,k I Q R,k K A E,k D K O,k J R J]),
  ([N D G J,P B D G,P F I L,P I L Q,P G K O,P F G J,P R S T,P E I L,P I L M],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A Q,k B A J,k A R A,k K L A,k L D A,k D A G,k D J S,k J J L,k B G Q,k D K F,k B A I,k A Q S,k A D D,k G F A,k B T J,k D K B,k F Q B,k B T R,k A B Q,k D K L,k L E D,k I S T,k I T B,k L E E,k E G L,k J G K,k L E F,k D E O,k E O B,k G E M,k J J D,k J J I,k E S J,k J R J,k E G I,k D K O,k B B L,k I Q Q,k E M S]), ([P B D G,P I L M,P E I L,P G K O,P F I L,N A B D,P I L Q,P R S T,P F G J],[k A A A,k A A B,k A A E,k A A I,k A A M,k B A D,k K L A,k L E G,k D J S,k B A B,k K G K,k G F A,k E G I,k F E D,k F E G,k I F T,k G F G]),
  ([N A B D,P I L Q,P G K O,P R S T,P G K M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K O E,k L E B,k B G J,k J J L,k J J O,k B Q O,k B I L,k B K I,k E G Q,k E G R,k E G O,k B G S,k L B A,k A Q M,k L D F,k L D K,k A Q L,k D G S,k L E I,k B R K,k B R L,k K G K,k I B E,k E G I,k F A L,k F D G,k G R R,k B R O]), ([P I L M,P L M Q,P R S T,P E I L,P A B D,P F I L,P I L Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K R L,k I O D,k F I T,k F K T,k J J L,k B R A,k E I G,k F J T,k J Q M,k D E O,k J S G,k J G K,k E E E]),
  ([N F Q R,N E F I,P R S T,P E I L,P I L Q,P E J M,P A B D,P F L Q,P L M R,P L M O,P M O R],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k J G Q,k F K T,k A A R,k A O R,k J J L,k J Q O,k E I K,k B K F,k D F F,k J D E,k D B M,k D E O,k E K O,k E I G,k E I I,k I G J,k I R A,k I T S,k E E Q,k J S L]), ([P F Q R,P L M R,P R S T,P E I L,P I L Q,P A B D,N J M O,P M O Q,P L M O,P F I Q],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A R A,k B A I,k E R M,k F J T,k F K T,k D J S,k J J L,k A Q S,k A D K,k A D O,k G D B,k A O L,k I O F,k D L M,k E E G,k E J E,k F R O,k F T G,k D A S,k D B F,k G R L,k G S L,k E I I,k I T S,k J A E,k J S L,k I F F,k E E Q]),
  ([P B D J,N E Q R,N J M O,P F I L,P J M R,P F J L,P I L Q,P A B D,N A E F,N B I J],[k A A G,k A A Q,k F S A,k A F B,k F M J,k I S M,k E K E,k D L M,k D J D,k A L I,k A L L]), ([N E Q R,P J M R,P R S T,P A B D,N D E L,N J M O,P F I L,P I L Q,N B E J,P E F I],[k A A D,k A A K,k A A M,k A A Q,k E Q G,k I S I,k E B R,k J E Q,k E D L,k I T A,k A F Q,k L E O,k D B F,k I E S,k I F F,k J B O,k E J M]),
  ([N G J M,N F Q R,P A B D,N J M O,P F I L,P I L Q,P E L Q,P R S T,P E F I,P E J M,N M R S,N M Q R],[k A A A,k A A B,k A A G,k A A K,k A A Q,k J G M,k E E Q,k E E O,k F I S,k A A R,k E J E,k D L M,k E L K,k L E Q,k E J L,k E R B,k I D T,k A D I,k D A M,k F T E,k G B K,k D B F,k I F K]), ([P E Q R,N F L M,P G J M,N F I J,P A B D,P F I L,P I L Q,P E I Q,P R S T],[k A A G,k A A I,k A A L,k A A M,k B A J,k E R B,k F G M,k D J S,k J J L,k B A I,k A D G,k I D T,k F R J,k B T F,k D A S,k G B R,k G S T])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N M Q R,P A B D,P F G J,P M O R,P F I L,P I L Q,P R S T,N J M O,P E I L,P M O Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B A J,k K O E,k A R A,k E G I,k F K T,k J J L,k I M K,k B A I,k B R A,k A Q S,k L E K,k J Q M,k E I T,k E J E,k E B T,k E D B,k J S G,k D G I,k L E M,k E E E,k J G Q,k L E L,k J G K,k E Q G,k F J B,k J S L,k L E R,k L E S,k I T F,k G S L,k I I J,k D A S,k F Q O]), ([P I L Q,P G K M,P G K O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K O E,k L E J,k F Q E,k J J L,k J J O,k B Q O,k J Q L,k J Q M,k B K I,k E G Q,k E G R,k E G O,k B M E,k E B O,k J Q O,k E E B,k B B J,k L B A,k L D K,k L D L,k L E T,k F L T,k F O A,k I Q L,k I L L,k J F K,k E I E,k D E O]),
  ([P F G J,P G J M,P E F I,N A L Q,P F I L,P A B D,N D E I,P R S T,P M O Q,N E L Q,P G K O,N F I M,N D E F,N E L M,P G J L],[k A A G,k A A I,k A A K,k A A L,k A A M,k K M Q,k I I J,k A A R,k J J L,k D E L,k E L A,k J D O,k A F F,k I Q J,k G S E,k D A S,k A E Q,k F Q O,k E J Q,k E Q I,k G E B,k J O Q,k D I R]), ([P G J M,N E Q R,P A B D,P R S T,N I L Q,P E I L,P F I L,P M O Q,P G K O,N D E F,N M Q R],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k E G I,k E I M,k B G J,k A O R,k B D R,k D J S,k D S M,k E D I,k J J L,k J J T,k B I T,k B L B,k E I K,k E D T,k A S M,k B O E,k E S I,k F L S,k F M T,k B E I,k E B B,k B D O,k B E M,k D F F,k B I F,k A S I,k G D M,k B B M,k E D O,k J D E,k D E O,k I O S,k L F B,k A M K,k D G S,k I I L,k E J O,k D A O,k G S B,k K I B,k G E D,k J O I,k F R J,k D T K,k D A S,k I F B]),
  ([N B D F,N I L T,N E Q R,N G J M,N J M O,N D E Q,P R S T,P J M Q,P G K O,N F I M,N D F G],[k E E L,k D A L,k J D O,k J D S,k B K A,k I E A,k J O O,k A E S,k E E Q,k D B F,k I F F]), ([N I L T,N G J M,N J M O,P A B D,P E F I,N A L Q,P R S T,N E L Q,P J M Q,N F I M,P F I L,N E Q R,P G K O,N D E I],[k A A A,k A A B,k A A D,k A A G,k A A K,k D T B,k B G E,k E B R,k J O Q,k G D M,k A T T,k I Q G,k G R E,k L F E,k E J Q,k E J S,k D I Q,k D I R,k D J D,k J O O,k G E B,k I Q A,k E E Q,k F S A,k I F F,k D B F]),
  ([N E Q R,P F I L,P I J M,N I L Q,P A B D,P R S T,P G K O,N J M O,P E I L,P M O Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K R L,k F Q K,k E I M,k B G J,k B K G,k J M F,k B D R,k E D D,k E D I,k J J L,k B R A,k B F M,k B M M,k D M D,k D S F,k E B L,k E D T,k A S M,k E S I,k F G I,k F L S,k F M T,k J S G,k E J A,k B I F,k A E A,k G D M,k A I I,k B B Q,k E E E,k G B A,k I F D,k G K T,k J E E,k K S B,k B O G,k E G I,k J M L,k A S I,k B B M,k K Q D,k D E O,k L F D,k I O S,k D K G,k E E O,k L F F,k E Q I,k J A L,k E J F,k G S M,k K F R]), ([N G J M,N A E Q,P A B D,N D E I,N J M O,P R S T,N D E L,N I L Q,P I J M,P F I L,N D G K,N M Q R],[k A A A,k A A E,k A A G,k A A L,k A A M,k D T B,k E E O,k E G I,k B K F,k E D I,k G D A,k B K J,k F G I,k F L S,k F M T,k G O K,k I D L,k I Q F,k B B M,k J F F,k D B F,k K Q D,k F S D,k D E O,k A D G,k K F S,k D G B,k J O Q]),
  ([P F I L,P A B D,P R S T,P M O Q,P G K O,N I L Q,N J M O,P I J M,P E I L],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K R L,k L F G,k F Q K,k E I M,k B K F,k J M F,k A O R,k D S M,k E D D,k E D I,k J J L,k B R A,k E R B,k I T G,k J A E,k J A K,k J B B,k J B I,k B M M,k D M D,k E B L,k E I K,k E S I,k F G I,k F L S,k F M T,k J S I,k E J K,k E I I,k E J B,k E J F,k E J I,k J S G,k D F F,k A I I,k A S K,k B B Q,k I B R,k E E E,k G K T,k I A F,k J E E,k D E O,k K S B,k F J A,k D G Q,k J M L,k L F I,k B G M,k A S E,k I O S,k I Q D,k B E M,k E B B,k L F B,k G S J,k A M K,k D G S,k I I L,k E J O,k D A O]), ([P G J M,P A B D,P R S T,N I L Q,P E I L,N M Q R,N F I L],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k E A L,k E G I,k B A F,k E I M,k B G J,k J D K,k D J S,k D S M,k J J L,k J J T,k E S I,k F L S,k B I T,k E A O,k E B B,k G D M,k A S G,k B A E,k J B T,k B I F,k E A M,k D G S,k E J O,k D A O,k G S B,k G S J,k K I B,k G E D,k E J F,k J O I,k F R J,k J B B,k D T K,k D A S,k I F B]),
  ([P A B D,N J M O,P R S T,N I L Q,P E I L,P G K O,P M O Q,P I J M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k L F J,k B G E,k F Q K,k E I M,k J M F,k E D D,k E D I,k A O A,k J B S,k J D J,k J D K,k A Q K,k D M D,k D S F,k E B L,k E S I,k F G I,k F I I,k F L S,k E I D,k E I T,k E J A,k A I I,k A M B,k A S K,k D E Q,k D G I,k G K T,k I D E,k I K Q,k K S B,k L F K,k D T B,k E E O,k G R E,k G E F,k I Q A,k D A L,k D J D,k F S I]), ([N D E I,P D F J,N A L Q,N E I J,N B L Q,P J M Q,N F G K,N J M O,N I Q R,P F G J,N D I J],[k A K I,k D G B,k G R E,k D G I,k B T E,k D A L,k G O B,k G F F,k F R R,k G D O]),
  ([N F I L,P J M Q,N A B D,N J M O,P F G J,P R S T,N I L Q,P E G M,P G K O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B L F,k D M Q,k E A L,k J E K,k J D J,k J M F,k B Q O,k B K L,k E S I,k F G I,k F I I,k F L S,k D J D,k D O E,k E B M,k G O K,k K S L,k I E M,k I Q F,k G F O,k K Q K,k D E L,k J L K,k J O Q,k L F M,k G M G,k I R J,k D A E,k D I I,k F R Q,k G F R,k G M R,k B R I,k I B M]), ([N F J M,N E F G,N B I J,P G K O,N J M O],[k A A K,k D O E,k J D S,k G F O,k D E L]),
  ([N D E F,P G K R,N I Q R,N B L Q,P B E F,N E F G,N F I J],[k D E L,k D E O,k J F O,k G M S]), ([P D E I,N G J M,N J M O,P R S T,N A L Q,P F I L,N B L Q,N F I J,P J M Q,N E L Q,P G K O,P I M Q,N A B D,N K R S,P F K O,N D E K,P E I L],[k A A G,k A A K,k A A L,k A A M,k D K G,k D Q E,k D T B,k E A D,k F A E,k G M G,k J J R,k G O L,k J L K,k J O Q,k E E E,k G F Q,k I R R,k A K K,k B R Q,k G M R,k I B M,k I B O,k B R I,k B R L,k D L D,k G F R,k G F K,k I R Q,k D I I,k G O F,k B S R,k I R J,k L F Q,k G O I,k I O J,k G F E,k L F R,k E M L,k D M S,k D M T,k J O O,k G D Q,k D L S,k F R S,k I R S,k D G I])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P D E F,P D G J,N E I J,N A L Q,N A B D,N B E J,N D E I,P G K O,P J K R,P R S T,P E J M,P J M Q,P E F L],[k A A G,k A A I,k A A K,k A A M,k A A O,k A J A,k B S S,k E T F,k B D R,k I K S,k G D R,k J I R,k E D T,k F M M,k I Q T,k I Q S,k D G B,k B S E,k G T T,k G D O,k B R L,k G F G]), ([N E F J,N I Q R,P D G J,P G K M,N D E I,N B L Q,P E F I,N E L Q,N A B D,P J K R,N F I M,N D E F],[k A A G,k A A I,k A A L,k A A M,k A A O,k D E Q,k J J O,k B Q O,k J D Q,k J F Q,k E G O,k G M S,k I Q J,k G F E,k G S F,k B R L]),
  ([N I Q R,P J M Q,N E I J,N B L Q,N A L Q,N D E I,N J M O,P F G J,N D I J,P G K O,N E L Q,P D G J,P G K M,P E F I,N A B D,P J K R,N F I M,N D E F],[k L G A,k I Q A,k D J D,k J D S,k L F M]), ([N G J M,P G K M,P R S T,P G K O],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B E D,k B E G,k K R L,k L F A,k B D G,k E D D,k J J O,k B Q O,k B G G,k J S S,k E D I,k E D J,k J K B,k K R B,k B Q T,k E G O,k E S I,k F G I,k F I I,k F L S,k F M T,k B O O,k D M D,k D S F,k E B L,k D K G,k D Q E,k D T B,k L B A,k J S F,k J K D,k A I I,k A M B,k A S K,k B B Q,k F L B,k L F L,k E E E,k G K M,k G K T,k I D E,k I K Q,k J E E,k G F Q,k K S B,k D F M,k B O G,k E D O,k E E O,k B J B,k L F O,k L F S,k A K F,k D G I,k G O B,k I L G,k L F T,k D E O,k I O S,k L G B,k J O Q,k K Q L,k K Q M]),
  ([P F G J,P I L T,P E F I,N A B E,N I L M,P G J M,N E L M],[k J B T,k I I J,k F E B,k B R S]), ([P I Q R,N D E I,P F J M,N B L M,P E F I,N I L M,P G J M,N E L M,P D J M,N A B D,P E I L,P F K O,P I M Q,P R S T],[k A A G,k A A I,k A A L,k A A M,k F G F,k F L J,k J O Q,k D J R,k J J L,k A I D,k A R F,k A J K,k B E I,k G S B,k D F F,k G S G,k B R G,k G J J,k B R Q,k G I L,k E L E,k L G E,k A M K,k D G S,k I I F,k K B K]),
  ([N B D F,N D E I,N E L Q,N D I M,P F K O,P F J M,P M O Q,N A B D],[k B R G,k B R I,k G S B,k I B J,k I Q J]), ([N F G J,N B E G,N A L Q,P E I Q,N D F J,P B D F],[k A A I,k A A L,k A A M,k D S M,k J J L,k A T F,k D G S,k A T E,k G F B,k B T G,k G D O,k F Q L]),
  ([N D E I,N D E F,P G K M,P G K O,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K R L,k L F A,k L G D,k D F S,k B G J,k D J S,k E D D,k J J L,k J J O,k B Q O,k J S S,k E D I,k E D J,k J K B,k J J M,k J J T,k A J K,k B E I,k B Q T,k E G O,k E S I,k F G I,k F I I,k F L S,k F M T,k B O O,k D M D,k D S F,k E B L,k B G T,k D F F,k J S F,k A I I,k A M B,k B B Q,k F L B,k L F L,k E E E,k G K M,k G K T,k I D E,k J E E,k B R O,k D E O,k K S B,k B O G,k D L R,k E B B,k E G I,k J M L,k B J B,k A I G,k A S G,k G M O,k I O S,k G J T,k L G F,k L G G,k D G B,k G J R,k L G I,k I I J,k D E L,k J D O,k I Q J,k G S F,k G S G,k D L D,k B R Q,k L F R,k G I L,k B R S,k G D O]), ([N D E F,P G K M,P R S T,P G K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K R L,k L F A,k L G D,k L G J,k B G J,k B D R,k E D D,k J J L,k J J O,k B Q O,k J S S,k E D I,k J K B,k J J M,k J J T,k A E L,k A I R,k A J B,k E D T,k B Q T,k E G O,k E S I,k F G I,k D M D,k D S F,k E B L,k L B A,k F D F,k F G O,k B I F,k J S F,k J K D,k A E A,k A I I,k G M G,k E I M,k F A A,k F A E,k E E E,k G K M,k G K T,k B D O,k E B T,k J O I,k J O Q,k K S B,k A D T,k A I F,k I R K,k I R R,k D R R,k E B B,k E D O,k B A R,k G J Q,k G M O,k D F E,k B S T,k A O E,k J F Q,k D E Q,k I R L,k D J G,k G J R,k B R F,k B R I,k G T K,k A J E,k D T K,k I J K,k I R O,k G A M,k D F F]),
  ([P E G J,N J R S,P G K O,N D I M,N B L M,P G J M,P M O Q,N F L Q,N A B D,N E F I,N I Q R,N E I Q],[k I G F,k I R O,k J F J,k D K O,k I B L,k G J S,k B R L]), ([P D E I,N A L Q,N B F G,P G K O,N D I M,N B L M,P G J M,P M O Q,N F L Q,N A B D,N E F I,N D E J,P J K R,P R S T,N B L Q,P E I L],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k B G L,k F A E,k G M G,k D O Q,k J J L,k J O I,k J O Q,k D M T,k I R R,k L G L,k B S T,k D F F,k F Q M,k G F D,k G D Q]),
  ([P G K M,P G K O,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K R L,k L F A,k L G D,k L G K,k B G J,k D J S,k D S M,k E D D,k J J L,k J J O,k B Q O,k J S S,k E D I,k E D J,k J K B,k J J M,k J J T,k E S K,k B Q T,k E G O,k E S I,k F G I,k F I I,k F L S,k F M T,k B O O,k D M D,k D S F,k E B L,k B G T,k L B A,k D M G,k J S F,k A I I,k G M E,k A M B,k A S K,k B B Q,k F L B,k L F L,k E E E,k G K M,k G K T,k I D E,k I K Q,k J E E,k B R O,k K S B,k B O G,k D R R,k E G I,k J M L,k B J B,k A I G,k B B M,k G M O,k J B T,k G J Q,k G K A,k E S M,k L G M,k A J K,k B S S,k D F F,k I G F,k I G J,k K A K,k J F J,k E M R,k J R O,k D G A,k I B L,k J I R,k G O A,k B R L,k I Q R,k G F G,k D K O]), ([P D E F,N A L Q,P R S T,P G K O,N A B D,P J K R,N D E I,P F O Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k L G O,k F O M,k E T I,k D J S,k J J L,k B F M,k B M S,k I K G,k A J K,k J M B,k E E D,k A K I,k B S S,k D F I,k D J T,k A K G,k D G D,k G D R,k B R O,k I Q T,k E R M,k F F R,k J I R,k A D Q,k E M R,k I J A,k I L F,k A D L,k F M T,k E D I,k E E G,k G L M,k F T J,k I B E,k B T L]),
  ([N D E F,P J K R,P R S T,P D G J,N E F I],[k A A A,k A A G,k A A I,k A A L,k A A M,k K D O,k D E O,k E D D,k J E E,k J G K,k I M R,k F J T]), ([P E F Q,P B D I,P G K O,P F I O,P R S T,P F L R,P D E F,P A D E],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K R L,k L G O,k E O A,k E O B,k G B D,k E I G,k B D R,k J J L,k B R A,k B F M,k B B R,k J J G,k E M J,k E D T,k J M B,k J Q M,k E D L,k G Q R,k D J T,k J S G,k G Q I,k E E E,k I B E,k J G K,k B R L,k G F K])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N D E I,N E F I,P R S T,N A B D,P G K O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K R L,k L G O,k B D R,k D J S,k J J L,k B Q O,k B R A,k J S S,k B F M,k E D T,k A J K,k E D S,k J M B,k D F I,k D J T,k I I Q,k B A Q,k J G F,k F M M,k J M R,k J S G,k E E E,k L G R,k E T I,k L G Q,k I K G,k E S I,k A K I,k B S S,k E D I,k E E G,k J G B,k A K G,k D G D,k E M Q,k B R O,k I Q O,k L G S,k I Q T,k E R M,k F F R,k A D M,k G L M,k F T J,k I B E,k B T L]), ([N L Q R,P D E I,P G K O,N G K M],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k B F M,k E D I,k J J L,k E E G,k J M B,k F A B,k D O R,k I J Q,k E T Q,k D F I]),
  ([N E F I,N A B D,P G K O,P R S T],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k K R L,k L G O,k L G T,k D M O,k E D D,k J J L,k B Q O,k B F M,k L I A,k B Q T,k J M B,k F G I,k F M J,k F M T,k A I I,k J K B,k B B Q,k G K T,k J S F,k J E E,k K R K,k E E E,k I J A,k K R F]), ([P L Q R,N A B D,P G K O,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K R L,k L G O,k L I B,k E S I,k F G I,k F I I,k F L S,k F Q E,k J S M,k B D R,k E D D,k J J L,k B Q O,k J S S,k B F I,k B F M,k J K B,k A I I,k A M B,k A S K,k B E E,k B Q T,k E D S,k J K D,k B K G,k J M B,k D S F,k E B L,k G K T,k I D E,k I K Q,k J S F,k I O T,k J S O,k D J T,k D S O,k G K M,k K R K,k B R O,k E E Q,k I J Q,k G M Q,k K D R,k J O Q,k K R E,k I D A,k I K O,k J F R,k B R G,k G E B,k G M J,k F S B,k I A J,k B T L]),
  ([N A B D,P G K O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k K R L,k L G O,k L I B,k L I D,k J J L,k B R A,k B F M,k F I S,k E D I,k E E G,k J Q M,k L I A,k J M B,k J S G,k D J T,k D S O,k E E E,k K L M,k B R F,k D I A,k J D J,k F B J,k F E A,k A L G,k A L F,k D I S,k B R O,k K L Q,k B R L,k B T L,k G F E,k F S G,k I S L,k G B T,k E R B]), ([N D F I,P E F I,P R S T,P D F Q,P D G K,P G K O],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k I A J,k L I E,k F I S,k B D R,k D A M,k E D T,k G B K,k I S K,k E R B]),
  ([P E F I,P F I L,P R S T,P I L Q,P D G K,P G K O,P J K R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k I M Q,k I O R,k L F A,k L I E,k I B E,k J M J,k F J T,k B F M,k E J E,k E K E,k J M B,k G R R,k I A F,k A F D,k A S L,k D B E,k I F J,k L I F,k I D T,k E J L,k E J M,k I S I,k J B O,k E D L]), ([N L Q R,P G K O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K R L,k L G O,k L I E,k B D R,k E D I,k J J L,k D R M,k E E G,k J Q M,k B R A,k B F M,k L I A,k E D T,k E I T,k J S G,k J M B,k E E E,k D G D,k D J T,k D S O,k I R T,k E K B,k K L M,k E J E,k D A T,k D I A,k G R R,k G T T,k I B E,k J D J,k E K E,k L I G,k A F D,k L G R,k D B E,k E I G,k E I I,k I Q S,k J A E,k E R M,k I F E,k G D B]),
  ([P G K O,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k K R L,k L G O,k L I E,k L I I,k B D R,k D O Q,k E D D,k J J L,k B Q O,k B F M,k E S I,k F L S,k F Q E,k E I J,k B Q T,k E D S,k J M B,k A E A,k G D M,k A S K,k J K B,k D F I,k D J T,k G B A,k I K Q,k J S F,k I J Q,k F S L,k E E E,k E I M,k D A T,k G T T,k I A F,k G E E,k E J F,k F S D,k J B B,k D B E,k I F E]), ([P R S T],[k A A A,k A A G,k A A L,k A A O,k A A Q,k L I J,k B Q O,k E F J,k E F I,k J Q M,k J M F,k F Q E]),
  ([N L M O,N G J L,P F G K,N D E F],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k L I K,k E E F,k E F D,k B Q O,k E E G,k E E I,k E F Q,k E G S,k B K T,k B Q Q,k B O O,k F M E,k J M Q,k J Q Q,k B G B,k B M M,k D E O,k J M F,k J M I,k F J D,k F K T,k F L G,k J D K,k I G B,k D E Q,k D E M,k I I G,k J E O]), ([P E L M,P F G K,N D E F,N E L Q],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k L I K,k A S G,k E D D,k J J L,k B Q O,k E G S,k E G I,k B O A,k A T F,k B Q Q,k L I L,k K M Q,k B M M,k J M I,k J Q K,k F L G,k I I I]),
  ([P A B D,P D G K,N G K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k B G E,k A A R,k B E J,k B G J,k D O Q,k J J L,k B Q O,k E F J,k E F Q,k E G T,k B G D,k B G O,k E I J,k A L S,k B Q Q,k E E T,k E F I,k E R Q,k J Q M,k D F J,k B G B,k B O R,k B K L,k J M F,k F S J,k F S L,k F O L,k E S A,k F K T,k F M J,k D G F,k A D R,k F T K,k D F S,k I J R,k D M O,k J D K,k F T O,k F S T,k E I R,k D G D,k E I A,k D G M,k I T M,k B G G,k F O F,k D E Q,k A Q I,k I D J,k B F K,k A F J,k I T L,k D T O,k D B B,k G G A,k L I M,k I D K,k D D K,k D G O,k G S M,k B G A,k B I O,k E F O,k I G Q,k I G R,k F O G,k D B L,k J E O,k J E R,k J F T,k G A D,k F O T,k I G S,k E F F,k F S R,k I D M,k D B I]), ([P G J L,P F G J,N G K M,N F J M,N A B D,P D G J,P E F J,P E G L],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k L I K,k A T J,k A Q A,k B Q O,k E F Q,k E G S,k E G T,k A T I,k B Q Q,k F G S,k J Q M,k B M M,k B O R,k B R O,k J M F,k F D J,k F G D,k F K T,k G R T,k G G Q,k G I B,k G I E,k D D E,k I G A,k I J R,k B R F,k B R M,k B R S,k D G D,k G G T,k B G G,k F O F,k D J D,k I F I,k E F E,k J Q I,k J R R,k E L J,k I T I]),
  ([P F J L,N K M O,N A B D,P D G K,N I L M,P E F J,P F G K,N G J L,P E F L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k L I K,k A O J,k B A T,k B K I,k B Q O,k E E G,k E E I,k E F Q,k E G S,k B G G,k B Q Q,k E G O,k B O O,k F G S,k J M Q,k B M M,k J K G,k F J L,k B R O,k J M F,k B E S,k F D L,k F G D,k F K T,k E F B,k G T G,k G G Q,k G I E,k D D D,k I G R,k I I B,k E F E,k G R J,k B R F,k D I E,k G G T,k G I A,k I G Q,k D J D,k D J I,k B R S,k J Q I,k I G S,k E L J,k G F S,k I T I,k B R M,k I F I]), ([P D F G,P F G K,N A B D],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k J J L,k B Q O,k E B Q,k E G S,k A T F,k B Q Q,k F F S,k F K K,k J M Q,k J Q M,k B D D,k B M M,k G F R,k G R E,k J M F,k B R J,k F A D,k F G D,k I J R,k G K G,k G R J,k A J J,k G G Q,k I M I])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P F G K,N I L M,P D G K,N A B D,N D E F],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k L I K,k L I S,k J L T,k J J L,k B Q O,k E F Q,k E G S,k E G T,k A I K,k B R F,k J J Q,k A L S,k A T F,k B Q Q,k F G S,k F M E,k J M R,k J Q M,k D F K,k B G B,k B M M,k B O R,k B R O,k D E O,k J M F,k F J J,k F D J,k F G D,k F K T,k J F B,k J F D,k G T G,k D E Q,k D F A,k I G R,k L I Q,k J K G,k D I E,k I G Q,k D E M,k J E O,k G G T,k L I R,k D I S,k F O F]), ([N I L M,N D E F,P D G K,N G K O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k L I K,k L I O,k B E J,k B Q O,k E F J,k E G T,k L I T,k B Q Q,k E E T,k E F I,k J Q M,k D T L,k B O R,k B K L,k J M F,k F O L,k F G D,k F I E,k F K T,k D T O,k G I D,k G T G,k I J R,k A E G,k D T M,k D B T,k F O F,k I M J,k D G D,k G G Q]),
  ([N D E F,P D G K,N G K O],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k L I K,k L I O,k L J A,k B G J,k J J L,k B Q O,k E F J,k E F Q,k B I L,k B I O,k B Q Q,k E F I,k J M R,k J Q M,k B G S,k E F D,k B G B,k J M F,k J M I,k E S A,k F G D,k F I E,k F K T,k F M J,k G A B,k B S M,k G I D,k I B F,k B T T,k J D K,k A A T,k E M F,k B R M,k B R Q,k E Q S,k D E Q,k B S J,k A I D,k I D S,k G J I,k E A R,k E E F,k J Q K,k F Q D,k J Q Q,k G M D,k I O J,k D T B,k D J D,k G R T,k G G T,k B R F]), ([P D G K,N G K O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k L I O,k L J B,k B G J,k J J L,k B Q O,k E F J,k E F Q,k E G T,k B G O,k A L S,k B Q Q,k E F I,k F F S,k J Q M,k B G B,k B O R,k J M F,k G F O,k E S A,k F G D,k F M J,k D O B,k G G M,k G K G,k D M O,k J D K,k E S R,k B T Q,k D O A,k J G T,k F O F,k I L D,k B F K,k A K D,k B R M,k G G B,k G I B,k G I D,k F T Q,k D Q B,k E F D,k A B B,k G F Q,k B I O,k B S B,k D F M,k G I T]),
  ([P D E F,N I L M,N G K O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k L J D,k D S L,k B Q O,k E F J,k E G T,k D K R,k E S K,k B Q Q,k F F S,k J Q M,k J M F,k D M J,k B O R,k G F O,k F M J,k J D A,k J D K,k D K Q,k D O A,k F O F]), ([N K M O,N I L M,N G K O,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k L J D,k L J E,k B G E,k J L T,k D J R,k J J L,k B Q O,k E F J,k E B Q,k B T M,k D K Q,k D K R,k D L A,k J J Q,k J M D,k B Q Q,k F F S,k J Q M,k J M F,k J Q G,k B D D,k E S A,k F G D,k F K T,k F M J,k E Q B,k G J D,k G K G,k I I A,k J D A,k J L B,k B S K,k D F J,k A T R,k G F Q,k G G O,k A T Q,k D Q A,k I L O,k D E T,k F T R,k A J J,k I G O,k B R J,k D J I,k G G E]),
  ([N J K M,N G K O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L J D,k B K I,k J J L,k E F J,k B T M,k D K R,k B F L,k D O R,k F F S,k J Q M,k B K M,k J M F,k G F Q,k F O L,k E S A,k F K T,k A B R,k D F I,k D L B,k I J R,k I M J,k D G D,k F T T]), ([N I L M,N G K O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L J D,k L J G,k D O O,k E F J,k D K R,k J M B,k J Q M,k J M F,k D K Q,k L J F,k F K T,k E I J,k I I A,k D F J]),
  ([P A B D,N E L Q,N L M O,P B D G],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k L I K,k B I M,k B G J,k J L T,k D J S,k D O Q,k J J L,k B Q O,k E G S,k B G O,k B G S,k F R J,k E I J,k B Q Q,k E R Q,k J M R,k D F F,k B M M,k F S L,k E Q S,k J M I,k D K E,k D K G,k A R F,k I O M,k I I I,k J Q Q,k J Q K,k F Q D]), ([P G J L,P E G J,N E L Q,P I L M,P A D G],[k A A A,k A A G,k A A I,k A A L,k A A O,k A A Q,k L I K,k B I L,k B G J,k B Q O,k E G S,k B G S,k B Q Q,k J Q M,k B M M,k J M F,k J M I,k A Q S,k E S A,k A R F,k G A A,k I I I,k D K G,k J Q K,k I O M,k F Q D,k J Q Q]),
  ([N D E G,N G K O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k L I K,k D F J,k L J D,k L J I,k B E J,k B G J,k B Q O,k E F J,k E B Q,k B T M,k D B A,k D K R,k D L A,k I A Q,k B I L,k B I O,k D F G,k B G O,k B Q Q,k J M R,k J Q M,k A B R,k B K M,k J M F,k J M I,k J Q G,k B G S,k B D D,k F O L,k E S A,k F G D,k F K T,k F M J,k D L B,k B S M,k D F S,k D I L,k I M J,k E M F,k E O O,k F T T,k A I D,k I T M,k D G I,k L J J,k L J K,k B R Q,k D S T,k E E F,k A R R,k G J I,k G J K,k G J F,k I D R,k B R J,k F B Q,k G F M,k J G T,k D I B,k I L A,k L I L,k A J I]), ([N G K O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k L J D,k L J I,k L J L,k B E J,k B G J,k D O Q,k D S M,k J J L,k B Q O,k E F J,k E B Q,k D K R,k B I O,k I A O,k B G O,k E I J,k E T M,k G F D,k B Q Q,k F F S,k J M R,k J Q M,k B K M,k J M F,k J M I,k D S D,k E B I,k A Q G,k B D D,k G F Q,k F F J,k J L B,k F O L,k F G D,k D Q B,k B A M,k G G O,k G G R,k G K G,k D Q L,k I L O,k B T A,k B F S,k A J J,k J Q K,k B R J,k J D D,k G I A,k A T O,k D M G,k D J L,k A T Q,k E M K,k I L M,k D E T]),
  ([P D E G,N A B D,N L M O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k L J M,k D S D,k E B I,k D O Q,k D S M,k J J L,k B Q O,k E B Q,k E F Q,k E G S,k E T K,k E T M,k G F D,k B Q Q,k J M R,k J Q M,k B D D,k B G B,k B M M,k F F J,k J L B,k B F O,k J K B,k J K E,k J K F,k J L A,k F G D,k B A M,k G G O,k G G R,k G K G,k D Q L,k I L O,k I L R,k B F Q,k B F S,k A J J,k B T A,k J K S,k J Q K,k B R J,k E S E,k J D D,k G I A,k D A B,k D M G,k D J L,k G A L,k E M K,k I L M,k J E G,k D E T]), ([N A B D,P I L M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k L J M,k B I L,k B I O,k B G J,k J J L,k B Q O,k E G S,k L J O,k B G S,k B Q Q,k F G S,k J M R,k J Q M,k D F F,k B M M,k B R O,k J K B,k J K F,k J M I,k F D R,k F G D,k F K T,k I E J,k B T T,k D F S,k B R L,k E Q S,k F A F,k G I B,k I I I,k D K G,k J Q K,k I O M,k F Q D,k J Q Q]),
  ([P I L M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k L J M,k L J Q,k B I O,k D O Q,k J J L,k B Q O,k E G S,k A A R,k E I J,k B Q Q,k J Q M,k D F F,k B M M,k J K B,k J K F,k J M I,k E S A,k F K T,k F T K,k D D E,k D F S,k D G O,k E L F,k E I R,k I I I,k I T M,k J Q K,k A S G]), ([P A B D],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k L J M,k L J R,k D O Q,k D S M,k J J L,k B Q O,k E G S,k E B T,k E I J,k B Q Q,k J Q M,k D F F,k B M M,k J K B,k J K F,k E S A,k F K T,k F M J,k F T K,k G A E,k D F R,k I G T,k I J Q,k I J S,k D M M,k J D J,k E I R,k J K I,k B T S,k F S S,k E I A,k I T J,k I T M,k J J O,k D E L,k J Q T,k I D O,k D B I,k I G A,k D B J,k I D M,k D G S,k J R Q,k E B K,k E J O,k I T K,k G S K,k J F L,k D A R])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N B D F,P E G J],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k L I K,k L J M,k L J R,k L J S,k J J L,k B Q O,k E B Q,k E G S,k E G T,k B R F,k B R I,k B R J,k B Q Q,k F G S,k J M R,k J Q M,k B M M,k B O R,k B R O,k J K B,k J K F,k F D R,k F D J,k F G D,k F K T,k I E J,k G R T,k G T E,k G I F,k D D D,k I G T,k I J Q,k B R L,k D S O,k D T B,k B S A,k G I B,k B G G,k F O F,k I F L,k E B J,k J Q I,k J R R,k E L J,k I T K]), ([N I S T,P B D F,N G L Q,N E F K,P J M O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k L J M,k L J R,k J Q G,k B D S,k J J L,k B Q O,k E G F,k E G S,k D O J,k B Q Q,k J K L,k J K R,k B L R,k B M M,k B K L,k J E G,k J K B,k J K F,k F O L,k F G D,k F K T,k F M J,k J Q J,k B S L,k G G S,k D M M,k J D J,k D S J,k E M F,k D G S,k G M A,k I G A,k D G L,k D E L,k E S R,k G G M,k J G T,k I L J]),
  ([N E F L,N B E G,N M Q R,N F L Q,P E K M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k L I K,k L J M,k L J S,k I L I,k J J L,k B Q O,k E F Q,k E G S,k D M B,k D B R,k B Q Q,k F F S,k J K S,k B G B,k B M M,k G F Q,k I L B,k I L D,k I L J,k G I J,k A K E,k B R R,k A K M]), ([N D E G],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k L J M,k L J R,k L J S,k B D R,k J J L,k B Q O,k E G S,k B D Q,k D F F,k B Q Q,k F G S,k J M R,k J Q M,k D F L,k L J T,k B M M,k B R O,k F K I,k J K B,k J K F,k F D R,k E S A,k F G D,k F K T,k F M J,k A Q A,k I E J,k G A E,k G A R,k G I F,k I G T,k I J Q,k I J R,k D I K,k J D J,k G G Q,k B R L,k A D E,k J K I,k B S A,k B T S,k G F T,k D G D,k G I B,k J J O,k B G G,k D K G,k D A A,k D J I,k F O T,k I G S,k L K A,k F B Q,k J G T,k L K B,k F T M,k D B K,k D B Q,k I G A,k J E G,k D G S,k G G S]),
  ([P D E K],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k L J M,k L J R,k L K D,k J J L,k B Q O,k E G S,k E T T,k G G D,k B Q Q,k F A K,k F F S,k J Q M,k B M M,k K R K,k J K B,k J K F,k J J O,k E S A,k F G D,k A R T,k F T R,k G I R,k G J D,k B T D,k F S Q]), ([],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k L I K,k L J M,k L J R,k L J S,k L K D,k L K E,k D O Q,k D S M,k J J L,k B Q O,k E B Q,k E G S,k B D O,k E T T,k E T M,k G F D,k B Q Q,k F F S,k J M R,k J Q M,k B D M,k B D D,k B M M,k G F Q,k K R K,k F F J,k J L B,k J K B,k J K F,k B T R,k D O R,k J J O,k B A J,k E S A,k F G D,k B G G,k D G K,k G G O,k G K G,k G J A,k I L O,k I L Q,k I L R,k A J J,k A K M,k B S F,k B R J,k B R R,k A B E,k G I S,k F T R,k D M B,k G G E,k F O T,k J L D,k D J I,k D E A,k I G O,k J B T,k D A B,k D M G,k G A J,k E K K,k J E I,k D B Q])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))) (.node (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.leaf rs25)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [N Q R S,N M O Q] := by by_contra hne; exact p4 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 10 11 12 <;> first | rfl | exact absurd ⟨N M O Q, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, p6⟩
  have he7 : EvalCl fn [N B D E,N O R S] := by by_contra hne; exact p7 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne)⟩
  have he8 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [N J K O] := ⟨N J K O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 11 <;> first | rfl | exact absurd hv p9⟩
  have he10 : EvalCl fn [P G I L] := ⟨P G I L, List.Mem.head _, p10.1⟩
  have he11 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p10.2⟩
  have he12 : EvalCl fn [P J L Q] := ⟨P J L Q, List.Mem.head _, p11⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he0
    · exact he1
    · exact he2
    · exact he3
    · exact he4
    · exact he5
    · exact he6
    · exact he7
    · exact he8
    · exact he9
    · exact he10
    · exact he11
    · exact he12
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1.main
